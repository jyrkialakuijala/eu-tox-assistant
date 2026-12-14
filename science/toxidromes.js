// Naive Bayes classification of clinical findings into toxidromes, and
// selection of the next finding to ask about by expected information gain.
//
// Model: findings are conditionally independent given the toxidrome. The
// likelihood table P(finding | toxidrome) is built from the expert-elicited
// "typical" findings in data/toxicology_reference.json: the typical value gets
// probability p (its strength), the other values share 1 - p equally. p < 1 is
// the regularisation: no single atypical finding can drive a posterior to
// zero. A background class with uniform likelihoods ("unspecified") absorbs
// patterns that fit no toxidrome. Missing findings are marginalised out, which
// under the independence assumption means they are skipped.

export const BACKGROUND_CLASS = "unspecified";

export function buildLikelihoodTable(toxidromeReference) {
  const { features, classes, strengths } = toxidromeReference;
  const table = {};
  for (const [classId, definition] of Object.entries(classes)) {
    table[classId] = {};
    for (const [feature, values] of Object.entries(features)) {
      const typical = definition.typical[feature];
      const uniform = 1 / values.length;
      table[classId][feature] = {};
      for (const value of values) {
        if (!typical) {
          table[classId][feature][value] = uniform;
        } else {
          const [typicalValue, strengthName] = typical;
          if (!values.includes(typicalValue)) throw new Error(`${classId}.${feature}: unknown value ${typicalValue}`);
          const strength = strengths[strengthName];
          if (!(strength > uniform && strength < 1)) throw new Error(`${classId}.${feature}: strength must lie in (1/n, 1)`);
          table[classId][feature][value] = value === typicalValue ? strength : (1 - strength) / (values.length - 1);
        }
      }
    }
  }
  table[BACKGROUND_CLASS] = {};
  for (const [feature, values] of Object.entries(features)) {
    table[BACKGROUND_CLASS][feature] = Object.fromEntries(values.map((value) => [value, 1 / values.length]));
  }
  return table;
}

function validateFindings(features, findings) {
  for (const [feature, value] of Object.entries(findings)) {
    if (!features[feature]) throw new Error(`unknown feature ${feature}`);
    if (!features[feature].includes(value)) throw new Error(`unknown value ${value} of feature ${feature}`);
  }
}

// Prior weights per class, not necessarily normalised. A class left out of
// `priors` keeps the weight 1, so that the background class cannot be dropped
// by omission; an unknown class id is an error.
function priorWeights(classIds, priors) {
  const weights = classIds.map(() => 1);
  for (const [classId, weight] of Object.entries(priors ?? {})) {
    const index = classIds.indexOf(classId);
    if (index < 0) throw new Error(`unknown class ${classId} in priors`);
    if (!(Number.isFinite(weight) && weight >= 0)) throw new RangeError(`prior of ${classId} must be finite and non-negative`);
    weights[index] = weight;
  }
  if (!weights.some((weight) => weight > 0)) throw new RangeError("at least one prior must be positive");
  return weights;
}

// findings: { feature: value } for the observed features only.
// priors: optional { classId: weight }; see priorWeights.
// Returns { posteriors, likelihoodsVerified, strengths }: posteriors is the
// list of { id, posterior } sorted by descending posterior; likelihoodsVerified
// repeats the verified flag of the likelihood table in the reference data, so
// that no consumer can show a posterior without knowing whether the numbers
// behind it are expert-elicited priors (false) or validated (true).
export function classifyToxidrome(toxidromeReference, findings, { priors = null, table = null } = {}) {
  validateFindings(toxidromeReference.features, findings);
  const likelihood = table ?? buildLikelihoodTable(toxidromeReference);
  const classIds = Object.keys(likelihood);
  const weights = priorWeights(classIds, priors);
  const logScores = classIds.map((classId, index) => {
    let logScore = weights[index] > 0 ? Math.log(weights[index]) : -Infinity;
    for (const [feature, value] of Object.entries(findings)) logScore += Math.log(likelihood[classId][feature][value]);
    return logScore;
  });
  // Normalise in the log domain (log-sum-exp) to avoid underflow. The maximum
  // is finite: some prior is positive and every likelihood is positive.
  const maximum = Math.max(...logScores);
  const normaliser = maximum + Math.log(logScores.reduce((sum, logScore) => sum + Math.exp(logScore - maximum), 0));
  const posteriors = classIds
    .map((id, index) => ({ id, posterior: Math.exp(logScores[index] - normaliser) }))
    .sort((a, b) => b.posterior - a.posterior);
  return { posteriors, likelihoodsVerified: toxidromeReference.verified === true, strengths: { ...toxidromeReference.strengths } };
}

// Shannon entropy in bits of a list of { posterior }.
export function posteriorEntropy(posteriors) {
  return -posteriors.reduce((sum, { posterior }) => sum + (posterior > 0 ? posterior * Math.log2(posterior) : 0), 0);
}

// For each feature not yet observed: the expected reduction of posterior
// entropy (mutual information between the feature and the class, in bits,
// given the findings so far). The feature with the largest value is the most
// useful one to examine next. Returns features sorted by descending gain.
export function expectedInformationGain(toxidromeReference, findings, { priors = null } = {}) {
  const table = buildLikelihoodTable(toxidromeReference);
  const current = classifyToxidrome(toxidromeReference, findings, { priors, table }).posteriors;
  const currentEntropy = posteriorEntropy(current);
  const gains = [];
  for (const [feature, values] of Object.entries(toxidromeReference.features)) {
    if (feature in findings) continue;
    let expectedEntropy = 0;
    for (const value of values) {
      // Predictive probability of this value under the current posterior.
      const predictive = current.reduce((sum, { id, posterior }) => sum + posterior * table[id][feature][value], 0);
      if (predictive <= 0) continue;
      const updated = classifyToxidrome(toxidromeReference, { ...findings, [feature]: value }, { priors, table }).posteriors;
      expectedEntropy += predictive * posteriorEntropy(updated);
    }
    gains.push({ feature, gain: currentEntropy - expectedEntropy });
  }
  return gains.sort((a, b) => b.gain - a.gain);
}
