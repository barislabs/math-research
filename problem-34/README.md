# Problem 34 on products that are perfect powers

For each fixed pair of integers $1<k<d$, the proposed order of growth
$n^{k/d}$ holds **exactly when $k=2$ and $d=3$**. This is true both when
the factors must be distinct and when they may repeat.

Fleiner, Juhász, Kövér, Pach and Sándor ask how many numbers must be
removed from $1,\ldots,n$ to prevent a
product of $k$ remaining numbers from being a perfect $d$th power. For
cube pairs, $2\cdot4=2^3$ forces at least one of 2 and 4 to be removed
when $n\ge4$. For pairs and fourth powers with repetition allowed,
$4\cdot4=2^4$ forces 4 itself to be removed when $n\ge4$. The paper's
exception for groups of $d$ equal entries is vacuous in the range $k<d$.
[Published Problem 34](https://www.research-collection.ethz.ch/server/api/core/bitstreams/1948a85b-de64-4a27-a516-1f024db571c8/content#page=24) · [Preprint Problem 28](https://arxiv.org/pdf/2405.12088#page=27)

## The limit for every fixed pair

Put $q=d-k$ and define

$$
A(k,q)=\min_{0<y\le1} y^{-q/k}\sum_{j=0}^{q} y^j.
$$

Divide either minimum deletion count by $n^{k/d}$ and let $n$ tend to infinity.

| Threshold | Limit of each ratio |
| --- | --- |
| $A(k,q)<2$ | Zero |
| $A(k,q)=2$ | The same positive finite constant for both counts |
| $A(k,q)>2$ | $+\infty$ |

Equality occurs exactly at $(k,d)=(2,3)$. The minimum in the definition
of $A$ is attained. The limits hold along all positive integer cutoffs.

## Lean proof

The three main theorems are in [Complete.lean](../Problem34/Complete.lean).

| Lean declaration | Statement |
| --- | --- |
| `Problem34.problem34_published_iff` | The simultaneous chain of inequalities in the published question holds exactly for pairs and cubes. |
| `Problem34.problem34_theta_iff` | For each tuple rule, the deletion count is bounded above and below by positive constant multiples of $n^{k/d}$ exactly for pairs and cubes. |
| `Problem34.problem34_limit_classification` | The three normalised limits and the equality case in the table above. |

[`Base.lean`](../Problem34/Base.lean) connects the deletion minima to the
paper's maximum sizes through `Problem34.deletionCount_complement_card`.
[`UpperLimit.lean`](../Problem34/UpperLimit.lean) bounds the number of
deletions below the threshold. For $k\ge3$ above the threshold,
[`WitnessExists.lean`](../Problem34/WitnessExists.lean) supplies a symmetric
distribution on exponent patterns. [`WitnessLimit.lean`](../Problem34/WitnessLimit.lean)
uses prime blocks to construct many forbidden tuples and counts their overlap
to bound how many deletions are necessary. The two-factor cases are in
[`CubeLimits.lean`](../Problem34/CubeLimits.lean) and
[`LargePowerPairs.lean`](../Problem34/LargePowerPairs.lean).

From the repository root, run `python verify_release.py --jobs 5` to
check the 100-module proof alongside the other release proofs.
[Verification instructions](../VERIFICATION.md)

## Earlier work and disclosure

Quan-Hui Yang and Lilu Zhao established the two-factor asymptotics and
already refuted the general proposal for $k=2$ and $d\ge4$. The Lean
proof here establishes the two-factor limits needed for the classification.
For $d\ge4$ those limits give divergence at the proposed scale, while Yang
and Zhao also determine the finer logarithmic asymptotic. Google DeepMind
previously formalised their two-factor results.
[Yang and Zhao's paper](https://arxiv.org/abs/2608.11921) · [Google DeepMind's formalisation](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2608.11921)

Baris Ari directed the work through BarisLabs, his independent research
project, and approved its publication. OpenAI Codex agents developed the
mathematical arguments, wrote the Lean proofs and explanatory text, and
performed the independent agent reviews. Verification consisted of those
reviews and a replay with pinned Lean and Mathlib versions.
