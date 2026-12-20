# Products of one fewer factor than the power

For the full classification of both versions for every fixed $1<k<d$, see
[Problem 34 in v1.1.0](../problem-34/README.md). This earlier note also gives
a finer logarithmic estimate for the special case $k=d-1$.

How few integers can one remove from 1 through $n$ so that no three left
multiply to a fourth power? For instance, $60\cdot90\cdot150=30^4$ forces
at least one deletion when $n\ge150$.

[Fleiner, Juhász, Kövér, Pach and Sándor, Problem 34](https://www.research-collection.ethz.ch/server/api/core/bitstreams/1948a85b-de64-4a27-a516-1f024db571c8/content#page=24)
ask whether the minimum is always within constant factors of $n^{k/d}$ for
$1<k<d$. The [preprint](https://arxiv.org/pdf/2405.12088#page=27) numbers this
question 28. [Yang and Zhao](https://arxiv.org/abs/2608.11921) showed that
more deletions are necessary for two factors and $d\ge4$.

## Result

For every fixed $d\ge4$ with $k=d-1$, **fewer deletions suffice**.
For triples and fourth powers the answer is
$n^{3/4}/(\log n)^{0.129106998\ldots+o(1)}$. This holds whether the three
factors must be distinct or may repeat. The two versions need not have the same
exact minimum.

1. [Two deletions of exceptional sets](Direct.md) gives the elementary disproof.
2. [The logarithmic exponent](Sharp.md) gives matching exponents in both bounds,
   leaving an uncertainty bounded by powers of $\log\log n$.
   The [multiplication-table proof](Proof.md) supplies its initial estimates.
3. [The Lean proof](../Proofs/Diagonal.lean) formalises the disproof for
   $n=N^d$. This subsequence suffices to contradict a uniform lower bound.

The quantitative lower bound constructs many disjoint forbidden tuples. Its
main counting step uses a forest to control how often an entry can recur.
Run `python check.py perfect-powers` from the repository root for finite
checks of the prime patterns, cyclic shifts and forest argument.
