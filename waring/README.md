# The exact Waring order for repeated digit blocks

Fix integers $b,k\ge2$. A repetition is a positive integer whose canonical
base-$b$ expansion consists of $k$ copies of a single block. For example,
$42=(101010)_2$ is a binary cube because it repeats `10` three times.
Summands in a representation may coincide.

The least number of summands that suffices for every sufficiently large
eligible integer is **$b^{k-1}+k$**. The eligible integers are the multiples
of the greatest common divisor $g=\gcd(k,1+b+\cdots+b^{k-1})$. Every
smaller bound fails for arbitrarily large multiples of $g$. The threshold
for sufficiency may depend on $b$ and $k$.

| Base $b$ | Copies $k$ | Integers covered eventually | Least bound |
| --- | --- | --- | --- |
| 2 | 2 | All | 4, previously known |
| 2 | 3 | All | 7 |
| 3 | 2 | Multiples of 2 | 5 |
| 10 | 3 | Multiples of 3 | 103 |

The binary example $2031=7+63+63+438+438+511+511$ requires all seven
summands. The paper verifies this example and proves that six fail
infinitely often. The theorem concerns the least eventual bound. The
greatest exception at that bound is a separate question.

## Paper and Lean proof

Read the [paper](waring.pdf) or its [LaTeX source](waring.tex). The lower
bound counts the residues of possible sums just before a new block length
becomes available. The upper bound uses two long lengths alongside the
short ones. Adjusting the coefficients at these lengths lets the proof
round to integer block values while preserving the exact sum.

In [ExactOrder.lean](../Proofs/ExactOrder.lean), `AllBasesWaring.exactOrder`
proves sufficiency and optimality for all bases and repeat counts in the
stated range. `AllBasesWaring.isRepetition_iff_concat` ties the arithmetic
definition to digit concatenation. `AllBasesWaring.dvd_every_repetition_iff`
characterises the common divisors.

From the repository root, run `python verify_release.py --jobs 5` to
check the proof alongside the other release proofs.
[Verification instructions](../VERIFICATION.md)

## Earlier work and disclosure

Daniel M. Kane, Carlo Sanna and Jeffrey Shallit identified the common
gcd, proved finite order and developed the Vandermonde method used as
the starting point here. Their published binary upper bound is
$2^{O(k^3)}$. [Waring's theorem for binary powers](https://doi.org/10.1007/s00493-019-3933-3)

P. Madhusudan, Dirk Nowotka, Aayush Rajasekaran and Jeffrey Shallit had
already established the optimal bound of four for binary squares.
[Lagrange's Theorem for Binary Squares](https://doi.org/10.4230/LIPIcs.MFCS.2018.18)

Baris Ari directed the work through BarisLabs, his independent research
project, and approved its publication. OpenAI Codex agents developed the
mathematical arguments, wrote the Lean proof, paper and explanatory text,
and performed the independent agent reviews. Verification consisted of
those reviews and a replay with pinned Lean and Mathlib versions.
