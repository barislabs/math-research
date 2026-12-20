# The lower density of sums of three binary squares

The lower asymptotic density of sums of three binary squares is **at most
$5/6$**, which is strictly below $9/10$. This proves Conjecture 13 from
Madhusudan, Nowotka, Rajasekaran and Shallit's MFCS 2018 paper, numbered
Conjecture 15 in the preprint.
[Proceedings, Conjecture 13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.18/LIPIcs.MFCS.2018.18.pdf#page=13) · [Preprint, Conjecture 15](https://arxiv.org/pdf/1710.04247#page=16)

A binary square is zero or a positive integer whose canonical binary
expansion is two copies of the same block. For example, $45=(101101)_2$
repeats `101`. The three summands may repeat. Count each positive
integer with a representation once, divide the count up to $N$ by $N$,
and take the liminf as $N$ tends to infinity. The result bounds this
liminf. Its exact value remains undetermined here.

## Paper and Lean proof

The [paper](three-squares.pdf) and its [LaTeX source](three-squares.tex)
give a direct counting proof. For each $m\ge1$, a representation in
$[3\cdot4^m/2,2\cdot4^m)$ needs at least two summands whose blocks have
length $m$. Those summands vanish modulo $2^m+1$. Bounding the number of
possible residues from the third summand shows that at least half the
integers in the interval are missing. Summing the omissions across
disjoint intervals gives the $5/6$ bound along a sequence of cutoffs.

In [Three.lean](../Proofs/Three.lean), `BinarySquares.isSquare_iff_digits`
connects the arithmetic definition to literal digit repetition.
`BinarySquares.three_lowerDensity_le` proves the $5/6$ bound and
`BinarySquares.mfcs_conjecture_13` proves the requested strict inequality.

From the repository root, run `python verify_release.py --jobs 5` to
check the proof alongside the other release proofs.
[Verification instructions](../VERIFICATION.md)

## Earlier work and disclosure

The proof uses the two-longest-blocks argument and common modulus from
Theorem 7 of Madhusudan, Nowotka, Rajasekaran and Shallit, which they
applied at a single endpoint. Here the argument counts omissions over a
whole interval at each scale.
[Lagrange's Theorem for Binary Squares](https://doi.org/10.4230/LIPIcs.MFCS.2018.18)

Baris Ari directed the work through BarisLabs, his independent research
project, and approved its publication. OpenAI Codex agents developed the
mathematical argument, wrote the Lean proof, paper and explanatory text,
and performed the independent agent reviews. Verification consisted of
those reviews and a replay with pinned Lean and Mathlib versions.
