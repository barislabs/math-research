# BarisLabs mathematics research

**Baris Ari · BarisLabs**

Research notes, Lean 4 proofs and reproducible computations in number theory and combinatorics.

## Research notes

- [Nonreal zeros for a family of four-chain products](antichain-boxes/four-chains/README.md).
  For every $2\le b\le c$, the antichain polynomial of
  $[2]\times[2]\times[b]\times[c]$ has a nonreal conjugate pair.
- [Three-radius covers by joining small tree blocks](weighted-burning/block-joins/README.md).
  Under the stated peel, partition and budget conditions, a spanning
  tree admits a cover giving a burning bound of $3W$ for uniform delay $W$.
- [Real-rootedness for three chains of lengths at least three](antichain-boxes/eight/README.md).
  For $3\le a\le b\le c$, all roots are real exactly when $a=b=3$ and $c\ge6$.
  The new certificate covers $a\ge8$ and links the earlier cases.
- [Nonreal zeros in 7 × b × c boxes](antichain-boxes/seven/README.md)
  occur for every pair of integers $b,c\ge7$. One determinant suffices.
- [Graph burning with a path remainder](weighted-burning/peel-path/README.md).
  For uniform delay $W$, the bound of $3W$ rounds extends to
  $8W+\lfloor W/2\rfloor$ vertices under a condition on a spanning tree.
- [Nonreal zeros for side six and for two long sides](antichain-boxes/six-and-tail/README.md).
  The computer-assisted proof covers every box with shortest side six.
  It also covers boxes with one side at least five and both other sides
  at least 3,145,975,089,910. This is a sufficient bound.
- [Nonreal zeros in 5 × b × c boxes](antichain-boxes/five-long/README.md)
  occur for all integers $b,c\ge5$. Two exact determinant checks
  cover the entire range.
- [Nonreal zeros in large boxes](antichain-boxes/large/README.md)
  occur for all three chain lengths at least 23,284,542.
  The proof uses the coefficients through degree 14.
- [Nonreal zeros in 4 × b × n boxes](antichain-boxes/four-long/README.md)
  occur for all integers $b,n\ge4$. Together with the two results for
  side three, this classifies real-rootedness for boxes whose shortest
  side is three or four.
- [Nonreal zeros in 3 × b × n boxes](antichain-boxes/three-long/README.md)
  occur for every pair of integers $b,n\ge4$. The proof uses an exact
  polynomial sign check in both dimensions.
- [Three-radius covers through 8W vertices](weighted-burning/eight/README.md).
  Every connected graph with uniform positive integer delay $W$ and
  at most $8W$ vertices burns within $3W$ rounds. The checker constructs
  centres for a supplied tree.

- [Antichains in a 3 × 4 × n box](antichain-boxes/three-by-four/README.md)
  have a counting polynomial with six simple negative roots and three
  nonreal conjugate pairs for every $n\ge7$. The proof also classifies
  the six smaller heights.
- [Earlier three-delay bound](weighted-burning/three-delay/README.md).
  With uniform positive integer delay $W$, every connected graph on at
  most $\lfloor31W/4\rfloor+1$ vertices burns within $3W$ rounds.
  The exact threshold remains open.
- [Antichains in a 3 × 3 × n box](antichain-boxes/README.md) classifies the roots
  of the polynomial that counts antichains by size. For $n=3,4,5$ there is
  one nonreal conjugate pair. For every $n\ge6$ all nine roots are simple and negative.
- [Vertex-weighted graph burning](weighted-burning/README.md) gives the smallest
  number of vertices for which a connected graph can need more than $2W$ rounds
  with uniform integer delay $W\ge1$. The answer is $\lfloor15W/4\rfloor+2$.

- [Partition ratios by parity](partition-ratios/README.md) gives leading constants
  for the two ratios in Remark 10.6 of Alanazi, Kalita, Mahanta and Saikia.
  The second ratio grows like a constant times $n^{5/4}$ on even inputs
  and $n^{3/4}$ on odd inputs.
- [Largest adjacent jumps](largest-jump/README.md) gives the limiting distribution
  of the gap between $n$ and the largest absolute adjacent difference in a uniform
  132-avoiding permutation. The limiting probability of a jump of size $n-1$ is $7/48$.

These notes contain written proofs and exact Python checks.
The proofs have not been formalised in Lean.

## [Version 1.2.0](https://github.com/barislabs/math-research/releases/tag/v1.2.0)

**[How many ways can you write an integer as a sum of four binary squares?](four-squares/README.md)**
For example, 30 has two representations if you ignore order and ten if you
count every ordering. This release gives estimates for both counts whose
relative errors tend to zero as the target grows. It addresses the question
following Conjecture 14 in the MFCS 2018 paper.

[Paper](four-squares/FourSquares.pdf) · [Proof](Proofs/Fast.lean) ·
[Calculator](four-squares/Run.lean) · [Verification](VERIFICATION.md)

## [Version 1.1.0](https://github.com/barislabs/math-research/releases/tag/v1.1.0)

| Question | Result | Proof |
| --- | --- | --- |
| [Perfect powers, Problem 34](problem-34/README.md) | For fixed $1<k<d$, the proposed deletion order $n^{k/d}$ holds exactly for $(k,d)=(2,3)$, under both rules for repeated factors. The proof classifies the normalised limits in all cases. | [Lean](Problem34/Complete.lean) |
| [How many repeated digit blocks suffice?](waring/README.md) | For $b,k\ge2$, the least eventual bound is $b^{k-1}+k$ for sums of $k$-fold repetitions in base $b$, on multiples of the common gcd. | [Paper](waring/waring.pdf) · [Lean](Proofs/ExactOrder.lean) |
| [Three binary squares, MFCS 2018 Conjecture 13](three-squares/README.md) | Their sums have lower asymptotic density at most $5/6$, strictly below $9/10$. | [Paper](three-squares/three-squares.pdf) · [Lean](Proofs/Three.lean) |

## [Version 1.0.0](https://github.com/barislabs/math-research/releases/tag/v1.0.0)

| Question | Earlier result | How to check it |
| --- | --- | --- |
| [How many deletions prevent perfect powers?](perfect-powers/README.md) | For every fixed $d \ge 4$ with $d-1$ factors, the proposed lower bound fails. We determine the logarithmic exponent up to powers of $\log\log n$. | [Written proof](perfect-powers/Sharp.md) · [Lean disproof](Proofs/Diagonal.lean) |
| [Which bases limit repeated final digits of squares?](nine-bases/README.md) | The nine bases conjectured by Borade and Mayle are exactly the exceptions. | [Short proof](nine-bases/README.md) · [Lean classification](Proofs/BoradeMayle.lean) |
| [Do counts of smaller compositions always rise and then fall?](compositions/README.md) | Sufficient conditions for Vatter's Conjecture 2.6, plus rank comparisons and equality criteria. The general conjecture remains unresolved here. | [Proofs and certificates](compositions/README.md) |

## A starting example

The square $38^2=1444$ ends in three copies of 4. In base ten, a square cannot end
in four copies of any one nonzero digit. In base three there is no such upper
limit. The [classification](nine-bases/README.md) explains every base in one argument.

## Reproduce the results

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or later.
From the repository root, check the four-square proof and print estimates with

```sh
lake exe cache get
python verify_four.py 30 3069 3148800
```

Run `python verify_release.py --jobs 5` for the three v1.1.0 proofs.
Use a smaller value of `--jobs` to reduce memory use. The [verification guide](VERIFICATION.md)
explains the checksums and proof scope. Run `python check.py lean` and
`python check.py python` for the earlier results. The logarithmic estimate in
[Sharp.md](perfect-powers/Sharp.md) and the composition results are written mathematics.

## Provenance and citation

Baris Ari directed the research through BarisLabs, his personal project for
studying how to guide and check AI agents while contributing to open source
and science. He authorised the numbered releases and set the publication
criteria for subsequent research notes. OpenAI Codex agents carried out the
mathematical discovery, proof development, formalisation, writing, testing
and release preparation. Separate AI agents reviewed the arguments and Lean
files. No external human review, endorsement or priority is claimed.

Use [CITATION.cff](CITATION.cff) for the v1.2.0 software. To cite a specific
result, give its title, the path to the proof and the release version or
the commit for an untagged note. [Credits and licensing](CREDITS.md) list the earlier work,
the roles of the contributors and the licence for each kind of material.
