# BarisLabs mathematics research

**Baris Ari · BarisLabs**

Research notes, Lean 4 proofs and reproducible computations in number theory and combinatorics.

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
and science. He authorised publication. OpenAI Codex agents carried out the
mathematical discovery, proof development, formalisation, writing, testing
and release preparation. Separate AI agents reviewed the arguments and Lean
files. No external human review, endorsement or priority is claimed.

Use [CITATION.cff](CITATION.cff) for the software. To cite a specific result, include
the title of the note, the release version
and the path to the proof. [Credits and licensing](CREDITS.md) list the earlier work,
the roles of the contributors and the licence for each kind of material.
