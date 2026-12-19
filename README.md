# BarisLabs mathematics research

**Baris Ari · BarisLabs**

Research notes, Lean 4 proofs and reproducible computations in number theory and combinatorics.

| Question | Result in this release | How to check it |
| --- | --- | --- |
| [How many deletions prevent perfect powers?](perfect-powers/README.md) | For every fixed $d \ge 4$ with $d-1$ factors, the proposed lower bound fails. We determine the logarithmic exponent up to powers of $\log\log n$. | [Written proof](perfect-powers/Sharp.md) · [Lean disproof](Proofs/Diagonal.lean) |
| [Which bases limit repeated final digits of squares?](nine-bases/README.md) | The nine bases conjectured by Borade and Mayle are exactly the exceptions. | [Short proof](nine-bases/README.md) · [Lean classification](Proofs/BoradeMayle.lean) |
| [Do counts of smaller compositions always rise and then fall?](compositions/README.md) | Sufficient conditions for Vatter's Conjecture 2.6, plus rank comparisons and equality criteria. The general conjecture remains unresolved here. | [Proofs and certificates](compositions/README.md) |

## A starting example

The square $38^2=1444$ ends in three copies of 4. In base ten, a square cannot end
in four copies of any one nonzero digit. In base three there is no such upper
limit. The [classification](nine-bases/README.md) explains every base in one argument.

## Reproduce the results

With Python 3.10 or later, run the numerical checks without installing any packages.

```sh
python check.py python
```

With [Elan](https://github.com/leanprover/elan) installed, run the formal checks
from the repository root. Lake fetches the pinned dependencies.

```sh
lake exe cache get
python check.py lean
```

[Verification details](VERIFICATION.md) describe the exact statements, versions,
checksums and the boundary between the written and formal proofs. The stronger
quantitative perfect-power estimate and the composition results are written mathematics.

## Provenance and citation

Baris Ari directed the project, reviewed the results and authorised this release.
AI agents by Baris Ari carried out the mathematical searches, proof development,
formalisation, writing and computational checks. Separate AI agents reviewed the
arguments and Lean files. This is a research software release with accompanying
notes. It has not undergone external peer review. No claim of priority is made.

Use [CITATION.cff](CITATION.cff) for the software. To cite a specific result, include
the title of the note, the [v1.0.0 release](https://github.com/barislabs/math-research/releases/tag/v1.0.0)
and the path to the proof. [Credits and licensing](CREDITS.md) list the earlier work,
the roles of the contributors and the licence for each kind of material.
