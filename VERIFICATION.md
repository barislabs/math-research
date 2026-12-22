# Reproduce the four-square result in version 1.2.0

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later.

```sh
git clone --branch v1.2.0 https://github.com/barislabs/math-research.git
cd math-research
lake exe cache get
python verify_four.py 30 3069 3148800
```

The [verifier](verify_four.py) checks [both source hashes](checks/lean-1.2.sha256)
and requires Lean 4.33.1 and Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`. In a temporary directory it
compiles the [proof](Proofs/Fast.lean) with extra axiom queries. It checks
90 public and 162 private theorems against the allowed set of `propext`,
`Classical.choice` and `Quot.sound`. It then checks four calculator outputs
and prints exact rational estimates for any targets you supplied.
The release checks used cached dependencies. The complexity analysis and
the two growth examples are written proofs in the [paper](four-squares/FourSquares.pdf).

## How to verify version 1.1.0

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later.
Use the tag to reproduce this exact release.

```sh
git clone --branch v1.1.0 https://github.com/barislabs/math-research.git
cd math-research
lake exe cache get
python verify_release.py --jobs 5
```

Lower `--jobs` to 1 if memory is limited. Keep the original line endings.
The [runner](verify_release.py) checks the [102 source hashes](checks/lean-1.1.sha256)
before compiling the proofs. It uses Lean 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and
[Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
The [Lake manifest](lake-manifest.json) pins transitive dependencies.
The release replay used this checkout's Lake configuration and cached dependencies.
A fresh dependency download on a second machine remains untested.

| Guide and formal entry point | Required axiom reports |
| --- | --- |
| [Problem 34](problem-34/README.md) · [Complete.lean](Problem34/Complete.lean) | 268 including `problem34_published_iff`, `problem34_theta_iff` and `problem34_limit_classification` in `Problem34` |
| [Waring](waring/README.md) · [ExactOrder.lean](Proofs/ExactOrder.lean) | 29 including `AllBasesWaring.exactOrder` |
| [Three binary squares](three-squares/README.md) · [Three.lean](Proofs/Three.lean) | 6 including `BinarySquares.mfcs_conjecture_13` |

All three PASS lines and a zero exit status are required. The runner treats
warnings as errors and permits only `propext`, `Classical.choice` and `Quot.sound`
in axiom reports. It builds all 100 Problem 34 modules in a fresh temporary
directory. [Problem34/Diagonal.lean](Problem34/Diagonal.lean) is byte-identical
to [the earlier standalone file](Proofs/Diagonal.lean) so both import layouts work.
The other two proofs compile separately.

Lean checks the formal statements. The papers and the correspondence with
the original questions were checked by AI agents. To inspect the papers,
compare the PDFs with the adjacent TeX sources, or run `tectonic waring.tex`
and `tectonic three-squares.tex` from their respective directories.
PDF bytes may vary with the build environment.

The [release](https://github.com/barislabs/math-research/releases/tag/v1.1.0)
provides `SHA256SUMS.txt` covering every tracked file, including both PDFs.
Save it in the repository root and run `sha256sum -c SHA256SUMS.txt` with GNU
coreutils. Each standalone paper download has the same bytes as the PDF in
its corresponding directory.

## Earlier checks from version 1.0.0

### Formal proof scope

| File and public theorem | What Lean checks |
| --- | --- |
| [BoradeMayle.lean](Proofs/BoradeMayle.lean) · `Repdigits.classification` | For every base $B \ge 2$, the eventual absence of nonzero repdigit square residues is equivalent to membership in the nine-element set. The file includes the coprime interval lemma. |
| [Diagonal.lean](Proofs/Diagonal.lean) · `PowerDiagonal.diagonal_sparse_deletions` | Fix $d \ge 4$ and $\varepsilon>0$. For every sufficiently large integer $N$, one can remove at most $\varepsilon N^{d-1}$ elements from $[1,N^d]$ to forbid a perfect $d$th power product of $d-1$ factors, even with repetitions. |

For the second theorem, any proposed positive lower-bound constant fails on
$n=N^d$ by taking a smaller $\varepsilon$. Distinct tuples are included. Since
all factors are positive, taking absolute values covers integer roots. This
argument does not require the stronger estimate in [Sharp.md](perfect-powers/Sharp.md).
The formalisation does not compute the logarithmic exponent.

Both files were reviewed independently by AI agents, then checked again with
Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).
The original build used the Mathlib environment of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
A separate replay used this repository’s Lake configuration with the existing
pinned dependency cache. A fresh download on a separate machine remains untested.

### Commands

Install [Elan](https://github.com/leanprover/elan) and Python 3.10 or later.
Run these commands from the repository root.

```sh
lake exe cache get
python check.py lean
python check.py python
```

The [runner](check.py) invokes `lake env lean` with implicit declarations disabled
and warnings treated as errors. Each public theorem must have an axiom report.
The only permitted entries are `propext`, `Classical.choice` and `Quot.sound`.
The [recorded output](checks/lean.txt) includes the private helper declarations
audited in the diagonal proof. Lean file SHA-256 values follow.

```text
5d07be6787fb67090704680d37ccfd9017ab8afd2d1a70c33a9e8ca4768d30cb  Proofs/BoradeMayle.lean
f2e289b8a13ee4eac4e37bf563fa9ed8ea444cb75e61fe13a6f5c65826703a6b  Proofs/Diagonal.lean
```

### Computational checks

Run a single group with `python check.py nine-bases`, `python check.py perfect-powers`
or `python check.py compositions`. The latter runs two independent implementations
of the log-concavity certificate. The [Python output](checks/python.txt) records
the tested ranges. The examples below explain how to interpret them.

- The nine-base program checks the finite witnesses and exclusions below 6,400.
  The proof handles larger bases by a uniform argument.
- The perfect-power checks test valuations, cyclic shifts, constraints on prime
  assignments and forest cuts. These finite examples do not prove an asymptotic estimate.
- For compositions, both implementations verify the 80,430 polynomial regions
  covering 441 offset patterns. The [gap argument](compositions/next/GapProof.md)
  explains why checking a finite grid of differences proves the inequalities
  throughout those regions. The additional examples test particular finite hosts.
