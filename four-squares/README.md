# Counting sums of four binary squares

A binary square repeats a block of bits. For example, repeating `101` gives
`101101`, or 45. Count zero as a binary square and allow repeated summands.

How many ways can we make 30? In increasing order with ties allowed, the only
possibilities are **0 + 0 + 15 + 15** and **0 + 10 + 10 + 10**. The first has
six orders and the second has four. So the unordered count is 2 and the ordered
count is 10. Dividing the ordered count by 24 would give the wrong answer.

[Read the paper](FourSquares.pdf) · [LaTeX](FourSquares.tex) ·
[Lean proof](../Proofs/Fast.lean) · [Calculator](Run.lean)

## The result

The question after Conjecture 14 in [Madhusudan, Nowotka, Rajasekaran and
Shallit, MFCS 2018, p. 18:13](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.18/LIPIcs.MFCS.2018.18.pdf#page=13)
asks for estimates for the [ordered](https://oeis.org/A290335) and
[unordered](https://oeis.org/A298731) counts. The estimates here are for each
target individually. Each estimate divided by the corresponding count tends
to one as the target grows.

The key is to count precisely the cases in which at least three blocks tie
for greatest width. Many choices can then satisfy the same divisibility
condition. For the remaining cases a sum of interval lengths estimates how
many lattice points fit. The paper proves that the total counts range from
order $N$ along one sequence of targets to order $N^{3/2}$ along another.

For $N>0$ put $M=\lfloor\log_4(2N)\rfloor$, and take $M=0$ for $N=0$.
The absolute errors before rounding are at most $480M2^M$ for the ordered
estimate and $20M2^M$ for the unordered one. The bounds can be loose for small
targets.

| Target | Ordered estimate, rounded | Ordered count | Unordered estimate, rounded | Unordered count |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 1 |
| 30 | 4 | 10 | 1 | 2 |
| 3,069 | 3,168 | 3,324 | 167 | 175 |
| 3,148,800 | 90,278,498 | 90,286,915 | 3,794,493 | 3,794,977 |

## Run it

Install [Elan](https://github.com/leanprover/elan), Git and Python 3.10 or
later. From the repository root run

```sh
lake exe cache get
python verify_four.py 0 30 3069 3148800
```

The script checks the source hashes and pins, compiles the proof and compares
the calculator's four example outputs with exact fractions. It then prints
the estimates and error bounds for each argument. Pass other nonnegative
integers to change the targets. The calculator returns estimates, even when
the corresponding counts happen to be known exactly.

## What was checked

In the namespace `BinarySquares.Line`, `fastEstimate_eq` relates the rational
calculation to the formula. Theorems `fast_error` and `fast_limit` prove the
absolute bounds and limiting ratios for the two counts. The bit-complexity
analysis and the examples attaining the two growth rates are written arguments.
The example output tests check the program interface separately.

Baris Ari directed the project and decided to release the work through
BarisLabs, his personal project studying how to guide and check AI agents
while contributing to science and open source. OpenAI Codex agents researched
the literature, developed the mathematics, wrote the proofs, programs and
paper, and prepared the release. Separate AI agents reviewed the mathematics
and formalisation. Human mathematical review and priority are unconfirmed.
See [credits and reuse](../CREDITS.md) and the [verification guide](../VERIFICATION.md).

