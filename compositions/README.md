# Partial results on Vatter’s Conjecture 2.6

Take a list of positive integers. Delete any entries and reduce others to smaller
positive integers, preserving order. Count each distinct resulting list once,
grouping by the sum of its entries. The empty list has sum zero.

For $(2,1,2)$ the counts are **1, 1, 2, 3, 3, 1**.
[Vatter’s Conjecture 2.6](https://dmtcs.episciences.org/en/articles/17543/download#page=7)
asks whether the counts can ever rise after a strict fall.

**The unrestricted conjecture remains open in this work.** These notes establish
sufficient conditions and separate results about equality of rank counts.

| Result | Argument |
| --- | --- |
| The sum of the other entries is at most the maximum plus five | [Large entries, extremal ranks and equality](Short-v2.md) |
| Entries are 1 and $M$ with one sufficiently long run of ones | [Reversing the gap product](next/GapProof.md) |
| Entries are 1 and 2, with at most four runs of three or more consecutive ones | [Binary induction](next/GapProof.md) and [unrestricted triples](next/Triple.md) |
| Appending enough twos to any list of ones and twos yields unimodality | [Quadratic bound](next/Quadratic.md) and [alternative argument](next/Smoothing.md) |

The binary result also permits additional long runs grouped into blocks of four
to seven lengths, each block having spread at most four. The triple argument
increases the number of ungrouped runs allowed by the initial proof from three
to four.

From the repository root run `python check.py compositions`. The two independent
certificate programs cover 441 families of offsets. Each uses exact integer
arithmetic to check coefficient inequalities on infinitely many lengths by
polynomial interpolation. See the [derivation](next/GapProof.md) for the
degree and coverage arguments. No Lean formalisation is included for this work.
