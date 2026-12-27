# Nonreal zeros of antichain polynomials in large boxes

Take three chains of integer lengths $a,b,c$ and order their product
coordinatewise. Write $A_k$ for the number of sets of $k$ pairwise
incomparable points, counting the empty set once.

**If each length is at least 23,284,542, the polynomial
$\sum_k A_k z^k$ has a nonreal conjugate pair.** The lengths can
vary independently. No restriction on their ratios is needed.

If one side is smaller, the [two-long-side result](../six-and-tail/README.md)
also gives a nonreal conjugate pair when that side is at least five
and both remaining sides are at least 3,145,975,089,910.

The [proof](PROOF.md) uses only the first 14 degrees. If every root
were real, a particular sum of squares formed from the roots would
be nonnegative. The checker constructs a rational witness for which
an upper bound on this sum is strictly negative. It counts rank
patterns, so its running time does not grow with the volume of a box.

The boundary below concerns this estimate. For sorted sides $a\le b\le c$,
the combined results leave possible gaps only for $7\le a<23{,}284{,}542$
and $b<3{,}145{,}975{,}089{,}910$.
For shorter sides see [the 3 × 3 × n classification](../README.md),
[the other side-three boxes](../three-long/README.md),
[side four](../four-long/README.md), [side five](../five-long/README.md)
and [side six](../six-and-tail/README.md).

## Reproduce the certificate

Run from this directory with Python 3.12.14 and its standard library.

    python3 -B check.py
    python3 -B check.py --bound 23284542

The default run finds the bound. Both commands print JSON containing
the rank counts, witness and exact rational estimates. Expect
`quadratic_upper_bound` to be negative and
`previous_bound_upper_bound` to be positive.
Each of these controls should exit with status 1.

    python3 -B check.py --bound 23284541
    python3 -B check.py --bound 13
    python3 -B -O check.py

## Earlier work and credits

[Jiang](https://arxiv.org/abs/2609.10609) and
[Chen, Dong and Tang](https://arxiv.org/abs/2609.28983) give results
for products with a two-element factor. [Ding and Dong](https://arxiv.org/abs/1905.06692)
discuss examples with nonreal zeros. We checked the distinct-rank
counts against [Andrew Elvey Price’s table](https://oeis.org/A007767/b007767.txt)
for [OEIS A007767](https://oeis.org/A007767). The checker recomputes
these counts independently.

Baris Ari directed the project. OpenAI Codex with GPT-6.2 Sol developed
the argument, checker and tests. GPT-6.3 Astra contributed the rounding
and error estimates. A separate agent reviewed the final proof and code.
This is a computer-assisted proof. We claim no human peer review,
Lean verification or priority. See [licences](../../CREDITS.md#licences).
