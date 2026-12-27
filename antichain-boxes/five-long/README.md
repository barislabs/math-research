# Nonreal zeros for antichains in a 5 × b × c box

For all integers $b,c\ge5$, the antichain size polynomial of
$[5]\times[b]\times[c]$ has a nonreal conjugate pair. The order is
coordinatewise. The coefficient of $z^k$ counts the sets of $k$ pairwise
incomparable points. The constant term counts the empty set.

Together with the results for [3 × 3 × c](../README.md),
[side three with larger remaining sides](../three-long/README.md)
and [side four](../four-long/README.md), this gives a classification
when the shortest side is three, four or five. Among those boxes,
only 3 × 3 × c with $c\ge6$ have all zeros real, up to permutation.
The [side-six proof](../six-and-tail/README.md) extends this classification
through shortest side six. It also covers some boxes beyond the
[large-box bound](../large/README.md) when two sides are sufficiently long.

## How to check it

The [computer-assisted proof](PROOF.md) reduces the infinite range
to two finite tables of integers. Either table suffices for the theorem.
The checker requires both. From this directory with Python 3.12.14
and its standard library, run

    python3 -B check.py

The checker compares six small boxes with a separate count by order
ideals, including 5 × 5 × 5. It generates both tables in a temporary
directory and verifies their SHA-256 digests, dimensions, symmetry and
strict signs. Expect 1,849 and 2,500 negative entries, no zeros or
positive entries, and eight successful checks of rejection on tampered
data. Optimised Python disables assertions and is rejected.

## Credits

The counting method extends the [side-four argument](../four-long/PROOF.md).
For earlier work on side two and examples of nonreal zeros, see
[Jiang](https://arxiv.org/abs/2609.10609),
[Chen, Dong and Tang](https://arxiv.org/abs/2609.28983) and
[Ding and Dong](https://arxiv.org/abs/1905.06692).

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol developed
the argument and computation. GPT-6.3 Astra independently reviewed
the mathematics and code. Human peer review and Lean formalisation
remain open. We make no priority claim. See [licences](../../CREDITS.md#licences).
