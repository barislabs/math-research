# Nonreal zeros for antichains of the 4 × b × n box

For every pair of integers b,n ≥ 4, the antichain size polynomial of
the coordinatewise ordered box [4] × [b] × [n] has a nonreal conjugate
pair. See [the proof](PROOF.md) for the tied-rank recurrence and the
finite-difference certificate.

An antichain is a set of pairwise incomparable points. The coefficient
of $z^k$ counts the antichains of size $k$, including the empty set at
$k=0$. We prove existence of a nonreal pair without counting all pairs.

## What this settles

Sort the side lengths as $a\le b\le n$. For $a=3$ or $a=4$, the
polynomial has only real zeros exactly when $a=b=3$ and $n\ge6$.
The [3 × 3 × n classification](../README.md) handles $a=b=3$.
The [side-three result](../three-long/README.md) handles $a=3$ and
$b\ge4$. The new certificate covers $a=4$.

## Reproduce the side-four check

From this directory, run the standalone checker with Python 3.12.14.

    python -B check.py

The checker compares five small boxes against independent ideal
counts, including the 4 × 4 × 4 case. It then verifies the exact
signs of 2,500 mixed forward differences. Expect zero positive entries
and a strictly negative constant. The checker rejects disabled assertions.

## Credits

The certificate uses the method of [the side-three result](../three-long/README.md).
For prior work on side length two and on nonreal zeros, see
[Jiang](https://arxiv.org/pdf/2609.10609#page=2),
[Chen, Dong and Tang](https://arxiv.org/pdf/2609.28983), and
[Ding and Dong](https://arxiv.org/pdf/1905.06692#page=7).

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and
GPT-6.3 Astra developed and checked the argument and software.
The review is by agents. Human peer review and Lean formalisation
remain open. We make no priority claim. See [licences](../../CREDITS.md#licences).
