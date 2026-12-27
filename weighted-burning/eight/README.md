# Three-radius covers through 8W vertices

For a positive integer W, every connected graph on at most 8W vertices
has a cover by at most
W balls of radius two, W of radius one and W singletons. The
[proof](PROOF.md) reduces to trees and gives the regrouping algorithm.

With uniform transmission delay W, this gives burning by round 3W
by [Yu's ball formulation, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1#page=3).
The first obstruction therefore has at least 8W + 1 vertices. Its
exact order remains open here. The proof builds on our
[unequal-budget lemma](../three-delay/PROOF.md) by moving some
radius-two balls between blocks and allowing more shifts.

The [path-remainder extension](../peel-path/README.md) reaches
$8W+\lfloor W/2\rfloor$ vertices under an additional spanning-tree condition.

Run these checks with Python 3.12. They independently verify coverage
by measuring distances from the selected centres in 245 trees.

    python -B test.py

For a specific tree, give a JSON object with integer `n`, integer
`W` and `edges` as pairs of vertex indices from 0 to n−1.

    python -B check.py tree.json

The checker prints the chosen centres and the branch used. It rejects
disabled assertions, disconnected inputs and orders outside the
bound.

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3
Astra developed and checked the argument and software. Review to date
is by agents. Lean formalisation and human peer review remain open.
We make no priority claim.
