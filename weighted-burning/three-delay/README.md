# A lower bound on the first three-delay obstruction

For a positive integer delay $W$, every connected graph of order at most ⌊31W/4⌋ + 1 has a cover by at most $W$ balls of each radius $2,1,0$. In Yu's radius-ball formulation this implies burning by time $3W$. The least order of a three-delay obstruction is therefore at least ⌊31W/4⌋ + 2. [Yu, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1)

Run the constructive checker with Python 3.12.

    python -B check.py

The proof uses a spanning tree, a two-delay lemma with unequal budgets, and a local change of centre for pure two- and three-arm blocks. The checker validates explicit centres, makes exact comparisons through order six, and checks boundary witnesses for both shift cases. [Proof](PROOF.md)

[Our two-delay proof](../NOTE.md) supplies the block-charge method. Yu gives the length-three two-arm upper construction. The sharp obstruction threshold remains open here. [Yu, Theorem 1.3 and §3.2](https://arxiv.org/pdf/2612.24508v1)

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3 Astra developed and checked the argument. Review to date is by agents. Lean formalisation and human peer review are outstanding. We make no priority claim.
