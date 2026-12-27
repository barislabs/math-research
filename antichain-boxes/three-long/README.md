# Nonreal zeros for antichains of the 3 × b × n box

For every pair of integers b,n ≥ 4, the antichain size polynomial of
the coordinatewise ordered box [3] × [b] × [n] has nonreal zeros.

With Python 3.12, run the standalone exact checker.

    python -B check.py

It counts antichains by distinct rows and distinct ranks, verifies
eight small full boxes and computes an exact finite-difference
certificate at b=n=4. It rejects disabled assertions. See
[the proof](PROOF.md) for the reduction to a polynomial sign test.
The sign test proves existence of a nonreal conjugate pair. It does
not count all the pairs.

The threshold 4 is the smallest **common** integer lower bound for
the two sides in this statement. At b = 3 and n = 6, all nine zeros
are real by [the earlier classification](../NOTE.md). For b = 4
we also have [a full root count](../three-by-four/README.md).
[Jiang](https://arxiv.org/pdf/2609.10609#page=2) and
[Chen, Dong and Tang](https://arxiv.org/pdf/2609.28983) treat
real-rootedness with a side of length two. See also
[Ding and Dong](https://arxiv.org/pdf/1905.06692#page=7) for earlier
examples with nonreal zeros.

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and
GPT-6.3 Astra developed and checked the argument and software.
Review to date is by agents. Lean formalisation and human peer review
remain open. We make no priority claim.
