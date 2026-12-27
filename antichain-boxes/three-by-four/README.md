# The antichain polynomial for the 3 × 4 × n box

For every integer n ≥ 7, the antichain polynomial of the coordinatewise ordered box [3] × [4] × [n] has six simple negative roots and three simple nonreal conjugate pairs. At heights 1 through 6, the numbers of nonreal pairs are $0,0,1,3,3,2$, respectively. All roots at these heights are simple.

Run the exact checker with Python 3.12.

    python -B check.py

The compressed-height recurrence gives coefficients that are polynomial in the height. Exact interpolation of the Hermite determinant of the monic reciprocal certifies its strict sign on the real ray t ≥ 7. Independent rational determinant evaluations and separate Sturm and Hermite calculations check the boundary cases. [Proof](PROOF.md)

The result is specific to the 3 × 4 base. Related work includes [our 3 × 3 note](../NOTE.md), the short-side results of Chen, Dong and Tang and Jiang, and non-real-rooted antichain examples of Ding and Dong. [Ding–Dong](https://arxiv.org/pdf/1905.06692#page=7) · [Chen–Dong–Tang](https://arxiv.org/pdf/2609.28983) · [Jiang](https://arxiv.org/pdf/2609.10609#page=2)

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3 Astra developed and checked the argument. Review to date is by agents. Lean formalisation and human peer review are outstanding. We make no priority claim.
