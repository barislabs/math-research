# Nonreal zeros for fixed side seven

For integers $b,c\ge7$, the antichain polynomial of
$[7]\times[b]\times[c]$ has a nonreal zero. The exact shift-one
Hankel test requires coefficients through degree 13. The counter
streams degrees 12 and 13 from the degree-11 rank states.
See [the proof](PROOF.md) and the earlier
[side-six and uniform-tail results](../six-and-tail/README.md).

Use Python 3.12.14 and GNU C++ 14.2.0 from this directory.

    sha256sum --strict -c SOURCE.SHA256SUMS
    python3.12 -B reproduce.py

The verifier compiles the counter in temporary storage and checks
the reconstructed rank counts and all 1,849 strictly negative
Newton coefficients. Independent controls check the small initial
census, seven order-ideal slices including the $7\times7\times7$ cube, two ways of aggregating the last
layers, and 840 rank-pair multiplicities.

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and
GPT-6.3 Astra developed and reviewed the argument and software.
Astra supplied the direct pair-count formula for the last two
layers. Related work includes [Jiang](https://arxiv.org/abs/2609.10609),
[Chen, Dong and Tang](https://arxiv.org/abs/2609.28983), and
[Ding and Dong](https://arxiv.org/abs/1905.06692).
See [licences](../../CREDITS.md#licences).
