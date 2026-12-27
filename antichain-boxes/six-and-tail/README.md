# Nonreal zeros for side six and a uniform two-axis tail

Let $A_{a,b,c}(z)=\sum_k c_kz^k$, where $c_k$ counts the $k$-element
antichains of $[a]\times[b]\times[c]$ in coordinatewise order.

- **Side six.** For all integers $b,c\ge6$, $A_{6,b,c}$ has a nonreal zero.
- **Uniform tail.** For all integers $a\ge5$ and
  $b,c\ge3{,}145{,}975{,}089{,}910$, $A_{a,b,c}$ has a nonreal zero.

These statements concern existence of a nonreal zero. Earlier classifications
cover shortest sides three and four, and the [fixed-five result](../five-long/README.md)
gives a nonreal zero when the shortest side is five. The side-six result
therefore completes the shortest-side range three through six. For sorted
sides $7\le a\le b\le c$, combining the uniform tail with the
[earlier common-side bound](../large/README.md) of $23{,}284{,}542$
leaves a gap only where $a<23{,}284{,}542$ and $b<3{,}145{,}975{,}089{,}910$.

## Reproduce the checks

From this directory on Linux, use Python 3.12.14 and GNU C++ 14.2.0.

    sha256sum --strict -c SOURCE.SHA256SUMS
    python3.12 -B verify.py

The verifier compiles both original counters in a temporary directory,
regenerates the exact sign tables, checks the uniform tail and its
preceding bounds, and checks independent counts on the fixed-five and
fixed-six limiting slices and at $(6,6,6)$. It checks the exact source
inventory and rejects optimised Python, changed sign data, and changed
rank counts. It uses the standard libraries and needs no prebuilt
binaries. See [the proof](PROOF.md).

## Credits

Baris Ari directed the work. OpenAI Codex with GPT-6.2 Sol and GPT-6.3
Astra developed and checked the argument and software. Astra suggested
the adjugate norm bound used for the uniform tail. Related work on the
zeros of antichain polynomials includes [Jiang](https://arxiv.org/abs/2609.10609),
[Chen, Dong and Tang](https://arxiv.org/abs/2609.28983), and
[Ding and Dong](https://arxiv.org/abs/1905.06692).

See the [repository licences](../../CREDITS.md#licences) and the
[notice for the original C++ counters](NOTICE-CXX.md).
