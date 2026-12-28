# Nonreal zeros for three-chain boxes of side at least eight

For all integers $a,b,c\geq 8$, the antichain polynomial of the product
of three chains $[a]\times[b]\times[c]$ has a nonreal conjugate pair.
The certificate uses coefficients of degrees 1 through 13 and exact integer
arithmetic. [Proof and recurrence](PROOF.md)

## Recheck

The checks ran on Linux with Python 3.12.14, GNU C++ 14.2.0 in C++17
mode and GMP 6.3.0. Install the GMP development headers and libraries
and use GNU sha256sum. Keep the directory inventory unchanged. The package includes source and text data. It runs offline.
Choose output directories that do not exist and are outside the source tree.

```sh
sha256sum --strict -c SHA256SUMS
python3 -B verify.py fast ../fast-results
python3 -B verify.py full ../full-results
```

Fast mode validates and consolidates the saved rank slices, checks them against
independent finite controls, and recomputes the entire sign certificate
by two methods. It relies on the saved counts for rank types beyond the
finite controls. Full mode first regenerates and compares every rank slice.
It enumerates degrees 0 to 2 directly in Python and uses the C++ counter
for degrees 3 to 13. It then runs the same two sign checks.
The entry points exit unsuccessfully on a failed command or mismatch.
Their output directories preserve each command's log, timing, and status.

Four held boxes outside the interpolation grid check exact evaluation.
Eight small boxes are checked by counting order ideals. The verifier also compares
against saved fixed-side and distinct-rank counts. These include
two-axis and three-axis distinct-rank controls. The fixed-side counters
share the final two-insertion identities. The package checks their
[stored receipts](PROVENANCE.md) without rerunning those counters.

## What this completes

Sort the lengths so that $3\le a\le b\le c$. The antichain polynomial
has only real roots exactly when $a=b=3$ and $c\ge6$.
The [two short sides](../README.md) result handles $a=b=3$.
For every other case, a nonreal pair follows from the results for
shortest side [three with $b\ge4$](../three-long/README.md),
[four](../four-long/README.md), [five](../five-long/README.md),
[six](../six-and-tail/README.md), [seven](../seven/README.md)
and the present certificate for $a\ge8$.
The commands above check the last range only.

[Citations and software credit](CREDITS.md)
