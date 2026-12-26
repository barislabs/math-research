# Antichain roots for a 3 × 3 × n box

For integer $n\ge3$, the antichain polynomial is real-rooted exactly when $n\ge6$. All roots are simple. At $n=3,4,5$ there is one nonreal conjugate pair and all other roots are negative.

See [the proof and credits](NOTE.md). The checks use Python 3.10 or later and only its standard library. Run from this directory with assertions enabled.

    python3 -B check.py --small
    python3 -B check.py --full

Both modes check the coefficient identity, the boundary root counts, and the exact all-$n$ sign certificate. Full mode extends the finite cross-checks through $n=100$. The scripts write their results to stdout.
