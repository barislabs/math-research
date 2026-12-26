# The two-delay burning threshold

For uniform integer delay $W\ge1$, the least order of a connected graph needing more than $2W$ rounds is $\lfloor15W/4\rfloor+2$. For $n\ge\lceil15W/4\rceil$ the exact minimum, over connected $n$-vertex graphs, of the maximum coverage by $W$ closed neighbourhoods is $\min(3W,\,2W+\lceil n/5\rceil)$.

See [the proof and credits](NOTE.md). Use Python 3.10 or later and its standard library. Run from this directory with assertions enabled.

    python3 -B check.py --small
    python3 -B check.py --full

The checker verifies the constructive bounds, tests all relevant order and delay pairs in a small-tree census against the coverage dynamic program, and independently compares that program with brute-force choices of centres on smaller trees. Full mode stops the census at order 13. The scripts write their results to stdout.
