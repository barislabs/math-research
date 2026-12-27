# Three-radius covers with a path remainder

For an integer $W\ge 1$, a connected graph with at most
$8W+\lfloor W/2\rfloor$ vertices burns by round $3W$ with uniform
transmission delay $W$ **if some spanning tree passes the following test**.

1. Root the tree. Remove a vertex together with all its descendants so
   that at least four vertices are removed and each child subtree of
   that vertex has at most three vertices.
2. Repeat on the remaining tree, choosing a new root if needed. Stop
   after $W$ removals or when fewer than four vertices remain.
3. The remainder must be a path. We allow a single vertex or the empty
   tree. The original tree may have many branch vertices.

The [proof](PROOF.md) constructs a cover by at most $W$ closed balls of
each radius 2, 1 and 0. The burning conclusion follows from
[Yu, Proposition 2.1](https://arxiv.org/pdf/2612.24508v1#page=3).
The [earlier bound of 8W](../eight/README.md) holds for every connected
graph. The larger bound here leaves the general branching case open.

## Check a tree

Run these commands in this directory with Python 3.12.14 and GNU coreutils.
The first checks the files. The second constructs covers and tests the
validator, including damaged covers and a branching remainder.

```sh
sha256sum --strict -c SOURCE.SHA256SUMS
python3.12 -B check.py
```

For a specific tree, save a file called `TREE.json` with the number of
vertices `n`, the delay `W` and the edges between vertices 0 to `n-1`.
Here is a path on eight vertices.

```json
{"n":8,"W":1,"edges":[[0,1],[1,2],[2,3],[3,4],[4,5],[5,6],[6,7]]}
```

Run `python3.12 -B check.py TREE.json`. Each entry in `balls` gives
`[radius, centre]`. The checker measures distances in the original tree
and verifies all three budgets. It roots each step at the smallest
remaining label and tries one removal order. A refusal for a branching
remainder leaves other orders and spanning trees undecided.

## Context and credit

See [Abdoli Masinan et al.](https://arxiv.org/abs/2612.02839),
[Tianxing Yu](https://arxiv.org/abs/2612.24508) and the
[Lean work on spiders and two phases](https://github.com/shubhamphal/arxiv-2612-02839).
The spider hypothesis concerns the original tree. Here the path condition
applies after removal.

Baris Ari directed the research. OpenAI Codex agents developed the argument,
software and documentation. GPT-6.2 Sol developed the proof and checker.
GPT-6.3 Astra agents contributed the cheapest shifts, the extra-vertex
argument and the use of spare radius-two balls. A separate Astra agent
reviewed the proof and code. This is a written proof with computational
tests. No Lean verification, human peer review or priority is claimed.
See [licences](../../CREDITS.md#licences).
