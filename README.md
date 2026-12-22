# Repeated final digits of squares in nine exceptional bases

**Baris Ari · BarisLabs**

For integer bases at least two, the lengths of constant nonzero suffixes of squares are bounded exactly in bases 2, 4, 6, 10, 12, 20, 28, 42 and 60. The proof includes the coprime interval estimate.

[Source and explanation](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37/nine-bases) · [Earlier Lean release](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37) · [Original question](https://cs.uwaterloo.ca/journals/JIS/VOL24/Mayle/mayle3.pdf#page=10)

This branch contains the standalone Lean 4.36.0 port. The linked release retains
the original development and its historical verification instructions.
See [Borade and Mayle, Section 6](https://cs.uwaterloo.ca/journals/JIS/VOL24/Mayle/mayle3.pdf#page=10) for the original problem. See the
[metadata](nine-bases/formalization.yaml) for attribution and the scope of the checks.

## Reproduce the proof

1. Compare the [challenge](nine-bases/Challenge.lean) against the source. The challenge
   declares the targets with intentional proof holes.
2. With Elan installed, run the following commands from the repository root.

~~~sh
cd nine-bases
lake exe cache get
lake build Challenge Solution
~~~

3. Inspect the [solution](nine-bases/Solution.lean) and [Comparator targets](nine-bases/comparator.json).
   The build checks the modules. Palomar compares the declarations separately.

Baris Ari directed the research. OpenAI Codex agents developed and checked the
proof and prepared the port. No independent human review or priority claim is implied.
