# Estimating representations by four binary squares

**Baris Ari · BarisLabs**

The ratios of the fast estimates to the corresponding counts tend to one, for ordered and nondecreasing representations. The count is over binary words formed by repeating a block, including the value zero.

[Source and explanation](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37/four-squares) · [Earlier Lean release](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37) · [Original question](https://doi.org/10.4230/LIPIcs.MFCS.2018.18)

This branch contains the standalone Lean 4.36.0 port. The linked release retains
the original development and its historical verification instructions.
See [Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018, question after Conjecture 14](https://doi.org/10.4230/LIPIcs.MFCS.2018.18) for the original problem. See the
[metadata](four-binary-squares/formalization.yaml) for attribution and the scope of the checks.

## Reproduce the proof

1. Compare the [challenge](four-binary-squares/Challenge.lean) against the source. The challenge
   declares the targets with intentional proof holes.
2. With Elan installed, run the following commands from the repository root.

~~~sh
cd four-binary-squares
lake exe cache get
lake build Challenge Solution
~~~

3. Inspect the [solution](four-binary-squares/Solution.lean) and [Comparator targets](four-binary-squares/comparator.json).
   The build checks the modules. Palomar compares the declarations separately.

Baris Ari directed the research. OpenAI Codex agents developed and checked the
proof and prepared the port. No independent human review or priority claim is implied.
