# The lower density of sums of three binary squares

**Baris Ari · BarisLabs**

The lower asymptotic density of sums of three binary squares is at most 5/6, hence strictly below 9/10. The statement gives an upper bound on the lower density, without asserting existence of a density.

[Source and explanation](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37/three-squares) · [Earlier Lean release](https://github.com/barislabs/math-research/tree/a92ab57ae5aa66cd5746835c7c2ce69e50880b37) · [Original question](https://doi.org/10.4230/LIPIcs.MFCS.2018.18)

This branch contains the standalone Lean 4.36.0 port. The linked release retains
the original development and its historical verification instructions.
See [Madhusudan, Nowotka, Rajasekaran and Shallit, MFCS 2018, Conjecture 13](https://doi.org/10.4230/LIPIcs.MFCS.2018.18) for the original problem. See the
[metadata](three-binary-squares/formalization.yaml) for attribution and the scope of the checks.

## Reproduce the proof

1. Compare the [challenge](three-binary-squares/Challenge.lean) against the source. The challenge
   declares the targets with intentional proof holes.
2. With Elan installed, run the following commands from the repository root.

~~~sh
cd three-binary-squares
lake exe cache get
lake build Challenge Solution
~~~

3. Inspect the [solution](three-binary-squares/Solution.lean) and [Comparator targets](three-binary-squares/comparator.json).
   The build checks the modules. Palomar compares the declarations separately.

Baris Ari directed the research. OpenAI Codex agents developed and checked the
proof and prepared the port. No independent human review or priority claim is implied.
