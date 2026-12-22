# Credits and reuse

## Project and process

For v1.2.0, Baris Ari set the research and verification goals and decided
to release the four-square result. BarisLabs is his personal project
studying how to guide and check AI agents while contributing to science
and open source. OpenAI Codex agents researched the literature, developed
the mathematical arguments, implemented the algorithms and tests, wrote the
Lean proofs and paper and prepared the release. Separate agents checked
the mathematics and formal statements, reviewed the programs and proofs
and suggested revisions. This describes AI review. No independent human
mathematical review, priority or endorsement is claimed for this result.

Baris Ari · BarisLabs maintains this repository. BarisLabs is Baris Ari’s
independent research and open-source initiative. Baris set the research goals
and approved publication. The original v1.0.0 record also credits him with
reviewing those earlier results.

For v1.1.0, Baris directed the use of OpenAI Codex agents to investigate
these problems as part of his work on guiding and evaluating AI agents.
Agents searched the literature, developed the mathematics, wrote the proofs
in Lean, wrote the papers and guides, ran the checks and prepared the release.
Separate agents checked the arguments and formal statements. Human mathematical
review, external endorsement and priority are unconfirmed.

### Roles in the earlier v1.0.0 release

AI agents by Baris Ari worked in Codex. The coordinating agent developed
arguments including the logarithmic exponent and the forest counting method.
GPT-6.2 Sol agents developed proofs, wrote the Lean formalisation, refined the
arguments and built the checking programs. GPT-6.3 Astra agents independently
reviewed the statements, proofs and computations, tested shorter proofs and
contributed refinements. AI assistance extended to the mathematical discovery
itself and to the writing. The repository citation identifies the software
project. It does not assert sole personal authorship of the mathematics.

## Earlier work

- [Fleiner, Juhász, Kövér, Pach and Sándor](https://doi.org/10.1016/j.ejc.2026.104342)
  posed Problem 34. [Yang and Zhao](https://arxiv.org/abs/2608.11921) already
  refuted the general estimate for pairs. [Ford](https://arxiv.org/abs/math/0401223)
  and [Koukoulopoulos](https://arxiv.org/abs/0809.1072) obtained related exponents
  for multiplication tables.
  The [full classification](problem-34/README.md) credits the stronger
  pair asymptotics and the prior Google DeepMind formalisation.
- [Kane, Sanna and Shallit](https://doi.org/10.1007/s00493-019-3933-3)
  developed the Waring approach for repeated digit blocks, including the
  common divisor and the Vandermonde argument. See the [Waring note](waring/README.md).
- [Madhusudan, Nowotka, Rajasekaran and Shallit](https://doi.org/10.4230/LIPIcs.MFCS.2018.18)
  established the binary square order of four, posed Conjecture 13 and
  introduced the modulus argument used in the [density proof](three-squares/README.md).
  They also asked for [estimates of the two counts](four-squares/README.md)
  after Conjecture 14. Jeffrey Shallit contributed the two OEIS entries.
  The paper credits the classical partition identities, the floor-sum
  recurrence and Dyer's earlier work on counting lattice points.
- [Borade and Mayle](https://cs.uwaterloo.ca/journals/JIS/VOL24/Mayle/mayle3.pdf#page=10)
  conjectured the nine bases and gave partial results.
  [Kiri8128](https://kiri8128.hatenablog.com/entry/2025/09/09/225217) gave the
  same list, local criteria and an interval argument. Footnote 4 identifies
  the coprimality issue for composite odd parts. The short note uses Kanold’s
  bound. The Lean proof proves a sufficient interval estimate directly.
- [Vatter](https://dmtcs.episciences.org/en/articles/17543/download#page=7)
  posed Conjecture 2.6. The notes credit the peak identity used by
  [Zhang and Zhang](https://arxiv.org/abs/2611.28619), the midpoint argument of
  [Pouzet and Rosenberg](https://doi.org/10.1016/S0195-6698%2886%2980007-5)
  and related partial results. The [comparison](compositions/Short-v2.md)
  identifies gaps in the literature search.

## Licences

Original Lean and Python code in this release is available under the
[Apache License 2.0](LICENSE). Original explanatory text, research notes and papers
are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
to the extent that the project controls the applicable rights. Attribute the
project as Baris Ari · BarisLabs, link the release and indicate changes.

These terms do not relicense third-party work or claim ownership of mathematical
facts. Lean, Mathlib and the other dependencies retain their own licences.
