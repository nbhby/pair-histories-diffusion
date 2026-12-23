# Matching pair histories does not determine diffusion

Two mixtures on five switches have identical probability products for every finite sequence of marks on any fixed pair. Interior mixture weights e and 1−e give the same support and rate histogram. For a particle wired to the parity of four switches the Poisson average of a displacement recursion yields diffusion coefficients of different orders as e decreases to zero.

Keep the wiring fixed while changing the mixture. The parity that changes the particle edge is invisible to a separately observed switch pair. The indexed mixture laws in Lean use positions 4 and 3 for switches numbered 5 and 4 in the paper. The rate of a change of edge is g e/2. Long time is taken before the small-mixture limit.

## Statement and scope

Comparison is pair by pair for switches only. The probability model uses 0≤e≤1, common support uses 0<e<1, and the separated experiment uses 0<e<1/2. The second moment starts from zero displacement and either initial direction. Lean checks the algebraic Poisson sum and limits for positive rates. The continuous-time coupling, bounded first moment, reversibility and interpretation as a centered variance remain in the manuscript.

- Section 1, total mask weights → `ATGR15.normalization`
- Section 1, no empty mask → `ATGR15.noEmpty`
- Sections 2–3, probabilities of finite mark lists → `Rack.pair_records`
- Section 2, equality for every test of mask masses → `Rack.matched_histogram`
- Section 2, interior support → `Rack.same_support`
- Section 1, direction and mask update → `Rack.gear_update`
- Theorem 1, uncentered second-moment limit → `Rack.actual`
- Section 3, small-parameter limits → `Rack.separation`

Read Challenge.lean first. Each intentional statement placeholder there is assigned to a proof in Solution.lean. The files are separate modules. They must not be imported together. The proof file contains no placeholders or custom axioms.

## Reproduce

Use Git, Elan and the exact toolchain in lean-toolchain. From this directory run

~~~sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Rat.Defs Mathlib.Data.Fintype.Basic Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Analysis.SpecialFunctions.Exponential Mathlib.Analysis.SpecialFunctions.Exp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FunProp
lake build
~~~

The cache command fetches the necessary Mathlib modules. Lake builds both targets and reports the expected statement placeholders only in Challenge. For independent comparison on Linux with bubblewrap available, follow the [starter verification script at the recorded revision](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/scripts/verify-comparator.sh) in a clean checkout. It adds the bundled NanoDa and con-ron kernels to the local verifier configuration. Local testing on Windows used separate compilation and export, followed by a statement comparison, an axiom check and all three kernels without Linux isolation. No registry verification is claimed.

## Mathematical background

- OpenAI model, [Arithmetic tensor geometry (11 December 2026)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). Inspiration for arithmetic restrictions and operational costs; the Lean statements do not assume its theorems.

- Bielecki, Tomasz R., Jakubowski, Jacek, Niewęgłowski, Mariusz. [Intricacies of Dependence between Components of Multivariate Markov Chains: Weak Markov Consistency and Markov Copulae](https://arxiv.org/abs/1105.2679).
- Preston Donovan, Muruhan Rathinam. [Homogenization of a Random Walk on a Graph in $\mathbb R^d$: An Approach to Predict Macroscale Diffusivity in Media with Finescale Obstructions and Interactions](https://doi.org/10.1137/18M1213981).

The source note and its fingerprint, the exact proof mapping and the review record are in formalization.yaml. The configuration follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) under its own [Apache-2.0 terms](https://github.com/PalomarRegistry/PalomarTemplate/blob/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6/LICENSE). The Lean repository is licensed under Apache-2.0. The standalone manuscript is not included in this repository or covered by that license. Bo Zhou ([ORCID](https://orcid.org/0009-0002-2407-244X)), Shanghai Jiao Tong University, initiated and directed the broader research and coordinated the exploration. Astra agents materially contributed to problem formulation, derivations, examples, formal proofs, literature searches and writing. The review is AI-led and machine-checked; no independent full human proof review or journal review is claimed.
