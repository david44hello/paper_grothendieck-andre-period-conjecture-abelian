# Polarized Hodge tensor projectors, local-ring ideal generation, level-4 2-adic connectedness, and symplectic 2-jet faithfulness

The [single compared theorem](RegistryChallenge.lean) proves four coupled unconditional pillars of [*The Grothendieck–André Generalized Period Conjecture Holds for Abelian Varieties in All Dimensions*](https://doi.org/10.5281/zenodo.25154448) (also posted on [Hexagon](https://hexagonmath.org/2612.01686)): constructed polarized `ℚ`-Hodge tensor projectors on `Sym^j(End(V)^∨)` with proved Hermitian positivity, rational descent, and universal Hodge norm bound (Theorem 3.3(1)–(2)); Galois descent, degree-`≤ r` cocharacter map `Φ₀`, diagonalizable torus cut-out, and local-ring Nakayama generation (Theorem 3.1 and Proposition 3.2); unconditional Minkowski–Serre `2`-adic matrix torsion-freeness over `ℤ_[2]`, congruence connectedness, and finite tensor-quotient monodromy triviality (Lemmas 2.1–2.2); and concrete `sp_{2g}(K)` plus general `3`-graded Lie `2`-jet faithfulness, contact telescoping, subgroup-transfer domination, and Appendix B finite-group transfer divisibility (Lemma 5.2, Theorem 5.5, Lemma 7.1(2), Appendices A–B).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the four unconditional pillar modules `AbelianPeriodCore.HodgeTensorProjectors`, `AbelianPeriodCore.GaloisDescentAndNakayama`, `AbelianPeriodCore.PadicLevel4`, and `AbelianPeriodCore.SymplecticJetsAndTransfer`. The [guide](WHAT_TO_READ.md) explains the mathematical structure and exact scope boundary, and links the [5 mapped declarations](CLAIM_MAP.tsv). Deligne's archimedean absolute-Hodge theorem, moving-sheet orbit extraction, Deligne's canonical model of Shimura varieties, the Bost–Chudnovsky–André–Wüstholz arithmetic algebraization step, Main Theorem 1.1, and Sections 4, 6, and 8 remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and pillar library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 5 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
