# Reading the polarized Hodge tensor projectors, local-ring ideal generation, level-4 2-adic connectedness, and symplectic 2-jet faithfulness theorem

[AbelianPeriodCore.hodge_projectors_padic_connectedness_and_symplectic_jets](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes four coupled unconditional pillars from [*The Grothendieck–André Generalized Period Conjecture Holds for Abelian Varieties in All Dimensions*](https://doi.org/10.5281/zenodo.25154448) (also posted on [Hexagon](https://hexagonmath.org/2612.01686)). See the [public v1.05 source](https://github.com/david44hello/paper_grothendieck-andre-period-conjecture-abelian/blob/7198eb7907d6c3c600ba0cc473701939e476c599/Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v1.05.tex), lines 445–470 (Lemmas 2.1–2.2), lines 480–530 (Theorem 3.1 and Proposition 3.2), lines 535–564 (Theorem 3.3(1)–(2)), lines 729–742 and 790–806 (Lemma 5.2 and Theorem 5.5), lines 958–996 (Lemma 7.1(2)), lines 1168–1172 (Appendix A), and lines 1179–1186 (Appendix B).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only 14 targeted Mathlib modules and uses zero custom definitions, zero custom interface structures, and zero custom axioms: every concept is expressed directly via `Matrix`, `Submodule`, `LinearMap`, `MvPolynomial`, `IsLocalRing`, `IsNoetherianRing`, `ℤ_[2]`, `LieAlgebra`, `MulAction`, and `Finset`.

The [proof](RegistrySolution.lean) uses the same 14 Mathlib public imports and privately imports only the four unconditional pillar modules `AbelianPeriodCore.HodgeTensorProjectors`, `AbelianPeriodCore.GaloisDescentAndNakayama`, `AbelianPeriodCore.PadicLevel4`, and `AbelianPeriodCore.SymplecticJetsAndTransfer`.

## Structure of the theorem and proof

1. **Pillar 1 — Polarized `ℚ`-Hodge tensor projectors on `Sym^j(End(V)^∨)`, proved Hermitian positivity, rational descent, and universal Hodge norm (`AbelianPeriodCore.HodgeTensorProjectors`).**
   - Starting from an actual polarized `ℚ`-Hodge structure `(ℚ^n, ψ, C)` (`ψᵀ = -ψ`, `IsUnit ψ.det`, `C² = -1`, `Cᵀ ψ C = ψ`, `vᵀ (Cᵀ ψ) v > 0`), forms the symmetric-power subspace `W_j = Sym^j(End(V)^∨)` (`S_j`-invariant tensors in `(Fin j → Fin n × Fin n) → ℚ`) and proves its exact dimension `C(n² + j - 1, j)`.
   - Constructs the weight-`j` rational bilinear form `Q_j`, the real/complex Weil operator `C_j`, and the complex Hermitian form `H_j(u, v) = Q_j(C_j u, v̄)`, proving `Q_j`-parity `(-1)^j`, `C_j² = (-1)^j`, `C_j`-invariance of `W_j`, `Q_j`-invariance under `C_j`, and strict Hermitian positivity `H_j(u, u) > 0` for all nonzero complex tensors `u` via Gram–Schmidt Cholesky factorization `Cᵀ ψ = Aᵀ A` lifted to Kronecker tensor powers.
   - For every `C_j`-invariant `ℚ`-subspace `I ≤ W_j`, proves `Q_j`-nondegeneracy on `I`, constructs the unique rational `Q_j`-orthogonal projector `e : W_j →ₗ[ℚ] W_j` via the rational Gram inverse, and proves that its real extension `e_ℝ` preserves `W_{j,ℝ}`, commutes with `C_j`, is `H_j`-self-adjoint, and has exact squared Hodge Frobenius norm `∑_{r,s} H_j(b_r, e_ℝ(b_s))² = dim_ℚ I ≤ C(n² + j - 1, j)` in every `H_j`-orthonormal basis `b`.
2. **Pillar 2 — Galois descent, degree-`≤ r` cocharacter map `Φ₀`, diagonalizable torus cut-out, and local-ring Nakayama generation (`AbelianPeriodCore.GaloisDescentAndNakayama`).**
   - Proves Galois descent of `Aut(K/F)`-stable subspaces `W ≤ K^N` over any field extension `K / F` whose `Aut(K/F)`-fixed field is `F` via minimal-support pivot elimination.
   - Constructs `Φ₀(t₁, ..., t_r) = ∏_k ((1 - P_k) + t_k P_k)` with `Φ₀(1, ..., 1) = 1` and entry total degree `≤ r`, and cuts out every diagonalizable torus `{M ∈ GL_n(ℂ) | M diagonal ∧ ∀ k, ∏ M_{ii}^{a_{ki}} = 1}` by finitely many multivariate polynomials of total degree `≤ max 1 D`.
   - Proves both Noetherian local-ring Nakayama theorems: `I ≤ J ≤ I ⊔ 𝔪 J ⇒ I = J`, and surjectivity of any finite local ring homomorphism `f : R →+* S` inducing a surjective residue-field map and surjective cotangent map `𝔪_S ≤ Ideal.map f 𝔪_R ⊔ 𝔪_S²`.
3. **Pillar 3 — Level-4 `2`-adic connectedness, Minkowski–Serre matrix torsion-freeness, and finite tensor-quotient monodromy triviality (`AbelianPeriodCore.PadicLevel4`).**
   - Proves unconditionally over `ℤ_[2]` that every finite-order matrix `1 + 4 M ∈ M_n(ℤ_[2])` (`(1 + 4 M)^d = 1`, `d ≥ 1`) equals `1`, with no splitting hypothesis, by `2`-adic binomial valuation ascent.
   - Proves congruence inversion `(1 + 4 M)⁻¹ ≡ 1 (mod 4)` over `ℤ_[2]` and integrality of `(λ - 1) / 4` for every eigenvalue `λ` in any characteristic-zero `ℤ_[2]`-algebra field `K`.
   - Proves eigenvalue and character-product torsion-freeness over characteristic-zero domains where `2` is a non-unit, and deduces finite tensor-quotient monodromy triviality for any `G`-action whose generators are congruent to `1 (mod 4)`.
4. **Pillar 4 — Symplectic `2`-jet faithfulness, contact telescoping, subgroup-transfer domination, and Appendix B finite-group transfer (`AbelianPeriodCore.SymplecticJetsAndTransfer`).**
   - Proves concrete `sp_{2g}(K)` `3`-graded `2`-jet faithfulness over every characteristic-zero field `K` (`C A + Aᵀ C = 0` for all symmetric `C ⇒ A = 0`; `C B C = 0` for all symmetric `C ⇒ B = 0`; and every `A ∈ M_g(K)` lies in the `K`-linear span of products `C B` of symmetric matrices `C, B`, establishing `[𝔤₋₁, 𝔤₊₁] = 𝔤₀` generation).
   - Proves general `3`-graded Lie-algebra `2`-jet faithfulness from the bracket relations of `𝔤 = 𝔤₋₁ ⊕ 𝔤₀ ⊕ 𝔤₊₁` and trivial center.
   - Proves the contact-telescoping binomial difference bound `C(j + h - 1, h) - C(j - δ₀ + h - 1, h) ≤ δ₀ · j^{h - 1}`, subgroup-transfer asymptotic domination for all `1 ≤ h ≤ M_dim`, and Appendix B transitive finite-group transfer divisibility `|S| ∣ |X|`.

## Scope boundary

This comparison covers the four unconditional algebraic, $p$-adic, and Lie-theoretic pillars above (Lemmas 2.1–2.2, Theorem 3.1, Proposition 3.2, Theorem 3.3(1)–(2), Lemma 5.2, Theorem 5.5, Lemma 7.1(2), and Appendices A–B). Deligne's archimedean absolute-Hodge theorem, moving-sheet orbit extraction (Theorem 3.4), Deligne's canonical model of Shimura varieties, the Bost–Chudnovsky–André–Wüstholz arithmetic algebraization step, Main Theorem 1.1, and Sections 4, 6, and 8 remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with the four unconditional pillar declarations in `AbelianPeriodCore`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 337) and is excluded from proof replay; the solution and pillar library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 6 proof modules (`AbelianPeriodCore`, its 4 pillar submodules `HodgeTensorProjectors`, `GaloisDescentAndNakayama`, `PadicLevel4`, `SymplecticJetsAndTransfer`, and `RegistrySolution`; 5 replayed modules and 1 confirmed declaration-free parent `AbelianPeriodCore`). All 135 requested safe names (135 distinct safe names; 130 private and 5 public) were covered with 0 missing and 0 unsafe or partial declarations skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (27,160 declarations), `con-leche` (27,163 declarations), `con-ron` (27,163 declarations), and bundled NanoDa (28,642 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `AbelianPeriodCore_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `31b0c8bff5481882aefdceaac6f2f88ea24b7634cc9f1e52597c14af0abad4f5` (27,163 declaration records, 155,922,746 bytes). Both versions of NanoDa reported 28,642 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`5` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
