# Reading the polarized orthogonal Hodge projector, exact stabilizer, and semidirect similitude splitting theorem

[HodgeProjector.polarized_projector_stabilizer_and_similitude_splitting](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the pure-algebraic Section 3 projector-stabilizer and semidirect-group engine (Theorems 3.3 and 3.4(2)–(3)) and the `1`-cocycle coboundary step of Theorem 6.5 in [*The Grothendieck–André Generalized Period Conjecture Holds for Abelian Varieties in All Dimensions*](https://doi.org/10.5281/zenodo.25154448) (also posted on [Hexagon](https://hexagonmath.org/2612.01686)). See the [public v1.05 source](https://github.com/david44hello/paper_grothendieck-andre-period-conjecture-abelian/blob/v1.05/Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v1.05.tex), lines 541–598 and 918.

## Setting and definitions

For a finite-dimensional real vector space `V`, a real bilinear form `Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`, a subspace `I ≤ V`, and a tuple `P : Fin d → V`, define the right `Q`-orthogonal complement, the `d × d` Gram matrix, and the explicit Gram-inverse projector formula:
```text
rightOrtho Q I             = ⨅ u : I, LinearMap.ker (Q u.1)
gramMatrix Q P α β         = Q (P α) (P β)
gramProjectorFun Q P M_inv w = ∑ α, ∑ β, (M_inv β α * Q (P α) w) • P β
```
For a group `G_amb`, subgroup `G ≤ G_amb`, and real-valued evaluation map `ev : W →ₗ[ℝ] (G_amb → ℝ)`, define the vanishing subspace:
```text
vanishingSubspace G ev = ⨅ h : G, LinearMap.ker ((LinearMap.proj h.1).comp ev)
```
For a group `G`, field `K`, and similitude character `t : G →* Kˣ`, define the similitude semidirect product operations on `G × (Fin r → K)`:
```text
semidirectMul t (g, η) (g', η') = (g * g', η + (t g : K) • η')
semidirectInv t (g, η)          = (g⁻¹, -((t g⁻¹ : K) • η))
```

## Structure of the theorem

The single compared theorem proves three coupled, unconditional pure-Mathlib parts with zero custom interface structures and zero custom axioms:

1. **Weil-polarized orthogonal Hodge projectors, unconditional Gram invertibility, and exact trace and squared real Frobenius norm (Theorems 3.3(1)–(2) and 3.4(2)).** Fix a finite-dimensional real vector space `V`, parity `ε : ℝ` with `ε ^ 2 = 1` (unifying symmetric `ε = 1` and skew-symmetric `ε = -1` polarizations), a bilinear form `Q` with `Q v u = ε * Q u v`, and a Weil operator `C : V →ₗ[ℝ] V` with `C (C v) = ε • v`, `Q (C u) (C v) = Q u v`, and assumed positivity `Q (C v) v > 0` for `v ≠ 0`.
   - The induced Hodge form `H(u, v) := Q (C u) v` is symmetric (`Q (C v) u = ε Q u (C v) = ε Q (C u) (C² v) = ε² Q (C u) v = Q (C u) v`) with `C` acting `H`-orthogonally, and finite-dimensional Gram–Schmidt induction constructs an `H`-orthonormal basis `b : Fin (finrank ℝ V) → V`.
   - For every `C`-invariant subspace `I ≤ V`, `rightOrtho Q I = rightOrtho (Q.comp C) I`, `I ⊓ rightOrtho Q I = ⊥`, and rank–nullity on `w ↦ (u ↦ Q u w)` gives the direct-sum decomposition `IsCompl I (rightOrtho Q I)`.
   - The resulting projection `e := I.subtype.comp (I.projectionOnto (rightOrtho Q I) hcompl)` is unique from `e ∘ e = e`, `range e = I`, and `ker e = rightOrtho Q I` alone; it commutes with `C`, is `H`-self-adjoint, satisfies `LinearMap.trace ℝ V e = finrank ℝ I` (computed in a block basis of `I × rightOrtho Q I`), and satisfies the squared real Frobenius norm identity `∑ i, ∑ j, (Q (C (b i)) (e (b j))) ^ 2 = finrank ℝ I` in every `H`-orthonormal basis `b` (via Parseval, `H`-self-adjointness, and idempotence).
   - For every basis `P : Fin d → V` of `I`, injectivity of `(gramMatrix Q P).mulVec` follows from `I ⊓ rightOrtho Q I = ⊥`, yielding unconditional Gram-matrix invertibility `IsUnit (gramMatrix Q P).det` and exact equality `e w = gramProjectorFun Q P M_inv w` whenever `M_inv * gramMatrix Q P = 1` (valid for both `ε = 1` and `ε = -1`, including `d = 0`).
2. **Exact common-centralizer reconstruction from equivariant vanishing subspaces (Theorem 3.3(2)–(3)).** Given a group `G_amb`, subgroup `G ≤ G_amb`, and real Weil-polarized representations `(W j, ε j, Q j, C j)` with left-translation equivariant evaluation maps `ev j` (`ev j (act j g u) x = ev j u (g⁻¹ * x)`) whose `C j`-invariant vanishing subspaces `I_j = vanishingSubspace G (ev j)` are assumed to cut out `G` set-theoretically inside `G_amb`, if every `g ∈ G` scales each `Q j` by a nonzero scalar, then `g ∈ G` preserves both `I_j` and `rightOrtho (Q j) I_j` and commutes with `e_j`; conversely, commuting with every `e_j` preserves every `I_j` and evaluates at `1 ∈ G` to `ev j u g⁻¹ = ev j (act j g u) 1 = 0`, forcing `g⁻¹ ∈ G` and `g ∈ G`.
3. **Exact bidirectional semidirect similitude splitting and unique `1`-cocycle coboundary rigidity (Theorem 3.4(3) and Theorem 6.5).** Given a group `G`, field `K`, similitude character `t : G →* Kˣ`, and central `c₀ ∈ Z(G)` with `(t c₀ : K) ≠ 1`: for any subgroup `H ≤ G ⋉ K^r` surjecting onto `G` with `K`-linear translation kernel `U`, taking any lift `(c₀, v₀) ∈ H` and setting `r_tor := ((t c₀ : K) - 1)⁻¹ • v₀` gives both `(g, η) ∈ H ↔ η - ((t g : K) - 1) • r_tor ∈ U` (via commutator extraction and translation by `(1, η - w) ∈ H`) and uniqueness of `r_tor` modulo `U`. Comparing `φ (c₀ * g) = φ (g * c₀)` proves every `1`-cocycle `φ : G → (Fin q → K)` is uniquely a coboundary `φ g = ((t g : K) - 1) • v₀` (applying to the paper's quotient `G_a^{r₀} / K` after choosing coordinates).

## Scope boundary and supporting library

This comparison covers the real Weil-polarized projector construction (with `H`-positivity assumed and Gram invertibility, uniqueness, `C`-commutation, `H`-self-adjointness, trace, and squared real Frobenius norm proved), the equivalence between centralizing the projectors and membership in `G` (with set-theoretic cut-out by the equivariant vanishing subspaces assumed), and bidirectional semidirect similitude splitting and unique `1`-cocycle coboundaries over an arbitrary field `K`. Because Parts 1–2 work over `ℝ`, complex/Hermitian extension `H_j(u, v) = Q_j(C u, v̄)`, rational descent of `e_j` over `ℚ`, the tensor-power polarization construction on `Sym^j(End(V)^∨)`, the dimension bound `√C(n² + j - 1, j)`, Deligne's archimedean absolute-Hodge invariance, proof of set-theoretic cut-out in degree `≤ D₀(n)` (Theorem 3.1 and Proposition 3.2), low-height entry bounds, integrality, and torsion equations in Theorem 3.4(2)–(3), the quotient dimension argument after the cocycle step at TeX line 918, Sections 1–2, 4–7, and Appendix B remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the compared theorem plus 37 separate supporting declarations in `AbelianGPC`: 18 unconditional pure-Mathlib algebraic/analytic cores across Sections 2–7 and Appendix B, 8 concrete model-consistency witnesses for `AbelianGPC/Defs/Inputs.lean`, and 11 conditional model deductions (`PROVED-GIVEN`). The compared [proof](RegistrySolution.lean) imports only Mathlib and does not import `AbelianGPC`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 227) and is excluded from proof replay; the solution and supporting library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 10 proof modules (`AbelianGPC`, its 8 submodules, and `RegistrySolution`; 9 replayed modules and 1 confirmed declaration-free parent `AbelianGPC`). All 743 requested safe names (743 distinct safe names; 145 private) were covered with 0 missing and 0 skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (26,330 declarations), `con-leche` (26,333 declarations), `con-ron` (26,333 declarations), and bundled NanoDa (27,836 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `AbelianGPC_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `9bcc7a03ab4cf125acd82ae60d437e16bb3d84c8a736615993fdfdaf9b08bf53` (26,333 declaration records, 149,484,481 bytes). Both versions of NanoDa reported 27,836 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
