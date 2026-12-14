/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs
public import AbelianGPC.Proofs.Level4AndBezout
public import AbelianGPC.Proofs.TransportAndTransfer
public import AbelianGPC.Proofs.MonodromyAndMain1
public import AbelianGPC.Proofs.ShimuraAndApplications
public import AbelianGPC.Proofs.NonVacuity

@[expose] public section

/-!
# Paper Statements

Public theorem interface mapping the unconditional algebraic/analytic cores, model
consistency witnesses, and conditional paper deductions for *The Grothendieck–André
Generalized Period Conjecture Holds for Abelian Varieties in All Dimensions*.
Exact manuscript line numbers and version details live in `CLAIM_MAP.tsv` and
`AUDIT_NOTES.md`.
-/

namespace AbelianGPC

/-! ### Part I: Unconditional Pure-Mathlib Core Engines & Auxiliary Lemmas -/

/-- **Lemma 2.1(1) scalar root core:** In any integral domain `R` with `4 ∤ 2` and `2 ∤ d₀`
for odd `d₀`, `1 + 4R` is closed under multiplication, powers, and unit inversion, and
contains no nontrivial roots of unity. -/
theorem lem_2_1_level4_no_nontrivial_roots_of_unity {R : Type*} [CommRing R] [IsDomain R]
    (h42 : ¬ ((4 : R) ∣ (2 : R)))
    (hodd : ∀ d₀ : ℕ, Odd d₀ → ¬ ((2 : R) ∣ (d₀ : R))) :
    (∀ x y : R, IsLevelFourElement x → IsLevelFourElement y → IsLevelFourElement (x * y)) ∧
    (∀ (x : R) (k : ℕ), IsLevelFourElement x → IsLevelFourElement (x ^ k)) ∧
    (∀ u : Rˣ, IsLevelFourElement (u : R) → IsLevelFourElement ((u⁻¹ : Rˣ) : R)) ∧
    (∀ (ζ : R) (d : ℕ), 0 < d → IsLevelFourElement ζ → ζ ^ d = 1 → ζ = 1) :=
  lem_2_1_level4_no_nontrivial_roots_of_unity_proved h42 hodd

/-- **Lemma 2.1(1) eigenvalue shift core:** If `A = 1 + 4 • M` and `A v = λ • v`,
then `M v = ((λ - 1) / 4) • v`. -/
theorem lem_2_1_level4_eigenvalue_shift {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [CharZero K]
    (A M : Matrix n n K) (hA : A = 1 + (4 : K) • M)
    (v : n → K) (lam : K) (heig : A.mulVec v = lam • v) :
    M.mulVec v = ((lam - 1) / 4) • v :=
  lem_2_1_level4_eigenvalue_shift_proved A M hA v lam heig

/-- **Lemma 2.2 tensor eigenvalue core:** Any finite-order product of `a` eigenvalues and `b`
inverse eigenvalues lying in `1 + 4R` equals `1`. -/
theorem lem_2_2_level4_finite_tensor_eigenvalue_one {R : Type*} [CommRing R] [IsDomain R]
    (h42 : ¬ ((4 : R) ∣ (2 : R)))
    (hodd : ∀ d₀ : ℕ, Odd d₀ → ¬ ((2 : R) ∣ (d₀ : R)))
    {a b : ℕ} (f : Fin a → R) (g : Fin b → Rˣ)
    (hf : ∀ i, IsLevelFourElement (f i))
    (hg : ∀ j, IsLevelFourElement (g j : R))
    {d : ℕ} (hd : 0 < d)
    (hfin : ((∏ i : Fin a, f i) * (∏ j : Fin b, ((g j)⁻¹ : Rˣ).val)) ^ d = 1) :
    (∏ i : Fin a, f i) * (∏ j : Fin b, ((g j)⁻¹ : Rˣ).val) = 1 :=
  lem_2_2_level4_finite_tensor_eigenvalue_one_proved h42 hodd f g hf hg hd hfin

/-- **Theorem 3.1(2) Bézout arithmetic core:** For `n ≥ 2`, `1 ≤ d_G ≤ n²`, `r ≤ d_G`,
`e ≥ 1`, and `e * δ ≤ r^{d_G}`, we have `δ ≤ d_G^{d_G} ≤ n^{2n²} = D₀(n)`. -/
theorem thm_3_1_bezout_bound_arithmetic {n dG r e δ : ℕ}
    (hn : 2 ≤ n) (hdG_pos : 1 ≤ dG) (hdG_le : dG ≤ n ^ 2)
    (hr : r ≤ dG) (he : 1 ≤ e) (hbez : e * δ ≤ r ^ dG) :
    δ ≤ dG ^ dG ∧ dG ^ dG ≤ bezoutBound n :=
  thm_3_1_bezout_bound_arithmetic_proved hn hdG_pos hdG_le hr he hbez

/-- **Proposition 3.2(2) linear-algebraic projection & conormal spanning core:**
(1) Given `v ∉ T`, a linear map `L : V →ₗ[K] W` injective on `T ⊕ K v`, and an annihilating
functional `α : W →ₗ[K] K` vanishing on `L(T)` and nonzero on `L v`, we have `L v ∉ L(T)` and
`α ∘ L ∈ T^⊥` nonvanishing on `v`; (2) in finite dimensions, any subset `S ⊆ T^⊥` separating
every `v ∉ T` spans `T^⊥`. -/
theorem prop_3_2_conormal_projection_core {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W]
    (T : Submodule K V) :
    (∀ (v : V), v ∉ T → ∀ (L : V →ₗ[K] W),
      (∀ t ∈ T, ∀ c : K, L (t + c • v) = 0 → t + c • v = 0) →
      ∀ (α : W →ₗ[K] K), (∀ t ∈ T, α (L t) = 0) → α (L v) ≠ 0 →
      L v ∉ Submodule.map L T ∧ (∀ t ∈ T, (α.comp L) t = 0) ∧ (α.comp L) v ≠ 0) ∧
    (∀ (S : Set (V →ₗ[K] K)),
      (∀ f ∈ S, ∀ t ∈ T, f t = 0) →
      (∀ v : V, v ∉ T → ∃ f ∈ S, f v ≠ 0) →
      Submodule.span K S = conormalSubmodule T) :=
  prop_3_2_conormal_projection_core_proved T

/-- **Theorem 3.3(1)–(2) & Theorem 3.4(2) Gram projector core:** For any bilinear form `Q`
(symmetric or skew-symmetric) and tuple `P : Fin d → V` with invertible Gram matrix
`M_inv * gramMatrix Q P = 1`, `e := gramProjector Q P M_inv` fixes each `P γ`, kills
`I^{⊥_Q}`, is idempotent, splits `V = range e ⊕ ker e`, and satisfies `range e = span(P)`
and `ker e = I^{⊥_Q}`. -/
theorem thm_3_3_gram_projector_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V →ₗ[K] V →ₗ[K] K) {d : ℕ} (P : Fin d → V)
    (M_inv : Matrix (Fin d) (Fin d) K) (hinv : M_inv * gramMatrix Q P = 1) :
    let e := gramProjector Q P M_inv
    (∀ γ : Fin d, e (P γ) = P γ) ∧
    (∀ w ∈ rightOrthoSubmodule Q P, e w = 0) ∧
    (e.comp e = e) ∧
    (LinearMap.range e = Submodule.span K (Set.range P)) ∧
    (LinearMap.ker e = rightOrthoSubmodule Q P) ∧
    IsCompl (LinearMap.range e) (LinearMap.ker e) :=
  thm_3_3_gram_projector_spec_proved Q P M_inv hinv

/-- **Theorem 3.3(2)–(3) common centralizer core:** Given the cut-out hypothesis `hcut`,
if `G ≤ G_amb` preserves each `I_j` and scales each `Q_j` by a nonzero scalar, then the
common centralizer of the `Q_j`-orthogonal projectors `{e_j}` equals `G`. -/
theorem thm_3_3_common_centralizer_eq_G
    {G_amb : Type*} [Group G_amb] (G : Subgroup G_amb)
    {ι : Type*} {W : ι → Type*} {K : Type*} [Field K]
    [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    (act : ∀ j, G_amb →* (W j →ₗ[K] W j))
    (Q : ∀ j, W j →ₗ[K] W j →ₗ[K] K)
    (I : ∀ j, Submodule K (W j))
    (e : ∀ j, W j →ₗ[K] W j)
    (he_idem : ∀ j, (e j).comp (e j) = e j)
    (he_range : ∀ j, LinearMap.range (e j) = I j)
    (he_ker : ∀ j, LinearMap.ker (e j) = {w : W j | ∀ u ∈ I j, Q j u w = 0})
    (hG_I : ∀ g ∈ G, ∀ j, ∀ u ∈ I j, act j g u ∈ I j)
    (hG_Q : ∀ g ∈ G, ∀ j, ∃ c : K, c ≠ 0 ∧ ∀ u v : W j, Q j (act j g u) (act j g v) = c * Q j u v)
    (hcut : ∀ g : G_amb, (∀ j, ∀ u ∈ I j, act j g u ∈ I j) → g ∈ G) :
    ∀ g : G_amb, (∀ j, (act j g).comp (e j) = (e j).comp (act j g)) ↔ g ∈ G :=
  thm_3_3_common_centralizer_eq_G_proved G act Q I e he_idem he_range he_ker hG_I hG_Q hcut

/-- **Theorem 3.4(3), Lemma 5.1(2), & Theorem 6.5 commutator / `1`-cocycle core:**
Given a central element `c₀` with `t(c₀) ≠ 1`: (1) any subgroup `H` of `G ⋉ G_a^r` containing
a lift `(c₀, v₀)` and having linear translation kernel `U` is contained in the affine-linear
locus `x.trans - (t(x.pure) - 1) • r_tor ∈ U` (forward containment only; no converse or height
estimate); (2) every `1`-cocycle `φ : G → K^q` is a coboundary `φ(g) = (t(g) - 1) • v₀`. -/
theorem thm_3_4_semidirect_commutator_rigidity {G K : Type*} [Group G] [Field K] {r q : ℕ}
    (t : G →* Kˣ) (c₀ : G) (hc₀_central : ∀ g : G, c₀ * g = g * c₀)
    (hc₀_sim : (t c₀ : K) ≠ 1) :
    (∀ (H : Set (AmbElem G K r)) (_ : IsAmbSubgroup t H)
       (U : Submodule K (Fin r → K))
       (_ : ∀ η : Fin r → K, (⟨1, η⟩ : AmbElem G K r) ∈ H ↔ η ∈ U)
       (v₀ : Fin r → K) (_ : (⟨c₀, v₀⟩ : AmbElem G K r) ∈ H),
       let r_tor : Fin r → K := ((t c₀ : K) - 1)⁻¹ • v₀
       ∀ x ∈ H, x.trans - ((t x.pure : K) - 1) • r_tor ∈ U) ∧
    (∀ (φ : G → (Fin q → K)), IsSimilitudeCocycle t φ →
       ∀ g : G, φ g = ((t g : K) - 1) • (((t c₀ : K) - 1)⁻¹ • φ c₀)) :=
  thm_3_4_semidirect_commutator_rigidity_proved t c₀ hc₀_central hc₀_sim

/-- **Lemma 4.2 Step 2 nilpotent residue core:** A nilpotent endomorphism `R` in characteristic
zero has no nonzero eigenvector with positive integer eigenvalue `m > 0`. -/
theorem lem_4_2_nilpotent_residue_no_pole {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (R : Module.End K V) {k : ℕ} (hnil : R ^ k = 0)
    (v : V) {m : ℕ} (hm : 0 < m) (heig : R v = (m : K) • v) :
    v = 0 :=
  lem_4_2_nilpotent_residue_no_pole_proved R hnil v hm heig

/-- **Theorem 4.4 root-gap exponential domination core:** For any `0 < γ < 1` and `C > 0`,
eventually `exp(-C * k) < exp(-k^γ)`. -/
theorem thm_4_4_root_gap_domination {γ C : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hC : 0 < C) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      Real.exp (-C * (k : ℝ)) < Real.exp (-((k : ℝ) ^ γ)) :=
  thm_4_4_root_gap_domination_proved hγ_pos hγ_lt hC

/-- **Lemma 5.1(1) Hilbert arithmetic lower bound core:** For `1 ≤ h ≤ M_dim` and `d ≥ 1`,
`d^h / M_dim! ≤ d^h / h! ≤ C(d + h, h)`. -/
theorem lem_5_1_hilbert_lower_bound {d h M_dim : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hM : h ≤ M_dim) :
    (d : ℝ) ^ h / (M_dim.factorial : ℝ) ≤ (d : ℝ) ^ h / (h.factorial : ℝ) ∧
    (d : ℝ) ^ h / (h.factorial : ℝ) ≤ (Nat.choose (d + h) h : ℝ) :=
  lem_5_1_hilbert_lower_bound_proved hd hh hM

/-- **Lemma 5.2(2) & Appendix A telescoping contact bound core:** For `1 ≤ δ₀ ≤ K₀`, `j ≥ 1`,
`h ≥ 1`, `C(j + h - 1, h) - C(j - δ₀ + h - 1, h) ≤ K₀ * C(j + h - 2, h - 1)` and
`C(j + h - 2, h - 1) ≤ j^{h - 1}`. -/
theorem lem_5_2_contact_bound_telescoping {j h δ₀ K₀ : ℕ}
    (hj : 1 ≤ j) (hh : 1 ≤ h) (hδ_pos : 1 ≤ δ₀) (hδ_le : δ₀ ≤ K₀) :
    Nat.choose (j + h - 1) h - Nat.choose (j - δ₀ + h - 1) h ≤
      K₀ * Nat.choose (j + h - 2) (h - 1) ∧
    Nat.choose (j + h - 2) (h - 1) ≤ j ^ (h - 1) :=
  lem_5_2_contact_bound_telescoping_proved hj hh hδ_pos hδ_le

/-- **Theorem 5.5 asymptotic contradiction core:** For any `η₀, κ₀, C₁ > 0` and `D, M_dim ≥ 1`,
there exist `J₀ ≥ 1` and `d ≥ D` such that for all `1 ≤ h ≤ M_dim` and `q ≥ κ₀ d^h`,
`((3 - η₀)/η₀) d < J₀ d - (C₁ / q) ∑_{j=1}^{J₀ d} j^{h - 1}`. -/
theorem thm_5_5_transfer_asymptotics {η₀ κ₀ C₁ : ℝ} {D M_dim : ℕ}
    (hη : 0 < η₀) (hκ : 0 < κ₀) (hC₁ : 0 < C₁) (hD : 1 ≤ D) (hM : 1 ≤ M_dim) :
    ∃ (J₀ d : ℕ), 1 ≤ J₀ ∧ D ≤ d ∧
      ∀ (h : ℕ) (q : ℝ), 1 ≤ h → h ≤ M_dim → κ₀ * (d : ℝ) ^ h ≤ q →
        ((3 - η₀) / η₀) * (d : ℝ) <
          ((J₀ * d : ℕ) : ℝ) - (C₁ / q) * ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1) :=
  thm_5_5_transfer_asymptotics_proved hη hκ hC₁ hD hM

/-- **Theorem 6.5 exact-sequence rank-nullity core:** If `ker(dΠ) ≤ A_x` with
`dim ker(dΠ) = dimN + (r - r₀)` and `dim dΠ(A_x) ≥ dimQ + r₀`, then `dim A_x ≥ dimM + r`
(where `dimM = dimN + dimQ`). -/
theorem lem_6_5_exact_sequence_rank {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    (dPi : E →ₗ[K] F) (Ax : Submodule K E)
    {dimM dimN dimQ r r₀ : ℕ}
    (hdimM : dimM = dimN + dimQ) (hr₀ : r₀ ≤ r)
    (hker_le : LinearMap.ker dPi ≤ Ax)
    (hker_dim : Module.finrank K (LinearMap.ker dPi) = dimN + (r - r₀))
    (himg_dim : dimQ + r₀ ≤ Module.finrank K (Submodule.map dPi Ax)) :
    dimM + r ≤ Module.finrank K Ax :=
  lem_6_5_exact_sequence_rank_proved dPi Ax hdimM hr₀ hker_le hker_dim himg_dim

/-- **Lemma 7.1(2) Lie-algebraic parabolic `2`-jet faithfulness core:** In any
`ThreeGradedLie K L` (requiring Killing duality, `[g_{-1}, g_{+1}] = g_0`, and trivial center
in addition to the `3`-grading) over a field of characteristic zero,
(a) `H ∈ g_0` commuting with `g_{-1}` vanishes;
(b) `Z ∈ g_{+1}` satisfying `[X, [X, Z]] = 0` for all `X ∈ g_{-1}` vanishes. -/
theorem lem_7_1_parabolic_2jet_faithful {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (g : ThreeGradedLie K L) :
    (∀ H ∈ g.gZero, (∀ X ∈ g.gNeg, ⁅H, X⁆ = 0) → H = 0) ∧
    (∀ Z ∈ g.gPos, (∀ X ∈ g.gNeg, ⁅X, ⁅X, Z⁆⁆ = 0) → Z = 0) :=
  lem_7_1_parabolic_2jet_faithful_proved g

/-- **Helper for `Theorem 1.4(1)` (`3`-graded full subalgebra generation):** Any Lie
subalgebra `m` containing both `g_{-1}` and `g_{+1}` of a `ThreeGradedLie K L` equals all
of `L`. (Unnumbered Lean helper used in `thm_1_4_algebraic_nome_independence`.) -/
theorem helper_three_graded_full_subalgebra {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (g : ThreeGradedLie K L)
    (m : LieSubalgebra K L)
    (hneg : ∀ X ∈ g.gNeg, X ∈ m) (hpos : ∀ Z ∈ g.gPos, Z ∈ m) :
    ∀ x : L, x ∈ m :=
  helper_three_graded_full_subalgebra_proved g m hneg hpos

/-- **Table 2 & Appendix B arithmetic dimension identities:** Pure arithmetic identities among
the defined Shimura dimension functions (Siegel, Hilbert, Quaternionic, Picard `d ≥ 2`,
Split `(1,1)` disk `d = 1`, Orthogonal/K3, Mumford fourfold `g = 4`), multi-point Siegel
ambient additivity, and `5, 14, 28` for `g = 1, 2, 3`. -/
theorem app_B_classical_shimura_table :
    (∀ g : ℕ, 1 + spDim g + siegelDim g = ramanujanAmbientDim g) ∧
    (∀ gs : List ℕ, 1 + multiSpDim gs + multiNomeCount gs = multiAmbientDim gs) ∧
    (ramanujanAmbientDim 1 = 5 ∧ ramanujanAmbientDim 2 = 14 ∧ ramanujanAmbientDim 3 = 28) ∧
    (∀ g : ℕ, hilbertGeff g + 1 = hilbertFullDim g) ∧
    (∀ d s c : ℕ, s ≤ d → 1 ≤ c → quatTwoJetPlus s ≤ quatFullDim d c) ∧
    (∀ d : ℕ, picardGeff d + 1 = picardTwoJetPlus d) ∧
    (∀ d : ℕ, 2 ≤ d → picardFullDim d = picardTwoJetPlus d + 1) ∧
    (picardDim 1 = 1 ∧ picardGeff 1 = 3 ∧ picardTwoJetPlus 1 = 4 ∧ picardFullDim 1 = 4) ∧
    (∀ d : ℕ, orthoGeff d + 1 = orthoFullDim d) ∧
    (mumfordDim = 1 ∧ mumfordGeff = 3 ∧ mumfordTwoJetPlus = 4 ∧ mumfordFullDim = 10 ∧
      mumfordFullDim = mumfordTwoJetPlus + 6) :=
  app_B_classical_shimura_table_proved

/-- **Appendix B item 3 central-torus divisibility core:** If a finite group `G` acts
transitively on `V` (`|V| = d`), `S ⊆ V` (`|S| = s`), and `a : V → ℤ` satisfies
`∑_{v ∈ S} a(g⁻¹ • v) = 1` for every `g ∈ G`, then `s * ∑_{v ∈ V} a(v) = d`, hence `s ∣ d`
(excluding `(d, s) = (3, 2)` at `c = 1` since `¬ (2 ∣ 3)`). -/
theorem app_B_quaternionic_central_torus_divisibility
    {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    [MulAction G V] (htrans : MulAction.IsPretransitive G V)
    (S : Finset V) (a : V → ℤ)
    (hsum : ∀ g : G, ∑ v ∈ S, a (g⁻¹ • v) = 1) :
    (S.card : ℤ) * (∑ v : V, a v) = (Fintype.card V : ℤ) ∧
    ((S.card : ℤ) ∣ (Fintype.card V : ℤ)) ∧
    ¬ ((2 : ℤ) ∣ (3 : ℤ)) :=
  app_B_quaternionic_central_torus_divisibility_proved htrans S a hsum

/-! ### Part II: Concrete Consistency Witnesses for `Inputs.lean` (Unconditional) -/

/-- Consistency witness showing `BezoutDegreeModel` is inhabited (not an abelian realization). -/
theorem nv_bezout_degree_model : Nonempty BezoutDegreeModel :=
  nv_bezout_degree_model_proved

/-- Consistency witness showing `OrbitExtractionModel` is inhabited (not an abelian realization). -/
theorem nv_orbit_extraction_model : Nonempty (OrbitExtractionModel ℚˣ ℚ 1) :=
  nv_orbit_extraction_model_proved

/-- Consistency witness showing `TransportSheetModel` is inhabited (not an abelian realization). -/
theorem nv_transport_sheet_model : Nonempty (TransportSheetModel ℚˣ ℚ 1) :=
  nv_transport_sheet_model_proved

/-- Consistency witness showing `SubgroupTransferModel` is inhabited (not an abelian realization). -/
theorem nv_subgroup_transfer_model : Nonempty SubgroupTransferModel :=
  nv_subgroup_transfer_model_proved

/-- Consistency witness showing `GraphMonodromyModel` is inhabited (not an abelian realization). -/
theorem nv_graph_monodromy_model : Nonempty (GraphMonodromyModel ℚ (Fin 2 → ℚ) (Fin 1 → ℚ) ℚˣ) :=
  nv_graph_monodromy_model_proved

/-- Consistency witness showing `PureExpModel` is inhabited. -/
theorem nv_pure_exp_model : Nonempty PureExpModel :=
  nv_pure_exp_model_proved

/-- Consistency witnesses showing `ShimuraPeriodModel`, `FonsecaSiegelComparison`, and
`AbelianTypeLiftModel` are inhabited (using `Sl2 ℚ`, not complex abelian realizations). -/
theorem nv_shimura_fonseca_and_abelian_type_models :
    Nonempty (ShimuraPeriodModel ℚ (Sl2 ℚ)) ∧
    Nonempty FonsecaSiegelComparison ∧
    Nonempty (AbelianTypeLiftModel ℚ (Sl2 ℚ)) :=
  nv_shimura_fonseca_and_abelian_type_models_proved

/-- Consistency witness showing `AlgebraicNomeModel` is inhabited (using `Sl2 ℚ`). -/
theorem nv_algebraic_nome_model : Nonempty (AlgebraicNomeModel ℚ (Sl2 ℚ)) :=
  nv_algebraic_nome_model_proved

/-! ### Part III: Conditional Paper Deductions (`PROVED-GIVEN`) -/

/-- **Theorem 3.1 Bézout degree bound:** Given `BezoutDegreeModel` (`[Ful98, Ex. 8.4.6]`),
`projDeg ≤ d_G^{d_G}` and `projDeg ≤ D₀(n) = n^{2n²}`. -/
theorem thm_3_1_bezout_degree_bound (M : BezoutDegreeModel) :
    M.projDeg ≤ M.dG ^ M.dG ∧ M.projDeg ≤ bezoutBound M.n :=
  thm_3_1_bezout_degree_bound_proved M

/-- **Theorem 3.4 moving-sheet projector & subgroup containment step:** Given
`OrbitExtractionModel`, `gramProjector` is an idempotent onto `span(basisP)` with kernel
`rightOrthoSubmodule`, and `H` is contained in the affine-linear locus
`x.trans - (t(x.pure) - 1) • r_tor ∈ U` (forward containment only; no uniqueness, converse,
or height bound). -/
theorem thm_3_4_orbit_extraction {G K : Type*} [Group G] [Field K] {r : ℕ}
    (M : OrbitExtractionModel G K r) :
    let e := gramProjector M.Q M.basisP M.M_inv
    (e.comp e = e ∧
     LinearMap.range e = Submodule.span K (Set.range M.basisP) ∧
     LinearMap.ker e = rightOrthoSubmodule M.Q M.basisP) ∧
    (∃ r_tor : Fin r → K, ∀ x ∈ M.H, x.trans - ((M.t x.pure : K) - 1) • r_tor ∈ M.U) :=
  thm_3_4_orbit_extraction_proved M

/-- **Theorem 4.4 fine-sheet inclusion step:** Given `TransportSheetModel` (gap and membership
interfaces along an unbounded scale sequence), for all sufficiently large `m` the sheet
`SheetPt m` is nonempty and satisfies `Φ(S_m) ⊆ H_m` and `Φ(p)⁻¹ Φ(S_m) ⊆ H_m`. -/
theorem thm_4_4_fine_sheet_inclusion {G K : Type*} [Group G] [Field K] {r : ℕ}
    (M : TransportSheetModel G K r) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      Nonempty (M.SheetPt m) ∧
      (∀ w : M.SheetPt m, M.phi m w ∈ M.Hm m) ∧
      (∀ p w : M.SheetPt m, ambMul M.t (ambInv M.t (M.phi m p)) (M.phi m w) ∈ M.Hm m) :=
  thm_4_4_fine_sheet_inclusion_proved M

/-- **Theorem 5.5 eventual sheet inclusion & constructible transfer step:** Given
`SubgroupTransferModel` (spreading chosen after `(d, N₀)` with eventual estimates), derives
parameters `d ≥ D`, `N₀ ≥ 1` and threshold `k₀` where `germIncl d N₀ k` holds for all
`k ≥ k₀`, and transfers via the separated sheet/closure/constructible steps to `x`. -/
theorem thm_5_5_subgroup_transfer (M : SubgroupTransferModel) :
    (∃ d N₀ k₀ : ℕ, M.D ≤ d ∧ 1 ≤ N₀ ∧ ∀ k ≥ k₀, M.germIncl d N₀ k) ∧
    M.xInClosureC ∧
    M.xInConstructibleC :=
  thm_5_5_subgroup_transfer_proved M

/-- **Lemmas 6.2 & 6.4 moving-ideal and toric-residue inclusion step:** Given
`GraphMonodromyModel`, derives `nSub ≤ Ax` from per-factor commutator containment and
derives `kTor ≤ Ax` by dual-functional separation against the residue lift modulo `nSub`,
hence `ker(dΠ₁) ≤ Ax`. -/
theorem lem_6_2_and_6_4_moving_and_toric {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (M : GraphMonodromyModel K E F M₀) :
    M.nSub ≤ M.Ax ∧ M.kTor ≤ M.Ax ∧ LinearMap.ker M.dPi ≤ M.Ax :=
  lem_6_2_and_6_4_moving_and_toric_proved M

/-- **Theorem 6.5 full differential rank & exact equality:** Given `GraphMonodromyModel`,
proves `qCocycle = 0` from `1`-cocycle coboundary rigidity, derives `dimQ + r₀ ≤ dim dΠ(Ax)`
from the factored fixed-point period chain, proves exact equality `dim Ax = dim M + r` and
`Ax = ⊤` via `lem_6_5_exact_sequence_rank` and `dim E = dim M + r`, and deduces
`dim M + r ≤ trdegFull`. -/
theorem thm_6_5_full_differential_rank {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (M : GraphMonodromyModel K E F M₀) :
    M.qCocycle = 0 ∧
    Module.finrank K M.Ax = M.dimM + M.r ∧
    M.Ax = ⊤ ∧
    M.dimM + M.r ≤ M.trdegFull :=
  thm_6_5_full_differential_rank_proved M

/-- **Main Theorem 1.1 (pure abelian GPC with `r` exponentials):** Combines the cited
`m = 0` input (`PureExpModel`), the proved `m ≥ 1` full-rank theorem (`thm_6_5`), and the
motivic Galois & finitely-generated field comparison (`dimGmot + r ≤ trdegMotField`). -/
theorem thm_1_1_abelian_gpc {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (E0 : PureExpModel) (M : GraphMonodromyModel K E F M₀) :
    (1 + E0.r ≤ E0.trdegExp) ∧
    (M.dimM + M.r ≤ M.trdegFull) ∧
    (M.dimGmot + M.r ≤ M.trdegMotField) :=
  thm_1_1_abelian_gpc_proved E0 M

/-- **Main Theorem 1.2 (Shimura Modular Schanuel & MLW tower deduction):** Chained directly
to a matching `GraphMonodromyModel` (via `thm_6_5`), proves `dim D_M + r ≤ trdegK`, and under
`r = 0` and `tauAlg` proves exact moduli equality `trdegB = dim D_M`, numerical criterion
`trdegB = 0 → dim D_M = 0`, and Hodge-generic Siegel value `g(g+1)/2`. -/
theorem thm_1_2_shimura_msc_and_mlw
    {K L K_g E F M₀ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    (G : GraphMonodromyModel K_g E F M₀) (M : ShimuraPeriodModel K L)
    (hdimM : M.dimM = G.dimM) (hr : M.r = G.r) (htrdegL : M.trdegL = G.trdegFull) :
    (M.dimD + M.r ≤ M.trdegK) ∧
    (M.r = 0 → M.tauAlg → M.trdegB = M.dimD) ∧
    (M.r = 0 → M.tauAlg → M.trdegB = 0 → M.dimD = 0) ∧
    (∀ g : ℕ, M.r = 0 → M.tauAlg → M.dimD = siegelDim g → M.trdegB = g * (g + 1) / 2) :=
  thm_1_2_shimura_msc_and_mlw_proved G M hdimM hr htrdegL

/-- **Main Theorem 1.3 (`2`-jet Shimura MSCD & Fonseca higher-Ramanujan deduction):**
Chained directly to matching `GraphMonodromyModel` instances (via `thm_6_5`) and `Lemma 7.1`,
proves `dim G_eff + r ≤ trdegK2`, `dim G_eff + 1 + r ≤ trdegK2pi` (including the `dimD = 0`
branch via `trdegL_over_K2pi ≤ dimM - 1`), the separate principally polarized Fonseca Siegel
bound `dimMT + r ≤ trdegFonseca`, and Hodge-generic Siegel bounds `g(2g+1)` and `1 + g(2g+1)`. -/
theorem thm_1_3_shimura_2jet_mscd_and_ramanujan
    {K L K_g E F M₀ K_f E_f F_f M_f : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    [Field K_f] [AddCommGroup E_f] [Module K_f E_f] [Module.Finite K_f E_f]
    [AddCommGroup F_f] [Module K_f F_f] [Module.Finite K_f F_f] [Group M_f]
    (G : GraphMonodromyModel K_g E F M₀) (M : ShimuraPeriodModel K L)
    (hdimM : M.dimM = G.dimM) (hr : M.r = G.r) (htrdegL : M.trdegL = G.trdegFull)
    (Gf : GraphMonodromyModel K_f E_f F_f M_f) (FS : FonsecaSiegelComparison)
    (hdimMT : FS.dimMT = Gf.dimM) (hrf : FS.r = Gf.r) (hper : FS.trdegPeriod = Gf.trdegFull) :
    (M.dimGeff + M.r ≤ M.trdegK2) ∧
    (M.dimGeff + 1 + M.r ≤ M.trdegK2pi) ∧
    (FS.dimMT + FS.r ≤ FS.trdegFonseca) ∧
    (M.r = 0 → FS.r = 0 → M.dimGeff = spDim FS.g → FS.dimMT = gspDim FS.g →
      FS.g * (2 * FS.g + 1) ≤ M.trdegK2 ∧ 1 + FS.g * (2 * FS.g + 1) ≤ FS.trdegFonseca) :=
  thm_1_3_shimura_2jet_mscd_and_ramanujan_proved G M hdimM hr htrdegL Gf FS hdimMT hrf hper

/-- **Main Theorem 1.4 (multi-point algebraic-nome Lie saturation & exact degree squeeze):**
Chained directly to a matching `GraphMonodromyModel` (via `thm_6_5`), derives
`dimD = multiNomeCount gs` from the `[OAI-S]` / compact-dual squeeze, derives `mDer = ⊤` via
`helper_three_graded_full_subalgebra`, proves `dimM = 1 + multiSpDim gs`, and deduces exact
maximal degree `trdegTotal = multiAmbientDim gs` (`5, 14, 28` for `[1], [2], [3]`). -/
theorem thm_1_4_algebraic_nome_independence
    {K L K_g E F M₀ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    (G : GraphMonodromyModel K_g E F M₀) (M : AlgebraicNomeModel K L)
    (hdimM : M.dimM = G.dimM) (hr : multiNomeCount M.gs = G.r)
    (hper : M.trdegPeriod = G.trdegFull) :
    M.dimD = multiNomeCount M.gs ∧
    (∀ x : L, x ∈ M.mDer) ∧
    M.dimM = 1 + multiSpDim M.gs ∧
    M.trdegTotal = multiAmbientDim M.gs ∧
    (M.gs = [1] → M.trdegTotal = 5) ∧
    (M.gs = [2] → M.trdegTotal = 14) ∧
    (M.gs = [3] → M.trdegTotal = 28) :=
  thm_1_4_algebraic_nome_independence_proved G M hdimM hr hper

/-- **Corollary 1.5 (abelian-type Shimura transfer):** Chained directly to a matching
`GraphMonodromyModel` for the Hodge-type lift, transfers derivative-free Shimura Modular
Schanuel, MLW equality on `trdegB_orig` under `r = 0` and lifted `tauAlg`, `2`-jet MSCD
with and without `2πi`, and lifted abelian GPC across the common finite étale cover. -/
theorem cor_1_5_abelian_type_transfer
    {K L K_g E F M₀ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    (G : GraphMonodromyModel K_g E F M₀) (M : AbelianTypeLiftModel K L)
    (hdimM : M.lift.dimM = G.dimM) (hr : M.lift.r = G.r) (htrdegL : M.lift.trdegL = G.trdegFull) :
    (M.lift.dimD + M.lift.r ≤ M.trdegK_orig) ∧
    (M.lift.r = 0 → M.lift.tauAlg → M.trdegB_orig = M.lift.dimD) ∧
    (M.lift.dimGeff + M.lift.r ≤ M.trdegK2_orig) ∧
    (M.lift.dimGeff + 1 + M.lift.r ≤ M.trdegK2pi_orig) ∧
    (M.lift.dimM + M.lift.r ≤ M.lift.trdegL) :=
  cor_1_5_abelian_type_transfer_proved G M hdimM hr htrdegL

end AbelianGPC
