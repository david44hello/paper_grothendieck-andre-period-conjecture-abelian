/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Graph Monodromy, Fixed Quotient `M/N`, and Theorem 1.1

Proofs of the unconditional exact-sequence rank-nullity core and the conditional model
deductions for moving-ideal/toric-residue inclusion (`Lemmas 6.2 & 6.4`), full differential
rank with exact equality `Ax = ⊤` (`Theorem 6.5`), and `Theorem 1.1`.
-/

namespace AbelianGPC

/-- Helper: `1`-cocycle coboundary rigidity for a central element `c₀` with `t(c₀) ≠ 1`. -/
private lemma cocycle_eq_coboundary {G K : Type*} [Group G] [Field K] {q : ℕ}
    (t : G →* Kˣ) (c₀ : G) (hc₀_central : ∀ g : G, c₀ * g = g * c₀)
    (hc₀_sim : (t c₀ : K) ≠ 1) (φ : G → (Fin q → K)) (hφ : IsSimilitudeCocycle t φ) :
    ∀ g : G, φ g = ((t g : K) - 1) • (((t c₀ : K) - 1)⁻¹ • φ c₀) := by
  intro g
  have hcomm : φ (c₀ * g) = φ (g * c₀) := by rw [hc₀_central g]
  rw [hφ c₀ g, hφ g c₀] at hcomm
  have hsub : ((t c₀ : K) - 1) • φ g = ((t g : K) - 1) • φ c₀ := by
    ext i
    have hi := congrFun hcomm i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hne : (t c₀ : K) - 1 ≠ 0 := sub_ne_zero.mpr hc₀_sim
  calc
    φ g = (1 : K) • φ g := (one_smul K _).symm
    _ = (((t c₀ : K) - 1)⁻¹ * ((t c₀ : K) - 1)) • φ g := by rw [inv_mul_cancel₀ hne]
    _ = ((t c₀ : K) - 1)⁻¹ • (((t c₀ : K) - 1) • φ g) := by rw [mul_smul]
    _ = ((t c₀ : K) - 1)⁻¹ • (((t g : K) - 1) • φ c₀) := by rw [hsub]
    _ = ((t g : K) - 1) • (((t c₀ : K) - 1)⁻¹ • φ c₀) := smul_comm _ _ _

/-- **Theorem 6.5 exact-sequence rank-nullity core:** If `ker(dΠ) ≤ A_x` with
`dim ker(dΠ) = dimN + (r - r₀)` and `dim dΠ(A_x) ≥ dimQ + r₀`, then `dim A_x ≥ dimM + r`
(where `dimM = dimN + dimQ`). -/
theorem lem_6_5_exact_sequence_rank_proved {K E F : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    (dPi : E →ₗ[K] F) (Ax : Submodule K E)
    {dimM dimN dimQ r r₀ : ℕ}
    (hdimM : dimM = dimN + dimQ) (hr₀ : r₀ ≤ r)
    (hker_le : LinearMap.ker dPi ≤ Ax)
    (hker_dim : Module.finrank K (LinearMap.ker dPi) = dimN + (r - r₀))
    (himg_dim : dimQ + r₀ ≤ Module.finrank K (Submodule.map dPi Ax)) :
    dimM + r ≤ Module.finrank K Ax := by
  let f : Ax →ₗ[K] F := dPi.domRestrict Ax
  have hrank : Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K Ax := LinearMap.finrank_range_add_finrank_ker f
  have hrange_eq : LinearMap.range f = Submodule.map dPi Ax := by
    ext y
    simp [f, Submodule.mem_map]
  have hker_equiv : LinearMap.ker f ≃ₗ[K] LinearMap.ker dPi :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hker_le x.2⟩, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_f : Module.finrank K (LinearMap.ker f) = dimN + (r - r₀) := by
    rw [LinearEquiv.finrank_eq hker_equiv, hker_dim]
  rw [hrange_eq, hker_f] at hrank
  omega

/-- **Lemmas 6.2 & 6.4 moving-ideal and toric-residue inclusion step:** Given
`GraphMonodromyModel`, derives `nSub ≤ Ax` from per-factor commutator containment and
derives `kTor ≤ Ax` by dual-functional separation against the residue lift modulo `nSub`,
hence `ker(dΠ₁) ≤ Ax`. -/
theorem lem_6_2_and_6_4_moving_and_toric_proved {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (M : GraphMonodromyModel K E F M₀) :
    M.nSub ≤ M.Ax ∧ M.kTor ≤ M.Ax ∧ LinearMap.ker M.dPi ≤ M.Ax := by
  have hnSub : M.nSub ≤ M.Ax := by
    rw [M.hnSub_eq]
    exact iSup_le fun α =>
      (M.hgAlpha_le_commJ α).trans ((M.hcommJ_le_dSub α).trans (M.hdSub_le_Ax α))
  have hkTor : M.kTor ≤ M.Ax := by
    intro v hv_kTor
    by_contra hv_not_Ax
    let S : Submodule K E := M.kTor ⊓ M.Ax
    have hv_not_S : v ∉ S := fun h => hv_not_Ax h.2
    let q : E ⧸ S := S.mkQ v
    have hq_ne : q ≠ 0 := by
      intro hq0
      exact hv_not_S ((Submodule.Quotient.mk_eq_zero S).mp hq0)
    let spanMap : K →ₗ[K] (E ⧸ S) := LinearMap.toSpanSingleton K (E ⧸ S) q
    have hker_bot : LinearMap.ker spanMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      change c • q = 0 at hc
      exact (smul_eq_zero.mp hc).resolve_right hq_ne
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective spanMap hker_bot
    let lam : E →ₗ[K] K := g.comp S.mkQ
    have hlam_S : ∀ w ∈ S, lam w = 0 := by
      intro w hw
      change g (S.mkQ w) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]
    have hlam_v : lam v ≠ 0 := by
      have h1 : lam v = 1 := by
        change g q = 1
        have := congrArg (fun φ : K →ₗ[K] K => φ 1) hg
        simpa [spanMap] using this
      rw [h1]
      exact one_ne_zero
    obtain ⟨m, hm_kTor, hlam_m, a, ha_Ax, n, hn_nSub, hdecomp⟩ :=
      M.hresidue_lift lam hlam_S ⟨v, hv_kTor, hlam_v⟩
    have hm_Ax : m ∈ M.Ax := by
      rw [hdecomp]
      exact M.Ax.add_mem ha_Ax (hnSub hn_nSub)
    exact hlam_m (hlam_S m ⟨hm_kTor, hm_Ax⟩)
  have hker : LinearMap.ker M.dPi ≤ M.Ax := by
    rw [M.hker_split]
    exact sup_le hnSub hkTor
  exact ⟨hnSub, hkTor, hker⟩

/-- **Theorem 6.5 full differential rank & exact equality:** Given `GraphMonodromyModel`,
proves `qCocycle = 0` from `1`-cocycle coboundary rigidity, derives `dimQ + r₀ ≤ dim dΠ(Ax)`
from the factored fixed-point period chain, proves exact equality `dim Ax = dim M + r` and
`Ax = ⊤` via `lem_6_5_exact_sequence_rank` and `dim E = dim M + r`, and deduces
`dim M + r ≤ trdegFull`. -/
theorem thm_6_5_full_differential_rank_proved {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (M : GraphMonodromyModel K E F M₀) :
    M.qCocycle = 0 ∧
    Module.finrank K M.Ax = M.dimM + M.r ∧
    M.Ax = ⊤ ∧
    M.dimM + M.r ≤ M.trdegFull := by
  have hcob : ∃ v₀ : Fin M.qCocycle → K,
      ∀ g : M₀, M.cocycle g = ((M.t₀ g : K) - 1) • v₀ :=
    ⟨((M.t₀ M.c₀ : K) - 1)⁻¹ • M.cocycle M.c₀,
      cocycle_eq_coboundary M.t₀ M.c₀ M.hc₀_central M.hc₀_sim M.cocycle M.hcocycle⟩
  have hdimImg_le : M.dimCocycleImg ≤ 1 := M.hcoboundary_dim hcob
  have hqZero : M.qCocycle = 0 := by
    have := M.hsurj_dim
    omega
  have hOAI : M.dimM₀ + M.r₀ ≤ M.trdegFixed := M.hOAI_fixed hqZero
  have himg_dim : M.dimQ + M.r₀ ≤ Module.finrank K (Submodule.map M.dPi M.Ax) := by
    have hloss := M.hproj_loss
    have hdiff := M.hdiff_comp
    have hle := M.hdimQ_le_M₀
    omega
  have hker_le : LinearMap.ker M.dPi ≤ M.Ax := (lem_6_2_and_6_4_moving_and_toric_proved M).2.2
  have hAx_ge : M.dimM + M.r ≤ Module.finrank K M.Ax :=
    lem_6_5_exact_sequence_rank_proved M.dPi M.Ax M.hdimM_split M.hr₀_le hker_le M.hker_dim himg_dim
  have hAx_le : Module.finrank K M.Ax ≤ M.dimM + M.r := by
    calc
      Module.finrank K M.Ax ≤ Module.finrank K E := Submodule.finrank_le M.Ax
      _ = M.dimM + M.r := M.hdimE
  have hAx_eq : Module.finrank K M.Ax = M.dimM + M.r := le_antisymm hAx_le hAx_ge
  have hAx_top : M.Ax = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hAx_eq.trans M.hdimE.symm)
  have htrdeg : M.dimM + M.r ≤ M.trdegFull := by
    have := M.htrdeg_ge_Ax
    omega
  exact ⟨hqZero, hAx_eq, hAx_top, htrdeg⟩

/-- **Main Theorem 1.1 (pure abelian GPC with `r` exponentials):** Combines the cited
`m = 0` input (`PureExpModel`), the proved `m ≥ 1` full-rank theorem (`thm_6_5`), and the
motivic Galois & finitely-generated field comparison (`dimGmot + r ≤ trdegMotField`). -/
theorem thm_1_1_abelian_gpc_proved {K E F M₀ : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] (E0 : PureExpModel) (M : GraphMonodromyModel K E F M₀) :
    (1 + E0.r ≤ E0.trdegExp) ∧
    (M.dimM + M.r ≤ M.trdegFull) ∧
    (M.dimGmot + M.r ≤ M.trdegMotField) := by
  have hmain := (thm_6_5_full_differential_rank_proved M).2.2.2
  have hmot : M.dimGmot + M.r ≤ M.trdegMotField := by
    rw [M.hGmot_eq]
    exact le_trans hmain M.hmot_field_le
  exact ⟨E0.hOAI_S, hmain, hmot⟩

end AbelianGPC
