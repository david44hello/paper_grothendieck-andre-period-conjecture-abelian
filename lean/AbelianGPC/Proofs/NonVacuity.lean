/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Concrete Consistency Witnesses for `Inputs.lean`

Unconditional inhabitation witnesses demonstrating logical consistency of every model
structure in `AbelianGPC.Defs.Inputs` (testing internal satisfiability, not complex
abelian variety realizations).
-/

namespace AbelianGPC

/-- Concrete `ThreeGradedLie ℚ (Sl2 ℚ)` instance (`g_{-1} = ℚ F`, `g_0 = ℚ H`, `g_{+1} = ℚ E`). -/
private def sl2ThreeGraded : ThreeGradedLie ℚ (Sl2 ℚ) where
  gNeg :=
    { carrier := {x : Sl2 ℚ | x.e = 0 ∧ x.h = 0}
      add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c x hx => ⟨by simp [hx.1], by simp [hx.2]⟩ }
  gZero :=
    { carrier := {x : Sl2 ℚ | x.e = 0 ∧ x.f = 0}
      add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c x hx => ⟨by simp [hx.1], by simp [hx.2]⟩ }
  gPos :=
    { carrier := {x : Sl2 ℚ | x.h = 0 ∧ x.f = 0}
      add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c x hx => ⟨by simp [hx.1], by simp [hx.2]⟩ }
  decomp x := ⟨⟨0, 0, x.f⟩, ⟨rfl, rfl⟩, ⟨0, x.h, 0⟩, ⟨rfl, rfl⟩, ⟨x.e, 0, 0⟩, ⟨rfl, rfl⟩, by
    ext <;> simp⟩
  neg_abelian X hX Y hY := by ext <;> simp [hX.1, hX.2, hY.1, hY.2]
  pos_abelian Z₁ hZ₁ Z₂ hZ₂ := by ext <;> simp [hZ₁.1, hZ₁.2, hZ₂.1, hZ₂.2]
  bracket_neg_pos X hX Z hZ := ⟨by simp [hX.1, hX.2, hZ.1], by simp [hX.2, hZ.1, hZ.2]⟩
  bracket_zero_neg H hH X hX := ⟨by simp [hH.1, hX.1, hX.2], by simp [hH.1, hH.2, hX.1]⟩
  bracket_zero_pos H hH Z hZ := ⟨by simp [hH.1, hH.2, hZ.2], by simp [hH.2, hZ.1, hZ.2]⟩
  killing_duality H hH hneg Z hZ := by
    have h1 := hneg ⟨0, 0, 1⟩ ⟨rfl, rfl⟩
    have hf := congrArg Sl2.f h1
    simp only [Sl2.bracket_f, Sl2.zero_f, hH.2, mul_zero, zero_sub, mul_one] at hf
    have hh : H.h = 0 := by linarith
    ext <;> simp [hH.1, hH.2, hh, hZ.1, hZ.2]
  zero_generated H hH := by
    apply Submodule.subset_span
    refine ⟨⟨0, 0, -H.h⟩, ⟨rfl, rfl⟩, ⟨1, 0, 0⟩, ⟨rfl, rfl⟩, ?_⟩
    ext
    · simp [hH.1]
    · simp
    · simp [hH.2]
  center_trivial x hx := by
    have he := congrArg Sl2.h (hx ⟨0, 0, 1⟩)
    have hh := congrArg Sl2.e (hx ⟨1, 0, 0⟩)
    have hf := congrArg Sl2.h (hx ⟨1, 0, 0⟩)
    simp only [Sl2.bracket_h, Sl2.bracket_e, Sl2.zero_h, Sl2.zero_e] at he hh hf
    ext
    · simp only [Sl2.zero_e]; linarith
    · simp only [Sl2.zero_h]; linarith
    · simp only [Sl2.zero_f]; linarith

/-- Consistency witness showing `BezoutDegreeModel` is inhabited (not an abelian realization). -/
theorem nv_bezout_degree_model_proved : Nonempty BezoutDegreeModel :=
  ⟨{ n := 2
     hn := le_rfl
     dG := 1
     hdG_pos := le_rfl
     hdG_le := by decide
     chainLen := 1
     hchain := le_rfl
     etaleDeg := 1
     hetale := le_rfl
     projDeg := 1
     hproj_pos := le_rfl
     hbezout := by decide }⟩

/-- Consistency witness showing `OrbitExtractionModel` is inhabited (not an abelian realization). -/
theorem nv_orbit_extraction_model_proved : Nonempty (OrbitExtractionModel ℚˣ ℚ 1) :=
  ⟨{ t := MonoidHom.id ℚˣ
     H := Set.univ
     hH := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
     U := ⊤
     hU := fun _ => ⟨fun _ => trivial, fun _ => trivial⟩
     c₀ := Units.mk0 (2 : ℚ) (by norm_num)
     hc₀_central := fun g => mul_comm _ g
     hc₀_sim := by norm_num
     hc₀_lift := ⟨0, trivial⟩
     V := ℚ
     Q := LinearMap.mul ℚ ℚ
     d := 1
     basisP := fun _ => 1
     M_inv := 1
     hGramInv := by
       ext i j
       fin_cases i; fin_cases j
       simp [gramMatrix] }⟩

/-- Consistency witness showing `TransportSheetModel` is inhabited (not an abelian realization). -/
theorem nv_transport_sheet_model_proved : Nonempty (TransportSheetModel ℚˣ ℚ 1) :=
  ⟨{ t := MonoidHom.id ℚˣ
     scale := id
     hscale_unbounded := fun B => ⟨B, fun m hm => hm⟩
     Gm := fun _ => Set.univ
     Hm := fun _ => Set.univ
     hHm_sub := fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
     SheetPt := fun _ => PUnit
     mStart := 0
     hSheetNonempty := fun _ _ => ⟨PUnit.unit⟩
     phi := fun _ _ => ambOne
     numProjEntries := 0
     numToricRows := 0
     projDefect := fun _ i => Fin.elim0 i
     toricDefect := fun _ j => Fin.elim0 j
     gamma := 1 / 2
     hgamma_pos := by norm_num
     hgamma_lt := by norm_num
     proxC := 1
     hproxC_pos := by norm_num
     hproj_nonneg := fun _ i => Fin.elim0 i
     hproj_sup := fun _ _ i => Fin.elim0 i
     htoric_nonneg := fun _ j => Fin.elim0 j
     htoric_sup := fun _ _ j => Fin.elim0 j
     hproj_gap := fun _ _ i => Fin.elim0 i
     htoric_gap := fun _ _ j => Fin.elim0 j
     hproj_mem_Gm := fun _ _ _ => trivial
     htoric_mem_Hm := fun _ _ _ _ => trivial }⟩

/-- Consistency witness showing `SubgroupTransferModel` is inhabited (not an abelian realization). -/
theorem nv_subgroup_transfer_model_proved : Nonempty SubgroupTransferModel :=
  ⟨{ eta₀ := 1
     heta₀_pos := by norm_num
     D := 1
     hD_pos := le_rfl
     dimMamb := 1
     hdimMamb_pos := le_rfl
     K₀ := 1
     hK₀_pos := le_rfl
     hk := fun _ _ _ => 1
     qk := fun d _ _ => d + 1
     hF := fun _ _ _ => 0
     germIncl := fun _ _ _ => True
     hspreading_eventual := fun d _ N₀ _ =>
       ⟨0, fun _ _ => ⟨le_rfl, le_rfl, by simp, by
         simp only [Nat.cast_zero, zero_div]
         have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
         linarith, fun h => (h trivial).elim⟩⟩
     sheetInC := fun _ _ _ => True
     xInClosureC := True
     xInConstructibleC := True
     hgerm_imp_sheetInC := fun _ _ _ _ _ _ => trivial
     hconvergence_closure := fun _ _ _ _ _ => trivial
     hgeneric_constructible := fun _ => trivial }⟩

/-- Consistency witness showing `GraphMonodromyModel` is inhabited (not an abelian realization). -/
theorem nv_graph_monodromy_model_proved : Nonempty (GraphMonodromyModel ℚ (Fin 2 → ℚ) (Fin 1 → ℚ) ℚˣ) := by
  let dPi : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
    { toFun := fun v _ => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange_top : LinearMap.range dPi = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨fun i => if i = 0 then y 0 else 0, ?_⟩
    ext j
    fin_cases j
    simp [dPi]
  have hmap_top : Submodule.map dPi ⊤ = ⊤ := by
    rw [Submodule.map_top, hrange_top]
  have hker_dim : Module.finrank ℚ (LinearMap.ker dPi) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker dPi
    rw [hrange_top, finrank_top] at h
    simp only [Module.finrank_fin_fun] at h
    omega
  have hmap_dim : Module.finrank ℚ (Submodule.map dPi ⊤) = 1 := by
    rw [hmap_top, finrank_top]
    simp
  exact
    ⟨{ dimM := 2
       dimN := 1
       dimQ := 1
       dimM₀ := 1
       r := 0
       r₀ := 0
       hdimM_split := rfl
       hdimQ_le_M₀ := le_rfl
       hr₀_le := le_rfl
       hdimE := by simp
       dPi := dPi
       Ax := ⊤
       ι_mov := PUnit
       gAlpha := fun _ => LinearMap.ker dPi
       commJ := fun _ => LinearMap.ker dPi
       dSub := fun _ => LinearMap.ker dPi
       nSub := LinearMap.ker dPi
       kTor := ⊥
       hnSub_eq := by simp
       hker_split := by simp
       hker_dim := by simpa using hker_dim
       hgAlpha_le_commJ := fun _ => le_rfl
       hcommJ_le_dSub := fun _ => le_rfl
       hdSub_le_Ax := fun _ => le_top
       hresidue_lift := fun lam _ ⟨v, hv, hlam_v⟩ => by
         rw [Submodule.mem_bot] at hv
         subst hv
         exact (hlam_v (map_zero lam)).elim
       qCocycle := 0
       dimCocycleImg := 1
       t₀ := MonoidHom.id ℚˣ
       cocycle := fun _ i => Fin.elim0 i
       hcocycle := fun _ _ => by ext i; exact Fin.elim0 i
       c₀ := Units.mk0 (2 : ℚ) (by norm_num)
       hc₀_central := fun g => mul_comm _ g
       hc₀_sim := by norm_num
       hsurj_dim := le_rfl
       hcoboundary_dim := fun _ => le_rfl
       trdegFixed := 1
       trdegQ := 1
       hOAI_fixed := fun _ => le_rfl
       hproj_loss := le_rfl
       hdiff_comp := hmap_dim.symm
       trdegFull := 2
       htrdeg_ge_Ax := by simp
       dimGmot := 2
       trdegMotField := 2
       hGmot_eq := rfl
       hmot_field_le := le_rfl }⟩

/-- Consistency witness showing `PureExpModel` is inhabited. -/
theorem nv_pure_exp_model_proved : Nonempty PureExpModel :=
  ⟨{ r := 0, trdegExp := 1, hOAI_S := le_rfl }⟩

/-- Consistency witnesses showing `ShimuraPeriodModel`, `FonsecaSiegelComparison`, and
`AbelianTypeLiftModel` are inhabited (using `Sl2 ℚ`, not complex abelian realizations). -/
theorem nv_shimura_fonseca_and_abelian_type_models_proved :
    Nonempty (ShimuraPeriodModel ℚ (Sl2 ℚ)) ∧
    Nonempty FonsecaSiegelComparison ∧
    Nonempty (AbelianTypeLiftModel ℚ (Sl2 ℚ)) := by
  let S : ShimuraPeriodModel ℚ (Sl2 ℚ) :=
    { dimM := 4
      dimD := 1
      dimGeff := 3
      r := 0
      hdimM_pos := by decide
      hdimD_le := by decide
      hdimGeff_le := by decide
      trdegL := 4
      trdegK := 1
      trdegB := 1
      trdegL_over_K := 3
      htower_K := rfl
      hfiber_K := le_rfl
      tauAlg := True
      halg_tau_transfer := fun _ _ => rfl
      hspecial_upper := fun _ => le_rfl
      trdegK2 := 3
      trdegL_over_K2 := 1
      htower_K2 := rfl
      trdegK2pi := 4
      trdegL_over_K2pi := 0
      htower_K2pi := rfl
      graded := sl2ThreeGraded
      hdimGeff_zero_of_dimD_zero := fun h => by cases h
      hdimGeff_succ_le_of_pos := fun _ => le_rfl
      hfiber_K2 := fun _ => le_rfl
      hfiber_K2pi_pos := fun _ _ => le_rfl
      hfiber_K2pi_zero := fun h => by cases h }
  let FS : FonsecaSiegelComparison :=
    { g := 1
      hg := le_rfl
      dimMT := 4
      r := 0
      trdegPeriod := 4
      trdegFonseca := 4
      hFonseca_eq := rfl }
  let A : AbelianTypeLiftModel ℚ (Sl2 ℚ) :=
    { lift := S
      trdegK_orig := 1
      trdegB_orig := 1
      trdegK2_orig := 3
      trdegK2pi_orig := 4
      hK_eq := rfl
      hB_eq := rfl
      hK2_eq := rfl
      hK2pi_eq := rfl }
  exact ⟨⟨S⟩, ⟨FS⟩, ⟨A⟩⟩

/-- Consistency witness showing `AlgebraicNomeModel` is inhabited (using `Sl2 ℚ`). -/
theorem nv_algebraic_nome_model_proved : Nonempty (AlgebraicNomeModel ℚ (Sl2 ℚ)) :=
  ⟨{ gs := [1]
     hgs_nonempty := by simp
     hgs_pos := fun g hg => by simp at hg; omega
     ambient := sl2ThreeGraded
     mDer := ⊤
     dimD := 1
     trdegThetaTau := 2
     hOAI_S_nome := by decide
     hcompact_dual_upper := le_rfl
     hdimD_le_nome := by decide
     hm_neg := fun _ _ _ => trivial
     hm_pos := fun _ _ _ => trivial
     dimM := 4
     hdimM_of_full := fun _ => by decide
     trdegTotal := 5
     trdegPeriod := 5
     hFonseca_eq := rfl
     hupper := by decide }⟩

end AbelianGPC
