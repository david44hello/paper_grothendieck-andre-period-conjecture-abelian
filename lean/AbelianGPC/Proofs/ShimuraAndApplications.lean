/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs

import AbelianGPC.Proofs.MonodromyAndMain1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Parabolic 2-Jet Faithfulness, Shimura Applications, and Classical Tables

Proofs of `Lemma 7.1(2)` (parabolic `2`-jet Lie faithfulness on `ThreeGradedLie`),
the `3`-graded full subalgebra helper, `Table 2` & `Appendix B` arithmetic dimension
identities and central-torus divisibility `s ∣ d`, and the conditional model deductions for
`Theorems 1.2–1.4` and `Corollary 1.5` chained directly to `thm_6_5_full_differential_rank`.
-/

namespace AbelianGPC

/-- **Lemma 7.1(2) Lie-algebraic parabolic `2`-jet faithfulness core:** In any
`ThreeGradedLie K L` (requiring Killing duality, `[g_{-1}, g_{+1}] = g_0`, and trivial center
in addition to the `3`-grading) over a field of characteristic zero,
(a) `H ∈ g_0` commuting with `g_{-1}` vanishes;
(b) `Z ∈ g_{+1}` satisfying `[X, [X, Z]] = 0` for all `X ∈ g_{-1}` vanishes. -/
theorem lem_7_1_parabolic_2jet_faithful_proved {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] (g : ThreeGradedLie K L) :
    (∀ H ∈ g.gZero, (∀ X ∈ g.gNeg, ⁅H, X⁆ = 0) → H = 0) ∧
    (∀ Z ∈ g.gPos, (∀ X ∈ g.gNeg, ⁅X, ⁅X, Z⁆⁆ = 0) → Z = 0) := by
  have hpartA : ∀ H ∈ g.gZero, (∀ X ∈ g.gNeg, ⁅H, X⁆ = 0) → H = 0 := by
    intro H hHz hHneg
    have hHpos : ∀ Z ∈ g.gPos, ⁅H, Z⁆ = 0 := g.killing_duality H hHz hHneg
    have hHzero : ∀ H' ∈ g.gZero, ⁅H, H'⁆ = 0 := by
      intro H' hH'
      have hmem := g.zero_generated H' hH'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro x ⟨U, hU, V, hV, rfl⟩
        rw [leibniz_lie, hHneg U hU, hHpos V hV, zero_lie, lie_zero, add_zero]
      · exact lie_zero H
      · intro x y _ _ hx hy
        rw [lie_add, hx, hy, add_zero]
      · intro c x _ hx
        rw [lie_smul, hx, smul_zero]
    apply g.center_trivial
    intro y
    obtain ⟨yNeg, hyNeg, yZero, hyZero, yPos, hyPos, rfl⟩ := g.decomp y
    rw [lie_add, lie_add, hHneg yNeg hyNeg, hHzero yZero hyZero, hHpos yPos hyPos, add_zero, add_zero]
  refine ⟨hpartA, ?_⟩
  intro Z hZp hZquad
  have hZpolar : ∀ X ∈ g.gNeg, ∀ Y ∈ g.gNeg, ⁅X, ⁅Y, Z⁆⁆ = 0 := by
    intro X hX Y hY
    have hXY : X + Y ∈ g.gNeg := g.gNeg.add_mem hX hY
    have hsum := hZquad (X + Y) hXY
    rw [add_lie, add_lie, lie_add, lie_add, hZquad X hX, hZquad Y hY,
      zero_add, add_zero] at hsum
    have hcomm : ⁅X, ⁅Y, Z⁆⁆ = ⁅Y, ⁅X, Z⁆⁆ := by
      have hjac := leibniz_lie X Y Z
      rw [g.neg_abelian X hX Y hY, zero_lie, zero_add] at hjac
      exact hjac
    rw [← hcomm] at hsum
    have htwo : (2 : K) • ⁅X, ⁅Y, Z⁆⁆ = 0 := by
      rw [two_smul]
      exact hsum
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hZneg : ∀ Y ∈ g.gNeg, ⁅Z, Y⁆ = 0 := by
    intro Y hY
    have hYZ_zero : ⁅Y, Z⁆ = 0 := by
      apply hpartA ⁅Y, Z⁆ (g.bracket_neg_pos Y hY Z hZp)
      intro X hX
      rw [← lie_skew, hZpolar X hX Y hY, neg_zero]
    rw [← lie_skew, hYZ_zero, neg_zero]
  have hZpos : ∀ Z' ∈ g.gPos, ⁅Z, Z'⁆ = 0 := fun Z' hZ' => g.pos_abelian Z hZp Z' hZ'
  have hZzero : ∀ H ∈ g.gZero, ⁅Z, H⁆ = 0 := by
    intro H hH
    have hmem := g.zero_generated H hH
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨U, hU, V, hV, rfl⟩
      rw [leibniz_lie, hZneg U hU, hZpos V hV, zero_lie, lie_zero, add_zero]
    · exact lie_zero Z
    · intro x y _ _ hx hy
      rw [lie_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [lie_smul, hx, smul_zero]
  apply g.center_trivial
  intro y
  obtain ⟨yNeg, hyNeg, yZero, hyZero, yPos, hyPos, rfl⟩ := g.decomp y
  rw [lie_add, lie_add, hZneg yNeg hyNeg, hZzero yZero hyZero, hZpos yPos hyPos, add_zero, add_zero]

/-- **Helper for `Theorem 1.4(1)` (`3`-graded full subalgebra generation):** Any Lie
subalgebra `m` containing both `g_{-1}` and `g_{+1}` of a `ThreeGradedLie K L` equals all
of `L`. (Unnumbered Lean helper used in `thm_1_4_algebraic_nome_independence`.) -/
theorem helper_three_graded_full_subalgebra_proved {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (g : ThreeGradedLie K L)
    (m : LieSubalgebra K L)
    (hneg : ∀ X ∈ g.gNeg, X ∈ m) (hpos : ∀ Z ∈ g.gPos, Z ∈ m) :
    ∀ x : L, x ∈ m := by
  have hzero : ∀ H ∈ g.gZero, H ∈ m := by
    intro H hH
    have hmem := g.zero_generated H hH
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨U, hU, V, hV, rfl⟩
      exact m.lie_mem (hneg U hU) (hpos V hV)
    · exact m.zero_mem
    · intro x y _ _ hx hy
      exact m.add_mem hx hy
    · intro c x _ hx
      exact m.smul_mem c hx
  intro x
  obtain ⟨xNeg, hxNeg, xZero, hxZero, xPos, hxPos, rfl⟩ := g.decomp x
  exact m.add_mem (m.add_mem (hneg xNeg hxNeg) (hzero xZero hxZero)) (hpos xPos hxPos)

private lemma spDim_add_siegelDim (g : ℕ) :
    spDim g + siegelDim g = (5 * g ^ 2 + 3 * g) / 2 := by
  unfold spDim siegelDim
  have hlin : 2 * (g * (2 * g + 1)) + g * (g + 1) = 5 * g ^ 2 + 3 * g := by ring
  omega

private lemma multiSpDim_add_multiNomeCount (gs : List ℕ) :
    multiSpDim gs + multiNomeCount gs = (gs.map (fun g => (5 * g ^ 2 + 3 * g) / 2)).sum := by
  induction gs with
  | nil => simp [multiSpDim, multiNomeCount]
  | cons g tl ih =>
    simp only [multiSpDim, multiNomeCount, List.map_cons, List.sum_cons] at ih ⊢
    have h := spDim_add_siegelDim g
    omega

/-- **Table 2 & Appendix B arithmetic dimension identities:** Pure arithmetic identities among
the defined Shimura dimension functions (Siegel, Hilbert, Quaternionic, Picard `d ≥ 2`,
Split `(1,1)` disk `d = 1`, Orthogonal/K3, Mumford fourfold `g = 4`), multi-point Siegel
ambient additivity, and `5, 14, 28` for `g = 1, 2, 3`. -/
theorem app_B_classical_shimura_table_proved :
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
      mumfordFullDim = mumfordTwoJetPlus + 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    unfold ramanujanAmbientDim
    have h := spDim_add_siegelDim g
    omega
  · intro gs
    unfold multiAmbientDim
    have h := multiSpDim_add_multiNomeCount gs
    omega
  · decide
  · intro g; unfold hilbertGeff hilbertFullDim; omega
  · intro d s c hsd hc; unfold quatTwoJetPlus quatFullDim; omega
  · intro d; unfold picardGeff picardTwoJetPlus; ring
  · intro d hd; unfold picardFullDim picardTwoJetPlus
    have hnot : ¬ (d ≤ 1) := by omega
    simp [hnot]
  · decide
  · intro d; unfold orthoGeff orthoFullDim; omega
  · decide

/-- **Appendix B item 3 central-torus divisibility core:** If a finite group `G` acts
transitively on `V` (`|V| = d`), `S ⊆ V` (`|S| = s`), and `a : V → ℤ` satisfies
`∑_{v ∈ S} a(g⁻¹ • v) = 1` for every `g ∈ G`, then `s * ∑_{v ∈ V} a(v) = d`, hence `s ∣ d`
(excluding `(d, s) = (3, 2)` at `c = 1` since `¬ (2 ∣ 3)`). -/
theorem app_B_quaternionic_central_torus_divisibility_proved
    {G V : Type*} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
    [MulAction G V] (htrans : MulAction.IsPretransitive G V)
    (S : Finset V) (a : V → ℤ)
    (hsum : ∀ g : G, ∑ v ∈ S, a (g⁻¹ • v) = 1) :
    (S.card : ℤ) * (∑ v : V, a v) = (Fintype.card V : ℤ) ∧
    ((S.card : ℤ) ∣ (Fintype.card V : ℤ)) ∧
    ¬ ((2 : ℤ) ∣ (3 : ℤ)) := by
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := hsum 1
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨v₀, _⟩ := hS_ne
  let C : ℤ := ∑ g : G, a (g⁻¹ • v₀)
  have hconst : ∀ v : V, ∑ g : G, a (g⁻¹ • v) = C := by
    intro v
    obtain ⟨h, hh⟩ := htrans.exists_smul_eq v₀ v
    calc
      ∑ g : G, a (g⁻¹ • v)
        = ∑ g : G, a ((h * g)⁻¹ • v) :=
          (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)).symm
      _ = ∑ g : G, a (g⁻¹ • v₀) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [mul_inv_rev, mul_smul, ← hh, inv_smul_smul]
  have hG_eq : (S.card : ℤ) * C = (Fintype.card G : ℤ) := by
    calc
      (S.card : ℤ) * C = ∑ _v ∈ S, C := by simp
      _ = ∑ v ∈ S, ∑ g : G, a (g⁻¹ • v) :=
          Finset.sum_congr rfl fun v _ => (hconst v).symm
      _ = ∑ g : G, ∑ v ∈ S, a (g⁻¹ • v) := Finset.sum_comm
      _ = ∑ _g : G, (1 : ℤ) := Finset.sum_congr rfl fun g _ => hsum g
      _ = (Fintype.card G : ℤ) := by simp
  have hV_eq : (Fintype.card V : ℤ) * C = (Fintype.card G : ℤ) * (∑ v : V, a v) := by
    calc
      (Fintype.card V : ℤ) * C = ∑ _v : V, C := by simp
      _ = ∑ v : V, ∑ g : G, a (g⁻¹ • v) :=
          Finset.sum_congr rfl fun v _ => (hconst v).symm
      _ = ∑ g : G, ∑ v : V, a (g⁻¹ • v) := Finset.sum_comm
      _ = ∑ _g : G, ∑ v : V, a v := by
          refine Finset.sum_congr rfl fun g _ => ?_
          exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun _ => rfl)
      _ = (Fintype.card G : ℤ) * (∑ v : V, a v) := by simp
  have hG_pos : (0 : ℤ) < (Fintype.card G : ℤ) := by
    have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast this
  have hC_ne : C ≠ 0 := by
    intro hC0
    rw [hC0, mul_zero] at hG_eq
    omega
  have hmain : (S.card : ℤ) * (∑ v : V, a v) = (Fintype.card V : ℤ) := by
    apply mul_right_cancel₀ hC_ne
    calc
      (S.card : ℤ) * (∑ v : V, a v) * C
        = ((S.card : ℤ) * C) * (∑ v : V, a v) := by ring
      _ = (Fintype.card G : ℤ) * (∑ v : V, a v) := by rw [hG_eq]
      _ = (Fintype.card V : ℤ) * C := hV_eq.symm
  refine ⟨hmain, ⟨∑ v : V, a v, hmain.symm⟩, ?_⟩
  decide

/-- **Main Theorem 1.2 (Shimura Modular Schanuel & MLW tower deduction):** Chained directly
to a matching `GraphMonodromyModel` (via `thm_6_5`), proves `dim D_M + r ≤ trdegK`, exact
moduli equality `trdegB = dim D_M` at algebraic `τ` (`r = 0`), numerical criterion
`trdegB = 0 → dim D_M = 0`, and Hodge-generic Siegel value `g(g+1)/2`. -/
theorem thm_1_2_shimura_msc_and_mlw_proved
    {K L K_g E F M₀ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    (G : GraphMonodromyModel K_g E F M₀) (M : ShimuraPeriodModel K L)
    (hdimM : M.dimM = G.dimM) (hr : M.r = G.r) (htrdegL : M.trdegL = G.trdegFull) :
    (M.dimD + M.r ≤ M.trdegK) ∧
    (M.r = 0 → M.tauAlg → M.trdegB = M.dimD) ∧
    (M.r = 0 → M.tauAlg → M.trdegB = 0 → M.dimD = 0) ∧
    (∀ g : ℕ, M.r = 0 → M.tauAlg → M.dimD = siegelDim g → M.trdegB = g * (g + 1) / 2) := by
  have hL : M.dimM + M.r ≤ M.trdegL := by
    rw [hdimM, hr, htrdegL]
    exact (thm_6_5_full_differential_rank_proved G).2.2.2
  have hK : M.dimD + M.r ≤ M.trdegK := by
    have := M.htower_K
    have := M.hfiber_K
    have := M.hdimD_le
    omega
  have hB : M.r = 0 → M.tauAlg → M.trdegB = M.dimD := by
    intro hr0 htau
    have htr := M.halg_tau_transfer hr0 htau
    have hup := M.hspecial_upper htau
    omega
  refine ⟨hK, hB, ?_, ?_⟩
  · intro hr0 htau hB0
    have := hB hr0 htau
    omega
  · intro g hr0 htau hD
    rw [hB hr0 htau, hD]
    rfl

/-- **Main Theorem 1.3 (`2`-jet Shimura MSCD & Fonseca higher-Ramanujan deduction):**
Chained directly to matching `GraphMonodromyModel` instances (via `thm_6_5`) and `Lemma 7.1`,
proves `dim G_eff + r ≤ trdegK2`, `dim G_eff + 1 + r ≤ trdegK2pi` (including the `dimD = 0`
branch via `trdegL_over_K2pi ≤ dimM - 1`), the separate principally polarized Fonseca Siegel
bound `dimMT + r ≤ trdegFonseca`, and Hodge-generic Siegel bounds `g(2g+1)` and `1 + g(2g+1)`. -/
theorem thm_1_3_shimura_2jet_mscd_and_ramanujan_proved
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
      FS.g * (2 * FS.g + 1) ≤ M.trdegK2 ∧ 1 + FS.g * (2 * FS.g + 1) ≤ FS.trdegFonseca) := by
  have hL : M.dimM + M.r ≤ M.trdegL := by
    rw [hdimM, hr, htrdegL]
    exact (thm_6_5_full_differential_rank_proved G).2.2.2
  have hfaith := lem_7_1_parabolic_2jet_faithful_proved M.graded
  have hK2 : M.dimGeff + M.r ≤ M.trdegK2 := by
    have hfib := M.hfiber_K2 hfaith
    have ht := M.htower_K2
    have hle := M.hdimGeff_le
    omega
  have hK2pi : M.dimGeff + 1 + M.r ≤ M.trdegK2pi := by
    rcases Nat.eq_zero_or_pos M.dimD with hD0 | hDpos
    · have hGeff0 := M.hdimGeff_zero_of_dimD_zero hD0
      have hfib := M.hfiber_K2pi_zero hD0
      have ht := M.htower_K2pi
      have hMpos := M.hdimM_pos
      omega
    · have hfib := M.hfiber_K2pi_pos hDpos hfaith
      have ht := M.htower_K2pi
      have hle := M.hdimGeff_succ_le_of_pos hDpos
      omega
  have hFS : FS.dimMT + FS.r ≤ FS.trdegFonseca := by
    rw [FS.hFonseca_eq, hdimMT, hrf, hper]
    exact (thm_6_5_full_differential_rank_proved Gf).2.2.2
  refine ⟨hK2, hK2pi, hFS, ?_⟩
  intro hr0 hrf0 hGeff hMT
  rw [hr0, hGeff, add_zero] at hK2
  rw [hrf0, hMT, add_zero] at hFS
  exact ⟨hK2, hFS⟩

/-- **Main Theorem 1.4 (multi-point algebraic-nome Lie saturation & exact degree squeeze):**
Chained directly to a matching `GraphMonodromyModel` (via `thm_6_5`), derives
`dimD = multiNomeCount gs` from the `[OAI-S]` / compact-dual squeeze, derives `mDer = ⊤` via
`helper_three_graded_full_subalgebra`, proves `dimM = 1 + multiSpDim gs`, and deduces exact
maximal degree `trdegTotal = multiAmbientDim gs` (`5, 14, 28` for `[1], [2], [3]`). -/
theorem thm_1_4_algebraic_nome_independence_proved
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
    (M.gs = [3] → M.trdegTotal = 28) := by
  have hdimD : M.dimD = multiNomeCount M.gs := by
    have h1 := M.hOAI_S_nome
    have h2 := M.hcompact_dual_upper
    have h3 := M.hdimD_le_nome
    omega
  have hfull : ∀ x : L, x ∈ M.mDer :=
    helper_three_graded_full_subalgebra_proved M.ambient M.mDer (M.hm_neg hdimD) (M.hm_pos hdimD)
  have hM_eq : M.dimM = 1 + multiSpDim M.gs := M.hdimM_of_full hfull
  have hlower : M.dimM + multiNomeCount M.gs ≤ M.trdegTotal := by
    rw [M.hFonseca_eq, hdimM, hr, hper]
    exact (thm_6_5_full_differential_rank_proved G).2.2.2
  have hadd : 1 + multiSpDim M.gs + multiNomeCount M.gs = multiAmbientDim M.gs :=
    app_B_classical_shimura_table_proved.2.1 M.gs
  have htot : M.trdegTotal = multiAmbientDim M.gs := by
    have hup := M.hupper
    omega
  refine ⟨hdimD, hfull, hM_eq, htot, ?_, ?_, ?_⟩
  · intro hgs; rw [htot, hgs]; decide
  · intro hgs; rw [htot, hgs]; decide
  · intro hgs; rw [htot, hgs]; decide

/-- **Corollary 1.5 (abelian-type Shimura transfer):** Chained directly to a matching
`GraphMonodromyModel` for the Hodge-type lift, transfers derivative-free Shimura Modular
Schanuel, algebraic-`τ` MLW equality on `trdegB_orig`, `2`-jet MSCD with and without `2πi`,
and lifted abelian GPC across the common finite étale cover. -/
theorem cor_1_5_abelian_type_transfer_proved
    {K L K_g E F M₀ : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [Field K_g] [AddCommGroup E] [Module K_g E] [Module.Finite K_g E]
    [AddCommGroup F] [Module K_g F] [Module.Finite K_g F] [Group M₀]
    (G : GraphMonodromyModel K_g E F M₀) (M : AbelianTypeLiftModel K L)
    (hdimM : M.lift.dimM = G.dimM) (hr : M.lift.r = G.r) (htrdegL : M.lift.trdegL = G.trdegFull) :
    (M.lift.dimD + M.lift.r ≤ M.trdegK_orig) ∧
    (M.lift.r = 0 → M.lift.tauAlg → M.trdegB_orig = M.lift.dimD) ∧
    (M.lift.dimGeff + M.lift.r ≤ M.trdegK2_orig) ∧
    (M.lift.dimGeff + 1 + M.lift.r ≤ M.trdegK2pi_orig) ∧
    (M.lift.dimM + M.lift.r ≤ M.lift.trdegL) := by
  have hL : M.lift.dimM + M.lift.r ≤ M.lift.trdegL := by
    rw [hdimM, hr, htrdegL]
    exact (thm_6_5_full_differential_rank_proved G).2.2.2
  have h12 := thm_1_2_shimura_msc_and_mlw_proved G M.lift hdimM hr htrdegL
  have hfaith := lem_7_1_parabolic_2jet_faithful_proved M.lift.graded
  have hK2 : M.lift.dimGeff + M.lift.r ≤ M.lift.trdegK2 := by
    have hfib := M.lift.hfiber_K2 hfaith
    have ht := M.lift.htower_K2
    have hle := M.lift.hdimGeff_le
    omega
  have hK2pi : M.lift.dimGeff + 1 + M.lift.r ≤ M.lift.trdegK2pi := by
    rcases Nat.eq_zero_or_pos M.lift.dimD with hD0 | hDpos
    · have hGeff0 := M.lift.hdimGeff_zero_of_dimD_zero hD0
      have hfib := M.lift.hfiber_K2pi_zero hD0
      have ht := M.lift.htower_K2pi
      have hMpos := M.lift.hdimM_pos
      omega
    · have hfib := M.lift.hfiber_K2pi_pos hDpos hfaith
      have ht := M.lift.htower_K2pi
      have hle := M.lift.hdimGeff_succ_le_of_pos hDpos
      omega
  refine ⟨?_, ?_, ?_, ?_, hL⟩
  · rw [M.hK_eq]; exact h12.1
  · intro hr0 htau; rw [M.hB_eq]; exact h12.2.1 hr0 htau
  · rw [M.hK2_eq]; exact hK2
  · rw [M.hK2pi_eq]; exact hK2pi

end AbelianGPC
