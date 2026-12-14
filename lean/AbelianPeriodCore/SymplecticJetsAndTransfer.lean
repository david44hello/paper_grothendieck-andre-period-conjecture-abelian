-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pillar 4: Concrete Symplectic `sp_{2g}(K)`, General `3`-Graded Lie `2`-Jet Faithfulness, and Transfer Engines

Unconditional pure-Mathlib proof of `pillar_4_symplectic_jets_and_transfer`
(Sections 5–7 & Appendix B, zero custom definitions, zero custom axioms).
-/

@[expose] public section

namespace AbelianPeriodCore

universe u v

open scoped BigOperators Matrix

/-! ## Helper Lemmas -/

private lemma choose_telescoping_nat (a h : ℕ) (hh : 1 ≤ h) :
    ∀ t : ℕ,
      Nat.choose (a + t + h - 1) h - Nat.choose (a + h - 1) h ≤
        t * Nat.choose (a + t + h - 2) (h - 1)
  | 0 => by simp
  | t + 1 => by
      have ih := choose_telescoping_nat a h hh t
      have hpascal :
          Nat.choose (a + (t + 1) + h - 1) h =
            Nat.choose (a + t + h - 1) h + Nat.choose (a + t + h - 1) (h - 1) := by
        have h1 : a + (t + 1) + h - 1 = (a + t + h - 1) + 1 := by omega
        have h2 : h = (h - 1) + 1 := by omega
        rw [h1]
        conv_lhs => rw [h2]
        rw [Nat.choose_succ_succ, add_comm]
        have h3 : (h - 1).succ = h := by omega
        rw [h3, ← h2]
      have hmono_bin :
          Nat.choose (a + t + h - 2) (h - 1) ≤ Nat.choose (a + (t + 1) + h - 2) (h - 1) :=
        Nat.choose_le_choose (h - 1) (by omega)
      have heq_idx : a + t + h - 1 = a + (t + 1) + h - 2 := by omega
      have hmono_base : Nat.choose (a + h - 1) h ≤ Nat.choose (a + t + h - 1) h :=
        Nat.choose_le_choose h (by omega)
      rw [hpascal]
      have hbin_eq :
          Nat.choose (a + t + h - 1) (h - 1) = Nat.choose (a + (t + 1) + h - 2) (h - 1) := by
        rw [heq_idx]
      rw [hbin_eq]
      have hmul_ih : t * Nat.choose (a + t + h - 2) (h - 1) ≤
          t * Nat.choose (a + (t + 1) + h - 2) (h - 1) :=
        Nat.mul_le_mul_left t hmono_bin
      calc
        Nat.choose (a + t + h - 1) h + Nat.choose (a + (t + 1) + h - 2) (h - 1) -
            Nat.choose (a + h - 1) h
          = (Nat.choose (a + t + h - 1) h - Nat.choose (a + h - 1) h) +
              Nat.choose (a + (t + 1) + h - 2) (h - 1) := by omega
        _ ≤ t * Nat.choose (a + t + h - 2) (h - 1) +
              Nat.choose (a + (t + 1) + h - 2) (h - 1) := Nat.add_le_add_right ih _
        _ ≤ t * Nat.choose (a + (t + 1) + h - 2) (h - 1) +
              Nat.choose (a + (t + 1) + h - 2) (h - 1) := Nat.add_le_add_right hmul_ih _
        _ = (t + 1) * Nat.choose (a + (t + 1) + h - 2) (h - 1) := by ring

private lemma succ_mul_choose_eq_choose_succ_mul :
    ∀ n k : ℕ, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by simp
  | 0, k + 1 => by
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | n + 1, 0 => by
      simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
      have ih1 := succ_mul_choose_eq_choose_succ_mul n k
      have ih2 := succ_mul_choose_eq_choose_succ_mul n (k + 1)
      have hsplit : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      calc
        (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by
            rw [hsplit]; ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [ih1, ih2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by
            rw [Nat.choose_succ_succ (n + 1) (k + 1)]

private lemma choose_le_pow_nat (j : ℕ) (hj : 1 ≤ j) :
    ∀ m : ℕ, Nat.choose (j - 1 + m) m ≤ j ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := choose_le_pow_nat j hj m
      have hrec : (j - 1 + m + 1) * Nat.choose (j - 1 + m) m =
          Nat.choose (j - 1 + (m + 1)) (m + 1) * (m + 1) := by
        have h := succ_mul_choose_eq_choose_succ_mul (j - 1 + m) m
        have hidx : j - 1 + (m + 1) = (j - 1 + m) + 1 := by omega
        rw [hidx]
        exact h
      have hlin : j - 1 + m + 1 ≤ (m + 1) * j := by
        have : j - 1 + m + 1 = j + m := by omega
        rw [this]
        nlinarith
      have hstep : Nat.choose (j - 1 + (m + 1)) (m + 1) * (m + 1) ≤ j ^ (m + 1) * (m + 1) := by
        calc
          Nat.choose (j - 1 + (m + 1)) (m + 1) * (m + 1)
            = (j - 1 + m + 1) * Nat.choose (j - 1 + m) m := hrec.symm
          _ ≤ ((m + 1) * j) * j ^ m := Nat.mul_le_mul hlin ih
          _ = j ^ (m + 1) * (m + 1) := by rw [pow_succ']; ring
      exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos m)

/-! ## Main Pillar 4 Theorem -/

/-- **Pillar 4 — Concrete `sp_{2g}(K)` & General `3`-Graded Lie `2`-Jet Faithfulness
plus Transfer Asymptotics, Contact Telescoping, and Quaternionic Central-Torus Divisibility
(Sections 5–7 & Appendix B).** -/
theorem pillar_4_symplectic_jets_and_transfer :
    ((∀ {K : Type u} [Field K] [CharZero K] (g : ℕ),
       (∀ A : Matrix (Fin g) (Fin g) K,
         (∀ C : Matrix (Fin g) (Fin g) K, Cᵀ = C → C * A + Aᵀ * C = 0) → A = 0) ∧
       (∀ B : Matrix (Fin g) (Fin g) K,
         Bᵀ = B → (∀ C : Matrix (Fin g) (Fin g) K, Cᵀ = C → C * B * C = 0) → B = 0) ∧
       (∀ A : Matrix (Fin g) (Fin g) K,
         A ∈ Submodule.span K
           { M : Matrix (Fin g) (Fin g) K |
             ∃ C B : Matrix (Fin g) (Fin g) K, Cᵀ = C ∧ Bᵀ = B ∧ M = C * B })) ∧
     (∀ {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
       (gm g0 gp : Submodule K L),
       gm ⊔ g0 ⊔ gp = ⊤ →
       (∀ X ∈ gm, ∀ Y ∈ gm, ⁅X, Y⁆ = 0) →
       (∀ X ∈ gm, ∀ Z ∈ gp, ⁅X, Z⁆ ∈ g0) →
       (∀ H ∈ g0, H ∈ Submodule.span K { W : L | ∃ X ∈ gm, ∃ Z ∈ gp, W = ⁅X, Z⁆ }) →
       (∀ H ∈ g0, (∀ X ∈ gm, ⁅H, X⁆ = 0) → ∀ Z ∈ gp, ⁅H, Z⁆ = 0) →
       (∀ Z ∈ gp, (∀ X ∈ gm, ⁅Z, X⁆ = 0) → ∀ H ∈ g0, ⁅Z, H⁆ = 0) →
       (∀ Z ∈ gp, ∀ Z' ∈ gp, ⁅Z, Z'⁆ = 0) →
       (∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → x = 0) →
       (∀ H ∈ g0, (∀ X ∈ gm, ⁅H, X⁆ = 0) → H = 0) ∧
       (∀ Z ∈ gp, (∀ X ∈ gm, ⁅X, ⁅X, Z⁆⁆ = 0) → Z = 0)) ∧
     (∀ h j δ₀ : ℕ, 1 ≤ h → 1 ≤ j → 1 ≤ δ₀ →
       Nat.choose (j + h - 1) h - Nat.choose (j - δ₀ + h - 1) h ≤ δ₀ * j ^ (h - 1)) ∧
     (∀ (η₀ C₁ κ₀ : ℝ) (M_dim D : ℕ),
       0 < η₀ → η₀ ≤ 1 → 0 < C₁ → 0 < κ₀ → 1 ≤ M_dim → 1 ≤ D →
       ∃ J₀ d : ℕ, 1 ≤ J₀ ∧ D ≤ d ∧
         ∀ h : ℕ, 1 ≤ h → h ≤ M_dim →
           ((3 - η₀) / η₀) * (d : ℝ) < (J₀ : ℝ) * (d : ℝ) - (C₁ / κ₀) * (J₀ : ℝ) ^ h) ∧
     (∀ {G : Type u} {X : Type v} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
       [MulAction G X] [MulAction.IsPretransitive G X]
       (S : Finset X) (a : X → ℤ),
       0 < S.card →
       (∀ g : G, ∑ x ∈ S, a (g • x) = 1) →
       S.card ∣ Fintype.card X)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Concrete sp_{2g}(K) 2-jet faithfulness and [g_{-1}, g_{+1}] = g_0 span
    intro K _ _ g
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      have h1 : (1 : Matrix (Fin g) (Fin g) K) * A + Aᵀ * 1 = 0 := hA 1 Matrix.transpose_one
      rw [one_mul, mul_one] at h1
      have hskew : Aᵀ = -A := eq_neg_of_add_eq_zero_right h1
      have hcomm : ∀ C : Matrix (Fin g) (Fin g) K, Cᵀ = C → C * A = A * C := by
        intro C hC
        have hCA := hA C hC
        rw [hskew, neg_mul] at hCA
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hCA)
      ext i j
      by_cases hij : i = j
      · subst hij
        have hdiag := congrFun (congrFun hskew i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
        have h2 : (2 : K) * A i i = 0 := by
          rw [two_mul]
          exact eq_neg_iff_add_eq_zero.mp hdiag
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · let Eii : Matrix (Fin g) (Fin g) K := Matrix.single i i (1 : K)
        have hEii_symm : Eiiᵀ = Eii := by
          simp [Eii, Matrix.transpose_single]
        have heq := congrFun (congrFun (hcomm Eii hEii_symm) i) j
        rw [Matrix.mul_apply, Matrix.mul_apply] at heq
        have hlhs : (∑ k : Fin g, Eii i k * A k j) = A i j := by
          simp [Eii, Matrix.single_apply]
        have hrhs : (∑ k : Fin g, A i k * Eii k j) = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          simp [Eii, hij]
        rw [hlhs, hrhs] at heq
        exact heq
    · intro B _ hB
      have h1 := hB 1 Matrix.transpose_one
      simpa using h1
    · intro A
      have hA_eq : A = ∑ i : Fin g, ∑ j : Fin g, A i j • Matrix.single i j (1 : K) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro b _ hbc; simp [hbc]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · intro a _ har
          refine Finset.sum_eq_zero (fun b _ => ?_)
          simp [har]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hA_eq]
      refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      by_cases hij : i = j
      · subst hij
        refine ⟨Matrix.single i i 1, Matrix.single i i 1,
          by simp [Matrix.transpose_single], by simp [Matrix.transpose_single], ?_⟩
        simp [Matrix.single_mul_single_same]
      · refine ⟨Matrix.single i i 1, Matrix.single i j 1 + Matrix.single j i 1,
          by simp [Matrix.transpose_single], ?_, ?_⟩
        · rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
        · have hzero : Matrix.single i i (1 : K) * Matrix.single j i (1 : K) = 0 := by
            ext r c
            rw [Matrix.mul_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero (fun k _ => ?_)
            by_cases hk : i = k
            · subst hk; simp [Matrix.single_apply, Ne.symm hij]
            · simp [Matrix.single_apply, hk]
          rw [mul_add, Matrix.single_mul_single_same, hzero, mul_one, add_zero]
  · -- (2) General CharZero 3-graded Lie 2-jet faithfulness
    intro K L _ _ _ _ gm g0 gp htop hgm_ab hgm_gp hg0_gen hdual hZ_g0 hgp_ab hcenter
    have hdecomp : ∀ y : L, ∃ ym ∈ gm, ∃ y0 ∈ g0, ∃ yp ∈ gp, y = ym + y0 + yp := by
      intro y
      have hy : y ∈ gm ⊔ g0 ⊔ gp := by rw [htop]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, yp, hyp, rfl⟩
      rcases Submodule.mem_sup.mp hy1 with ⟨ym, hym, y0, hy0, rfl⟩
      exact ⟨ym, hym, y0, hy0, yp, hyp, rfl⟩
    have hpartA : ∀ H ∈ g0, (∀ X ∈ gm, ⁅H, X⁆ = 0) → H = 0 := by
      intro H hH0 hHneg
      have hHpos : ∀ Z ∈ gp, ⁅H, Z⁆ = 0 := hdual H hH0 hHneg
      have hHzero : ∀ H' ∈ g0, ⁅H, H'⁆ = 0 := by
        intro H' hH'
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hg0_gen H' hH')
        · rintro _ ⟨U, hU, V, hV, rfl⟩
          rw [leibniz_lie, hHneg U hU, hHpos V hV, zero_lie, lie_zero, add_zero]
        · exact lie_zero H
        · intro x y _ _ hx hy
          rw [lie_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [lie_smul, hx, smul_zero]
      apply hcenter
      intro y
      obtain ⟨ym, hym, y0, hy0, yp, hyp, rfl⟩ := hdecomp y
      rw [lie_add, lie_add, hHneg ym hym, hHzero y0 hy0, hHpos yp hyp, add_zero, add_zero]
    refine ⟨hpartA, ?_⟩
    intro Z hZp hZquad
    have hZpolar : ∀ X ∈ gm, ∀ Y ∈ gm, ⁅X, ⁅Y, Z⁆⁆ = 0 := by
      intro X hX Y hY
      have hXY : X + Y ∈ gm := gm.add_mem hX hY
      have hsum := hZquad (X + Y) hXY
      rw [add_lie, add_lie, lie_add, lie_add, hZquad X hX, hZquad Y hY,
        zero_add, add_zero] at hsum
      have hcomm : ⁅X, ⁅Y, Z⁆⁆ = ⁅Y, ⁅X, Z⁆⁆ := by
        have hjac := leibniz_lie X Y Z
        rw [hgm_ab X hX Y hY, zero_lie, zero_add] at hjac
        exact hjac
      rw [← hcomm] at hsum
      have htwo : (2 : K) • ⁅X, ⁅Y, Z⁆⁆ = 0 := by
        rw [two_smul]
        exact hsum
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    have hZneg : ∀ Y ∈ gm, ⁅Z, Y⁆ = 0 := by
      intro Y hY
      have hYZ_zero : ⁅Y, Z⁆ = 0 := by
        apply hpartA ⁅Y, Z⁆ (hgm_gp Y hY Z hZp)
        intro X hX
        rw [← lie_skew, hZpolar X hX Y hY, neg_zero]
      rw [← lie_skew, hYZ_zero, neg_zero]
    have hZzero : ∀ H ∈ g0, ⁅Z, H⁆ = 0 := hZ_g0 Z hZp hZneg
    have hZpos : ∀ Z' ∈ gp, ⁅Z, Z'⁆ = 0 := fun Z' hZ' => hgp_ab Z hZp Z' hZ'
    apply hcenter
    intro y
    obtain ⟨ym, hym, y0, hy0, yp, hyp, rfl⟩ := hdecomp y
    rw [lie_add, lie_add, hZneg ym hym, hZzero y0 hy0, hZpos yp hyp, add_zero, add_zero]
  · -- (3) Contact-bound binomial telescoping
    intro h j δ₀ hh hj _
    have htele := choose_telescoping_nat (j - δ₀) h hh (min j δ₀)
    have hsum : (j - δ₀) + min j δ₀ = j := by omega
    rw [hsum] at htele
    have hmin_le : min j δ₀ ≤ δ₀ := min_le_right j δ₀
    have hstep1 : Nat.choose (j + h - 1) h - Nat.choose (j - δ₀ + h - 1) h ≤
        δ₀ * Nat.choose (j + h - 2) (h - 1) :=
      le_trans htele (Nat.mul_le_mul_right _ hmin_le)
    have hstep2 : Nat.choose (j + h - 2) (h - 1) ≤ j ^ (h - 1) := by
      have hidx : j + h - 2 = j - 1 + (h - 1) := by omega
      rw [hidx]
      exact choose_le_pow_nat j hj (h - 1)
    exact le_trans hstep1 (Nat.mul_le_mul_left δ₀ hstep2)
  · -- (4) Subgroup-transfer asymptotic domination
    intro η₀ C₁ κ₀ M_dim D hη_pos _ hC₁ hκ _ hD
    set J₀ : ℕ := Nat.ceil ((3 - η₀) / η₀) + 1
    have hJ₀_pos : 1 ≤ J₀ := Nat.succ_le_succ (Nat.zero_le _)
    have hJ₀_gt : (3 - η₀) / η₀ < (J₀ : ℝ) := by
      have h1 : (3 - η₀) / η₀ ≤ (Nat.ceil ((3 - η₀) / η₀) : ℝ) := Nat.le_ceil _
      have h2 : (J₀ : ℝ) = (Nat.ceil ((3 - η₀) / η₀) : ℝ) + 1 := by simp [J₀]
      linarith
    set gap : ℝ := (J₀ : ℝ) - (3 - η₀) / η₀
    have hgap_pos : 0 < gap := sub_pos.mpr hJ₀_gt
    set M_bound : ℝ := (C₁ / κ₀) * (J₀ : ℝ) ^ M_dim
    set d : ℕ := max D (Nat.ceil (M_bound / gap) + 1)
    have hd_ge_D : D ≤ d := le_max_left _ _
    have hd_gt : M_bound / gap < (d : ℝ) := by
      have h1 : M_bound / gap ≤ (Nat.ceil (M_bound / gap) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (M_bound / gap) : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast le_max_right D (Nat.ceil (M_bound / gap) + 1)
      linarith
    have hM_lt_gapd : M_bound < gap * (d : ℝ) := by
      have := mul_lt_mul_of_pos_left hd_gt hgap_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hgap_pos)] at this
    refine ⟨J₀, d, hJ₀_pos, hd_ge_D, ?_⟩
    intro h _ hh_le
    have hJ_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀_pos
    have hJ_pow : (J₀ : ℝ) ^ h ≤ (J₀ : ℝ) ^ M_dim := pow_le_pow_right₀ hJ_ge1 hh_le
    have hterm_le : (C₁ / κ₀) * (J₀ : ℝ) ^ h ≤ M_bound :=
      mul_le_mul_of_nonneg_left hJ_pow (by positivity)
    have hgap_def : gap * (d : ℝ) = (J₀ : ℝ) * (d : ℝ) - ((3 - η₀) / η₀) * (d : ℝ) := by
      dsimp [gap]; ring
    linarith
  · -- (5) Quaternionic central-torus divisibility
    intro G X _ _ _ _ _ htrans S a hS_pos hsum
    obtain ⟨x₀, _⟩ := Finset.card_pos.mp hS_pos
    let C : ℤ := ∑ g : G, a (g • x₀)
    have hconst : ∀ x : X, ∑ g : G, a (g • x) = C := by
      intro x
      obtain ⟨h, hh⟩ := htrans.exists_smul_eq x x₀
      calc
        ∑ g : G, a (g • x)
          = ∑ g : G, a ((g * h) • x) :=
            (Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)).symm
        _ = ∑ g : G, a (g • x₀) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [mul_smul, hh]
    have hG_eq : (S.card : ℤ) * C = (Fintype.card G : ℤ) := by
      calc
        (S.card : ℤ) * C = ∑ _x ∈ S, C := by simp
        _ = ∑ x ∈ S, ∑ g : G, a (g • x) :=
            Finset.sum_congr rfl fun x _ => (hconst x).symm
        _ = ∑ g : G, ∑ x ∈ S, a (g • x) := Finset.sum_comm
        _ = ∑ _g : G, (1 : ℤ) := Finset.sum_congr rfl fun g _ => hsum g
        _ = (Fintype.card G : ℤ) := by simp
    have hX_eq : (Fintype.card X : ℤ) * C = (Fintype.card G : ℤ) * (∑ x : X, a x) := by
      calc
        (Fintype.card X : ℤ) * C = ∑ _x : X, C := by simp
        _ = ∑ x : X, ∑ g : G, a (g • x) :=
            Finset.sum_congr rfl fun x _ => (hconst x).symm
        _ = ∑ g : G, ∑ x : X, a (g • x) := Finset.sum_comm
        _ = ∑ _g : G, ∑ x : X, a x := by
            refine Finset.sum_congr rfl fun g _ => ?_
            exact Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ => rfl)
        _ = (Fintype.card G : ℤ) * (∑ x : X, a x) := by simp
    have hG_pos : (0 : ℤ) < (Fintype.card G : ℤ) := by
      have : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
      exact_mod_cast this
    have hC_ne : C ≠ 0 := by
      intro hC0
      rw [hC0, mul_zero] at hG_eq
      omega
    have hmain : (S.card : ℤ) * (∑ x : X, a x) = (Fintype.card X : ℤ) := by
      apply mul_right_cancel₀ hC_ne
      calc
        (S.card : ℤ) * (∑ x : X, a x) * C
          = ((S.card : ℤ) * C) * (∑ x : X, a x) := by ring
        _ = (Fintype.card G : ℤ) * (∑ x : X, a x) := by rw [hG_eq]
        _ = (Fintype.card X : ℤ) * C := hX_eq.symm
    exact Int.ofNat_dvd.mp ⟨∑ x : X, a x, hmain.symm⟩

end AbelianPeriodCore
