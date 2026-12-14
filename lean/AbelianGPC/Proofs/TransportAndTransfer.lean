/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Nilpotent Residue Core, Root-Gap Domination, and Conditional Transport/Transfer Steps

Proofs of the unconditional analytic/combinatorial cores and conditional model deductions:
- `lem_4_2_nilpotent_residue_no_pole`, `thm_4_4_root_gap_domination`, `thm_4_4_fine_sheet_inclusion`
- `lem_5_1_hilbert_lower_bound`, `lem_5_2_contact_bound_telescoping`,
  `thm_5_5_transfer_asymptotics`, `thm_5_5_subgroup_transfer`
-/

namespace AbelianGPC

theorem lem_4_2_nilpotent_residue_no_pole_proved {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (R : Module.End K V) {k : ℕ} (hnil : R ^ k = 0)
    (v : V) {m : ℕ} (hm : 0 < m) (heig : R v = (m : K) • v) :
    v = 0 := by
  have hpow : ∀ j : ℕ, (R ^ j) v = ((m : K) ^ j) • v := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, heig, smul_smul, mul_comm, pow_succ']
  have hk := hpow k
  rw [hnil, LinearMap.zero_apply] at hk
  have hm_ne : ((m : K) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
  exact (smul_eq_zero.mp hk.symm).resolve_left hm_ne

theorem thm_4_4_root_gap_domination_proved {γ C : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hC : 0 < C) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      Real.exp (-C * (k : ℝ)) < Real.exp (-((k : ℝ) ^ γ)) := by
  set α : ℝ := 1 - γ
  have hα_pos : 0 < α := sub_pos.mpr hγ_lt
  set B : ℝ := (1 / C + 1) ^ α⁻¹
  refine ⟨Nat.ceil B + 1, ?_⟩
  intro k hk
  have hk_pos_nat : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  have hB_lt : B < (k : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hbase_pos : (0 : ℝ) < 1 / C + 1 := by positivity
  have hB_nonneg : 0 ≤ B := Real.rpow_nonneg (le_of_lt hbase_pos) _
  have hrpow_gt : 1 / C + 1 < (k : ℝ) ^ α := by
    have hlt := Real.rpow_lt_rpow hB_nonneg hB_lt hα_pos
    have hsimp : B ^ α = 1 / C + 1 := by
      dsimp [B]
      rw [← Real.rpow_mul (le_of_lt hbase_pos), inv_mul_cancel₀ (ne_of_gt hα_pos), Real.rpow_one]
    rwa [hsimp] at hlt
  have h1C_lt : 1 / C < (k : ℝ) ^ α := by linarith
  have hmul : 1 < C * (k : ℝ) ^ α := by
    have := mul_lt_mul_of_pos_left h1C_lt hC
    rwa [mul_one_div_cancel (ne_of_gt hC)] at this
  have hkg_pos : 0 < (k : ℝ) ^ γ := Real.rpow_pos_of_pos hk_pos γ
  have hstep : (k : ℝ) ^ γ < C * (k : ℝ) := by
    have h2 := mul_lt_mul_of_pos_right hmul hkg_pos
    rw [one_mul, mul_assoc, ← Real.rpow_add hk_pos] at h2
    have hsum : α + γ = 1 := by dsimp [α]; ring
    rwa [hsum, Real.rpow_one] at h2
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma descFactorial_mono {a b : ℕ} (hab : a ≤ b) :
    ∀ k : ℕ, a.descFactorial k ≤ b.descFactorial k
  | 0 => by simp
  | k + 1 => by
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right hab k) (descFactorial_mono hab k)

private lemma pow_le_descFactorial_add (d : ℕ) :
    ∀ h : ℕ, d ^ h ≤ (d + h).descFactorial h
  | 0 => by simp
  | h + 1 => by
      have ih := pow_le_descFactorial_add d h
      have hsucc : (d + (h + 1)).descFactorial (h + 1) =
          (d + 1) * (d + (h + 1)).descFactorial h := by
        rw [Nat.descFactorial_succ]
        have hsub : d + (h + 1) - h = d + 1 := by omega
        rw [hsub]
      have hmono : (d + h).descFactorial h ≤ (d + (h + 1)).descFactorial h :=
        descFactorial_mono (by omega) h
      calc
        d ^ (h + 1) = d * d ^ h := by rw [pow_succ']
        _ ≤ (d + 1) * (d + h).descFactorial h := Nat.mul_le_mul (by omega) ih
        _ ≤ (d + 1) * (d + (h + 1)).descFactorial h := Nat.mul_le_mul_left _ hmono
        _ = (d + (h + 1)).descFactorial (h + 1) := hsucc.symm

theorem lem_5_1_hilbert_lower_bound_proved {d h M_dim : ℕ} (_hd : 1 ≤ d) (_hh : 1 ≤ h)
    (hM : h ≤ M_dim) :
    (d : ℝ) ^ h / (M_dim.factorial : ℝ) ≤ (d : ℝ) ^ h / (h.factorial : ℝ) ∧
    (d : ℝ) ^ h / (h.factorial : ℝ) ≤ (Nat.choose (d + h) h : ℝ) := by
  have hfact_pos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have hfact_le : (h.factorial : ℝ) ≤ (M_dim.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hM
  have hpow_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ h := by positivity
  have hpart1 : (d : ℝ) ^ h / (M_dim.factorial : ℝ) ≤ (d : ℝ) ^ h / (h.factorial : ℝ) :=
    div_le_div_of_nonneg_left hpow_nonneg hfact_pos hfact_le
  have hnat : d ^ h ≤ h.factorial * Nat.choose (d + h) h := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_add d h
  have hreal : (d : ℝ) ^ h ≤ (h.factorial : ℝ) * (Nat.choose (d + h) h : ℝ) := by
    exact_mod_cast hnat
  have hpart2 : (d : ℝ) ^ h / (h.factorial : ℝ) ≤ (Nat.choose (d + h) h : ℝ) := by
    rw [div_le_iff₀ hfact_pos]
    linarith
  exact ⟨hpart1, hpart2⟩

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
      have hmono_bin : Nat.choose (a + t + h - 2) (h - 1) ≤ Nat.choose (a + (t + 1) + h - 2) (h - 1) :=
        Nat.choose_le_choose (h - 1) (by omega)
      have heq_idx : a + t + h - 1 = a + (t + 1) + h - 2 := by omega
      have hmono_base : Nat.choose (a + h - 1) h ≤ Nat.choose (a + t + h - 1) h :=
        Nat.choose_le_choose h (by omega)
      rw [hpascal]
      have hbin_eq : Nat.choose (a + t + h - 1) (h - 1) = Nat.choose (a + (t + 1) + h - 2) (h - 1) := by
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

theorem lem_5_2_contact_bound_telescoping_proved {j h δ₀ K₀ : ℕ}
    (hj : 1 ≤ j) (hh : 1 ≤ h) (_hδ_pos : 1 ≤ δ₀) (hδ_le : δ₀ ≤ K₀) :
    Nat.choose (j + h - 1) h - Nat.choose (j - δ₀ + h - 1) h ≤
      K₀ * Nat.choose (j + h - 2) (h - 1) ∧
    Nat.choose (j + h - 2) (h - 1) ≤ j ^ (h - 1) := by
  have h1 : Nat.choose (j + h - 1) h - Nat.choose (j - δ₀ + h - 1) h ≤
      K₀ * Nat.choose (j + h - 2) (h - 1) := by
    have htele := choose_telescoping_nat (j - δ₀) h hh (min j δ₀)
    have hsum : (j - δ₀) + min j δ₀ = j := by omega
    rw [hsum] at htele
    have hmin_le : min j δ₀ ≤ K₀ := le_trans (min_le_right j δ₀) hδ_le
    exact le_trans htele (Nat.mul_le_mul_right _ hmin_le)
  have h2 : Nat.choose (j + h - 2) (h - 1) ≤ j ^ (h - 1) := by
    have hidx : j + h - 2 = j - 1 + (h - 1) := by omega
    rw [hidx]
    exact choose_le_pow_nat j hj (h - 1)
  exact ⟨h1, h2⟩

theorem thm_5_5_transfer_asymptotics_proved {η₀ κ₀ C₁ : ℝ} {D M_dim : ℕ}
    (_hη : 0 < η₀) (hκ : 0 < κ₀) (hC₁ : 0 < C₁) (hD : 1 ≤ D) (_hM : 1 ≤ M_dim) :
    ∃ (J₀ d : ℕ), 1 ≤ J₀ ∧ D ≤ d ∧
      ∀ (h : ℕ) (q : ℝ), 1 ≤ h → h ≤ M_dim → κ₀ * (d : ℝ) ^ h ≤ q →
        ((3 - η₀) / η₀) * (d : ℝ) <
          ((J₀ * d : ℕ) : ℝ) - (C₁ / q) * ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1) := by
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
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega : 0 < D) hd_ge_D)
  have hd_gt : M_bound / gap < (d : ℝ) := by
    have h1 : M_bound / gap ≤ (Nat.ceil (M_bound / gap) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (M_bound / gap) : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast le_max_right D (Nat.ceil (M_bound / gap) + 1)
    linarith
  have hM_lt_gapd : M_bound < gap * (d : ℝ) := by
    have := mul_lt_mul_of_pos_left hd_gt hgap_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hgap_pos)] at this
  refine ⟨J₀, d, hJ₀_pos, hd_ge_D, ?_⟩
  intro h q hh_pos hh_le hq
  have hdh_pos : 0 < (d : ℝ) ^ h := pow_pos hd_pos h
  have hκd_pos : 0 < κ₀ * (d : ℝ) ^ h := mul_pos hκ hdh_pos
  have hq_pos : 0 < q := lt_of_lt_of_le hκd_pos hq
  have hsum_le :
      (∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1)) ≤ ((J₀ * d : ℕ) : ℝ) ^ h := by
    have hterm : ∀ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1) ≤ ((J₀ * d : ℕ) : ℝ) ^ (h - 1) := by
      intro j hj
      have hj_le : (j : ℝ) ≤ ((J₀ * d : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hj).2
      exact pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le (h - 1)
    calc
      (∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1))
        ≤ ∑ _j ∈ Finset.Icc 1 (J₀ * d), ((J₀ * d : ℕ) : ℝ) ^ (h - 1) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 (J₀ * d)).card : ℝ) * ((J₀ * d : ℕ) : ℝ) ^ (h - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((J₀ * d : ℕ) : ℝ) * ((J₀ * d : ℕ) : ℝ) ^ (h - 1) := by
          rw [Nat.card_Icc]
          have : J₀ * d + 1 - 1 = J₀ * d := by omega
          rw [this]
      _ = ((J₀ * d : ℕ) : ℝ) ^ h := by
          rw [← pow_succ']
          have : h - 1 + 1 = h := by omega
          rw [this]
  have hterm_le :
      (C₁ / q) * (∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1)) ≤ M_bound := by
    have hdiv_le : C₁ / q ≤ C₁ / (κ₀ * (d : ℝ) ^ h) :=
      div_le_div_of_nonneg_left (le_of_lt hC₁) hκd_pos hq
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1) :=
      Finset.sum_nonneg (fun j _ => pow_nonneg (Nat.cast_nonneg j) _)
    have hJ_ge1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀_pos
    have hJ_pow : (J₀ : ℝ) ^ h ≤ (J₀ : ℝ) ^ M_dim := pow_le_pow_right₀ hJ_ge1 hh_le
    calc
      (C₁ / q) * (∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (h - 1))
        ≤ (C₁ / (κ₀ * (d : ℝ) ^ h)) * ((J₀ * d : ℕ) : ℝ) ^ h :=
          mul_le_mul hdiv_le hsum_le hsum_nonneg (by positivity)
      _ = (C₁ / κ₀) * (J₀ : ℝ) ^ h := by
          push_cast
          rw [mul_pow]
          field_simp [ne_of_gt hκ, ne_of_gt hdh_pos]
      _ ≤ (C₁ / κ₀) * (J₀ : ℝ) ^ M_dim :=
          mul_le_mul_of_nonneg_left hJ_pow (by positivity)
      _ = M_bound := rfl
  have hcast : ((J₀ * d : ℕ) : ℝ) = (J₀ : ℝ) * (d : ℝ) := by push_cast; rfl
  rw [hcast]
  have hgap_def : gap * (d : ℝ) = (J₀ : ℝ) * (d : ℝ) - ((3 - η₀) / η₀) * (d : ℝ) := by
    dsimp [gap]; ring
  linarith

theorem thm_4_4_fine_sheet_inclusion_proved {G K : Type*} [Group G] [Field K] {r : ℕ}
    (M : TransportSheetModel G K r) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      Nonempty (M.SheetPt m) ∧
      (∀ w : M.SheetPt m, M.phi m w ∈ M.Hm m) ∧
      (∀ p w : M.SheetPt m, ambMul M.t (ambInv M.t (M.phi m p)) (M.phi m w) ∈ M.Hm m) := by
  rcases thm_4_4_root_gap_domination_proved M.hgamma_pos M.hgamma_lt M.hproxC_pos with ⟨K₁, hK₁⟩
  rcases M.hscale_unbounded K₁ with ⟨N₁, hN₁⟩
  refine ⟨max M.mStart N₁, ?_⟩
  intro m hm
  have hm_start : M.mStart ≤ m := le_trans (le_max_left _ _) hm
  have hm_dom : K₁ ≤ M.scale m := hN₁ m (le_trans (le_max_right _ _) hm)
  have hdom : Real.exp (-M.proxC * (M.scale m : ℝ)) < Real.exp (-((M.scale m : ℝ) ^ M.gamma)) :=
    hK₁ (M.scale m) hm_dom
  have hmem : ∀ w : M.SheetPt m, M.phi m w ∈ M.Hm m := by
    intro w
    have hproj0 : ∀ i, M.projDefect m i w = 0 := by
      intro i
      rcases M.hproj_gap m hm_start i w with h0 | hge
      · exact h0
      · exfalso
        have hsup := M.hproj_sup m hm_start i w
        linarith
    have htor0 : ∀ j, M.toricDefect m j w = 0 := by
      intro j
      rcases M.htoric_gap m hm_start j w with h0 | hge
      · exact h0
      · exfalso
        have hsup := M.htoric_sup m hm_start j w
        linarith
    exact M.htoric_mem_Hm m w (M.hproj_mem_Gm m w hproj0) htor0
  refine ⟨M.hSheetNonempty m hm_start, hmem, ?_⟩
  intro p w
  exact (M.hHm_sub m).mul_mem ((M.hHm_sub m).inv_mem (hmem p)) (hmem w)

theorem thm_5_5_subgroup_transfer_proved (M : SubgroupTransferModel) :
    (∃ d N₀ k₀ : ℕ, M.D ≤ d ∧ 1 ≤ N₀ ∧ ∀ k ≥ k₀, M.germIncl d N₀ k) ∧
    M.xInClosureC ∧
    M.xInConstructibleC := by
  have hκ_pos : (0 : ℝ) < (1 : ℝ) / (M.dimMamb.factorial : ℝ) :=
    div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos M.dimMamb))
  have hK₀_pos_real : (0 : ℝ) < (M.K₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one M.hK₀_pos)
  rcases thm_5_5_transfer_asymptotics_proved M.heta₀_pos hκ_pos hK₀_pos_real M.hD_pos M.hdimMamb_pos with
    ⟨J₀, d, hJ₀_pos, hd_ge_D, hasymp⟩
  have hd_pos : 1 ≤ d := le_trans M.hD_pos hd_ge_D
  have hN₀_pos : 1 ≤ J₀ * d := Nat.mul_pos hJ₀_pos hd_pos
  rcases M.hspreading_eventual d hd_ge_D (J₀ * d) hN₀_pos with ⟨k₀, hk₀⟩
  have hall : ∀ k ≥ k₀, M.germIncl d (J₀ * d) k := by
    intro k hk
    rcases hk₀ k hk with ⟨hhk_pos, hhk_le, hhilb_nat, hupper, hdef_imp⟩
    by_contra hnot
    rcases hdef_imp hnot with ⟨δ₀, hδ_pos, hδ_le, hdef⟩
    have ⟨hlb1, hlb2⟩ := lem_5_1_hilbert_lower_bound_proved hd_pos hhk_pos hhk_le
    have hq_lb : (1 / (M.dimMamb.factorial : ℝ)) * (d : ℝ) ^ (M.hk d (J₀ * d) k) ≤
        (M.qk d (J₀ * d) k : ℝ) := by
      have h1 : (d : ℝ) ^ (M.hk d (J₀ * d) k) / (M.dimMamb.factorial : ℝ) ≤
          (Nat.choose (d + M.hk d (J₀ * d) k) (M.hk d (J₀ * d) k) : ℝ) :=
        le_trans hlb1 hlb2
      have h2 : (Nat.choose (d + M.hk d (J₀ * d) k) (M.hk d (J₀ * d) k) : ℝ) ≤
          (M.qk d (J₀ * d) k : ℝ) := by exact_mod_cast hhilb_nat
      have h3 : (1 / (M.dimMamb.factorial : ℝ)) * (d : ℝ) ^ (M.hk d (J₀ * d) k) =
          (d : ℝ) ^ (M.hk d (J₀ * d) k) / (M.dimMamb.factorial : ℝ) := by ring
      linarith
    have hq_pos : (0 : ℝ) < (M.qk d (J₀ * d) k : ℝ) := by
      have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have : (0 : ℝ) < (1 / (M.dimMamb.factorial : ℝ)) * (d : ℝ) ^ (M.hk d (J₀ * d) k) :=
        mul_pos hκ_pos (pow_pos hd_r _)
      linarith
    have hsum_le :
        (∑ j ∈ Finset.Icc 1 (J₀ * d),
          ((Nat.choose (j + M.hk d (J₀ * d) k - 1) (M.hk d (J₀ * d) k) -
            Nat.choose (j - δ₀ + M.hk d (J₀ * d) k - 1) (M.hk d (J₀ * d) k) : ℕ) : ℝ)) ≤
        (M.K₀ : ℝ) * ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (M.hk d (J₀ * d) k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have ⟨ht1, ht2⟩ := lem_5_2_contact_bound_telescoping_proved hj_pos hhk_pos hδ_pos hδ_le
      have hnat : Nat.choose (j + M.hk d (J₀ * d) k - 1) (M.hk d (J₀ * d) k) -
          Nat.choose (j - δ₀ + M.hk d (J₀ * d) k - 1) (M.hk d (J₀ * d) k) ≤
          M.K₀ * j ^ (M.hk d (J₀ * d) k - 1) :=
        le_trans ht1 (Nat.mul_le_mul_left M.K₀ ht2)
      exact_mod_cast hnat
    have hdiv_def :
        ((J₀ * d : ℕ) : ℝ) -
          ((M.K₀ : ℝ) / (M.qk d (J₀ * d) k : ℝ)) *
            ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (M.hk d (J₀ * d) k - 1) ≤
        (M.hF d (J₀ * d) k : ℝ) / (M.qk d (J₀ * d) k : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      have hrew :
          (((J₀ * d : ℕ) : ℝ) -
            ((M.K₀ : ℝ) / (M.qk d (J₀ * d) k : ℝ)) *
              ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (M.hk d (J₀ * d) k - 1)) *
            (M.qk d (J₀ * d) k : ℝ) =
          ((J₀ * d : ℕ) : ℝ) * (M.qk d (J₀ * d) k : ℝ) -
            (M.K₀ : ℝ) * ∑ j ∈ Finset.Icc 1 (J₀ * d), (j : ℝ) ^ (M.hk d (J₀ * d) k - 1) := by
        field_simp [ne_of_gt hq_pos]
      rw [hrew]
      linarith
    have hstrict := hasymp (M.hk d (J₀ * d) k) (M.qk d (J₀ * d) k : ℝ) hhk_pos hhk_le hq_lb
    linarith
  have hsheets : ∃ k₀' : ℕ, ∀ k ≥ k₀', M.sheetInC d (J₀ * d) k :=
    ⟨k₀, fun k hk => M.hgerm_imp_sheetInC d hd_ge_D (J₀ * d) hN₀_pos k (hall k hk)⟩
  have hclos : M.xInClosureC := M.hconvergence_closure d hd_ge_D (J₀ * d) hN₀_pos hsheets
  exact ⟨⟨d, J₀ * d, k₀, hd_ge_D, hN₀_pos, hall⟩, hclos, M.hgeneric_constructible hclos⟩

end AbelianGPC
