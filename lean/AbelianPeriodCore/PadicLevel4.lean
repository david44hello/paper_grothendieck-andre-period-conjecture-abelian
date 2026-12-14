-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pillar 3: Level-4 `2`-Adic Zariski Connectedness and Finite Tensor-Quotient Triviality

Unconditional pure-Mathlib proof of `pillar_3_padic_level4_connectedness_and_triviality`
(Lemmas 2.1–2.2, zero custom definitions, zero custom axioms).
-/

@[expose] public section

namespace AbelianPeriodCore

universe u v

open scoped BigOperators Matrix

/-! ## Helper Lemmas -/

private lemma toZMod_two_eq_zero : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  have : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := rfl
  rw [this, map_natCast]
  decide

private lemma one_add_two_pow_smul_pow {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (N : Matrix (Fin n) (Fin n) ℤ_[2]) :
    ∀ d : ℕ, ∃ S : Matrix (Fin n) (Fin n) ℤ_[2],
      (1 + ((2 : ℤ_[2]) ^ k) • N) ^ d =
        1 + ((2 : ℤ_[2]) ^ k) • ((d : ℤ_[2]) • N + (2 : ℤ_[2]) • S)
  | 0 => ⟨0, by simp⟩
  | d + 1 => by
      rcases one_add_two_pow_smul_pow k hk N d with ⟨S, hS⟩
      let T : Matrix (Fin n) (Fin n) ℤ_[2] := (d : ℤ_[2]) • N + (2 : ℤ_[2]) • S
      refine ⟨S + ((2 : ℤ_[2]) ^ (k - 1)) • (T * N), ?_⟩
      rw [pow_succ, hS]
      have hk_split : (2 : ℤ_[2]) ^ k = (2 : ℤ_[2]) * (2 : ℤ_[2]) ^ (k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T]
      push_cast
      rw [hk_split]
      ring

private lemma exists_min_valuation_factor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ_[2]) (hM : M ≠ 0) :
    ∃ (v : ℕ) (N : Matrix (Fin n) (Fin n) ℤ_[2]),
      M = ((2 : ℤ_[2]) ^ v) • N ∧ ∃ i j : Fin n, PadicInt.toZMod (N i j) ≠ 0 := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => M p.1 p.2 ≠ 0)
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hM
    apply Matrix.ext
    intro i j
    by_contra hij
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  let v : ℕ := S.inf' hSne (fun p => (M p.1 p.2).valuation)
  obtain ⟨p₀, hp₀S, hp₀v⟩ := Finset.exists_mem_eq_inf' hSne (fun p => (M p.1 p.2).valuation)
  have hp₀_ne : M p₀.1 p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀S).2
  let N : Matrix (Fin n) (Fin n) ℤ_[2] := Matrix.of fun i j =>
    if h : M i j = 0 then 0
    else (2 : ℤ_[2]) ^ ((M i j).valuation - v) * (PadicInt.unitCoeff h : ℤ_[2])
  refine ⟨v, N, ?_, p₀.1, p₀.2, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases h : M i j = 0
    · simp [N, h]
    · simp only [N, Matrix.of_apply, h, ↓reduceDIte]
      have hvle : v ≤ (M i j).valuation :=
        Finset.inf'_le (fun p => (M p.1 p.2).valuation)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), h⟩)
      have hspec := PadicInt.unitCoeff_spec h
      calc
        M i j = (PadicInt.unitCoeff h : ℤ_[2]) * (2 : ℤ_[2]) ^ (M i j).valuation := hspec
        _ = (2 : ℤ_[2]) ^ (v + ((M i j).valuation - v)) * (PadicInt.unitCoeff h : ℤ_[2]) := by
            rw [Nat.add_sub_of_le hvle, mul_comm]
        _ = (2 : ℤ_[2]) ^ v * ((2 : ℤ_[2]) ^ ((M i j).valuation - v) *
              (PadicInt.unitCoeff h : ℤ_[2])) := by
            rw [pow_add, mul_assoc]
  · have hNp₀ : N p₀.1 p₀.2 = (PadicInt.unitCoeff hp₀_ne : ℤ_[2]) := by
      simp only [N, Matrix.of_apply, hp₀_ne, ↓reduceDIte]
      have hsub : (M p₀.1 p₀.2).valuation - v = 0 := by
        simp only [v, ← hp₀v, Nat.sub_self]
      rw [hsub, pow_zero, one_mul]
    rw [hNp₀]
    intro h0
    have hu : IsUnit (PadicInt.toZMod (PadicInt.unitCoeff hp₀_ne : ℤ_[2])) :=
      (PadicInt.unitCoeff hp₀_ne).isUnit.map PadicInt.toZMod
    rw [h0] at hu
    exact not_isUnit_zero hu

private lemma minkowski_serre_padic_matrix_torsion_free (n d : ℕ)
    (M : Matrix (Fin n) (Fin n) ℤ_[2]) (hd : 1 ≤ d)
    (hpow : (1 + (4 : ℤ_[2]) • M) ^ d = 1) :
    1 + (4 : ℤ_[2]) • M = 1 := by
  induction d using Nat.strong_induction_on generalizing M with
  | h d ih =>
    by_contra hne
    have hMne : M ≠ 0 := by
      intro h0
      rw [h0, smul_zero, add_zero] at hne
      exact hne rfl
    rcases Nat.even_or_odd d with ⟨d', hd'⟩ | hodd
    · have hd'_pos : 1 ≤ d' := by omega
      have hd'_lt : d' < d := by omega
      have h4_eq : (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 := by norm_num
      rcases one_add_two_pow_smul_pow 2 le_rfl M d' with ⟨S, hS⟩
      let M₁ : Matrix (Fin n) (Fin n) ℤ_[2] := (d' : ℤ_[2]) • M + (2 : ℤ_[2]) • S
      have hB_eq : (1 + (4 : ℤ_[2]) • M) ^ d' = 1 + (4 : ℤ_[2]) • M₁ := by
        simpa [h4_eq, M₁] using hS
      by_cases hB1 : (1 + (4 : ℤ_[2]) • M) ^ d' = 1
      · exact hne (ih d' hd'_lt M hd'_pos hB1)
      · have hM₁_ne : M₁ ≠ 0 := by
          intro h0
          rw [h0, smul_zero, add_zero] at hB_eq
          exact hB1 hB_eq
        have hBsq : (1 + (4 : ℤ_[2]) • M₁) ^ 2 = 1 := by
          rw [← hB_eq, ← pow_mul]
          have : d' * 2 = d := by omega
          rw [this, hpow]
        rcases exists_min_valuation_factor M₁ hM₁_ne with ⟨v, N, hM₁_fac, i, j, hij⟩
        let k : ℕ := v + 2
        have h4M₁ : (4 : ℤ_[2]) • M₁ = ((2 : ℤ_[2]) ^ k) • N := by
          rw [hM₁_fac, smul_smul]
          congr 1
          simp only [k, pow_add]
          norm_num
          ring
        rw [h4M₁, sq] at hBsq
        have hdiff : ((2 : ℤ_[2]) ^ (k + 1)) • (N + ((2 : ℤ_[2]) ^ (k - 1)) • (N * N)) = 0 := by
          have hexp : (1 + ((2 : ℤ_[2]) ^ k) • N) * (1 + ((2 : ℤ_[2]) ^ k) • N) =
              1 + ((2 : ℤ_[2]) ^ (k + 1)) • (N + ((2 : ℤ_[2]) ^ (k - 1)) • (N * N)) := by
            apply Matrix.ext
            intro r c
            simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            have hp1 : (2 : ℤ_[2]) ^ (k + 1) = (2 : ℤ_[2]) * (2 : ℤ_[2]) ^ k := by rw [pow_succ']
            have hp2 : (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ k =
                (2 : ℤ_[2]) ^ (k + 1) * (2 : ℤ_[2]) ^ (k - 1) := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            calc
              (1 : Matrix (Fin n) (Fin n) ℤ_[2]) r c + (2 : ℤ_[2]) ^ k * N r c +
                  (2 : ℤ_[2]) ^ k * (N r c + (2 : ℤ_[2]) ^ k * (N * N) r c)
                = (1 : Matrix (Fin n) (Fin n) ℤ_[2]) r c +
                    ((2 : ℤ_[2]) * (2 : ℤ_[2]) ^ k) * N r c +
                    ((2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ k) * (N * N) r c := by ring
              _ = (1 : Matrix (Fin n) (Fin n) ℤ_[2]) r c +
                    (2 : ℤ_[2]) ^ (k + 1) * N r c +
                    ((2 : ℤ_[2]) ^ (k + 1) * (2 : ℤ_[2]) ^ (k - 1)) * (N * N) r c := by
                  rw [← hp1, hp2]
              _ = (1 : Matrix (Fin n) (Fin n) ℤ_[2]) r c +
                    (2 : ℤ_[2]) ^ (k + 1) * (N r c + (2 : ℤ_[2]) ^ (k - 1) * (N * N) r c) := by
                  ring
          rw [hexp] at hBsq
          exact add_left_cancel (hBsq.trans (add_zero 1).symm)
        have h2k_ne : ((2 : ℤ_[2]) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hentry : (2 : ℤ_[2]) ^ (k + 1) * (N i j + (2 : ℤ_[2]) ^ (k - 1) * (N * N) i j) = 0 := by
          have h := congrFun (congrFun hdiff i) j
          simpa [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using h
        have hzero : N i j + (2 : ℤ_[2]) ^ (k - 1) * (N * N) i j = 0 :=
          (mul_eq_zero.mp hentry).resolve_left h2k_ne
        have hmod := congrArg PadicInt.toZMod hzero
        have hkm1 : 1 ≤ k - 1 := by omega
        have hpow_mod : PadicInt.toZMod ((2 : ℤ_[2]) ^ (k - 1)) = 0 := by
          rw [map_pow, toZMod_two_eq_zero, zero_pow (by omega)]
        rw [map_add, map_mul, hpow_mod, zero_mul, add_zero, map_zero] at hmod
        exact hij hmod
    · rcases exists_min_valuation_factor M hMne with ⟨v, N, hM_fac, i, j, hij⟩
      let k : ℕ := v + 2
      have h4M : (4 : ℤ_[2]) • M = ((2 : ℤ_[2]) ^ k) • N := by
        rw [hM_fac, smul_smul]
        congr 1
        simp only [k, pow_add]
        norm_num
        ring
      rw [h4M] at hpow
      rcases one_add_two_pow_smul_pow k (by omega) N d with ⟨S, hS⟩
      rw [hS] at hpow
      have hdiff : ((2 : ℤ_[2]) ^ k) • ((d : ℤ_[2]) • N + (2 : ℤ_[2]) • S) = 0 :=
        add_left_cancel (hpow.trans (add_zero 1).symm)
      have h2k_ne : ((2 : ℤ_[2]) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hentry : (2 : ℤ_[2]) ^ k * ((d : ℤ_[2]) * N i j + (2 : ℤ_[2]) * S i j) = 0 := by
        have h := congrFun (congrFun hdiff i) j
        simpa [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using h
      have hzero : (d : ℤ_[2]) * N i j + (2 : ℤ_[2]) * S i j = 0 :=
        (mul_eq_zero.mp hentry).resolve_left h2k_ne
      have hmod := congrArg PadicInt.toZMod hzero
      have hd_mod : PadicInt.toZMod (d : ℤ_[2]) = 1 := by
        rcases hodd with ⟨m, rfl⟩
        rw [map_natCast]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        rw [h2z, zero_mul, zero_add]
      rw [map_add, map_mul, map_mul, hd_mod, one_mul, toZMod_two_eq_zero, zero_mul,
        add_zero, map_zero] at hmod
      exact hij hmod

private lemma not_four_dvd_two_of_not_isUnit_two {O : Type*} [CommRing O] [IsDomain O]
    [CharZero O] (h2 : ¬ IsUnit (2 : O)) : ¬ ((4 : O) ∣ (2 : O)) := by
  rintro ⟨m, hm⟩
  have hmul : (2 : O) * 1 = (2 : O) * (2 * m) := by linear_combination hm
  have h2ne : (2 : O) ≠ 0 := by norm_num
  have h1 : (1 : O) = 2 * m := mul_left_cancel₀ h2ne hmul
  exact h2 (isUnit_iff_exists_inv.mpr ⟨m, h1.symm⟩)

private lemma not_two_dvd_odd_of_not_isUnit_two {O : Type*} [CommRing O] [IsDomain O]
    (h2 : ¬ IsUnit (2 : O)) {d₀ : ℕ} (hodd : Odd d₀) : ¬ ((2 : O) ∣ (d₀ : O)) := by
  rintro ⟨m, hm⟩
  rcases hodd with ⟨k, rfl⟩
  push_cast at hm
  have h1 : (2 : O) * (m - (k : O)) = 1 := by linear_combination -hm
  exact h2 (isUnit_iff_exists_inv.mpr ⟨m - (k : O), h1⟩)

private lemma one_add_four_mul_pow {O : Type*} [CommRing O] (m : O) :
    ∀ n : ℕ, ∃ S : O, (1 + 4 * m) ^ n = 1 + 4 * m * ((n : O) + 4 * S)
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
      rcases one_add_four_mul_pow m n with ⟨S, hS⟩
      refine ⟨S + m * ((n : O) + 4 * S), ?_⟩
      rw [pow_succ, hS]
      push_cast
      ring

private lemma four_dvd_sub_one_mul {O : Type*} [CommRing O] {x y : O}
    (hx : (4 : O) ∣ x - 1) (hy : (4 : O) ∣ y - 1) : (4 : O) ∣ x * y - 1 := by
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  refine ⟨a + b + 4 * a * b, ?_⟩
  have hx' : x = 1 + 4 * a := eq_add_of_sub_eq' ha
  have hy' : y = 1 + 4 * b := eq_add_of_sub_eq' hb
  rw [hx', hy']
  ring

private lemma four_dvd_sub_one_pow {O : Type*} [CommRing O] {x : O}
    (hx : (4 : O) ∣ x - 1) : ∀ k : ℕ, (4 : O) ∣ x ^ k - 1
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
      rw [pow_succ]
      exact four_dvd_sub_one_mul (four_dvd_sub_one_pow hx k) hx

private lemma four_dvd_sub_one_inv {O : Type*} [CommRing O] (u : Oˣ)
    (hu : (4 : O) ∣ (u : O) - 1) : (4 : O) ∣ ((u⁻¹ : Oˣ) : O) - 1 := by
  rcases hu with ⟨a, ha⟩
  refine ⟨-(a * ((u⁻¹ : Oˣ) : O)), ?_⟩
  have hu' : (u : O) = 1 + 4 * a := eq_add_of_sub_eq' ha
  have hmul : (u : O) * ((u⁻¹ : Oˣ) : O) = 1 := u.mul_inv
  rw [hu'] at hmul
  linear_combination hmul

private lemma four_dvd_sub_one_zpow {O : Type*} [CommRing O] (u : Oˣ)
    (hu : (4 : O) ∣ (u : O) - 1) (e : ℤ) : (4 : O) ∣ ((u ^ e : Oˣ) : O) - 1 := by
  cases e with
  | ofNat k =>
    simpa using four_dvd_sub_one_pow hu k
  | negSucc k =>
    have hinv : (u ^ Int.negSucc k : Oˣ) = (u⁻¹) ^ (k + 1) := by
      rw [zpow_negSucc, inv_pow]
    rw [hinv]
    simpa using four_dvd_sub_one_pow (four_dvd_sub_one_inv u hu) (k + 1)

private lemma four_dvd_sub_one_finset_prod {O : Type*} [CommRing O] {ι : Type*}
    (s : Finset ι) (f : ι → Oˣ) (hf : ∀ i ∈ s, (4 : O) ∣ (f i : O) - 1) :
    (4 : O) ∣ ((∏ i ∈ s, f i : Oˣ) : O) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul]
    exact four_dvd_sub_one_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma level4_root_of_unity_eq_one {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (h2 : ¬ IsUnit (2 : O)) (ζ : Oˣ) (d : ℕ) (hd : 1 ≤ d)
    (h4 : (4 : O) ∣ (ζ : O) - 1) (hpow1 : ζ ^ d = 1) : ζ = 1 := by
  have h42 := not_four_dvd_two_of_not_isUnit_two h2
  have hval : (ζ : O) = 1 := by
    have hpow_val : (ζ : O) ^ d = 1 := by
      have h := congrArg (fun u : Oˣ => (u : O)) hpow1
      simpa using h
    clear hpow1
    induction d using Nat.strong_induction_on generalizing ζ with
    | h d ih =>
      rcases Nat.even_or_odd d with ⟨d', hd'⟩ | hodd_d
      · have hd'_pos : 1 ≤ d' := by omega
        have hd'_lt : d' < d := by omega
        have hsq : ((ζ : O) ^ d') ^ 2 = 1 := by
          rw [← pow_mul]
          have : d' * 2 = d := by omega
          rw [this, hpow_val]
        have hfac : ((ζ : O) ^ d' - 1) * ((ζ : O) ^ d' + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | hneg1
        · exact ih d' hd'_lt ζ hd'_pos h4 (sub_eq_zero.mp h1)
        · exfalso
          have hneg : (ζ : O) ^ d' = -1 := eq_neg_of_add_eq_zero_left hneg1
          rcases four_dvd_sub_one_pow h4 d' with ⟨m, hm⟩
          rw [hneg] at hm
          exact h42 ⟨-m, by linear_combination -hm⟩
      · rcases h4 with ⟨m, hm⟩
        have hζeq : (ζ : O) = 1 + 4 * m := eq_add_of_sub_eq' hm
        rcases one_add_four_mul_pow m d with ⟨S, hS⟩
        rw [← hζeq, hpow_val] at hS
        have hprod : (4 * m) * ((d : O) + 4 * S) = 0 := by linear_combination -hS
        rcases mul_eq_zero.mp hprod with h4m | hsum
        · rw [hζeq, h4m, add_zero]
        · exfalso
          exact not_two_dvd_odd_of_not_isUnit_two h2 hodd_d
            ⟨-2 * S, by linear_combination hsum⟩
  exact Units.ext hval

private lemma aeval_charpoly_eq_det {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (x : K) :
    Polynomial.aeval x A.charpoly =
      Matrix.det (x • (1 : Matrix (Fin n) (Fin n) K) - A.map (algebraMap R K)) := by
  have hmap : A.charpoly.map (algebraMap R K) = (A.map (algebraMap R K)).charpoly :=
    (Matrix.charpoly_map A (algebraMap R K)).symm
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Matrix.eval_charpoly, Matrix.scalar_apply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

private lemma root_pow_eq_one_of_matrix_pow_eq_one {K : Type*} [Field K] {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (hAd : A ^ d = 1) (r : K)
    (hr : A.charpoly.eval r = 0) : r ^ d = 1 := by
  rw [Matrix.eval_charpoly] at hr
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  have heig : A.mulVec v = r • v := by
    rw [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero] at hv_ker
    ext i
    have hi := congrFun hv_ker i
    simp only [Matrix.mulVec_diagonal] at hi
    simpa [Pi.smul_apply, smul_eq_mul] using hi.symm
  have hpow : ∀ t : ℕ, (A ^ t).mulVec v = (r ^ t) • v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul,
        pow_succ', mul_comm]
  have hd := hpow d
  rw [hAd, Matrix.one_mulVec] at hd
  have hsub : (r ^ d - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hd, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hv0
  · exact sub_eq_zero.mp h0
  · exact absurd hv0 hv_ne

private lemma isCoprime_X_sub_one_geom_sum {K : Type*} [Field K] [CharZero K]
    (d : ℕ) (hd : 1 ≤ d) :
    IsCoprime (Polynomial.X - 1 : Polynomial K) (∑ j ∈ Finset.range d, Polynomial.X ^ j) := by
  let q : Polynomial K := ∑ j ∈ Finset.range d, Polynomial.X ^ j
  have hq1 : q.eval (1 : K) = (d : K) := by
    simp [q, Polynomial.eval_finsetSum]
  have hdne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdvd : (Polynomial.X - 1 : Polynomial K) ∣ (q - Polynomial.C (d : K)) := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, hq1, sub_self]
  rcases hdvd with ⟨r, hr⟩
  refine ⟨-(Polynomial.C (d : K)⁻¹ * r), Polynomial.C (d : K)⁻¹, ?_⟩
  have h1 : Polynomial.C (d : K)⁻¹ * q - Polynomial.C (d : K)⁻¹ * (Polynomial.X - 1) * r = 1 := by
    have hmul : Polynomial.C (d : K)⁻¹ * (q - Polynomial.C (d : K)) =
        Polynomial.C (d : K)⁻¹ * ((Polynomial.X - 1) * r) := congrArg (Polynomial.C (d : K)⁻¹ * ·) hr
    rw [mul_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hdne, Polynomial.C_1] at hmul
    linear_combination hmul
  linear_combination h1

/-! ## Main Pillar 3 Theorem -/

/-- **Pillar 3 — Level-4 `2`-Adic Zariski Connectedness and Finite Tensor-Quotient Monodromy
Triviality over `ℤ_[2]` (Lemmas 2.1–2.2):**
(1) Unconditional Minkowski–Serre `2`-adic matrix torsion-freeness directly over `ℤ_[2]`:
    `(1 + 4 • M) ^ d = 1` (`d ≥ 1`) forces `1 + 4 • M = 1`;
(2) Every matrix `γ = 1 + 4 • M ∈ M_n(ℤ_[2])` has unit determinant over `ℤ_[2]`, inverse
    `γ⁻¹ = 1 + 4 • M'`, and every root `λ ∈ K` (`CharZero K`) of `γ.charpoly` has `(λ - 1) / 4`
    integral over `ℤ_[2]`;
(3) In any characteristic-zero domain `O` with `¬ IsUnit (2 : O)`, every root of unity in `1 + 4 O`
    equals `1`, and every character-relation lattice of `1 + 4 O` units is saturated in `ℤ^n`;
(4) Every finite-order matrix `A ∈ M_m(K)` (`A^d = 1`, `d ≥ 1`) whose characteristic polynomial
    splits with all roots in the multiplicative subgroup generated by `1 + 4 O` units equals `1`. -/
theorem pillar_3_padic_level4_connectedness_and_triviality :
    ((∀ (n d : ℕ) (M : Matrix (Fin n) (Fin n) ℤ_[2]),
       1 ≤ d →
       (1 + (4 : ℤ_[2]) • M) ^ d = 1 →
       1 + (4 : ℤ_[2]) • M = 1) ∧
     (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ_[2]),
       let γ : Matrix (Fin n) (Fin n) ℤ_[2] := 1 + (4 : ℤ_[2]) • M
       IsUnit γ.det ∧
       (∃ M' : Matrix (Fin n) (Fin n) ℤ_[2],
         γ * (1 + (4 : ℤ_[2]) • M') = 1 ∧ (1 + (4 : ℤ_[2]) • M') * γ = 1) ∧
       ∀ {K : Type u} [Field K] [CharZero K] [Algebra ℤ_[2] K] (lam : K),
         Polynomial.aeval lam γ.charpoly = 0 →
         IsIntegral ℤ_[2] ((lam - 1) / (4 : K))) ∧
     (∀ {O : Type u} [CommRing O] [IsDomain O] [CharZero O],
       ¬ IsUnit (2 : O) →
       (∀ (ζ : Oˣ) (d : ℕ), 1 ≤ d → (4 : O) ∣ ((ζ : O) - 1) → ζ ^ d = 1 → ζ = 1) ∧
       ∀ (n : ℕ) (lam : Fin n → Oˣ),
         (∀ i : Fin n, (4 : O) ∣ ((lam i : O) - 1)) →
         ∀ (m : ℤ) (a : Fin n → ℤ),
           m ≠ 0 →
           (∏ i : Fin n, (lam i) ^ (m * a i) = 1) →
           ∏ i : Fin n, (lam i) ^ (a i) = 1) ∧
     (∀ {O : Type u} {K : Type v} [CommRing O] [IsDomain O] [CharZero O]
       [Field K] [CharZero K] [Algebra O K],
       Function.Injective (algebraMap O K) →
       ¬ IsUnit (2 : O) →
       ∀ (m d : ℕ) (A : Matrix (Fin m) (Fin m) K),
         1 ≤ d →
         A ^ d = 1 →
         (∃ roots : Fin m → K,
           A.charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (roots i)) ∧
           ∀ i : Fin m, ∃ (k : ℕ) (u : Fin k → Oˣ) (e : Fin k → ℤ),
             (∀ j : Fin k, (4 : O) ∣ ((u j : O) - 1)) ∧
             roots i = ∏ j : Fin k, (algebraMap O K (u j : O)) ^ (e j)) →
         A = 1)) := by
  refine ⟨minkowski_serre_padic_matrix_torsion_free, ?_, ?_, ?_⟩
  · intro n M
    dsimp only
    let γ : Matrix (Fin n) (Fin n) ℤ_[2] := 1 + (4 : ℤ_[2]) • M
    have hdet_unit : IsUnit γ.det := by
      have hmap_γ : γ.map PadicInt.toZMod = 1 := by
        ext i j
        simp only [γ, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          map_add, map_mul]
        have h4 : PadicInt.toZMod (4 : ℤ_[2]) = 0 := by
          have : (4 : ℤ_[2]) = ((4 : ℕ) : ℤ_[2]) := rfl
          rw [this, map_natCast]
          decide
        rw [h4, zero_mul, add_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hdet_mod : PadicInt.toZMod γ.det = 1 := by
        rw [RingHom.map_det PadicInt.toZMod γ, RingHom.mapMatrix_apply, hmap_γ, Matrix.det_one]
      have hdet_ne : PadicInt.toZMod γ.det ≠ 0 := by
        rw [hdet_mod]; exact one_ne_zero
      exact IsLocalRing.notMem_maximalIdeal.mp (by
        rw [← PadicInt.ker_toZMod]
        exact hdet_ne)
    refine ⟨hdet_unit, ?_, ?_⟩
    · have hγ_unit : IsUnit γ := (Matrix.isUnit_iff_isUnit_det γ).mpr hdet_unit
      rcases hγ_unit with ⟨U, hU⟩
      let γinv : Matrix (Fin n) (Fin n) ℤ_[2] := (U⁻¹ : (Matrix (Fin n) (Fin n) ℤ_[2])ˣ)
      have hmul_r : γ * γinv = 1 := by rw [← hU]; exact U.mul_inv
      have hmul_l : γinv * γ = 1 := by rw [← hU]; exact U.inv_mul
      let M' : Matrix (Fin n) (Fin n) ℤ_[2] := -(γinv * M)
      have hinv_eq : 1 + (4 : ℤ_[2]) • M' = γinv := by
        have h1 : γinv * γ = γinv + (4 : ℤ_[2]) • (γinv * M) := by
          simp only [γ, mul_add, mul_one, Matrix.mul_smul]
        rw [hmul_l] at h1
        apply Matrix.ext
        intro i j
        have hij := congrFun (congrFun h1 i) j
        simp only [M', Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hij ⊢
        calc
          (1 : Matrix (Fin n) (Fin n) ℤ_[2]) i j + 4 * -(γinv * M) i j
            = (γinv i j + 4 * (γinv * M) i j) + 4 * -(γinv * M) i j := by rw [← hij]
          _ = γinv i j := by ring
      exact ⟨M', by rw [hinv_eq]; exact hmul_r, by rw [hinv_eq]; exact hmul_l⟩
    · intro K _ _ _ lam hroot
      have h4zero : (4 : K) ≠ 0 := by norm_num
      let μ : K := (lam - 1) / (4 : K)
      have hlam : lam = 1 + (4 : K) * μ := by
        simp only [μ]
        field_simp [h4zero]
        ring
      have hmat_eq :
          lam • (1 : Matrix (Fin n) (Fin n) K) - γ.map (algebraMap ℤ_[2] K) =
            (4 : K) • (μ • (1 : Matrix (Fin n) (Fin n) K) - M.map (algebraMap ℤ_[2] K)) := by
        ext i j
        simp only [γ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
          Matrix.add_apply, smul_eq_mul, map_add, map_mul, map_ofNat]
        rw [hlam]
        by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      have hdet0 : Matrix.det (lam • (1 : Matrix (Fin n) (Fin n) K) -
          γ.map (algebraMap ℤ_[2] K)) = 0 := by
        rw [← aeval_charpoly_eq_det γ lam, hroot]
      rw [hmat_eq, Matrix.det_smul, Fintype.card_fin] at hdet0
      have h4pow : (4 : K) ^ n ≠ 0 := pow_ne_zero n h4zero
      have hMdet0 : Matrix.det (μ • (1 : Matrix (Fin n) (Fin n) K) -
          M.map (algebraMap ℤ_[2] K)) = 0 := (mul_eq_zero.mp hdet0).resolve_left h4pow
      have hMroot : Polynomial.aeval μ M.charpoly = 0 := by
        rw [aeval_charpoly_eq_det, hMdet0]
      exact ⟨M.charpoly, M.charpoly_monic, hMroot⟩
  · intro O _ _ _ h2
    refine ⟨fun ζ d hd h4 hpow1 => level4_root_of_unity_eq_one h2 ζ d hd h4 hpow1, ?_⟩
    intro n lam hlam m a hm hprod
    let x : Oˣ := ∏ i : Fin n, (lam i) ^ (a i)
    have hx4 : (4 : O) ∣ (x : O) - 1 :=
      four_dvd_sub_one_finset_prod Finset.univ (fun i => (lam i) ^ (a i))
        (fun i _ => four_dvd_sub_one_zpow (lam i) (hlam i) (a i))
    have hxm : x ^ m = 1 := by
      simp only [x]
      rw [← Finset.prod_zpow]
      convert hprod using 2
      rw [← zpow_mul, mul_comm]
    have hnat_pow : x ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with hpos | hneg
      · have : x ^ (m.natAbs : ℤ) = 1 := by rw [← hpos]; exact hxm
        simpa [zpow_natCast] using this
      · have : x ^ (-(m.natAbs : ℤ)) = 1 := by rw [← hneg]; exact hxm
        rw [zpow_neg, inv_eq_one, zpow_natCast] at this
        exact this
    have hm_pos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
    exact level4_root_of_unity_eq_one h2 x m.natAbs hm_pos hx4 hnat_pow
  · intro O K _ _ _ _ _ _ hinj h2 m d A hd hAd hsplit
    rcases hsplit with ⟨roots, hchar, hroots⟩
    have hall_one : ∀ i : Fin m, roots i = 1 := by
      intro i
      rcases hroots i with ⟨k, u, e, hu, hri⟩
      let v : Oˣ := ∏ j : Fin k, (u j) ^ (e j)
      have hv4 : (4 : O) ∣ (v : O) - 1 :=
        four_dvd_sub_one_finset_prod Finset.univ (fun j => (u j) ^ (e j))
          (fun j _ => four_dvd_sub_one_zpow (u j) (hu j) (e j))
      have hri_eq : roots i = algebraMap O K (v : O) := by
        rw [hri]
        have hv_val : (v : O) = ∏ j : Fin k, ((u j ^ e j : Oˣ) : O) := by
          simp [v]
        rw [hv_val, map_prod]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hu_map : algebraMap O K ((u j ^ e j : Oˣ) : O) =
            (algebraMap O K (u j : O)) ^ (e j) := by
          cases hj : e j with
          | ofNat t =>
            simp [zpow_natCast]
          | negSucc t =>
            rw [zpow_negSucc, zpow_negSucc]
            apply eq_inv_of_mul_eq_one_right
            rw [← map_pow, ← Units.val_pow_eq_pow_val, ← map_mul, Units.mul_inv, map_one]
        exact hu_map.symm
      have heval0 : A.charpoly.eval (roots i) = 0 := by
        rw [hchar, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hr_pow1 : (roots i) ^ d = 1 :=
        root_pow_eq_one_of_matrix_pow_eq_one A hAd (roots i) heval0
      have hv_pow1 : v ^ d = 1 := by
        apply Units.ext
        apply hinj
        rw [Units.val_pow_eq_pow_val, map_pow, ← hri_eq, hr_pow1, Units.val_one, map_one]
      have hv1 : v = 1 := level4_root_of_unity_eq_one h2 v d hd hv4 hv_pow1
      rw [hri_eq, hv1, Units.val_one, map_one]
    have hchar_pow : A.charpoly = (Polynomial.X - 1 : Polynomial K) ^ m := by
      rw [hchar]
      simp_rw [hall_one, Polynomial.C_1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnilp : (A - 1) ^ m = 0 := by
      have hch := Matrix.aeval_self_charpoly A
      rw [hchar_pow, map_pow, map_sub, Polynomial.aeval_X, map_one] at hch
      exact hch
    let q : Polynomial K := ∑ j ∈ Finset.range d, Polynomial.X ^ j
    have hcop : IsCoprime ((Polynomial.X - 1 : Polynomial K) ^ m) q :=
      (isCoprime_X_sub_one_geom_sum d hd).pow_left
    rcases hcop with ⟨a, b, hab⟩
    have hbez : a * (Polynomial.X - 1) * (Polynomial.X - 1) ^ m +
        b * (Polynomial.X ^ d - 1) = Polynomial.X - 1 := by
      have hgeom : (Polynomial.X - 1 : Polynomial K) * q = Polynomial.X ^ d - 1 := by
        simpa [q, mul_comm] using geom_sum_mul (Polynomial.X : Polynomial K) d
      calc
        a * (Polynomial.X - 1) * (Polynomial.X - 1) ^ m + b * (Polynomial.X ^ d - 1)
          = (a * (Polynomial.X - 1) ^ m + b * q) * (Polynomial.X - 1) := by
              rw [← hgeom]; ring
        _ = 1 * (Polynomial.X - 1) := by rw [hab]
        _ = Polynomial.X - 1 := one_mul _
    have hev := congrArg (Polynomial.aeval A) hbez
    simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_one] at hev
    rw [hnilp, mul_zero, hAd, sub_self, mul_zero, add_zero] at hev
    exact sub_eq_zero.mp hev.symm

end AbelianPeriodCore
