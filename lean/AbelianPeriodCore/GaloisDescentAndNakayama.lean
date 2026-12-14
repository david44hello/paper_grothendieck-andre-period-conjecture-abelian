-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pillar 2: Galois Descent of Homogeneous Ideals, Cocharacter Map `Φ₀`, Diagonalizable Torus Cut-Out, and Local-Ring Nakayama Ideal Generation

Unconditional pure-Mathlib proofs of Pillar 2 (Theorem 3.1 & Proposition 3.2,
TeX lines 480–530).
-/

public section

namespace AbelianPeriodCore

universe u v

open scoped BigOperators Matrix

/-! ### 2a. Galois Descent of `Aut(K/F)`-Stable Subspaces -/

private lemma exists_rational_vec_of_galois_stable
    {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] {N : ℕ}
    (hfix : ∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ q : F, algebraMap F K q = x)
    (W : Submodule K (Fin N → K))
    (hW : ∀ (σ : K ≃ₐ[F] K) (v : Fin N → K), v ∈ W → (fun i => σ (v i)) ∈ W)
    (hne : W ≠ ⊥) :
    ∃ (i₀ : Fin N) (v₀ : Fin N → F),
      v₀ i₀ = 1 ∧ (fun i => algebraMap F K (v₀ i)) ∈ W := by
  classical
  have hex : ∃ n : ℕ, ∃ v : Fin N → K, v ∈ W ∧ v ≠ 0 ∧
      (Finset.univ.filter fun i => v i ≠ 0).card = n := by
    have : ∃ v : Fin N → K, v ∈ W ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne ((Submodule.eq_bot_iff W).2 h)
    rcases this with ⟨v, hvW, hv0⟩
    exact ⟨_, v, hvW, hv0, rfl⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨v, hvW, hv0, hvcard⟩
  have hmin : ∀ w : Fin N → K, w ∈ W → w ≠ 0 →
      m ≤ (Finset.univ.filter fun i => w i ≠ 0).card :=
    fun w hwW hw0 => Nat.find_min' hex ⟨w, hwW, hw0, rfl⟩
  have hne_i : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  rcases hne_i with ⟨i₀, hi₀⟩
  let w : Fin N → K := (v i₀)⁻¹ • v
  have hwW : w ∈ W := W.smul_mem _ hvW
  have hwi₀ : w i₀ = 1 := by simp [w, inv_mul_cancel₀ hi₀]
  have hsupp_w : (Finset.univ.filter fun i => w i ≠ 0) =
      (Finset.univ.filter fun i => v i ≠ 0) := by
    ext i
    simp [w, inv_ne_zero hi₀]
  have hfixed : ∀ (σ : K ≃ₐ[F] K) (i : Fin N), σ (w i) = w i := by
    intro σ
    let u : Fin N → K := fun i => w i - σ (w i)
    have huW : u ∈ W := W.sub_mem hwW (hW σ w hwW)
    have hui₀ : u i₀ = 0 := by simp [u, hwi₀]
    have hsub : (Finset.univ.filter fun i => u i ≠ 0) ⊂
        (Finset.univ.filter fun i => v i ≠ 0) := by
      rw [← hsupp_w, Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro h0
        apply hi
        simp [u, h0]
      · intro heq
        have hmem : i₀ ∈ Finset.univ.filter fun i => w i ≠ 0 := by
          simp [hwi₀]
        rw [← heq] at hmem
        simp [hui₀] at hmem
    have hu0 : u = 0 := by
      by_contra hne_u
      have hle := hmin u huW hne_u
      have hlt : (Finset.univ.filter fun i => u i ≠ 0).card < m := by
        dsimp only [m]
        rw [← hvcard]
        exact Finset.card_lt_card hsub
      omega
    intro i
    have hi := congrFun hu0 i
    simp only [u, Pi.zero_apply, sub_eq_zero] at hi
    exact hi.symm
  have hrat : ∀ i : Fin N, ∃ q : F, algebraMap F K q = w i :=
    fun i => hfix (w i) (fun σ => hfixed σ i)
  choose v₀ hv₀ using hrat
  refine ⟨i₀, v₀, ?_, ?_⟩
  · apply (algebraMap F K).injective
    rw [hv₀ i₀, hwi₀, map_one]
  · convert hwW using 1
    funext i
    exact hv₀ i

private lemma galois_descent_aux
    {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] {N : ℕ}
    (hfix : ∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ q : F, algebraMap F K q = x) :
    ∀ (d : ℕ) (W : Submodule K (Fin N → K)),
      Module.finrank K W = d →
      (∀ (σ : K ≃ₐ[F] K) (v : Fin N → K), v ∈ W → (fun i => σ (v i)) ∈ W) →
      ∃ W₀ : Submodule F (Fin N → F),
        W = Submodule.span K
          ((fun v : Fin N → F => fun i => algebraMap F K (v i)) '' (W₀ : Set (Fin N → F))) := by
  intro d
  induction d with
  | zero =>
    intro W hd _
    have hbot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have h1 : 1 ≤ Module.finrank K W := by
        have hle : Module.finrank K (K ∙ (⟨x, hx⟩ : W)) ≤ Module.finrank K W :=
          Submodule.finrank_le _
        have hne_x : (⟨x, hx⟩ : W) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
        rw [finrank_span_singleton hne_x] at hle
        exact hle
      omega
    refine ⟨⊥, ?_⟩
    rw [hbot]
    symm
    rw [Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    rw [(Submodule.mem_bot F).1 hv]
    ext i
    simp
  | succ d ih =>
    intro W hd hW
    have hne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      omega
    rcases exists_rational_vec_of_galois_stable hfix W hW hne with ⟨i₀, v₀, hv₀i, hv₀W⟩
    let w : Fin N → K := fun i => algebraMap F K (v₀ i)
    let W' : Submodule K (Fin N → K) := W ⊓ LinearMap.ker (LinearMap.proj i₀)
    have hW'_gal : ∀ (σ : K ≃ₐ[F] K) (v : Fin N → K), v ∈ W' → (fun i => σ (v i)) ∈ W' := by
      intro σ v hv
      refine ⟨hW σ v hv.1, ?_⟩
      have hv0 : v i₀ = 0 := hv.2
      change σ (v i₀) = 0
      rw [hv0, map_zero]
    have hsplit : W = (K ∙ w) ⊔ W' := by
      apply le_antisymm
      · intro u hu
        have hdecomp : u = u i₀ • w + (u - u i₀ • w) := by simp
        rw [hdecomp]
        refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)) ?_
        refine ⟨W.sub_mem hu (W.smul_mem _ hv₀W), ?_⟩
        simp [w, hv₀i]
      · refine sup_le ?_ inf_le_left
        rw [Submodule.span_singleton_le_iff_mem]
        exact hv₀W
    have hdisj : (K ∙ w) ⊓ W' = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rcases Submodule.mem_span_singleton.1 hu.1 with ⟨c, rfl⟩
      have h0 : (c • w) i₀ = 0 := hu.2.2
      simp only [Pi.smul_apply, smul_eq_mul, w, hv₀i, map_one, mul_one] at h0
      simp [h0]
    have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w) W'
    rw [← hsplit, hd, hdisj, finrank_bot, add_zero] at hdim_add
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congrFun h0 i₀
      simp [w, hv₀i] at this
    have hdim_w : Module.finrank K (K ∙ w) = 1 := finrank_span_singleton hw_ne
    have hdim_W' : Module.finrank K W' = d := by omega
    rcases ih W' hdim_W' hW'_gal with ⟨W₀', hW₀'⟩
    refine ⟨(F ∙ v₀) ⊔ W₀', ?_⟩
    rw [hsplit, hW₀']
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨v₀, Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₀), rfl⟩
      · refine Submodule.span_mono ?_
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u, Submodule.mem_sup_right hu, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      rcases Submodule.mem_sup.1 hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rcases Submodule.mem_span_singleton.1 hu1 with ⟨c, rfl⟩
      have hadd : (fun i => algebraMap F K ((c • v₀ + u2) i)) =
          (algebraMap F K c) • w + (fun i => algebraMap F K (u2 i)) := by
        ext i; simp [w, Algebra.smul_def]
      change (fun i => algebraMap F K ((c • v₀ + u2) i)) ∈ _
      rw [hadd]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
        (Submodule.subset_span ⟨u2, hu2, rfl⟩)

/-! ### 2b. Cocharacter Degree-`≤ r` Multiplication Map `Φ₀` -/

private lemma totalDegree_matrix_mul_le {n r : ℕ} {d₁ d₂ : ℕ}
    (A B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ))
    (hA : ∀ i j, MvPolynomial.totalDegree (A i j) ≤ d₁)
    (hB : ∀ i j, MvPolynomial.totalDegree (B i j) ≤ d₂) :
    ∀ i j, MvPolynomial.totalDegree ((A * B) i j) ≤ d₁ + d₂ := by
  intro i j
  rw [Matrix.mul_apply]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun k _ => ?_
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hA i k) (hB k j))

private lemma list_prod_map_eval {n r : ℕ}
    (L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)))
    (x : Fin r → ℂ) :
    L.prod.map (MvPolynomial.eval x) = (L.map (fun M => M.map (MvPolynomial.eval x))).prod := by
  induction L with
  | nil =>
    ext i j
    simp [Matrix.one_apply]
  | cons M Ms ih =>
    simp only [List.prod_cons, List.map_cons]
    rw [← ih]
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

private lemma totalDegree_list_prod_le {n r : ℕ}
    (L : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ)))
    (hL : ∀ M ∈ L, ∀ i j, MvPolynomial.totalDegree (M i j) ≤ 1) :
    ∀ i j, MvPolynomial.totalDegree (L.prod i j) ≤ L.length := by
  induction L with
  | nil =>
    intro i j
    simp only [List.prod_nil, List.length_nil]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | cons M Ms ih =>
    intro i j
    simp only [List.prod_cons, List.length_cons]
    have hM := hL M List.mem_cons_self
    have hMs := ih (fun N hN => hL N (List.mem_cons_of_mem M hN))
    have h := totalDegree_matrix_mul_le M Ms.prod hM hMs i j
    omega

/-! ### 2c. Diagonalizable Torus Cut-Out -/

private lemma totalDegree_prod_X_pow_le {n : ℕ}
    (f : Fin n → ℕ) :
    MvPolynomial.totalDegree
      (∏ i : Fin n, (MvPolynomial.X (i, i) : MvPolynomial (Fin n × Fin n) ℂ) ^ (f i)) ≤
      ∑ i : Fin n, f i := by
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
  simp [MvPolynomial.totalDegree_X]

/-! ### 2d. Local-Ring Nakayama Generation (Proposition 3.2(2)) -/

private lemma local_ring_nakayama_ideal_eq
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I J : Ideal R)
    (hIJ : I ≤ J)
    (hJ : J ≤ I ⊔ (IsLocalRing.maximalIdeal R * J)) :
    I = J := by
  apply le_antisymm hIJ
  have hfg : J.FG := IsNoetherian.noetherian J
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  rw [← smul_eq_mul] at hJ
  exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hjac hJ

private lemma local_hom_surjective_of_cotangent_surj
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Module.Finite R S]
    (hloc : IsLocalHom (algebraMap R S))
    (hres : ∀ y : S, ∃ x : R, y - algebraMap R S x ∈ IsLocalRing.maximalIdeal S)
    (hcot : IsLocalRing.maximalIdeal S ≤
      Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ⊔
        (IsLocalRing.maximalIdeal S) ^ 2) :
    Function.Surjective (algebraMap R S) := by
  -- Step 1: Nakayama in S shows Ideal.map f m_R = m_S
  have hmap_le : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤
      IsLocalRing.maximalIdeal S := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    intro hunit
    exact (IsLocalRing.mem_maximalIdeal x).1 hx (hloc.map_nonunit x hunit)
  have hm_eq : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S := by
    apply local_ring_nakayama_ideal_eq _ _ hmap_le
    simpa [sq] using hcot
  -- Step 2: Nakayama in S as a finite R-module shows range (algebraMap R S) = ⊤
  let N : Submodule R S := LinearMap.range (Algebra.linearMap R S)
  have htop_le : (⊤ : Submodule R S) ≤ N ⊔ (IsLocalRing.maximalIdeal R • (⊤ : Submodule R S)) := by
    intro y _
    rcases hres y with ⟨x, hxy⟩
    rw [← hm_eq] at hxy
    have hsmul : y - algebraMap R S x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R S) := by
      have hset : (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) : Set S) ⊆
          ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R S) : Submodule R S) : Set S) := by
        intro z hz
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun s a _ ha => ?_) hz
        · rintro _ ⟨r, hr, rfl⟩
          have h1 : algebraMap R S r = r • (1 : S) := by rw [Algebra.smul_def, mul_one]
          rw [h1]
          exact Submodule.smul_mem_smul hr Submodule.mem_top
        · -- s • a for s ∈ S, a ∈ m_R • ⊤
          refine Submodule.smul_induction_on ha ?_ ?_
          · intro r hr t _
            have hcomm : s * (r • t) = r • (s * t) := by
              rw [Algebra.smul_def, Algebra.smul_def]; ring
            simpa [smul_eq_mul, hcomm] using Submodule.smul_mem_smul hr (Submodule.mem_top : s * t ∈ ⊤)
          · intro a1 a2 h1 h2
            simpa [smul_eq_mul, mul_add] using Submodule.add_mem _ h1 h2
      exact hset hxy
    have hdecomp : y = algebraMap R S x + (y - algebraMap R S x) := by ring
    rw [hdecomp]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hsmul
  have hfg_top : (⊤ : Submodule R S).FG := Module.Finite.fg_top
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have htop_eq : (⊤ : Submodule R S) ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hfg_top hjac htop_le
  intro y
  exact htop_eq Submodule.mem_top

/-- **Pillar 2 Combined Theorem (Theorem 3.1 & Proposition 3.2, TeX lines 480–530).** -/
theorem pillar_2_galois_descent_cocharacter_torus_and_nakayama :
    (∀ {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K] (N : ℕ),
      (∀ x : K, (∀ σ : K ≃ₐ[F] K, σ x = x) → ∃ q : F, algebraMap F K q = x) →
      ∀ (W : Submodule K (Fin N → K)),
        (∀ (σ : K ≃ₐ[F] K) (v : Fin N → K), v ∈ W → (fun i => σ (v i)) ∈ W) →
        ∃ W₀ : Submodule F (Fin N → F),
          W = Submodule.span K
            ((fun v : Fin N → F => fun i => algebraMap F K (v i)) '' (W₀ : Set (Fin N → F)))) ∧
    (∀ (n r : ℕ) (P : Fin r → Matrix (Fin n) (Fin n) ℂ),
      let factor : Fin r → Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ) :=
        fun k =>
          (1 - P k).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ) +
            (MvPolynomial.X k : MvPolynomial (Fin r) ℂ) •
              (P k).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ)
      let Φ₀ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ) :=
        (List.ofFn factor).prod
      Φ₀.map (MvPolynomial.eval (fun _ : Fin r => (1 : ℂ))) = 1 ∧
      ∀ i j : Fin n, MvPolynomial.totalDegree (Φ₀ i j) ≤ r) ∧
    (∀ (n m D : ℕ) (a : Fin m → Fin n → ℤ),
      (∀ k : Fin m, ∑ i : Fin n, (a k i).natAbs ≤ D) →
      ∃ S : Finset (MvPolynomial (Fin n × Fin n) ℂ),
        (∀ P ∈ S, MvPolynomial.totalDegree P ≤ max 1 D) ∧
        ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det →
          ((∀ P ∈ S, MvPolynomial.eval (fun p => M p.1 p.2) P = 0) ↔
            ((∀ i j : Fin n, i ≠ j → M i j = 0) ∧
             ∀ k : Fin m, ∏ i : Fin n, (M i i) ^ (a k i) = 1))) ∧
    ((∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
        (I J : Ideal R),
        I ≤ J → J ≤ I ⊔ (IsLocalRing.maximalIdeal R * J) → I = J) ∧
     (∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S]
        [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
        [Algebra R S] [Module.Finite R S],
        IsLocalHom (algebraMap R S) →
        (∀ y : S, ∃ x : R, y - algebraMap R S x ∈ IsLocalRing.maximalIdeal S) →
        IsLocalRing.maximalIdeal S ≤
          Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ⊔
            (IsLocalRing.maximalIdeal S) ^ 2 →
        Function.Surjective (algebraMap R S))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F K _ _ _ N hfix W hW
    exact galois_descent_aux hfix (Module.finrank K W) W rfl hW
  · intro n r P
    dsimp only
    let factor : Fin r → Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) ℂ) :=
      fun k =>
        (1 - P k).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ) +
          (MvPolynomial.X k : MvPolynomial (Fin r) ℂ) •
            (P k).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ)
    refine ⟨?_, ?_⟩
    · rw [list_prod_map_eval]
      have hall : ∀ M ∈ (List.ofFn factor).map (fun M => M.map (MvPolynomial.eval (fun _ : Fin r => (1 : ℂ)))),
          M = 1 := by
        intro M hM
        rcases List.mem_map.1 hM with ⟨N, hN, rfl⟩
        rcases List.mem_ofFn.1 hN with ⟨k, rfl⟩
        ext i j
        simp [factor]
      have hprod_one : ∀ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ M ∈ L, M = 1) → L.prod = 1 := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons M Ms ih =>
          intro h
          rw [List.prod_cons, h M List.mem_cons_self, one_mul]
          exact ih (fun N hN => h N (List.mem_cons_of_mem M hN))
      exact hprod_one _ hall
    · intro i j
      have hdeg := totalDegree_list_prod_le (List.ofFn factor) (by
        intro M hM a b
        rcases List.mem_ofFn.1 hM with ⟨k, rfl⟩
        simp only [factor, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]) i j
      simpa [List.length_ofFn] using hdeg
  · intro n m D a ha
    classical
    let offDiag : Finset (MvPolynomial (Fin n × Fin n) ℂ) :=
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).image
        (fun p => (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) ℂ))
    let posPoly : Fin m → MvPolynomial (Fin n × Fin n) ℂ := fun k =>
      ∏ i : Fin n, (MvPolynomial.X (i, i) : MvPolynomial (Fin n × Fin n) ℂ) ^
        (if 0 ≤ a k i then (a k i).natAbs else 0)
    let negPoly : Fin m → MvPolynomial (Fin n × Fin n) ℂ := fun k =>
      ∏ i : Fin n, (MvPolynomial.X (i, i) : MvPolynomial (Fin n × Fin n) ℂ) ^
        (if a k i < 0 then (a k i).natAbs else 0)
    let relPolys : Finset (MvPolynomial (Fin n × Fin n) ℂ) :=
      (Finset.univ : Finset (Fin m)).image (fun k => posPoly k - negPoly k)
    refine ⟨offDiag ∪ relPolys, ?_, ?_⟩
    · intro P hP
      rcases Finset.mem_union.1 hP with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨p, _, rfl⟩
        rw [MvPolynomial.totalDegree_X]
        exact le_max_left 1 D
      · rcases Finset.mem_image.1 h2 with ⟨k, _, rfl⟩
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_prod_X_pow_le _) (le_trans ?_ (le_trans (ha k) (le_max_right 1 D)))
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> omega
        · refine le_trans (totalDegree_prod_X_pow_le _) (le_trans ?_ (le_trans (ha k) (le_max_right 1 D)))
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> omega
    · intro M hdet
      have hdiag_nz : (∀ i j : Fin n, i ≠ j → M i j = 0) → ∀ i : Fin n, M i i ≠ 0 := by
        intro hdiag i hi
        have hM_diag : M = Matrix.diagonal (fun j => M j j) := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp
          · simp [Matrix.diagonal, hab, hdiag a b hab]
        have hdet0 : M.det = 0 := by
          rw [hM_diag, Matrix.det_diagonal]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hi
        exact hdet.ne_zero hdet0
      have hrel_equiv : ∀ (hdiag : ∀ i j : Fin n, i ≠ j → M i j = 0) (k : Fin m),
          MvPolynomial.eval (fun p => M p.1 p.2) (posPoly k - negPoly k) = 0 ↔
            ∏ i : Fin n, (M i i) ^ (a k i) = 1 := by
        intro hdiag k
        have hnz := hdiag_nz hdiag
        simp only [posPoly, negPoly, map_sub, map_prod, map_pow, MvPolynomial.eval_X, sub_eq_zero]
        have hpos_ne : ∏ i : Fin n, (M i i) ^ (if a k i < 0 then (a k i).natAbs else 0) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hnz i)
        have hdiv :
            (∏ i : Fin n, (M i i) ^ (if 0 ≤ a k i then (a k i).natAbs else 0)) /
              (∏ i : Fin n, (M i i) ^ (if a k i < 0 then (a k i).natAbs else 0)) =
              ∏ i : Fin n, (M i i) ^ (a k i) := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h0 : 0 ≤ a k i
          · have hnot : ¬ a k i < 0 := not_lt.2 h0
            rw [ite_eq_left h0, ite_eq_right hnot, pow_zero, div_one]
            have ha_eq : (a k i) = ((a k i).natAbs : ℤ) := (Int.natAbs_of_nonneg h0).symm
            conv_rhs => rw [ha_eq]
            exact (zpow_natCast (M i i) (a k i).natAbs).symm
          · have hlt : a k i < 0 := not_le.1 h0
            rw [ite_eq_right h0, ite_eq_left hlt, pow_zero]
            have ha_eq : (a k i) = -((a k i).natAbs : ℤ) := by
              have := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)
              omega
            conv_rhs => rw [ha_eq]
            rw [zpow_neg, zpow_natCast, one_div]
        constructor
        · intro heq
          rw [← hdiv, heq, div_self hpos_ne]
        · intro heq
          rw [← hdiv, div_eq_one_iff_eq hpos_ne] at heq
          exact heq
      constructor
      · intro hall
        have hdiag : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
          intro i j hij
          have hmem : (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) ℂ) ∈ offDiag ∪ relPolys :=
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, rfl⟩)
          simpa using hall _ hmem
        refine ⟨hdiag, fun k => ?_⟩
        have hmem : posPoly k - negPoly k ∈ offDiag ∪ relPolys :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩)
        exact (hrel_equiv hdiag k).1 (hall _ hmem)
      · rintro ⟨hdiag, hrel⟩ P hP
        rcases Finset.mem_union.1 hP with h1 | h2
        · rcases Finset.mem_image.1 h1 with ⟨p, hp, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simpa using hdiag p.1 p.2 hp
        · rcases Finset.mem_image.1 h2 with ⟨k, _, rfl⟩
          exact (hrel_equiv hdiag k).2 (hrel k)
  · intro R _ _ _ I J hIJ hJ
    exact local_ring_nakayama_ideal_eq I J hIJ hJ
  · intro R S _ _ _ _ _ _ _ _ hloc hres hcot
    exact local_hom_surjective_of_cotangent_surj hloc hres hcot

end AbelianPeriodCore
