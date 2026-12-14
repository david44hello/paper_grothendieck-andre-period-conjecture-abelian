/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core
public import AbelianGPC.Defs.Inputs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Level-4 Scalar/Tensor Cores, Bézout Bounds, Conormal Projection, and Projectors

Proofs of the unconditional scalar/tensor/algebraic cores and conditional model deductions:
- `lem_2_1_level4_no_nontrivial_roots_of_unity`, `lem_2_1_level4_eigenvalue_shift`,
  `lem_2_2_level4_finite_tensor_eigenvalue_one`
- `thm_3_1_bezout_bound_arithmetic`, `thm_3_1_bezout_degree_bound`
- `prop_3_2_conormal_projection_core`
- `thm_3_3_gram_projector_spec`, `thm_3_3_common_centralizer_eq_G`
- `thm_3_4_semidirect_commutator_rigidity`, `thm_3_4_orbit_extraction`
-/

namespace AbelianGPC

private lemma one_add_four_mul_pow {R : Type*} [CommRing R] (m : R) :
    ∀ n : ℕ, ∃ S : R, (1 + 4 * m) ^ n = 1 + 4 * m * ((n : R) + 4 * S)
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
      rcases one_add_four_mul_pow m n with ⟨S, hS⟩
      refine ⟨S + m * ((n : R) + 4 * S), ?_⟩
      rw [pow_succ, hS]
      push_cast
      ring

theorem lem_2_1_level4_no_nontrivial_roots_of_unity_proved {R : Type*} [CommRing R] [IsDomain R]
    (h42 : ¬ ((4 : R) ∣ (2 : R)))
    (hodd : ∀ d₀ : ℕ, Odd d₀ → ¬ ((2 : R) ∣ (d₀ : R))) :
    (∀ x y : R, IsLevelFourElement x → IsLevelFourElement y → IsLevelFourElement (x * y)) ∧
    (∀ (x : R) (k : ℕ), IsLevelFourElement x → IsLevelFourElement (x ^ k)) ∧
    (∀ u : Rˣ, IsLevelFourElement (u : R) → IsLevelFourElement ((u⁻¹ : Rˣ) : R)) ∧
    (∀ (ζ : R) (d : ℕ), 0 < d → IsLevelFourElement ζ → ζ ^ d = 1 → ζ = 1) := by
  have hmul : ∀ x y : R, IsLevelFourElement x → IsLevelFourElement y → IsLevelFourElement (x * y) := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b + 4 * a * b, by ring⟩
  have hpow : ∀ (x : R) (k : ℕ), IsLevelFourElement x → IsLevelFourElement (x ^ k) := by
    intro x k hx
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rw [pow_succ]
      exact hmul _ _ ih hx
  have hinv : ∀ u : Rˣ, IsLevelFourElement (u : R) → IsLevelFourElement ((u⁻¹ : Rˣ) : R) := by
    rintro u ⟨m, hm⟩
    refine ⟨-(m * ((u⁻¹ : Rˣ) : R)), ?_⟩
    have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    rw [hm] at hu
    linear_combination hu
  refine ⟨hmul, hpow, hinv, ?_⟩
  intro ζ d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hζ hpow1
    rcases Nat.even_or_odd d with ⟨d', hd'⟩ | hodd_d
    · have hd'_pos : 0 < d' := by omega
      have hd'_lt : d' < d := by omega
      have hsq : (ζ ^ d') ^ 2 = 1 := by
        rw [← pow_mul]
        have : d' * 2 = d := by omega
        rw [this, hpow1]
      have hfac : (ζ ^ d' - 1) * (ζ ^ d' + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | hneg1
      · exact ih d' hd'_lt hd'_pos hζ (sub_eq_zero.mp h1)
      · have hval : ζ ^ d' = -1 := eq_neg_of_add_eq_zero_left hneg1
        rcases hpow ζ d' hζ with ⟨m, hm⟩
        rw [hval] at hm
        exfalso
        apply h42
        refine ⟨-m, ?_⟩
        linear_combination -hm
    · rcases hζ with ⟨m, rfl⟩
      rcases one_add_four_mul_pow m d with ⟨S, hS⟩
      rw [hpow1] at hS
      have hprod : (4 * m) * ((d : R) + 4 * S) = 0 := by linear_combination -hS
      rcases mul_eq_zero.mp hprod with h4m | hsum
      · rw [h4m, add_zero]
      · exfalso
        apply hodd d hodd_d
        refine ⟨-2 * S, ?_⟩
        linear_combination hsum

theorem lem_2_1_level4_eigenvalue_shift_proved {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [CharZero K]
    (A M : Matrix n n K) (hA : A = 1 + (4 : K) • M)
    (v : n → K) (lam : K) (heig : A.mulVec v = lam • v) :
    M.mulVec v = ((lam - 1) / 4) • v := by
  rw [hA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at heig
  ext i
  have hi := congr_fun heig i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have h4 : (4 : K) ≠ 0 := by norm_num
  field_simp [h4]
  linear_combination hi

theorem lem_2_2_level4_finite_tensor_eigenvalue_one_proved {R : Type*} [CommRing R] [IsDomain R]
    (h42 : ¬ ((4 : R) ∣ (2 : R)))
    (hodd : ∀ d₀ : ℕ, Odd d₀ → ¬ ((2 : R) ∣ (d₀ : R)))
    {a b : ℕ} (f : Fin a → R) (g : Fin b → Rˣ)
    (hf : ∀ i, IsLevelFourElement (f i))
    (hg : ∀ j, IsLevelFourElement (g j : R))
    {d : ℕ} (hd : 0 < d)
    (hfin : ((∏ i : Fin a, f i) * (∏ j : Fin b, ((g j)⁻¹ : Rˣ).val)) ^ d = 1) :
    (∏ i : Fin a, f i) * (∏ j : Fin b, ((g j)⁻¹ : Rˣ).val) = 1 := by
  have ⟨hmul, _, hinv, hroot⟩ := lem_2_1_level4_no_nontrivial_roots_of_unity_proved h42 hodd
  have h1 : IsLevelFourElement (∏ i : Fin a, f i) := by
    refine Finset.prod_induction f IsLevelFourElement (fun _ _ ha hb => hmul _ _ ha hb)
      ⟨0, by simp⟩ (fun i _ => hf i)
  have h2 : IsLevelFourElement (∏ j : Fin b, ((g j)⁻¹ : Rˣ).val) := by
    refine Finset.prod_induction (fun j => ((g j)⁻¹ : Rˣ).val) IsLevelFourElement
      (fun _ _ ha hb => hmul _ _ ha hb) ⟨0, by simp⟩ (fun j _ => hinv (g j) (hg j))
  exact hroot _ d hd (hmul _ _ h1 h2) hfin

theorem thm_3_1_bezout_bound_arithmetic_proved {n dG r e δ : ℕ}
    (hn : 2 ≤ n) (_hdG_pos : 1 ≤ dG) (hdG_le : dG ≤ n ^ 2)
    (hr : r ≤ dG) (he : 1 ≤ e) (hbez : e * δ ≤ r ^ dG) :
    δ ≤ dG ^ dG ∧ dG ^ dG ≤ bezoutBound n := by
  have hδ_le_ed : δ ≤ e * δ := Nat.le_mul_of_pos_left δ he
  have hr_pow : r ^ dG ≤ dG ^ dG := Nat.pow_le_pow_left hr dG
  have h1 : δ ≤ dG ^ dG := le_trans hδ_le_ed (le_trans hbez hr_pow)
  have h2 : dG ^ dG ≤ (n ^ 2) ^ dG := Nat.pow_le_pow_left hdG_le dG
  have h3 : (n ^ 2) ^ dG ≤ (n ^ 2) ^ (n ^ 2) :=
    Nat.pow_le_pow_right (by positivity) hdG_le
  have h4 : (n ^ 2) ^ (n ^ 2) = bezoutBound n := by
    unfold bezoutBound
    rw [← pow_mul]
  exact ⟨h1, le_trans h2 (h4 ▸ h3)⟩

theorem prop_3_2_conormal_projection_core_proved {K V W : Type*} [Field K]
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
      Submodule.span K S = conormalSubmodule T) := by
  constructor
  · intro v hv L hinj α hαT hαv
    refine ⟨?_, fun t ht => hαT t ht, hαv⟩
    rintro ⟨t, ht, hLt⟩
    have h0 : L (t + (-1 : K) • v) = 0 := by
      rw [map_add, map_smul, hLt, neg_one_smul, add_neg_cancel]
    have htv : t + (-1 : K) • v = 0 := hinj t ht (-1) h0
    have hv_eq : v = t := by
      rw [neg_one_smul] at htv
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using htv)).symm
    exact hv (hv_eq ▸ ht)
  · intro S hS_van hS_sep
    set U : Submodule K (V →ₗ[K] K) := Submodule.span K S
    have hU_le : U ≤ conormalSubmodule T := Submodule.span_le.mpr hS_van
    apply Submodule.eq_of_le_of_finrank_le hU_le
    let liftMap : conormalSubmodule T →ₗ[K] ((V ⧸ T) →ₗ[K] K) :=
      { toFun := fun f => T.liftQ f.1 (fun t ht => f.2 t ht)
        map_add' := fun f g => by
          apply Submodule.linearMap_qext
          rfl
        map_smul' := fun c f => by
          apply Submodule.linearMap_qext
          rfl }
    have hlift_inj : Function.Injective liftMap := by
      intro f g hfg
      apply Subtype.ext
      ext v
      have := congr_fun (congr_arg DFunLike.coe hfg) (Submodule.Quotient.mk v)
      exact this
    have hle1 : Module.finrank K (conormalSubmodule T) ≤ Module.finrank K (V ⧸ T) := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hlift_inj
      rwa [Subspace.dual_finrank_eq] at h1
    let ev : V →ₗ[K] (U →ₗ[K] K) :=
      { toFun := fun v =>
          { toFun := fun f => f.1 v
            map_add' := fun f g => rfl
            map_smul' := fun c f => rfl }
        map_add' := fun u v => by ext f; exact map_add f.1 u v
        map_smul' := fun c u => by ext f; exact map_smul f.1 c u }
    have hT_le_ker : T ≤ LinearMap.ker ev := by
      intro t ht
      change ev t = 0
      ext f
      exact (hU_le f.2) t ht
    let evQ : (V ⧸ T) →ₗ[K] (U →ₗ[K] K) := T.liftQ ev hT_le_ker
    have hevQ_inj : Function.Injective evQ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.Quotient.mk_surjective T q with ⟨v, rfl⟩
      have hev0 : ev v = 0 := hq
      rw [Submodule.Quotient.mk_eq_zero]
      by_contra hv_not
      rcases hS_sep v hv_not with ⟨f, hfS, hfv⟩
      have hfU : f ∈ U := Submodule.subset_span hfS
      have h0 : (ev v) ⟨f, hfU⟩ = 0 := by rw [hev0]; rfl
      exact hfv h0
    have hle2 : Module.finrank K (V ⧸ T) ≤ Module.finrank K U := by
      have h2 : Module.finrank K (V ⧸ T) ≤ Module.finrank K (↥U →ₗ[K] K) :=
        LinearMap.finrank_le_finrank_of_injective hevQ_inj
      have hdual : Module.finrank K (↥U →ₗ[K] K) = Module.finrank K ↥U := by
        convert Subspace.dual_finrank_eq (K := K) (V := ↥U)
      omega
    exact le_trans hle1 hle2

theorem thm_3_3_gram_projector_spec_proved {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V →ₗ[K] V →ₗ[K] K) {d : ℕ} (P : Fin d → V)
    (M_inv : Matrix (Fin d) (Fin d) K) (hinv : M_inv * gramMatrix Q P = 1) :
    let e := gramProjector Q P M_inv
    (∀ γ : Fin d, e (P γ) = P γ) ∧
    (∀ w ∈ rightOrthoSubmodule Q P, e w = 0) ∧
    (e.comp e = e) ∧
    (LinearMap.range e = Submodule.span K (Set.range P)) ∧
    (LinearMap.ker e = rightOrthoSubmodule Q P) ∧
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  intro e
  have hfix : ∀ γ : Fin d, e (P γ) = P γ := by
    intro γ
    change ∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) (P γ)) • P β = P γ
    rw [Finset.sum_comm]
    have hstep : ∀ β : Fin d,
        (∑ α : Fin d, (M_inv β α * Q (P α) (P γ)) • P β) =
          ((M_inv * gramMatrix Q P) β γ) • P β := by
      intro β
      rw [← Finset.sum_smul]
      congr 1
    simp_rw [hstep, hinv, Matrix.one_apply]
    simp
  have hkill : ∀ w ∈ rightOrthoSubmodule Q P, e w = 0 := by
    intro w hw
    change ∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) w) • P β = 0
    refine Finset.sum_eq_zero (fun α _ => ?_)
    have hQ0 : Q (P α) w = 0 := hw α
    simp [hQ0]
  have hrange_le : LinearMap.range e ≤ Submodule.span K (Set.range P) := by
    rintro _ ⟨w, rfl⟩
    change ∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) w) • P β ∈ Submodule.span K (Set.range P)
    refine Submodule.sum_mem _ (fun α _ => Submodule.sum_mem _ (fun β _ => ?_))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  have hrange_eq : LinearMap.range e = Submodule.span K (Set.range P) := by
    refine le_antisymm hrange_le ?_
    rw [Submodule.span_le]
    rintro _ ⟨γ, rfl⟩
    exact ⟨P γ, hfix γ⟩
  have hfix_span : ∀ u ∈ Submodule.span K (Set.range P), e u = u := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun c x _ hx => by simp [hx]) hu
    rintro _ ⟨γ, rfl⟩
    exact hfix γ
  have hidem : e.comp e = e := by
    ext w
    exact hfix_span (e w) (hrange_le ⟨w, rfl⟩)
  have hinv_right : gramMatrix Q P * M_inv = 1 := mul_eq_one_comm.mp hinv
  have hker_eq : LinearMap.ker e = rightOrthoSubmodule Q P := by
    refine le_antisymm ?_ (fun w hw => hkill w hw)
    intro w hw γ
    have hew : e w = 0 := hw
    have h0 : Q (P γ) (e w) = 0 := by rw [hew, map_zero]
    change Q (P γ) (∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) w) • P β) = 0 at h0
    simp only [map_sum, map_smul, smul_eq_mul] at h0
    have hre : (∑ α : Fin d, ∑ β : Fin d, M_inv β α * Q (P α) w * Q (P γ) (P β)) =
        ∑ α : Fin d, ((gramMatrix Q P * M_inv) γ α) * Q (P α) w := by
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      change M_inv β α * Q (P α) w * Q (P γ) (P β) = Q (P γ) (P β) * M_inv β α * Q (P α) w
      ring
    rw [hre, hinv_right] at h0
    simp [Matrix.one_apply] at h0
    exact h0
  have hcompl : IsCompl (LinearMap.range e) (LinearMap.ker e) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨y, rfl⟩, hx⟩
      have h1 : e (e y) = e y := congr_fun (congr_arg DFunLike.coe hidem) y
      rw [hx] at h1
      exact h1.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx_eq : x = e x + (x - e x) := by abel
      rw [hx_eq]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change e (x - e x) = 0
      rw [map_sub]
      have h1 : e (e x) = e x := congr_fun (congr_arg DFunLike.coe hidem) x
      rw [h1, sub_self]
  exact ⟨hfix, hkill, hidem, hrange_eq, hker_eq, hcompl⟩

theorem thm_3_3_common_centralizer_eq_G_proved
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
    ∀ g : G_amb, (∀ j, (act j g).comp (e j) = (e j).comp (act j g)) ↔ g ∈ G := by
  intro g
  constructor
  · intro hcomm
    apply hcut
    intro j u hu
    rw [← he_range j] at hu ⊢
    rcases hu with ⟨y, rfl⟩
    refine ⟨act j g y, ?_⟩
    have hc := congr_fun (congr_arg DFunLike.coe (hcomm j)) y
    exact hc.symm
  · intro hg j
    have hfixI : ∀ u ∈ I j, e j u = u := by
      intro u hu
      rw [← he_range j] at hu
      rcases hu with ⟨y, rfl⟩
      exact congr_fun (congr_arg DFunLike.coe (he_idem j)) y
    have hpres_ker : ∀ w ∈ LinearMap.ker (e j), act j g w ∈ LinearMap.ker (e j) := by
      intro w hw
      have hker_mem : ∀ x, x ∈ LinearMap.ker (e j) ↔ ∀ u ∈ I j, Q j u x = 0 := by
        intro x
        exact Set.ext_iff.mp (he_ker j) x
      rw [hker_mem] at hw ⊢
      intro u hu
      rcases hG_Q g hg j with ⟨c, _, hQc⟩
      have hginv : g⁻¹ ∈ G := G.inv_mem hg
      have hu' : act j g⁻¹ u ∈ I j := hG_I g⁻¹ hginv j u hu
      have hact_id : act j g (act j g⁻¹ u) = u := by
        have h1 : (act j g).comp (act j g⁻¹) = act j (g * g⁻¹) := (map_mul (act j) g g⁻¹).symm
        rw [mul_inv_cancel, map_one] at h1
        exact congr_fun (congr_arg DFunLike.coe h1) u
      rw [← hact_id, hQc, hw (act j g⁻¹ u) hu', mul_zero]
    ext v
    have hv_split : v = e j v + (v - e j v) := by abel
    have h1 : e j v ∈ I j := by rw [← he_range j]; exact ⟨v, rfl⟩
    have h2 : v - e j v ∈ LinearMap.ker (e j) := by
      change e j (v - e j v) = 0
      rw [map_sub]
      have hid : e j (e j v) = e j v := congr_fun (congr_arg DFunLike.coe (he_idem j)) v
      rw [hid, sub_self]
    have hg1 : act j g (e j v) ∈ I j := hG_I g hg j (e j v) h1
    have hg2 : act j g (v - e j v) ∈ LinearMap.ker (e j) := hpres_ker (v - e j v) h2
    calc
      ((act j g).comp (e j)) v = act j g (e j v) := rfl
      _ = e j (act j g (e j v)) + e j (act j g (v - e j v)) := by
          rw [hfixI _ hg1, hg2, add_zero]
      _ = e j (act j g (e j v + (v - e j v))) := by rw [map_add, map_add]
      _ = ((e j).comp (act j g)) v := by rw [← hv_split]; rfl

theorem thm_3_4_semidirect_commutator_rigidity_proved {G K : Type*} [Group G] [Field K] {r q : ℕ}
    (t : G →* Kˣ) (c₀ : G) (hc₀_central : ∀ g : G, c₀ * g = g * c₀)
    (hc₀_sim : (t c₀ : K) ≠ 1) :
    (∀ (H : Set (AmbElem G K r)) (_ : IsAmbSubgroup t H)
       (U : Submodule K (Fin r → K))
       (_ : ∀ η : Fin r → K, (⟨1, η⟩ : AmbElem G K r) ∈ H ↔ η ∈ U)
       (v₀ : Fin r → K) (_ : (⟨c₀, v₀⟩ : AmbElem G K r) ∈ H),
       let r_tor : Fin r → K := ((t c₀ : K) - 1)⁻¹ • v₀
       ∀ x ∈ H, x.trans - ((t x.pure : K) - 1) • r_tor ∈ U) ∧
    (∀ (φ : G → (Fin q → K)), IsSimilitudeCocycle t φ →
       ∀ g : G, φ g = ((t g : K) - 1) • (((t c₀ : K) - 1)⁻¹ • φ c₀)) := by
  have hden : (t c₀ : K) - 1 ≠ 0 := sub_ne_zero.mpr hc₀_sim
  constructor
  · intro H hH U hU v₀ hv₀ r_tor x hx
    let y₀ : AmbElem G K r := ⟨c₀, v₀⟩
    have ha : ambMul t y₀ x ∈ H := hH.mul_mem hv₀ hx
    have hb : ambMul t x y₀ ∈ H := hH.mul_mem hx hv₀
    have hcomm : ambMul t (ambMul t y₀ x) (ambInv t (ambMul t x y₀)) ∈ H :=
      hH.mul_mem ha (hH.inv_mem hb)
    have hcomm_eq :
        ambMul t (ambMul t y₀ x) (ambInv t (ambMul t x y₀)) =
          ⟨1, ((t c₀ : K) - 1) • x.trans - ((t x.pure : K) - 1) • v₀⟩ := by
      refine AmbElem.ext ?_ (funext fun i => ?_)
      · change (c₀ * x.pure) * (x.pure * c₀)⁻¹ = 1
        rw [hc₀_central x.pure, mul_inv_cancel]
      · change (v₀ i + (t c₀ : K) * x.trans i) +
            (t (c₀ * x.pure) : K) * (-((t ((x.pure * c₀)⁻¹) : K) * (x.trans i + (t x.pure : K) * v₀ i))) =
            ((t c₀ : K) - 1) * x.trans i - ((t x.pure : K) - 1) * v₀ i
        have hts : (t (c₀ * x.pure) : K) * (t ((x.pure * c₀)⁻¹) : K) = 1 := by
          rw [hc₀_central x.pure, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
        calc
          (v₀ i + (t c₀ : K) * x.trans i) +
              (t (c₀ * x.pure) : K) * (-((t ((x.pure * c₀)⁻¹) : K) * (x.trans i + (t x.pure : K) * v₀ i)))
            = (v₀ i + (t c₀ : K) * x.trans i) -
                ((t (c₀ * x.pure) : K) * (t ((x.pure * c₀)⁻¹) : K)) * (x.trans i + (t x.pure : K) * v₀ i) := by ring
          _ = (v₀ i + (t c₀ : K) * x.trans i) - 1 * (x.trans i + (t x.pure : K) * v₀ i) := by rw [hts]
          _ = ((t c₀ : K) - 1) * x.trans i - ((t x.pure : K) - 1) * v₀ i := by ring
    rw [hcomm_eq] at hcomm
    have hmemU : ((t c₀ : K) - 1) • x.trans - ((t x.pure : K) - 1) • v₀ ∈ U := (hU _).mp hcomm
    have hscaled := U.smul_mem ((t c₀ : K) - 1)⁻¹ hmemU
    have heq :
        ((t c₀ : K) - 1)⁻¹ • (((t c₀ : K) - 1) • x.trans - ((t x.pure : K) - 1) • v₀) =
          x.trans - ((t x.pure : K) - 1) • r_tor := by
      ext i
      simp only [r_tor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hden]
    rwa [heq] at hscaled
  · intro φ hφ g
    have h1 : φ (c₀ * g) = φ c₀ + (t c₀ : K) • φ g := hφ c₀ g
    have h2 : φ (g * c₀) = φ g + (t g : K) • φ c₀ := hφ g c₀
    rw [hc₀_central g] at h1
    have h3 : φ c₀ + (t c₀ : K) • φ g = φ g + (t g : K) • φ c₀ := h1.symm.trans h2
    ext i
    have hi := congr_fun h3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hden]
    linear_combination hi

theorem thm_3_1_bezout_degree_bound_proved (M : BezoutDegreeModel) :
    M.projDeg ≤ M.dG ^ M.dG ∧ M.projDeg ≤ bezoutBound M.n := by
  have ⟨h1, h2⟩ := thm_3_1_bezout_bound_arithmetic_proved M.hn M.hdG_pos M.hdG_le M.hchain M.hetale M.hbezout
  exact ⟨h1, le_trans h1 h2⟩

theorem thm_3_4_orbit_extraction_proved {G K : Type*} [Group G] [Field K] {r : ℕ}
    (M : OrbitExtractionModel G K r) :
    let e := gramProjector M.Q M.basisP M.M_inv
    (e.comp e = e ∧
     LinearMap.range e = Submodule.span K (Set.range M.basisP) ∧
     LinearMap.ker e = rightOrthoSubmodule M.Q M.basisP) ∧
    (∃ r_tor : Fin r → K, ∀ x ∈ M.H, x.trans - ((M.t x.pure : K) - 1) • r_tor ∈ M.U) := by
  have ⟨_, _, hidem, hrange, hker, _⟩ := thm_3_3_gram_projector_spec_proved M.Q M.basisP M.M_inv M.hGramInv
  have hrig := (thm_3_4_semidirect_commutator_rigidity_proved (r := r) (q := 0) M.t M.c₀ M.hc₀_central M.hc₀_sim).1
  rcases M.hc₀_lift with ⟨v₀, hv₀⟩
  refine ⟨⟨hidem, hrange, hker⟩, ⟨((M.t M.c₀ : K) - 1)⁻¹ • v₀, ?_⟩⟩
  exact hrig M.H M.hH M.U M.hU v₀ hv₀

end AbelianGPC
