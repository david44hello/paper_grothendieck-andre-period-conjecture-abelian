-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pillar 1: Constructed Polarized `ℚ`-Hodge Structure on `Sym^j(End(V)^∨)`, Proved Hermitian Positivity, Rational Descent, and Universal Hodge Norm Bound

Unconditional pure-Mathlib proof of Pillar 1 (Theorem 3.3(1)–(2), TeX lines 535–564).
-/

public section

namespace AbelianPeriodCore

open scoped BigOperators Matrix

/-! ### 1a. General Real Gram–Schmidt & Parseval Helpers -/

private lemma gram_schmidt_exists_aux
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hH_sym : ∀ u v, H u v = H v u)
    (hH_pos : ∀ v, v ≠ 0 → 0 < H v v) :
    ∀ (d : ℕ) (S : Submodule ℝ E),
      Module.finrank ℝ S = d →
      ∃ b : Fin d → E,
        (∀ i, b i ∈ S) ∧
        Submodule.span ℝ (Set.range b) = S ∧
        ∀ i j, H (b i) (b j) = if i = j then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro S hd
    have hbot : S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have h1 : 1 ≤ Module.finrank ℝ S := by
        have hle : Module.finrank ℝ (ℝ ∙ (⟨x, hx⟩ : S)) ≤ Module.finrank ℝ S :=
          Submodule.finrank_le _
        have hne : (⟨x, hx⟩ : S) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
        rw [finrank_span_singleton hne] at hle
        exact hle
      omega
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    rw [hbot]
    simp
  | succ d ih =>
    intro S hd
    have hne : S ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      omega
    have hex : ∃ v : E, v ∈ S ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hne ((Submodule.eq_bot_iff S).2 h)
    rcases hex with ⟨v₀, hv₀S, hv₀ne⟩
    have hpos0 : 0 < H v₀ v₀ := hH_pos v₀ hv₀ne
    let s0 : ℝ := (Real.sqrt (H v₀ v₀))⁻¹
    let e₀ : E := s0 • v₀
    have he₀S : e₀ ∈ S := S.smul_mem s0 hv₀S
    have he₀_norm : H e₀ e₀ = 1 := by
      simp only [e₀, map_smul, LinearMap.smul_apply, smul_eq_mul, s0]
      have hsq : Real.sqrt (H v₀ v₀) * Real.sqrt (H v₀ v₀) = H v₀ v₀ :=
        Real.mul_self_sqrt (le_of_lt hpos0)
      have hne_s : Real.sqrt (H v₀ v₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos0)
      field_simp [hne_s]
      linarith
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at he₀_norm
      norm_num at he₀_norm
    let S' : Submodule ℝ E := S ⊓ LinearMap.ker (H e₀)
    have hsplit : S = (ℝ ∙ e₀) ⊔ S' := by
      apply le_antisymm
      · intro w hw
        have hdec : w = H e₀ w • e₀ + (w - H e₀ w • e₀) := by simp
        rw [hdec]
        refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)) ?_
        refine ⟨S.sub_mem hw (S.smul_mem _ he₀S), ?_⟩
        simp [he₀_norm]
      · refine sup_le ?_ inf_le_left
        rw [Submodule.span_singleton_le_iff_mem]
        exact he₀S
    have hdisj : (ℝ ∙ e₀) ⊓ S' = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rcases Submodule.mem_span_singleton.1 hw.1 with ⟨c, rfl⟩
      have h0 : H e₀ (c • e₀) = 0 := hw.2.2
      simp only [map_smul, smul_eq_mul, he₀_norm, mul_one] at h0
      simp [h0]
    have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ e₀) S'
    rw [← hsplit, hd, hdisj, finrank_bot, add_zero, finrank_span_singleton he₀_ne] at hdim_add
    have hdim_S' : Module.finrank ℝ S' = d := by omega
    rcases ih S' hdim_S' with ⟨b', hb'S', hb'span, hb'ortho⟩
    let b : Fin (d + 1) → E := Fin.cons e₀ b'
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases he₀S (fun j => (hb'S' j).1) i
    · have hrange : Set.range b = insert e₀ (Set.range b') := Fin.range_cons e₀ b'
      rw [hrange, Submodule.span_insert, hb'span, hsplit]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [b, he₀_norm]
      · have h0 : H e₀ (b' j') = 0 := (hb'S' j').2
        simp [b, h0, (Fin.succ_ne_zero j').symm]
      · have h0 : H e₀ (b' i') = 0 := (hb'S' i').2
        simp [b, hH_sym (b' i') e₀, h0, Fin.succ_ne_zero i']
      · simp [b, hb'ortho i' j']

private lemma orthonormal_expand
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (S : Submodule ℝ E)
    (b : Fin d → E)
    (hbspan : Submodule.span ℝ (Set.range b) = S)
    (hbortho : ∀ i j, H (b i) (b j) = if i = j then 1 else 0)
    (w : E) (hw : w ∈ S) :
    w = ∑ i : Fin d, H (b i) w • b i := by
  rw [← hbspan, Submodule.mem_span_range_iff_exists_fun] at hw
  rcases hw with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [map_sum, map_smul, smul_eq_mul, hbortho, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma parseval_identity
    {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (S : Submodule ℝ E)
    (b : Fin d → E)
    (hbspan : Submodule.span ℝ (Set.range b) = S)
    (hbortho : ∀ i j, H (b i) (b j) = if i = j then 1 else 0)
    (u v : E) (hu : u ∈ S) :
    H u v = ∑ i : Fin d, H (b i) u * H (b i) v := by
  have hu_exp := orthonormal_expand H S b hbspan hbortho u hu
  conv_lhs => rw [hu_exp]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-! ### 1b. Symmetric Tensor Subspace Dimension `C(n² + j - 1, j)` -/

private lemma multiset_map_univ_eq_ofFn {α : Type*} {j : ℕ} (f : Fin j → α) :
    (Finset.univ : Finset (Fin j)).val.map f = Multiset.ofList (List.ofFn f) := by
  have h : (Finset.univ : Finset (Fin j)).val = Multiset.ofList (List.finRange j) := by
    rfl
  rw [h, Multiset.map_coe, ← List.ofFn_eq_map]

private lemma perm_of_multiset_eq {α : Type*} [DecidableEq α] {j : ℕ} (f g : Fin j → α)
    (h : (Finset.univ : Finset (Fin j)).val.map f = (Finset.univ : Finset (Fin j)).val.map g) :
    ∃ σ : Equiv.Perm (Fin j), f ∘ σ = g := by
  have hcard : ∀ x : α,
      (Finset.univ.filter fun k : Fin j => f k = x).card =
      (Finset.univ.filter fun k : Fin j => g k = x).card := by
    intro x
    have h1 := congrArg (Multiset.count x) h
    have hcnt : ∀ (h0 : Fin j → α),
        Multiset.count x ((Finset.univ : Finset (Fin j)).val.map h0) =
        (Finset.univ.filter fun k : Fin j => h0 k = x).card := by
      intro h0
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun k _ => eq_comm
    rw [hcnt f, hcnt g] at h1
    exact h1
  let eqvFiber : ∀ x : α,
      { k : Fin j // g k = x } ≃ { k : Fin j // f k = x } := fun x =>
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype]
      exact (hcard x).symm)
  let σfun : Fin j → Fin j := fun k => (eqvFiber (g k) ⟨k, rfl⟩).1
  let τfun : Fin j → Fin j := fun k => ((eqvFiber (f k)).symm ⟨k, rfl⟩).1
  have hfg : ∀ k, f (σfun k) = g k := fun k => (eqvFiber (g k) ⟨k, rfl⟩).2
  have hgf : ∀ k, g (τfun k) = f k := fun k => ((eqvFiber (f k)).symm ⟨k, rfl⟩).2
  have hleft : Function.LeftInverse τfun σfun := by
    intro k
    have hstep : ∀ (x y : α) (_ : x = y) (m : Fin j) (hx : f m = x) (hy : f m = y),
        ((eqvFiber x).symm ⟨m, hx⟩).1 = ((eqvFiber y).symm ⟨m, hy⟩).1 := by
      rintro x _ rfl m hx hy; rfl
    have h1 : (⟨σfun k, hfg k⟩ : { m : Fin j // f m = g k }) = eqvFiber (g k) ⟨k, rfl⟩ := rfl
    calc
      τfun (σfun k) = ((eqvFiber (f (σfun k))).symm ⟨σfun k, rfl⟩).1 := rfl
      _ = ((eqvFiber (g k)).symm ⟨σfun k, hfg k⟩).1 := hstep _ _ (hfg k) (σfun k) rfl (hfg k)
      _ = ((eqvFiber (g k)).symm (eqvFiber (g k) ⟨k, rfl⟩)).1 := by rw [h1]
      _ = k := by rw [Equiv.symm_apply_apply]
  have hright : Function.RightInverse τfun σfun := by
    intro k
    have hstep : ∀ (x y : α) (_ : x = y) (m : Fin j) (hx : g m = x) (hy : g m = y),
        (eqvFiber x ⟨m, hx⟩).1 = (eqvFiber y ⟨m, hy⟩).1 := by
      rintro x _ rfl m hx hy; rfl
    have h1 : (⟨τfun k, hgf k⟩ : { m : Fin j // g m = f k }) = (eqvFiber (f k)).symm ⟨k, rfl⟩ := rfl
    calc
      σfun (τfun k) = (eqvFiber (g (τfun k)) ⟨τfun k, rfl⟩).1 := rfl
      _ = (eqvFiber (f k) ⟨τfun k, hgf k⟩).1 := hstep _ _ (hgf k) (τfun k) rfl (hgf k)
      _ = (eqvFiber (f k) ((eqvFiber (f k)).symm ⟨k, rfl⟩)).1 := by rw [h1]
      _ = k := by rw [Equiv.apply_symm_apply]
  exact ⟨⟨σfun, τfun, hleft, hright⟩, funext hfg⟩

private lemma sym_subspace_finrank (K : Type*) [Field K] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (j : ℕ) (_hι : 1 ≤ Fintype.card ι) :
    Module.finrank K
      ((⨅ σ : Equiv.Perm (Fin j),
        LinearMap.ker (LinearMap.funLeft K K (fun α : Fin j → ι => α ∘ σ) - LinearMap.id)) :
        Submodule K ((Fin j → ι) → K)) =
      Nat.choose (Fintype.card ι + j - 1) j := by
  let W : Submodule K ((Fin j → ι) → K) :=
    ⨅ σ : Equiv.Perm (Fin j),
      LinearMap.ker (LinearMap.funLeft K K (fun α : Fin j → ι => α ∘ σ) - LinearMap.id)
  let toSym : (Fin j → ι) → Sym ι j :=
    fun α => ⟨(Finset.univ : Finset (Fin j)).val.map α, by simp⟩
  have htoSym_perm : ∀ (α : Fin j → ι) (σ : Equiv.Perm (Fin j)), toSym (α ∘ σ) = toSym α := by
    intro α σ
    apply Subtype.ext
    dsimp only [toSym]
    rw [← Multiset.map_map]
    congr 1
    have hσ : (Finset.univ : Finset (Fin j)).val.map σ = (Finset.univ : Finset (Fin j)).val := by
      have : (Finset.univ.map σ.toEmbedding).val = Finset.univ.val := by
        rw [Finset.map_univ_equiv]
      exact this
    exact hσ
  have htoSym_surj : Function.Surjective toSym := by
    intro s
    rcases Quot.exists_rep s.1 with ⟨l, hl⟩
    have hlen : l.length = j := by
      have := s.2
      rw [← hl] at this
      simpa using this
    refine ⟨fun k => l[k.1]'(by omega), ?_⟩
    apply Subtype.ext
    dsimp only [toSym]
    rw [multiset_map_univ_eq_ofFn, ← hl]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [List.getElem_ofFn]
  have hmem_W : ∀ u : (Fin j → ι) → K,
      u ∈ W ↔ ∀ (σ : Equiv.Perm (Fin j)) (α : Fin j → ι), u (α ∘ σ) = u α := by
    intro u
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro h σ α; exact congrFun (h σ) α
    · intro h σ; funext α; exact h σ α
  let pull : (Sym ι j → K) →ₗ[K] W :=
    { toFun := fun f => ⟨fun α => f (toSym α), (hmem_W _).2 fun σ α => by
        rw [htoSym_perm]⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  have hbij : Function.Bijective pull := by
    constructor
    · intro f1 f2 h
      funext s
      rcases htoSym_surj s with ⟨α, rfl⟩
      exact congrFun (congrArg Subtype.val h) α
    · intro u
      choose sec hsec using htoSym_surj
      refine ⟨fun s => u.1 (sec s), ?_⟩
      apply Subtype.ext
      funext α
      have hms : (Finset.univ : Finset (Fin j)).val.map (sec (toSym α)) =
          (Finset.univ : Finset (Fin j)).val.map α :=
        congrArg Subtype.val (hsec (toSym α))
      rcases perm_of_multiset_eq (sec (toSym α)) α hms with ⟨σ, hσ⟩
      have hu := (hmem_W u.1).1 u.2 σ (sec (toSym α))
      rw [hσ] at hu
      exact hu.symm
  let equiv : (Sym ι j → K) ≃ₗ[K] W := LinearEquiv.ofBijective pull hbij
  rw [← equiv.finrank_eq, Module.finrank_pi, Sym.card_sym_eq_choose]

/-! ### 1c. Internal Helper Definitions for Weight-`j` Polarized Tensor Construction -/

private def Q1fn {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℚ) :
    (Fin n × Fin n) → (Fin n × Fin n) → ℚ :=
  fun p q => if p.2 = q.2 then ψ p.1 q.1 else 0

private def C1fn {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
  fun p q => if p.2 = q.2 then C p.1 q.1 else 0

private def WjSub (K : Type*) [Field K] (n j : ℕ) :
    Submodule K ((Fin j → Fin n × Fin n) → K) :=
  ⨅ σ : Equiv.Perm (Fin j),
    LinearMap.ker (LinearMap.funLeft K K (fun α : Fin j → Fin n × Fin n => α ∘ σ) - LinearMap.id)

private def QjQfn {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ)
    (u v : (Fin j → Fin n × Fin n) → ℚ) : ℚ :=
  ∑ α, ∑ β, u α * v β * ∏ k : Fin j, Q1fn ψ (α k) (β k)

private def QjRfn {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ)
    (u v : (Fin j → Fin n × Fin n) → ℝ) : ℝ :=
  ∑ α, ∑ β, u α * v β * ∏ k : Fin j, (Q1fn ψ (α k) (β k) : ℝ)

private def CjRfn {n : ℕ} (j : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin j → Fin n × Fin n) → ℝ) : (Fin j → Fin n × Fin n) → ℝ :=
  fun α => ∑ β, (∏ k : Fin j, C1fn C (α k) (β k)) * u β

private def CjCfn {n : ℕ} (j : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin j → Fin n × Fin n) → ℂ) : (Fin j → Fin n × Fin n) → ℂ :=
  fun α => ∑ β, (∏ k : Fin j, (C1fn C (α k) (β k) : ℂ)) * u β

private def HjCfn {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : (Fin j → Fin n × Fin n) → ℂ) : ℂ :=
  ∑ α, ∑ β, CjCfn j C u α * (∏ k : Fin j, (Q1fn ψ (α k) (β k) : ℂ)) * starRingEnd ℂ (v β)

private def HjRfn {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : (Fin j → Fin n × Fin n) → ℝ) : ℝ :=
  QjRfn j ψ (CjRfn j C u) v

private lemma kron_mul_sum {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {j : ℕ}
    (A B : ι → ι → R) (α γ : Fin j → ι) :
    ∑ β : Fin j → ι, (∏ k : Fin j, A (α k) (β k)) * (∏ k : Fin j, B (β k) (γ k)) =
      ∏ k : Fin j, ∑ p : ι, A (α k) p * B p (γ k) := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (k : Fin j) (p : ι) => A (α k) p * B p (γ k))).symm

private lemma base_hodge_matrix_symm {n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hψ : ψᵀ = -ψ)
    (hC2 : C * C = -1)
    (hCψ : Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * C = ψ.map (algebraMap ℚ ℝ)) :
    (Cᵀ * ψ.map (algebraMap ℚ ℝ))ᵀ = Cᵀ * ψ.map (algebraMap ℚ ℝ) := by
  have hψR : (ψ.map (algebraMap ℚ ℝ))ᵀ = -(ψ.map (algebraMap ℚ ℝ)) := by
    ext i j
    have hij : ψ j i = -ψ i j := congrFun (congrFun hψ i) j
    simp [hij]
  have hmulC : Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * (C * C) = (ψ.map (algebraMap ℚ ℝ)) * C := by
    rw [← Matrix.mul_assoc, hCψ]
  rw [hC2, Matrix.mul_neg, Matrix.mul_one] at hmulC
  have htrans : (Cᵀ * ψ.map (algebraMap ℚ ℝ))ᵀ = (ψ.map (algebraMap ℚ ℝ))ᵀ * C := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htrans, hψR, Matrix.neg_mul, ← hmulC, neg_neg]

private lemma base_hodge_factorization {n : ℕ}
    (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hψ : ψᵀ = -ψ)
    (hC2 : C * C = -1)
    (hCψ : Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * C = ψ.map (algebraMap ℚ ℝ))
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < ∑ a : Fin n, ∑ b : Fin n, (C.mulVec v) a * ((ψ a b : ℝ) * v b)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      B * A = 1 ∧ A * B = 1 ∧
      ∀ a b : Fin n,
        (Cᵀ * ψ.map (algebraMap ℚ ℝ)) a b = ∑ r : Fin n, A r a * A r b := by
  let ψR : Matrix (Fin n) (Fin n) ℝ := ψ.map (algebraMap ℚ ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := Cᵀ * ψR
  have hM_sym : Mᵀ = M := base_hodge_matrix_symm ψ C hψ hC2 hCψ
  let HV : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => ∑ a : Fin n, ∑ b : Fin n, u a * M a b * v b
          map_add' := fun v1 v2 => by
            simp only [Pi.add_apply]
            simp_rw [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring }
      map_add' := fun u1 u2 => LinearMap.ext fun v => by
        change ∑ a : Fin n, ∑ b : Fin n, (u1 a + u2 a) * M a b * v b =
          (∑ a : Fin n, ∑ b : Fin n, u1 a * M a b * v b) +
            ∑ a : Fin n, ∑ b : Fin n, u2 a * M a b * v b
        simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => LinearMap.ext fun v => by
        change ∑ a : Fin n, ∑ b : Fin n, (c * u a) * M a b * v b =
          c * ∑ a : Fin n, ∑ b : Fin n, u a * M a b * v b
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring }
  have hHV_eq : ∀ u v : Fin n → ℝ,
      HV u v = ∑ a : Fin n, ∑ b : Fin n, (C.mulVec u) a * ((ψ a b : ℝ) * v b) := by
    intro u v
    change ∑ a : Fin n, ∑ b : Fin n, u a * (∑ c : Fin n, C c a * (ψ c b : ℝ)) * v b =
      ∑ c : Fin n, ∑ b : Fin n, (∑ a : Fin n, C c a * u a) * ((ψ c b : ℝ) * v b)
    calc
      ∑ a : Fin n, ∑ b : Fin n, u a * (∑ c : Fin n, C c a * (ψ c b : ℝ)) * v b
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (C c a * u a) * ((ψ c b : ℝ) * v b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_; ring
      _ = ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n, (C c a * u a) * ((ψ c b : ℝ) * v b) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ c : Fin n, ∑ b : Fin n, (∑ a : Fin n, C c a * u a) * ((ψ c b : ℝ) * v b) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
  have hHV_sym : ∀ u v, HV u v = HV v u := by
    intro u v
    change ∑ a : Fin n, ∑ b : Fin n, u a * M a b * v b =
      ∑ a : Fin n, ∑ b : Fin n, v a * M a b * u b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : M b a = M a b := congrFun (congrFun hM_sym a) b
    rw [hab]; ring
  have hHV_pos : ∀ v, v ≠ 0 → 0 < HV v v := fun v hv => by rw [hHV_eq]; exact hpos v hv
  have hdim_top : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
    rw [finrank_top, Module.finrank_pi]; simp
  rcases gram_schmidt_exists_aux HV hHV_sym hHV_pos n ⊤ hdim_top with ⟨e, _, _, he_ortho⟩
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a r => e r a
  have hPtMP : Pᵀ * M * P = 1 := by
    ext r s
    rw [Matrix.one_apply]
    have hcalc : (Pᵀ * M * P) r s = HV (e r) (e s) := by
      change ∑ b : Fin n, (∑ a : Fin n, e r a * M a b) * e s b =
        ∑ a : Fin n, ∑ b : Fin n, e r a * M a b * e s b
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    rw [hcalc, he_ortho r s]
  have hP_unit : IsUnit P.det := by
    have hdet : P.det * (Pᵀ * M).det = 1 := by
      rw [mul_comm, ← Matrix.det_mul, hPtMP, Matrix.det_one]
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  let A : Matrix (Fin n) (Fin n) ℝ := P⁻¹
  have hPA : P * A = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hAP : A * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hM_eq : M = Aᵀ * A := by
    have h1 : Aᵀ * (Pᵀ * M * P) * A = Aᵀ * 1 * A := by rw [hPtMP]
    rw [Matrix.mul_one] at h1
    have h2 : Aᵀ * (Pᵀ * M * P) * A = (P * A)ᵀ * M * (P * A) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h2, hPA, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  refine ⟨A, P, hPA, hAP, ?_⟩
  intro a b
  have hab : M a b = (Aᵀ * A) a b := congrFun (congrFun hM_eq a) b
  change M a b = ∑ r : Fin n, A r a * A r b
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using hab

/-! ### 1d. Modular Tensor-Power Lemmas -/

private lemma QjQ_parity_lem {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ) (hψ : ψᵀ = -ψ)
    (u v : (Fin j → Fin n × Fin n) → ℚ) :
    QjQfn j ψ v u = (-1 : ℚ) ^ j * QjQfn j ψ u v := by
  have hQ1_skew : ∀ p q, Q1fn ψ q p = -Q1fn ψ p q := by
    intro p q
    simp only [Q1fn]
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h, ite_eq_left h.symm]
      exact congrFun (congrFun hψ p.1) q.1
    · have h' : q.2 ≠ p.2 := fun he => h he.symm
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  simp only [QjQfn]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hprod : ∏ k : Fin j, Q1fn ψ (β k) (α k) = (-1 : ℚ) ^ j * ∏ k : Fin j, Q1fn ψ (α k) (β k) := by
    have h1 : ∏ k : Fin j, Q1fn ψ (β k) (α k) = ∏ k : Fin j, ((-1 : ℚ) * Q1fn ψ (α k) (β k)) :=
      Finset.prod_congr rfl fun k _ => by rw [hQ1_skew, neg_one_mul]
    rw [h1, Finset.prod_mul_distrib]; simp
  rw [hprod]; ring

private lemma QjR_parity_lem {n : ℕ} (j : ℕ) (ψ : Matrix (Fin n) (Fin n) ℚ) (hψ : ψᵀ = -ψ)
    (u v : (Fin j → Fin n × Fin n) → ℝ) :
    QjRfn j ψ v u = (-1 : ℝ) ^ j * QjRfn j ψ u v := by
  have hQ1_skew : ∀ p q, Q1fn ψ q p = -Q1fn ψ p q := by
    intro p q
    simp only [Q1fn]
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h, ite_eq_left h.symm]
      exact congrFun (congrFun hψ p.1) q.1
    · have h' : q.2 ≠ p.2 := fun he => h he.symm
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  simp only [QjRfn]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hprod : ∏ k : Fin j, (Q1fn ψ (β k) (α k) : ℝ) =
      (-1 : ℝ) ^ j * ∏ k : Fin j, (Q1fn ψ (α k) (β k) : ℝ) := by
    have h1 : ∏ k : Fin j, (Q1fn ψ (β k) (α k) : ℝ) =
        ∏ k : Fin j, ((-1 : ℝ) * (Q1fn ψ (α k) (β k) : ℝ)) :=
      Finset.prod_congr rfl fun k _ => by rw [hQ1_skew]; push_cast; ring
    rw [h1, Finset.prod_mul_distrib]; simp
  rw [hprod]; ring

private lemma CjR_sq_lem {n : ℕ} (j : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (hC2 : C * C = -1)
    (u : (Fin j → Fin n × Fin n) → ℝ) (α : Fin j → Fin n × Fin n) :
    CjRfn j C (CjRfn j C u) α = (-1 : ℝ) ^ j * u α := by
  have hC1_sq : ∀ p r : Fin n × Fin n, ∑ q : Fin n × Fin n, C1fn C p q * C1fn C q r =
      if p = r then (-1 : ℝ) else 0 := by
    intro p r
    simp only [C1fn]
    have hsum : ∑ q : Fin n × Fin n,
        (if p.2 = q.2 then C p.1 q.1 else 0) * (if q.2 = r.2 then C q.1 r.1 else 0) =
        if p.2 = r.2 then ∑ a : Fin n, C p.1 a * C a r.1 else 0 := by
      rw [Fintype.sum_prod_type]
      by_cases h2 : p.2 = r.2
      · rw [ite_eq_left h2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp [h2]
        · intro b _ hb; have : p.2 ≠ b := fun he => hb he.symm; simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hpb : p.2 = b
        · have hbr : b ≠ r.2 := fun he => h2 (hpb.trans he); simp [hbr]
        · simp [hpb]
    rw [hsum]
    have hCC : ∑ a : Fin n, C p.1 a * C a r.1 = if p.1 = r.1 then (-1 : ℝ) else 0 := by
      have h := congrFun (congrFun hC2 p.1) r.1
      by_cases h1 : p.1 = r.1
      · simpa [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, h1] using h
      · simpa [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, h1] using h
    rw [hCC]
    by_cases hpr : p = r
    · subst hpr; simp
    · rw [ite_eq_right hpr]
      by_cases h2 : p.2 = r.2
      · have h1 : p.1 ≠ r.1 := fun h1 => hpr (Prod.ext h1 h2); simp [h2, h1]
      · simp [h2]
  simp only [CjRfn]
  calc
    ∑ β : Fin j → Fin n × Fin n, (∏ k : Fin j, C1fn C (α k) (β k)) *
        ∑ γ : Fin j → Fin n × Fin n, (∏ k : Fin j, C1fn C (β k) (γ k)) * u γ
        = ∑ γ : Fin j → Fin n × Fin n,
            (∑ β : Fin j → Fin n × Fin n,
              (∏ k : Fin j, C1fn C (α k) (β k)) * (∏ k : Fin j, C1fn C (β k) (γ k))) * u γ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ => ?_; ring
    _ = ∑ γ : Fin j → Fin n × Fin n, (∏ k : Fin j, if α k = γ k then (-1 : ℝ) else 0) * u γ := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [kron_mul_sum]
          congr 1
          exact Finset.prod_congr rfl fun k _ => hC1_sq (α k) (γ k)
    _ = (-1 : ℝ) ^ j * u α := by
          rw [Finset.sum_eq_single α]
          · simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · intro γ _ hγα
            have hex : ∃ k : Fin j, α k ≠ γ k := by
              by_contra h; push Not at h; exact hγα (funext fun k => (h k).symm)
            rcases hex with ⟨k, hk⟩
            have hp0 : (∏ m : Fin j, if α m = γ m then (-1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
            rw [hp0, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h

private lemma CjR_pres_WjR_lem {n : ℕ} (j : ℕ) (C : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin j → Fin n × Fin n) → ℝ) (hu : u ∈ WjSub ℝ n j) :
    CjRfn j C u ∈ WjSub ℝ n j := by
  have hmem : ∀ w, w ∈ WjSub ℝ n j ↔ ∀ (σ : Equiv.Perm (Fin j)) α, w (α ∘ σ) = w α := by
    intro w
    simp only [WjSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro h σ α; exact congrFun (h σ) α
    · intro h σ; funext α; exact h σ α
  rw [hmem] at hu ⊢
  intro σ α
  simp only [CjRfn]
  let ePerm : (Fin j → Fin n × Fin n) ≃ (Fin j → Fin n × Fin n) :=
    Equiv.arrowCongr σ.symm (Equiv.refl _)
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hprod : ∏ k : Fin j, C1fn C ((α ∘ σ) k) ((ePerm β) k) =
      ∏ k : Fin j, C1fn C (α k) (β k) := by
    refine Fintype.prod_equiv σ _ _ fun k => ?_
    simp [ePerm]
  have hu' : u (ePerm β) = u β := by
    have : ePerm β = β ∘ σ := by funext k; simp [ePerm]
    rw [this]; exact hu σ β
  rw [hprod, hu']

private lemma QjR_Cinv_lem {n : ℕ} (j : ℕ)
    (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hCψ : Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * C = ψ.map (algebraMap ℚ ℝ))
    (u v : (Fin j → Fin n × Fin n) → ℝ) :
    QjRfn j ψ (CjRfn j C u) (CjRfn j C v) = QjRfn j ψ u v := by
  have hC1Q1C1 : ∀ p r : Fin n × Fin n, ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
      C1fn C a p * (Q1fn ψ a b : ℝ) * C1fn C b r = (Q1fn ψ p r : ℝ) := by
    intro p r
    simp only [C1fn, Q1fn]
    have h1 : ∀ a b : Fin n × Fin n,
        (if a.2 = p.2 then C a.1 p.1 else 0) * ((if a.2 = b.2 then ψ a.1 b.1 else 0 : ℚ) : ℝ) *
          (if b.2 = r.2 then C b.1 r.1 else 0) =
        if a.2 = p.2 ∧ b.2 = r.2 ∧ p.2 = r.2 then C a.1 p.1 * (ψ a.1 b.1 : ℝ) * C b.1 r.1 else 0 := by
      intro a b
      by_cases hap : a.2 = p.2 <;> by_cases hbr : b.2 = r.2 <;> by_cases hpr : p.2 = r.2
      · simp [hap, hbr, hpr]
      · simp [hap, hbr, hpr]
      · simp [hap, hbr]
      · simp [hap, hbr]
      · simp [hap]
      · simp [hap]
      · simp [hap]
      · simp [hap]
    simp_rw [h1]
    by_cases hpr : p.2 = r.2
    · rw [ite_eq_left hpr]
      have hsum :
          ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
            (if a.2 = p.2 ∧ b.2 = r.2 ∧ p.2 = r.2 then C a.1 p.1 * (ψ a.1 b.1 : ℝ) * C b.1 r.1 else 0) =
            ∑ i : Fin n, ∑ k : Fin n, C i p.1 * (ψ i k : ℝ) * C k r.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single p.2]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single r.2]
          · simp [hpr]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hmat := congrFun (congrFun hCψ p.1) r.1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hmat
      rw [Finset.sum_comm]
      have hmat2 : ∑ k : Fin n, ∑ i : Fin n, C i p.1 * (ψ i k : ℝ) * C k r.1 = (ψ p.1 r.1 : ℝ) := by
        simpa [Finset.sum_mul] using hmat
      exact hmat2
    · rw [ite_eq_right hpr, Rat.cast_zero]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [hpr]
  simp only [QjRfn, CjRfn]
  have hstep1 :
      ∑ α : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n,
          (∑ γ : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (γ k)) * u γ) *
          (∑ δ : Fin j → Fin n × Fin n, (∏ k, C1fn C (β k) (δ k)) * v δ) *
          ∏ k, (Q1fn ψ (α k) (β k) : ℝ) =
        ∑ γ : Fin j → Fin n × Fin n, ∑ δ : Fin j → Fin n × Fin n, u γ * v δ *
          (∑ α : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n,
            (∏ k, C1fn C (α k) (γ k)) * (∏ k, (Q1fn ψ (α k) (β k) : ℝ)) *
            (∏ k, C1fn C (β k) (δ k))) := by
    have hinner : ∀ α β : Fin j → Fin n × Fin n,
        (∑ γ : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (γ k)) * u γ) *
          (∑ δ : Fin j → Fin n × Fin n, (∏ k, C1fn C (β k) (δ k)) * v δ) *
          ∏ k, (Q1fn ψ (α k) (β k) : ℝ) =
        ∑ γ : Fin j → Fin n × Fin n, ∑ δ : Fin j → Fin n × Fin n, u γ * v δ *
          ((∏ k, C1fn C (α k) (γ k)) * (∏ k, (Q1fn ψ (α k) (β k) : ℝ)) *
          (∏ k, C1fn C (β k) (δ k))) := by
      intro α β
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun δ _ => ?_; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext γ
      rw [Finset.sum_comm]
      arg 2; ext β
      rw [Finset.sum_comm]
    conv_lhs => arg 2; ext γ; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
  rw [hstep1]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  congr 1
  have h1 : ∀ α β : Fin j → Fin n × Fin n,
      (∏ k, C1fn C (α k) (γ k)) * (∏ k, (Q1fn ψ (α k) (β k) : ℝ)) * (∏ k, C1fn C (β k) (δ k)) =
        ∏ k : Fin j, C1fn C (α k) (γ k) * (Q1fn ψ (α k) (β k) : ℝ) * C1fn C (β k) (δ k) := by
    intro α β; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have hinner : ∀ α : Fin j → Fin n × Fin n,
      ∑ β : Fin j → Fin n × Fin n,
        ∏ k : Fin j, C1fn C (α k) (γ k) * (Q1fn ψ (α k) (β k) : ℝ) * C1fn C (β k) (δ k) =
        ∏ k : Fin j, ∑ b : Fin n × Fin n,
          C1fn C (α k) (γ k) * (Q1fn ψ (α k) b : ℝ) * C1fn C b (δ k) := fun α =>
    (Fintype.prod_sum fun (k : Fin j) (b : Fin n × Fin n) =>
      C1fn C (α k) (γ k) * (Q1fn ψ (α k) b : ℝ) * C1fn C b (δ k)).symm
  simp_rw [hinner]
  rw [(Fintype.prod_sum fun (k : Fin j) (a : Fin n × Fin n) =>
    ∑ b : Fin n × Fin n, C1fn C a (γ k) * (Q1fn ψ a b : ℝ) * C1fn C b (δ k)).symm]
  exact Finset.prod_congr rfl fun k _ => hC1Q1C1 (γ k) (δ k)

private lemma HjC_hermitian_and_pos_lem {n : ℕ} (j : ℕ)
    (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hψ : ψᵀ = -ψ) (hC2 : C * C = -1)
    (hCψ : Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * C = ψ.map (algebraMap ℚ ℝ))
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < ∑ a : Fin n, ∑ b : Fin n, (C.mulVec v) a * ((ψ a b : ℝ) * v b)) :
    (∀ u v, HjCfn j ψ C v u = starRingEnd ℂ (HjCfn j ψ C u v)) ∧
    (∀ u : (Fin j → Fin n × Fin n) → ℂ, u ≠ 0 →
      (HjCfn j ψ C u u).im = 0 ∧ 0 < (HjCfn j ψ C u u).re) := by
  rcases base_hodge_factorization ψ C hψ hC2 hCψ hpos with ⟨A, B, hBA, _, hM_fact⟩
  let A1 : (Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
    fun r p => if r.2 = p.2 then A r.1 p.1 else 0
  let B1 : (Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
    fun p r => if p.2 = r.2 then B p.1 r.1 else 0
  have hB1A1 : ∀ p q : Fin n × Fin n, ∑ r : Fin n × Fin n, B1 p r * A1 r q =
      if p = q then 1 else 0 := by
    intro p q
    simp only [B1, A1]
    rw [Fintype.sum_prod_type]
    by_cases h2 : p.2 = q.2
    · have hsum :
          ∑ a : Fin n, ∑ b : Fin n,
            (if p.2 = b then B p.1 a else 0) * (if b = q.2 then A a q.1 else 0) =
            ∑ a : Fin n, B p.1 a * A a q.1 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp [h2]
        · intro b _ hb; have : p.2 ≠ b := fun he => hb he.symm; simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have h1 : ∑ a : Fin n, B p.1 a * A a q.1 = if p.1 = q.1 then 1 else 0 := by
        have h := congrFun (congrFun hBA p.1) q.1
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      rw [h1]
      by_cases hpq : p = q
      · subst hpq; simp
      · have h1ne : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 h2); simp [hpq, h1ne]
    · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
      rw [ite_eq_right hpq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hpb : p.2 = b
      · have hbq : b ≠ q.2 := fun h => h2 (hpb.trans h); simp [hbq]
      · simp [hpb]
  have hH1_fact : ∀ p q : Fin n × Fin n,
      ∑ a : Fin n × Fin n, C1fn C a p * (Q1fn ψ a q : ℝ) = ∑ r : Fin n × Fin n, A1 r p * A1 r q := by
    intro p q
    simp only [C1fn, Q1fn, A1]
    by_cases h2 : p.2 = q.2
    · have hlhs :
          ∑ a : Fin n × Fin n, (if a.2 = p.2 then C a.1 p.1 else 0) *
              ((if a.2 = q.2 then ψ a.1 q.1 else 0 : ℚ) : ℝ) =
            ∑ i : Fin n, C i p.1 * (ψ i q.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp [h2]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs :
          ∑ r : Fin n × Fin n, (if r.2 = p.2 then A r.1 p.1 else 0) *
              (if r.2 = q.2 then A r.1 q.1 else 0) =
            ∑ i : Fin n, A i p.1 * A i q.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single p.2]
        · simp [h2]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlhs, hrhs]
      have hm := hM_fact p.1 q.1
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using hm
    · have hlhs :
          ∑ a : Fin n × Fin n, (if a.2 = p.2 then C a.1 p.1 else 0) *
              ((if a.2 = q.2 then ψ a.1 q.1 else 0 : ℚ) : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases hap : a.2 = p.2
        · have haq : a.2 ≠ q.2 := fun h => h2 (hap.symm.trans h); simp [haq]
        · simp [hap]
      have hrhs :
          ∑ r : Fin n × Fin n, (if r.2 = p.2 then A r.1 p.1 else 0) *
              (if r.2 = q.2 then A r.1 q.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrp : r.2 = p.2
        · have hrq : r.2 ≠ q.2 := fun h => h2 (hrp.symm.trans h); simp [hrq]
        · simp [hrp]
      rw [hlhs, hrhs]
  let wC : ((Fin j → Fin n × Fin n) → ℂ) → (Fin j → Fin n × Fin n) → ℂ :=
    fun u ρ => ∑ γ, (∏ k : Fin j, (A1 (ρ k) (γ k) : ℂ)) * u γ
  have hHjC_fact : ∀ u v : (Fin j → Fin n × Fin n) → ℂ,
      HjCfn j ψ C u v = ∑ ρ, wC u ρ * starRingEnd ℂ (wC v ρ) := by
    intro u v
    simp only [HjCfn, CjCfn, wC]
    have hstep1 :
        ∑ α : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n,
            (∑ γ : Fin j → Fin n × Fin n, (∏ k, (C1fn C (α k) (γ k) : ℂ)) * u γ) *
            (∏ k, (Q1fn ψ (α k) (β k) : ℂ)) * starRingEnd ℂ (v β) =
          ∑ γ : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n, u γ * starRingEnd ℂ (v β) *
            (∑ α : Fin j → Fin n × Fin n,
              (∏ k, (C1fn C (α k) (γ k) : ℂ)) * (∏ k, (Q1fn ψ (α k) (β k) : ℂ))) := by
      have hinner : ∀ α β : Fin j → Fin n × Fin n,
          (∑ γ : Fin j → Fin n × Fin n, (∏ k, (C1fn C (α k) (γ k) : ℂ)) * u γ) *
            (∏ k, (Q1fn ψ (α k) (β k) : ℂ)) * starRingEnd ℂ (v β) =
          ∑ γ : Fin j → Fin n × Fin n, u γ * starRingEnd ℂ (v β) *
            ((∏ k, (C1fn C (α k) (γ k) : ℂ)) * (∏ k, (Q1fn ψ (α k) (β k) : ℂ))) := by
        intro α β; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
    rw [hstep1]
    have hstep2 : ∀ γ β : Fin j → Fin n × Fin n,
        ∑ α : Fin j → Fin n × Fin n,
            (∏ k, (C1fn C (α k) (γ k) : ℂ)) * (∏ k, (Q1fn ψ (α k) (β k) : ℂ)) =
          ∑ ρ : Fin j → Fin n × Fin n,
            (∏ k, (A1 (ρ k) (γ k) : ℂ)) * (∏ k, (A1 (ρ k) (β k) : ℂ)) := by
      intro γ β
      have hl : ∑ α : Fin j → Fin n × Fin n,
            (∏ k, (C1fn C (α k) (γ k) : ℂ)) * (∏ k, (Q1fn ψ (α k) (β k) : ℂ)) =
          ∏ k, ∑ a : Fin n × Fin n, (C1fn C a (γ k) : ℂ) * (Q1fn ψ a (β k) : ℂ) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun (k : Fin j) (a : Fin n × Fin n) =>
          (C1fn C a (γ k) : ℂ) * (Q1fn ψ a (β k) : ℂ)).symm
      have hr : ∑ ρ : Fin j → Fin n × Fin n,
            (∏ k, (A1 (ρ k) (γ k) : ℂ)) * (∏ k, (A1 (ρ k) (β k) : ℂ)) =
          ∏ k, ∑ r : Fin n × Fin n, (A1 r (γ k) : ℂ) * (A1 r (β k) : ℂ) := by
        simp_rw [← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum fun (k : Fin j) (r : Fin n × Fin n) =>
          (A1 r (γ k) : ℂ) * (A1 r (β k) : ℂ)).symm
      rw [hl, hr]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hr_eq := congrArg (algebraMap ℝ ℂ) (hH1_fact (γ k) (β k))
      simpa [map_sum, map_mul] using hr_eq
    simp_rw [hstep2]
    have hrhs_exp :
        ∑ ρ : Fin j → Fin n × Fin n,
            (∑ γ : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (γ k) : ℂ)) * u γ) *
            starRingEnd ℂ (∑ β : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (β k) : ℂ)) * v β) =
          ∑ γ : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n,
            u γ * starRingEnd ℂ (v β) *
            (∑ ρ : Fin j → Fin n × Fin n,
              (∏ k, (A1 (ρ k) (γ k) : ℂ)) * (∏ k, (A1 (ρ k) (β k) : ℂ))) := by
      have hconj : ∀ ρ : Fin j → Fin n × Fin n,
          starRingEnd ℂ (∑ β : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (β k) : ℂ)) * v β) =
            ∑ β : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (β k) : ℂ)) * starRingEnd ℂ (v β) := by
        intro ρ
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun k _ => Complex.conj_ofReal _
      simp_rw [hconj]
      have h1 : ∀ ρ : Fin j → Fin n × Fin n,
          (∑ γ : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (γ k) : ℂ)) * u γ) *
              (∑ β : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (β k) : ℂ)) * starRingEnd ℂ (v β)) =
            ∑ γ : Fin j → Fin n × Fin n, ∑ β : Fin j → Fin n × Fin n,
              u γ * starRingEnd ℂ (v β) *
              ((∏ k, (A1 (ρ k) (γ k) : ℂ)) * (∏ k, (A1 (ρ k) (β k) : ℂ))) := by
        intro ρ; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_; ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
    exact hrhs_exp.symm
  refine ⟨?_, ?_⟩
  · intro u v
    rw [hHjC_fact v u, hHjC_fact u v, map_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  · intro u hu
    have hwC_inj : wC u = 0 → u = 0 := by
      intro hu0
      funext α
      have hrec : ∑ ρ : Fin j → Fin n × Fin n, (∏ k, (B1 (α k) (ρ k) : ℂ)) * wC u ρ = u α := by
        simp only [wC]
        calc
          ∑ ρ : Fin j → Fin n × Fin n, (∏ k, (B1 (α k) (ρ k) : ℂ)) *
              ∑ γ : Fin j → Fin n × Fin n, (∏ k, (A1 (ρ k) (γ k) : ℂ)) * u γ
              = ∑ γ : Fin j → Fin n × Fin n,
                  (∑ ρ : Fin j → Fin n × Fin n,
                    (∏ k, (B1 (α k) (ρ k) : ℂ)) * (∏ k, (A1 (ρ k) (γ k) : ℂ))) * u γ := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun γ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ρ _ => ?_; ring
          _ = ∑ γ : Fin j → Fin n × Fin n, (∏ k, if α k = γ k then (1 : ℂ) else 0) * u γ := by
                refine Finset.sum_congr rfl fun γ _ => ?_
                rw [kron_mul_sum (fun p q => (B1 p q : ℂ)) (fun p q => (A1 p q : ℂ))]
                congr 1
                refine Finset.prod_congr rfl fun k _ => ?_
                have h := congrArg (algebraMap ℝ ℂ) (hB1A1 (α k) (γ k))
                simpa [map_sum, map_mul] using h
          _ = u α := by
                rw [Finset.sum_eq_single α]
                · simp only [↓reduceIte, Finset.prod_const_one, one_mul]
                · intro γ _ hγα
                  have hex : ∃ k : Fin j, α k ≠ γ k := by
                    by_contra h; push Not at h; exact hγα (funext fun k => (h k).symm)
                  rcases hex with ⟨k, hk⟩
                  have hp0 : (∏ m : Fin j, if α m = γ m then (1 : ℂ) else 0) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
                  rw [hp0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu0] at hrec
      simpa using hrec.symm
    rw [hHjC_fact u u]
    have hterm_im : ∀ ρ, (wC u ρ * starRingEnd ℂ (wC u ρ)).im = 0 := by
      intro ρ; simp [Complex.mul_im]; ring
    have hterm_re : ∀ ρ, (wC u ρ * starRingEnd ℂ (wC u ρ)).re =
        (wC u ρ).re ^ 2 + (wC u ρ).im ^ 2 := by
      intro ρ; simp [Complex.mul_re]; ring
    refine ⟨?_, ?_⟩
    · rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun ρ _ => hterm_im ρ
    · rw [Complex.re_sum]
      simp_rw [hterm_re]
      have hne_w : wC u ≠ 0 := fun h => hu (hwC_inj h)
      have hex : ∃ ρ, wC u ρ ≠ 0 := by
        by_contra h; push Not at h; exact hne_w (funext h)
      rcases hex with ⟨ρ₀, hρ₀⟩
      have hpos_ρ : 0 < (wC u ρ₀).re ^ 2 + (wC u ρ₀).im ^ 2 := by
        by_contra hle; push Not at hle
        have hre0 : (wC u ρ₀).re = 0 := by nlinarith [sq_nonneg (wC u ρ₀).re, sq_nonneg (wC u ρ₀).im]
        have him0 : (wC u ρ₀).im = 0 := by nlinarith [sq_nonneg (wC u ρ₀).re, sq_nonneg (wC u ρ₀).im]
        exact hρ₀ (Complex.ext hre0 him0)
      exact Finset.sum_pos' (fun ρ _ => by positivity) ⟨ρ₀, Finset.mem_univ _, hpos_ρ⟩

/-- **Pillar 1 Combined Theorem (Theorem 3.3(1)–(2), TeX lines 535–564).** -/
theorem pillar_1_polarized_hodge_tensor_projectors :
    ∀ (n j : ℕ), 1 ≤ n → 1 ≤ j →
      ∀ (ψ : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin n) (Fin n) ℝ),
        ψᵀ = -ψ →
        IsUnit ψ.det →
        C * C = -1 →
        Cᵀ * (ψ.map (algebraMap ℚ ℝ)) * C = ψ.map (algebraMap ℚ ℝ) →
        (∀ v : Fin n → ℝ, v ≠ 0 →
          0 < ∑ a : Fin n, ∑ b : Fin n,
            (C.mulVec v) a * ((ψ a b : ℝ) * v b)) →
        let Q1 : (Fin n × Fin n) → (Fin n × Fin n) → ℚ :=
          fun p q => if p.2 = q.2 then ψ p.1 q.1 else 0
        let C1 : (Fin n × Fin n) → (Fin n × Fin n) → ℝ :=
          fun p q => if p.2 = q.2 then C p.1 q.1 else 0
        let Wj : Submodule ℚ ((Fin j → Fin n × Fin n) → ℚ) :=
          ⨅ σ : Equiv.Perm (Fin j),
            LinearMap.ker (LinearMap.funLeft ℚ ℚ (fun α : Fin j → Fin n × Fin n => α ∘ σ) -
              LinearMap.id)
        let WjR : Submodule ℝ ((Fin j → Fin n × Fin n) → ℝ) :=
          ⨅ σ : Equiv.Perm (Fin j),
            LinearMap.ker (LinearMap.funLeft ℝ ℝ (fun α : Fin j → Fin n × Fin n => α ∘ σ) -
              LinearMap.id)
        let QjQ : ((Fin j → Fin n × Fin n) → ℚ) → ((Fin j → Fin n × Fin n) → ℚ) → ℚ :=
          fun u v => ∑ α, ∑ β, u α * v β * ∏ k : Fin j, Q1 (α k) (β k)
        let QjR : ((Fin j → Fin n × Fin n) → ℝ) → ((Fin j → Fin n × Fin n) → ℝ) → ℝ :=
          fun u v => ∑ α, ∑ β, u α * v β * ∏ k : Fin j, (Q1 (α k) (β k) : ℝ)
        let CjR : ((Fin j → Fin n × Fin n) → ℝ) → ((Fin j → Fin n × Fin n) → ℝ) :=
          fun u α => ∑ β, (∏ k : Fin j, C1 (α k) (β k)) * u β
        let CjC : ((Fin j → Fin n × Fin n) → ℂ) → ((Fin j → Fin n × Fin n) → ℂ) :=
          fun u α => ∑ β, (∏ k : Fin j, (C1 (α k) (β k) : ℂ)) * u β
        let HjC : ((Fin j → Fin n × Fin n) → ℂ) → ((Fin j → Fin n × Fin n) → ℂ) → ℂ :=
          fun u v =>
            ∑ α, ∑ β, CjC u α * (∏ k : Fin j, (Q1 (α k) (β k) : ℂ)) * starRingEnd ℂ (v β)
        let HjR : ((Fin j → Fin n × Fin n) → ℝ) → ((Fin j → Fin n × Fin n) → ℝ) → ℝ :=
          fun u v => QjR (CjR u) v
        Module.finrank ℚ Wj = Nat.choose (n ^ 2 + j - 1) j ∧
        (∀ u v, QjQ v u = (-1 : ℚ) ^ j * QjQ u v) ∧
        (∀ u α, CjR (CjR u) α = (-1 : ℝ) ^ j * u α) ∧
        (∀ u, u ∈ WjR → CjR u ∈ WjR) ∧
        (∀ u v, QjR (CjR u) (CjR v) = QjR u v) ∧
        (∀ u v, HjC v u = starRingEnd ℂ (HjC u v)) ∧
        (∀ u : (Fin j → Fin n × Fin n) → ℂ, u ≠ 0 →
          (HjC u u).im = 0 ∧ 0 < (HjC u u).re) ∧
        (∃ b : Fin (Nat.choose (n ^ 2 + j - 1) j) → ((Fin j → Fin n × Fin n) → ℝ),
          (∀ r, b r ∈ WjR) ∧
          Submodule.span ℝ (Set.range b) = WjR ∧
          ∀ r s, HjR (b r) (b s) = if r = s then 1 else 0) ∧
        ∀ (I : Submodule ℚ Wj),
          (∀ u : Wj, u ∈ I →
            CjR (fun α => (u.1 α : ℝ)) ∈
              Submodule.span ℝ ((fun w : Wj => fun α => (w.1 α : ℝ)) '' (I : Set Wj))) →
          (∀ u : Wj, u ∈ I → (∀ v : Wj, v ∈ I → QjQ u.1 v.1 = 0) → u = 0) ∧
          ∃! e : Wj →ₗ[ℚ] Wj,
            e.comp e = e ∧
            LinearMap.range e = I ∧
            (∀ w : Wj, e w = 0 ↔ ∀ u : Wj, u ∈ I → QjQ u.1 w.1 = 0) ∧
            Module.finrank ℚ I ≤ Nat.choose (n ^ 2 + j - 1) j ∧
            ∃ eR : ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ] ((Fin j → Fin n × Fin n) → ℝ),
              (∀ w ∈ WjR, eR w ∈ WjR) ∧
              (∀ w : Wj, ∀ α, eR (fun β => (w.1 β : ℝ)) α = ((e w).1 α : ℝ)) ∧
              (∀ w ∈ WjR, eR (CjR w) = CjR (eR w)) ∧
              (∀ u ∈ WjR, ∀ v ∈ WjR, HjR (eR u) v = HjR u (eR v)) ∧
              (∀ b : Fin (Nat.choose (n ^ 2 + j - 1) j) → ((Fin j → Fin n × Fin n) → ℝ),
                (∀ r, b r ∈ WjR) →
                Submodule.span ℝ (Set.range b) = WjR →
                (∀ r s, HjR (b r) (b s) = if r = s then 1 else 0) →
                ∑ r, ∑ s, (HjR (b r) (eR (b s))) ^ 2 = (Module.finrank ℚ I : ℝ)) := by
  intro n j hn _ ψ C hψ _ hC2 hCψ hpos
  change
    Module.finrank ℚ (WjSub ℚ n j) = Nat.choose (n ^ 2 + j - 1) j ∧
    (∀ u v, QjQfn j ψ v u = (-1 : ℚ) ^ j * QjQfn j ψ u v) ∧
    (∀ u α, CjRfn j C (CjRfn j C u) α = (-1 : ℝ) ^ j * u α) ∧
    (∀ u, u ∈ WjSub ℝ n j → CjRfn j C u ∈ WjSub ℝ n j) ∧
    (∀ u v, QjRfn j ψ (CjRfn j C u) (CjRfn j C v) = QjRfn j ψ u v) ∧
    (∀ u v, HjCfn j ψ C v u = starRingEnd ℂ (HjCfn j ψ C u v)) ∧
    (∀ u : (Fin j → Fin n × Fin n) → ℂ, u ≠ 0 →
      (HjCfn j ψ C u u).im = 0 ∧ 0 < (HjCfn j ψ C u u).re) ∧
    (∃ b : Fin (Nat.choose (n ^ 2 + j - 1) j) → ((Fin j → Fin n × Fin n) → ℝ),
      (∀ r, b r ∈ WjSub ℝ n j) ∧
      Submodule.span ℝ (Set.range b) = WjSub ℝ n j ∧
      ∀ r s, HjRfn j ψ C (b r) (b s) = if r = s then 1 else 0) ∧
    ∀ (I : Submodule ℚ (WjSub ℚ n j)),
      (∀ u : WjSub ℚ n j, u ∈ I →
        CjRfn j C (fun α => (u.1 α : ℝ)) ∈
          Submodule.span ℝ ((fun w : WjSub ℚ n j => fun α => (w.1 α : ℝ)) '' (I : Set (WjSub ℚ n j)))) →
      (∀ u : WjSub ℚ n j, u ∈ I → (∀ v : WjSub ℚ n j, v ∈ I → QjQfn j ψ u.1 v.1 = 0) → u = 0) ∧
      ∃! e : WjSub ℚ n j →ₗ[ℚ] WjSub ℚ n j,
        e.comp e = e ∧
        LinearMap.range e = I ∧
        (∀ w : WjSub ℚ n j, e w = 0 ↔ ∀ u : WjSub ℚ n j, u ∈ I → QjQfn j ψ u.1 w.1 = 0) ∧
        Module.finrank ℚ I ≤ Nat.choose (n ^ 2 + j - 1) j ∧
        ∃ eR : ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ] ((Fin j → Fin n × Fin n) → ℝ),
          (∀ w ∈ WjSub ℝ n j, eR w ∈ WjSub ℝ n j) ∧
          (∀ w : WjSub ℚ n j, ∀ α, eR (fun β => (w.1 β : ℝ)) α = ((e w).1 α : ℝ)) ∧
          (∀ w ∈ WjSub ℝ n j, eR (CjRfn j C w) = CjRfn j C (eR w)) ∧
          (∀ u ∈ WjSub ℝ n j, ∀ v ∈ WjSub ℝ n j, HjRfn j ψ C (eR u) v = HjRfn j ψ C u (eR v)) ∧
          (∀ b : Fin (Nat.choose (n ^ 2 + j - 1) j) → ((Fin j → Fin n × Fin n) → ℝ),
            (∀ r, b r ∈ WjSub ℝ n j) →
            Submodule.span ℝ (Set.range b) = WjSub ℝ n j →
            (∀ r s, HjRfn j ψ C (b r) (b s) = if r = s then 1 else 0) →
            ∑ r, ∑ s, (HjRfn j ψ C (b r) (eR (b s))) ^ 2 = (Module.finrank ℚ I : ℝ))
  have hcard_sq : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [sq]
  have hcard_ge1 : 1 ≤ Fintype.card (Fin n × Fin n) := by rw [hcard_sq]; nlinarith
  have hfin_Wj : Module.finrank ℚ (WjSub ℚ n j) = Nat.choose (n ^ 2 + j - 1) j := by
    have h := sym_subspace_finrank ℚ (Fin n × Fin n) j hcard_ge1
    rw [hcard_sq] at h
    exact h
  have hfin_WjR : Module.finrank ℝ (WjSub ℝ n j) = Nat.choose (n ^ 2 + j - 1) j := by
    have h := sym_subspace_finrank ℝ (Fin n × Fin n) j hcard_ge1
    rw [hcard_sq] at h
    exact h
  have hHjC_pair := HjC_hermitian_and_pos_lem j ψ C hψ hC2 hCψ hpos
  have hHjC_herm := hHjC_pair.1
  have hHjC_pos := hHjC_pair.2
  have hHjR_eq_HjC : ∀ u v : (Fin j → Fin n × Fin n) → ℝ,
      (HjRfn j ψ C u v : ℂ) = HjCfn j ψ C (fun α => (u α : ℂ)) (fun α => (v α : ℂ)) := by
    intro u v
    simp only [HjRfn, QjRfn, CjRfn, HjCfn, CjCfn]
    push_cast
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp [Complex.conj_ofReal]; ring
  have hHjR_sym : ∀ u v, HjRfn j ψ C u v = HjRfn j ψ C v u := by
    intro u v
    apply Complex.ofReal_injective
    rw [hHjR_eq_HjC u v, hHjR_eq_HjC v u, hHjC_herm (fun α => (u α : ℂ)) (fun α => (v α : ℂ)),
      ← hHjR_eq_HjC u v, Complex.conj_ofReal]
  have hHjR_pos : ∀ u, u ≠ 0 → 0 < HjRfn j ψ C u u := by
    intro u hu
    have huC : (fun α => (u α : ℂ)) ≠ 0 := by
      intro h; apply hu; funext α; exact Complex.ofReal_injective (congrFun h α)
    have hre := (hHjC_pos (fun α => (u α : ℂ)) huC).2
    rw [← hHjR_eq_HjC u u, Complex.ofReal_re] at hre
    exact hre
  let HjR_bilin : ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ]
      ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => HjRfn j ψ C u v
          map_add' := fun v1 v2 => by
            simp only [HjRfn, QjRfn, Pi.add_apply]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [HjRfn, QjRfn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring }
      map_add' := fun u1 u2 => LinearMap.ext fun v => by
        change HjRfn j ψ C (u1 + u2) v = HjRfn j ψ C u1 v + HjRfn j ψ C u2 v
        simp only [HjRfn, QjRfn, CjRfn, Pi.add_apply]
        have hadd : ∀ α : Fin j → Fin n × Fin n,
            ∑ β : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (β k)) * (u1 β + u2 β) =
            (∑ β : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (β k)) * u1 β) +
            (∑ β : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (β k)) * u2 β) := by
          intro α; simp_rw [mul_add, Finset.sum_add_distrib]
        simp_rw [hadd, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => LinearMap.ext fun v => by
        change HjRfn j ψ C (c • u) v = c * HjRfn j ψ C u v
        simp only [HjRfn, QjRfn, CjRfn, Pi.smul_apply, smul_eq_mul]
        have hsm : ∀ α : Fin j → Fin n × Fin n,
            ∑ β : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (β k)) * (c * u β) =
            c * ∑ β : Fin j → Fin n × Fin n, (∏ k, C1fn C (α k) (β k)) * u β := by
          intro α; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_; ring
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hsm α]; ring }
  have hbasis_WjR :=
    gram_schmidt_exists_aux HjR_bilin hHjR_sym hHjR_pos
      (Nat.choose (n ^ 2 + j - 1) j) (WjSub ℝ n j) hfin_WjR
  refine ⟨hfin_Wj, QjQ_parity_lem j ψ hψ, CjR_sq_lem j C hC2, CjR_pres_WjR_lem j C,
    QjR_Cinv_lem j ψ C hCψ, hHjC_herm, hHjC_pos, hbasis_WjR, ?_⟩
  -- Part (1d): Rational nondegeneracy, rational descent of unique e, real extension eR, Hodge norm
  intro I hI_C
  let emb : WjSub ℚ n j → ((Fin j → Fin n × Fin n) → ℝ) := fun w α => (w.1 α : ℝ)
  let IR : Submodule ℝ ((Fin j → Fin n × Fin n) → ℝ) := Submodule.span ℝ (emb '' (I : Set (WjSub ℚ n j)))
  have hQjR_emb : ∀ u v : WjSub ℚ n j, (QjQfn j ψ u.1 v.1 : ℝ) = QjRfn j ψ (emb u) (emb v) := by
    intro u v; simp only [QjQfn, QjRfn, emb]; push_cast; rfl
  have hCjR_lin_add : ∀ u v, CjRfn j C (u + v) = CjRfn j C u + CjRfn j C v := by
    intro u v; funext α; simp only [CjRfn, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hCjR_lin_smul : ∀ (c : ℝ) u, CjRfn j C (c • u) = c • CjRfn j C u := by
    intro c u; funext α; simp only [CjRfn, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_; ring
  have hIR_C : ∀ u ∈ IR, CjRfn j C u ∈ IR := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨w, hwI, rfl⟩; exact hI_C w hwI
    · have h0 : CjRfn j C 0 = 0 := by funext α; simp [CjRfn]
      rw [h0]; exact IR.zero_mem
    · intro x y _ _ hx hy; rw [hCjR_lin_add]; exact IR.add_mem hx hy
    · intro c x _ hx; rw [hCjR_lin_smul]; exact IR.smul_mem c hx
  have hIR_le_WjR : IR ≤ WjSub ℝ n j := by
    rw [Submodule.span_le]
    rintro _ ⟨w, _, rfl⟩
    change emb w ∈ WjSub ℝ n j
    simp only [WjSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
    intro σ
    funext α
    have hm := w.2
    simp only [WjSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero] at hm
    have hw := congrFun (hm σ) α
    change (w.1 (α ∘ σ) : ℝ) = (w.1 α : ℝ)
    exact congrArg (algebraMap ℚ ℝ) hw
  have hQ_nondeg : ∀ u : WjSub ℚ n j, u ∈ I →
      (∀ v : WjSub ℚ n j, v ∈ I → QjQfn j ψ u.1 v.1 = 0) → u = 0 := by
    intro u huI horth
    have horthR : ∀ vR ∈ IR, QjRfn j ψ (emb u) vR = 0 := by
      intro vR hvR
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hvR
      · rintro _ ⟨v, hvI, rfl⟩; rw [← hQjR_emb, horth v hvI, Rat.cast_zero]
      · simp [QjRfn]
      · intro x y _ _ hx hy
        have hadd : QjRfn j ψ (emb u) (x + y) = QjRfn j ψ (emb u) x + QjRfn j ψ (emb u) y := by
          simp only [QjRfn, Pi.add_apply]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
        rw [hadd, hx, hy, add_zero]
      · intro c x _ hx
        have hsm : QjRfn j ψ (emb u) (c • x) = c * QjRfn j ψ (emb u) x := by
          simp only [QjRfn, Pi.smul_apply, smul_eq_mul]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring
        rw [hsm, hx, mul_zero]
    have h0 : QjRfn j ψ (emb u) (CjRfn j C (emb u)) = 0 := horthR _ (hI_C u huI)
    have hH0 : HjRfn j ψ C (emb u) (emb u) = 0 := by
      dsimp only [HjRfn]; rw [QjR_parity_lem j ψ hψ, h0, mul_zero]
    have hemb0 : emb u = 0 := by
      by_contra hne; linarith [hHjR_pos (emb u) hne]
    apply Subtype.ext; funext α
    simpa [emb] using congrFun hemb0 α
  refine ⟨hQ_nondeg, ?_⟩
  let QjQ_bilin : WjSub ℚ n j →ₗ[ℚ] WjSub ℚ n j →ₗ[ℚ] ℚ :=
    { toFun := fun u =>
        { toFun := fun v => QjQfn j ψ u.1 v.1
          map_add' := fun v1 v2 => by
            simp only [QjQfn, Submodule.coe_add, Pi.add_apply]
            simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [QjQfn, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring }
      map_add' := fun u1 u2 => LinearMap.ext fun v => by
        change QjQfn j ψ (u1.1 + u2.1) v.1 = QjQfn j ψ u1.1 v.1 + QjQfn j ψ u2.1 v.1
        simp only [QjQfn, Pi.add_apply]; simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => LinearMap.ext fun v => by
        change QjQfn j ψ (c • u.1) v.1 = c * QjQfn j ψ u.1 v.1
        simp only [QjQfn, Pi.smul_apply, smul_eq_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring }
  have : Module.Free ℚ I := Module.Free.of_divisionRing ℚ I
  let d := Module.finrank ℚ I
  let bI : Module.Basis (Fin d) ℚ I := Module.finBasis ℚ I
  let P : Fin d → WjSub ℚ n j := fun α => (bI α).1
  have hI_exp : ∀ (u : WjSub ℚ n j) (hu : u ∈ I), u = ∑ α : Fin d, bI.repr ⟨u, hu⟩ α • P α := by
    intro u hu
    have h := congrArg Subtype.val (bI.sum_repr ⟨u, hu⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h.symm
  let M_Q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun α β => QjQfn j ψ (P α).1 (P β).1
  have hMQ_unit : IsUnit M_Q.det := by
    have hinj : Function.Injective M_Q.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      change M_Q.mulVec c = 0 at hc
      let v : WjSub ℚ n j := ∑ β : Fin d, c β • P β
      have hvI : v ∈ I := Submodule.sum_mem I fun β _ => I.smul_mem _ (bI β).2
      have horth : ∀ u : WjSub ℚ n j, u ∈ I → QjQfn j ψ u.1 v.1 = 0 := by
        intro u hu
        have hu_val : u = ∑ α : Fin d, bI.repr ⟨u, hu⟩ α • P α := hI_exp u hu
        rw [hu_val]
        change QjQ_bilin (∑ α : Fin d, bI.repr ⟨u, hu⟩ α • P α) v = 0
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun α _ => ?_
        have hrow : QjQ_bilin (P α) v = 0 := by
          simp only [v, map_sum, map_smul, smul_eq_mul]
          have hα := congrFun hc α
          simpa [Matrix.mulVec, dotProduct, M_Q, QjQ_bilin, mul_comm] using hα
        rw [hrow, mul_zero]
      have hv0 : v = 0 := hQ_nondeg v hvI fun w hw => by
        rw [QjQ_parity_lem j ψ hψ, horth w hw, mul_zero]
      have hcomb : ∑ β : Fin d, c β • bI β = 0 := by
        apply Subtype.ext; simpa [v, P] using hv0
      funext β
      have hβ := congrArg (fun x => bI.repr x β) hcomb
      simpa [Finsupp.single_apply] using hβ
    have hsurj : Function.Surjective M_Q.mulVecLin := LinearMap.injective_iff_surjective.1 hinj
    let eM : (Fin d → ℚ) ≃ₗ[ℚ] (Fin d → ℚ) := LinearEquiv.ofBijective M_Q.mulVecLin ⟨hinj, hsurj⟩
    let N : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun α β => eM.symm (Pi.single β 1) α
    have hMN : M_Q * N = 1 := by
      ext α β
      have h1 : M_Q.mulVecLin (eM.symm (Pi.single β 1)) = Pi.single β 1 := eM.apply_symm_apply _
      have h2 := congrFun h1 α
      simpa [N, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    have hdet : M_Q.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  let Minv : Matrix (Fin d) (Fin d) ℚ := M_Q⁻¹
  have hMinv_M : Minv * M_Q = 1 := Matrix.nonsing_inv_mul M_Q hMQ_unit
  let e : WjSub ℚ n j →ₗ[ℚ] WjSub ℚ n j :=
    { toFun := fun w => ∑ α : Fin d, ∑ β : Fin d, (Minv β α * QjQ_bilin (P α) w) • P β
      map_add' := fun w1 w2 => by simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
        rw [smul_smul]; congr 1; ring }
  have he_mem_I : ∀ w, e w ∈ I := fun w => by
    change (∑ α : Fin d, ∑ β : Fin d, (Minv β α * QjQ_bilin (P α) w) • P β) ∈ I
    exact Submodule.sum_mem I fun α _ => Submodule.sum_mem I fun β _ => I.smul_mem _ (bI β).2
  have he_fix_P : ∀ γ : Fin d, e (P γ) = P γ := by
    intro γ
    simp only [e, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    have hrew :
        ∑ β : Fin d, ∑ α : Fin d, (Minv β α * QjQ_bilin (P α) (P γ)) • P β =
          ∑ β : Fin d, (∑ α : Fin d, Minv β α * M_Q α γ) • P β := by
      refine Finset.sum_congr rfl fun β _ => ?_; rw [Finset.sum_smul]; rfl
    rw [hrew]
    have hmul : ∀ β : Fin d, ∑ α : Fin d, Minv β α * M_Q α γ = if β = γ then 1 else 0 := by
      intro β; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hMinv_M β) γ
    simp_rw [hmul]; simp
  have he_fix_I : ∀ u, u ∈ I → e u = u := by
    intro u hu
    have hu_exp : u = ∑ γ : Fin d, bI.repr ⟨u, hu⟩ γ • P γ := hI_exp u hu
    rw [hu_exp, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_; rw [map_smul, he_fix_P γ]
  have he_idem : e.comp e = e := by
    ext w α; exact congrFun (congrArg Subtype.val (he_fix_I (e w) (he_mem_I w))) α
  have he_range : LinearMap.range e = I := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩; exact he_mem_I w
    · intro u hu; exact ⟨u, he_fix_I u hu⟩
  have he_ker : ∀ w, e w = 0 ↔ ∀ u, u ∈ I → QjQfn j ψ u.1 w.1 = 0 := by
    intro w; constructor
    · intro hw0 u hu
      have hu_exp : u = ∑ γ : Fin d, bI.repr ⟨u, hu⟩ γ • P γ := hI_exp u hu
      have hcoeff0 : ∀ β : Fin d, ∑ α : Fin d, Minv β α * QjQ_bilin (P α) w = 0 := by
        have hsum0 : ∑ β : Fin d, (∑ α : Fin d, Minv β α * QjQ_bilin (P α) w) • bI β = 0 := by
          apply Subtype.ext
          have h1 : (∑ β : Fin d, (∑ α : Fin d, Minv β α * QjQ_bilin (P α) w) • P β) = e w := by
            simp only [e, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => ?_; rw [Finset.sum_smul]
          simpa [P, h1] using hw0
        intro β
        have hβ := congrArg (fun x => bI.repr x β) hsum0
        simpa [Finsupp.single_apply] using hβ
      have hPw0 : ∀ α : Fin d, QjQ_bilin (P α) w = 0 := by
        let qv : Fin d → ℚ := fun α => QjQ_bilin (P α) w
        have hMinv_qv : Minv.mulVec qv = 0 := funext fun β => hcoeff0 β
        have hMMinv : M_Q * Minv = 1 := Matrix.mul_nonsing_inv M_Q hMQ_unit
        have hqv0 : qv = 0 := by
          calc
            qv = (1 : Matrix (Fin d) (Fin d) ℚ).mulVec qv := (Matrix.one_mulVec qv).symm
            _ = (M_Q * Minv).mulVec qv := by rw [hMMinv]
            _ = M_Q.mulVec (Minv.mulVec qv) := (Matrix.mulVec_mulVec qv M_Q Minv).symm
            _ = 0 := by rw [hMinv_qv, Matrix.mulVec_zero]
        intro α; exact congrFun hqv0 α
      rw [hu_exp]
      change QjQ_bilin (∑ γ : Fin d, bI.repr ⟨u, hu⟩ γ • P γ) w = 0
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hPw0, mul_zero, Finset.sum_const_zero]
    · intro horth
      simp only [e, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have h0 : QjQ_bilin (P α) w = 0 := horth (P α) (bI α).2
      rw [h0, mul_zero, zero_smul]
  have hfin_I_le : Module.finrank ℚ I ≤ Nat.choose (n ^ 2 + j - 1) j := by
    rw [← hfin_Wj]; exact Submodule.finrank_le I
  let QjR_bilin : ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ]
      ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => QjRfn j ψ u v
          map_add' := fun v1 v2 => by
            simp only [QjRfn, Pi.add_apply]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [QjRfn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring }
      map_add' := fun u1 u2 => LinearMap.ext fun v => by
        change QjRfn j ψ (u1 + u2) v = QjRfn j ψ u1 v + QjRfn j ψ u2 v
        simp only [QjRfn, Pi.add_apply]; simp_rw [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => LinearMap.ext fun v => by
        change QjRfn j ψ (c • u) v = c * QjRfn j ψ u v
        simp only [QjRfn, Pi.smul_apply, smul_eq_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_; ring }
  let eR : ((Fin j → Fin n × Fin n) → ℝ) →ₗ[ℝ] ((Fin j → Fin n × Fin n) → ℝ) :=
    { toFun := fun w =>
        ∑ α : Fin d, ∑ β : Fin d, ((Minv β α : ℝ) * QjR_bilin (emb (P α)) w) • emb (P β)
      map_add' := fun w1 w2 => by simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
        rw [smul_smul]; congr 1; ring }
  have heR_mem_IR : ∀ w, eR w ∈ IR := fun w => by
    change (∑ α : Fin d, ∑ β : Fin d,
      ((Minv β α : ℝ) * QjR_bilin (emb (P α)) w) • emb (P β)) ∈ IR
    exact Submodule.sum_mem IR fun α _ => Submodule.sum_mem IR fun β _ =>
      IR.smul_mem _ (Submodule.subset_span ⟨P β, (bI β).2, rfl⟩)
  have heR_mem_WjR : ∀ w ∈ WjSub ℝ n j, eR w ∈ WjSub ℝ n j := fun w _ => hIR_le_WjR (heR_mem_IR w)
  have heR_ext : ∀ (w : WjSub ℚ n j) α, eR (emb w) α = ((e w).1 α : ℝ) := by
    intro w α
    simp only [eR, e, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcoe : ((∑ γ : Fin d, ∑ β : Fin d, (Minv β γ * QjQ_bilin (P γ) w) • P β).1 α : ℝ) =
        ∑ γ : Fin d, ∑ β : Fin d, ((Minv β γ : ℝ) * (QjQ_bilin (P γ) w : ℝ)) * (P β).1 α := by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast; rfl
    rw [hcoe]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => ?_
    rw [show QjR_bilin (emb (P γ)) (emb w) = (QjQ_bilin (P γ) w : ℝ) from (hQjR_emb (P γ) w).symm]
  have heR_fix_IR : ∀ u ∈ IR, eR u = u := by
    intro u hu
    refine Submodule.span_induction ?_ (map_zero eR) (fun x y _ _ hx hy => by rw [map_add, hx, hy])
      (fun c x _ hx => by rw [map_smul, hx]) hu
    rintro _ ⟨w, hwI, rfl⟩; funext α; rw [heR_ext w α, he_fix_I w hwI]
  have heR_Qorth : ∀ w u, u ∈ IR → QjRfn j ψ u (w - eR w) = 0 := by
    intro w u hu
    have hP : ∀ γ : Fin d, QjRfn j ψ (emb (P γ)) (eR w) = QjRfn j ψ (emb (P γ)) w := by
      intro γ
      change QjR_bilin (emb (P γ)) (eR w) = QjR_bilin (emb (P γ)) w
      simp only [eR, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
      have hstep :
          ∑ α : Fin d, ∑ β : Fin d, (Minv β α : ℝ) * QjR_bilin (emb (P α)) w *
              QjR_bilin (emb (P γ)) (emb (P β)) =
            ∑ α : Fin d, QjR_bilin (emb (P α)) w *
              (∑ β : Fin d, (M_Q γ β : ℝ) * (Minv β α : ℝ)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show QjR_bilin (emb (P γ)) (emb (P β)) = (M_Q γ β : ℝ) from (hQjR_emb (P γ) (P β)).symm]
        ring
      rw [hstep]
      have hMMinv : M_Q * Minv = 1 := Matrix.mul_nonsing_inv M_Q hMQ_unit
      have hprod : ∀ α : Fin d, ∑ β : Fin d, (M_Q γ β : ℝ) * (Minv β α : ℝ) =
          if γ = α then 1 else 0 := by
        intro α
        have h := congrArg (algebraMap ℚ ℝ) (congrFun (congrFun hMMinv γ) α)
        simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using h
      simp_rw [hprod]; simp
    have hsub : ∀ v, v ∈ IR → QjRfn j ψ v (eR w) = QjRfn j ψ v w := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp [QjRfn]) ?_ ?_ hv
      · rintro _ ⟨v0, hv0I, rfl⟩
        have hv_exp : v0 = ∑ γ : Fin d, bI.repr ⟨v0, hv0I⟩ γ • P γ := hI_exp v0 hv0I
        have hemb_exp : emb v0 = ∑ γ : Fin d, (bI.repr ⟨v0, hv0I⟩ γ : ℝ) • emb (P γ) := by
          funext α
          conv_lhs => rw [hv_exp]
          simp only [emb, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          push_cast; rfl
        rw [hemb_exp]
        change QjR_bilin (∑ γ : Fin d, (bI.repr ⟨v0, hv0I⟩ γ : ℝ) • emb (P γ)) (eR w) =
          QjR_bilin (∑ γ : Fin d, (bI.repr ⟨v0, hv0I⟩ γ : ℝ) • emb (P γ)) w
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [show QjR_bilin (emb (P γ)) (eR w) = QjR_bilin (emb (P γ)) w from hP γ]
      · intro x y _ _ hx hy
        change QjR_bilin (x + y) (eR w) = QjR_bilin (x + y) w
        simp only [map_add, LinearMap.add_apply]
        exact congrArg₂ (· + ·) hx hy
      · intro c x _ hx
        change QjR_bilin (c • x) (eR w) = QjR_bilin (c • x) w
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (c * ·) hx
    change QjR_bilin u (w - eR w) = 0
    rw [map_sub, sub_eq_zero]
    exact (hsub u hu).symm
  have heR_Horth : ∀ w u, u ∈ IR → HjRfn j ψ C u (w - eR w) = 0 :=
    fun w u hu => heR_Qorth w (CjRfn j C u) (hIR_C u hu)
  have heR_selfadj : ∀ u ∈ WjSub ℝ n j, ∀ v ∈ WjSub ℝ n j,
      HjRfn j ψ C (eR u) v = HjRfn j ψ C u (eR v) := by
    intro u _ v _
    have h1 : HjRfn j ψ C (eR u) v = HjRfn j ψ C (eR u) (eR v) := by
      have h0 := heR_Horth v (eR u) (heR_mem_IR u)
      change HjR_bilin (eR u) (v - eR v) = 0 at h0
      rw [map_sub, sub_eq_zero] at h0; exact h0
    have h2 : HjRfn j ψ C u (eR v) = HjRfn j ψ C (eR u) (eR v) := by
      rw [hHjR_sym u (eR v), hHjR_sym (eR u) (eR v)]
      have h0 := heR_Horth u (eR v) (heR_mem_IR v)
      change HjR_bilin (eR v) (u - eR u) = 0 at h0
      rw [map_sub, sub_eq_zero] at h0; exact h0
    rw [h1, h2]
  have heR_comm_C : ∀ w ∈ WjSub ℝ n j, eR (CjRfn j C w) = CjRfn j C (eR w) := by
    intro w _
    have hfix : eR (CjRfn j C (eR w)) = CjRfn j C (eR w) :=
      heR_fix_IR _ (hIR_C (eR w) (heR_mem_IR w))
    have hrem : eR (CjRfn j C (w - eR w)) = 0 := by
      have horth : ∀ u ∈ IR, QjRfn j ψ u (CjRfn j C (w - eR w)) = 0 := by
        intro u hu
        have hCu : CjRfn j C u ∈ IR := hIR_C u hu
        have hC2u : CjRfn j C (CjRfn j C u) = (-1 : ℝ) ^ j • u := by
          funext α; simpa using CjR_sq_lem j C hC2 u α
        have h1 : QjRfn j ψ (CjRfn j C (CjRfn j C u)) (CjRfn j C (w - eR w)) =
            QjRfn j ψ (CjRfn j C u) (w - eR w) := QjR_Cinv_lem j ψ C hCψ (CjRfn j C u) (w - eR w)
        rw [hC2u] at h1
        have hsm : QjRfn j ψ ((-1 : ℝ) ^ j • u) (CjRfn j C (w - eR w)) =
            (-1 : ℝ) ^ j * QjRfn j ψ u (CjRfn j C (w - eR w)) := by
          change QjR_bilin ((-1 : ℝ) ^ j • u) _ = (-1 : ℝ) ^ j * QjR_bilin u _
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hsm, heR_Qorth w (CjRfn j C u) hCu] at h1
        have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
        exact (mul_eq_zero.1 h1).resolve_left hne
      change (∑ α : Fin d, ∑ β : Fin d,
        ((Minv β α : ℝ) * QjR_bilin (emb (P α)) (CjRfn j C (w - eR w))) • emb (P β)) = 0
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have h0 : QjR_bilin (emb (P α)) (CjRfn j C (w - eR w)) = 0 :=
        horth (emb (P α)) (Submodule.subset_span ⟨P α, (bI α).2, rfl⟩)
      rw [h0, mul_zero, zero_smul]
    have hsub : CjRfn j C (w - eR w) = CjRfn j C w - CjRfn j C (eR w) := by
      have hneg : CjRfn j C (-(eR w)) = -(CjRfn j C (eR w)) := by
        simpa using hCjR_lin_smul (-1 : ℝ) (eR w)
      rw [sub_eq_add_neg, hCjR_lin_add, hneg, ← sub_eq_add_neg]
    rw [hsub, map_sub, hfix, sub_eq_zero] at hrem
    exact hrem
  have hfin_IR : Module.finrank ℝ IR = d := by
    have hlin : LinearIndependent ℝ (fun α : Fin d => emb (P α)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hM_mul : ∀ γ : Fin d, ∑ β : Fin d, (M_Q γ β : ℝ) * c β = 0 := by
        intro γ
        have h0 : QjR_bilin (emb (P γ)) (∑ β : Fin d, c β • emb (P β)) = 0 := by
          rw [hc, map_zero]
        simp only [map_sum, map_smul, smul_eq_mul] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [show QjR_bilin (emb (P γ)) (emb (P β)) = (M_Q γ β : ℝ) from (hQjR_emb (P γ) (P β)).symm]
        ring
      let MR : Matrix (Fin d) (Fin d) ℝ := M_Q.map (algebraMap ℚ ℝ)
      let MinvR : Matrix (Fin d) (Fin d) ℝ := Minv.map (algebraMap ℚ ℝ)
      have hMinvMR : MinvR * MR = 1 := by
        have h := congrArg (Matrix.map · (algebraMap ℚ ℝ)) hMinv_M
        ext a b
        simpa [MR, MinvR, Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using
          congrFun (congrFun h a) b
      have hMR_c : MR.mulVec c = 0 := funext fun γ => by
        simpa [MR, Matrix.mulVec, dotProduct] using hM_mul γ
      have hc0 : c = 0 := by
        calc
          c = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec c := (Matrix.one_mulVec c).symm
          _ = (MinvR * MR).mulVec c := by rw [hMinvMR]
          _ = MinvR.mulVec (MR.mulVec c) := (Matrix.mulVec_mulVec c MinvR MR).symm
          _ = 0 := by rw [hMR_c, Matrix.mulVec_zero]
      intro α; exact congrFun hc0 α
    have hspan_IR : Submodule.span ℝ (Set.range (fun α : Fin d => emb (P α))) = IR := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨α, rfl⟩
        exact Submodule.subset_span ⟨P α, (bI α).2, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨v0, hv0I, rfl⟩
        have hv_exp : v0 = ∑ γ : Fin d, bI.repr ⟨v0, hv0I⟩ γ • P γ := hI_exp v0 hv0I
        have hemb_exp : emb v0 = ∑ γ : Fin d, (bI.repr ⟨v0, hv0I⟩ γ : ℝ) • emb (P γ) := by
          funext α
          conv_lhs => rw [hv_exp]
          simp only [emb, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul]
          push_cast; rfl
        rw [hemb_exp]
        exact Submodule.sum_mem _ fun γ _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
    rw [← hspan_IR, finrank_span_eq_card hlin]; simp
  have hnorm_id :
      ∀ b : Fin (Nat.choose (n ^ 2 + j - 1) j) → ((Fin j → Fin n × Fin n) → ℝ),
        (∀ r, b r ∈ WjSub ℝ n j) →
        Submodule.span ℝ (Set.range b) = WjSub ℝ n j →
        (∀ r s, HjRfn j ψ C (b r) (b s) = if r = s then 1 else 0) →
        ∑ r, ∑ s, (HjRfn j ψ C (b r) (eR (b s))) ^ 2 = (Module.finrank ℚ I : ℝ) := by
    intro b hbW hbspan hbortho
    rcases gram_schmidt_exists_aux HjR_bilin hHjR_sym hHjR_pos d IR hfin_IR with
      ⟨c, hcIR, hcspan, hcortho⟩
    have hHb : ∀ u v, HjR_bilin u v = HjRfn j ψ C u v := fun _ _ => rfl
    have hinner : ∀ s, ∑ r, (HjRfn j ψ C (b r) (eR (b s))) ^ 2 =
        ∑ k : Fin d, (HjRfn j ψ C (b s) (c k)) ^ 2 := by
      intro s
      have hp := parseval_identity HjR_bilin (WjSub ℝ n j) b hbspan hbortho
        (eR (b s)) (eR (b s)) (heR_mem_WjR (b s) (hbW s))
      have hsq : ∑ r, (HjRfn j ψ C (b r) (eR (b s))) ^ 2 =
          HjRfn j ψ C (eR (b s)) (eR (b s)) := by
        simpa [hHb, sq] using hp.symm
      rw [hsq]
      have hpc := parseval_identity HjR_bilin IR c hcspan hcortho
        (eR (b s)) (eR (b s)) (heR_mem_IR (b s))
      have heq_c : ∀ k : Fin d, HjRfn j ψ C (c k) (eR (b s)) = HjRfn j ψ C (b s) (c k) := by
        intro k
        have h0 := heR_Horth (b s) (c k) (hcIR k)
        change HjR_bilin (c k) (b s - eR (b s)) = 0 at h0
        rw [map_sub, sub_eq_zero, hHb, hHb] at h0
        rw [← h0, hHjR_sym]
      simpa [hHb, sq, heq_c] using hpc
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have houter : ∀ k : Fin d, ∑ s, (HjRfn j ψ C (b s) (c k)) ^ 2 = 1 := by
      intro k
      have hp := parseval_identity HjR_bilin (WjSub ℝ n j) b hbspan hbortho
        (c k) (c k) (hIR_le_WjR (hcIR k))
      have hck : HjRfn j ψ C (c k) (c k) = 1 := by simpa [hHb] using hcortho k k
      simpa [hHb, sq, hck] using hp.symm
    simp_rw [houter]; simp [d]
  refine ⟨e, ⟨he_idem, he_range, he_ker, hfin_I_le,
    ⟨eR, heR_mem_WjR, heR_ext, heR_comm_C, heR_selfadj, hnorm_id⟩⟩, ?_⟩
  intro e' ⟨he'_idem, he'_range, he'_ker, _, _⟩
  ext w α
  have hdec : w = e w + (w - e w) := by simp
  have he'_ew : e' (e w) = e w := by
    have hmem : e w ∈ LinearMap.range e' := by rw [he'_range]; exact he_mem_I w
    rcases hmem with ⟨u, hu⟩
    rw [← hu]
    exact congrFun (congrArg DFunLike.coe he'_idem) u
  have he'_rem : e' (w - e w) = 0 := by
    rw [he'_ker]
    intro u hu
    have h0 : e (w - e w) = 0 := by
      rw [map_sub]
      have h1 : e (e w) = e w := congrFun (congrArg DFunLike.coe he_idem) w
      rw [h1, sub_self]
    exact (he_ker (w - e w)).1 h0 u hu
  have he'_eq : e' w = e w := by
    conv_lhs => rw [hdec]; rw [map_add, he'_ew, he'_rem, add_zero]
  exact congrFun (congrArg Subtype.val he'_eq) α

end AbelianPeriodCore
