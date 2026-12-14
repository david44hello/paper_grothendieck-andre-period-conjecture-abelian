-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polarized orthogonal Hodge projectors, exact stabilizer, and semidirect similitude splitting

Standalone pure-Mathlib proof of
`HodgeProjector.polarized_projector_stabilizer_and_similitude_splitting`
matching `RegistryChallenge.lean` byte-for-byte on public imports, definitions,
and theorem type.
-/

@[expose] public section

namespace HodgeProjector

universe u v w

open scoped BigOperators

/-- Right `Q`-orthogonal complement `I^{⊥_Q} = {w : V | ∀ u ∈ I, Q u w = 0}` of a
subspace `I ≤ V` under a real bilinear form `Q`. -/
def rightOrtho {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (I : Submodule ℝ V) : Submodule ℝ V :=
  ⨅ u : I, LinearMap.ker (Q u.1)

/-- Gram matrix `M_{αβ} = Q(P_α, P_β)` of a tuple `P : Fin d → V` under `Q`. -/
def gramMatrix {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {d : ℕ} (P : Fin d → V) : Matrix (Fin d) (Fin d) ℝ :=
  fun α β => Q (P α) (P β)

/-- Explicit `Q`-orthogonal Gram-inverse projector formula
`w ↦ ∑_{α,β} (M_inv)_{βα} Q(P_α, w) P_β` (valid for both symmetric and
skew-symmetric `Q`). -/
def gramProjectorFun {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {d : ℕ} (P : Fin d → V)
    (M_inv : Matrix (Fin d) (Fin d) ℝ) (w : V) : V :=
  ∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) w) • P β

/-- Vanishing subspace `I(G) = {u : W | ∀ h ∈ G, ev u h = 0}` associated to a
subgroup `G ≤ G_amb` and an evaluation map `ev : W →ₗ[ℝ] (G_amb → ℝ)`. -/
def vanishingSubspace {G_amb : Type v} {W : Type w} [Group G_amb]
    [AddCommGroup W] [Module ℝ W]
    (G : Subgroup G_amb) (ev : W →ₗ[ℝ] (G_amb → ℝ)) : Submodule ℝ W :=
  ⨅ h : G, LinearMap.ker ((LinearMap.proj h.1).comp ev)

/-- Multiplication `(g, η) · (g', η') = (g g', η + t(g) • η')` in the similitude
semidirect product `G ⋉ K^r`. -/
def semidirectMul {G : Type u} {K : Type v} [Group G] [Field K] {r : ℕ}
    (t : G →* Kˣ) (x y : G × (Fin r → K)) : G × (Fin r → K) :=
  (x.1 * y.1, x.2 + (t x.1 : K) • y.2)

/-- Inverse `(g⁻¹, -t(g)⁻¹ • η)` in the similitude semidirect product `G ⋉ K^r`. -/
def semidirectInv {G : Type u} {K : Type v} [Group G] [Field K] {r : ℕ}
    (t : G →* Kˣ) (x : G × (Fin r → K)) : G × (Fin r → K) :=
  (x.1⁻¹, -((t x.1⁻¹ : K) • x.2))

private lemma mem_rightOrtho {V : Type u} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (I : Submodule ℝ V) (w : V) :
    w ∈ rightOrtho Q I ↔ ∀ u ∈ I, Q u w = 0 := by
  simp only [rightOrtho, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

private lemma mem_vanishingSubspace {G_amb : Type v} {W : Type w} [Group G_amb]
    [AddCommGroup W] [Module ℝ W]
    (G : Subgroup G_amb) (ev : W →ₗ[ℝ] (G_amb → ℝ)) (u : W) :
    u ∈ vanishingSubspace G ev ↔ ∀ h ∈ G, ev u h = 0 := by
  simp only [vanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearMap.proj_apply, Subtype.forall]

private lemma hodge_symm {V : Type u} [AddCommGroup V] [Module ℝ V]
    (ε : ℝ) (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (C : V →ₗ[ℝ] V)
    (hε : ε ^ 2 = 1)
    (hpar : ∀ u v : V, Q v u = ε * Q u v)
    (hC2 : ∀ v : V, C (C v) = ε • v)
    (hCQ : ∀ u v : V, Q (C u) (C v) = Q u v) :
    (∀ u v : V, Q (C u) v = Q (C v) u) ∧
    (∀ u v : V, Q (C (C u)) (C v) = Q (C u) v) := by
  refine ⟨?_, fun u v => hCQ (C u) v⟩
  intro u v
  calc
    Q (C u) v = (ε ^ 2) * Q (C u) v := by rw [hε, one_mul]
    _ = ε * (ε * Q (C u) v) := by ring
    _ = ε * Q (C u) (ε • v) := by rw [map_smul, smul_eq_mul]
    _ = ε * Q (C u) (C (C v)) := by rw [hC2 v]
    _ = ε * Q u (C v) := by rw [hCQ u (C v)]
    _ = Q (C v) u := (hpar u (C v)).symm

private lemma exists_onb_submodule {V : Type u} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V]
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ u v : V, H u v = H v u)
    (hpos : ∀ v : V, v ≠ 0 → 0 < H v v) :
    ∀ (k : ℕ) (S : Submodule ℝ V), Module.finrank ℝ S = k →
      ∃ b : Fin k → V,
        (∀ i : Fin k, b i ∈ S) ∧
        Submodule.span ℝ (Set.range b) = S ∧
        (∀ i j : Fin k, H (b i) (b j) = if i = j then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    rw [hSbot]
    simp
  | succ m ih =>
    intro S hS
    have hSne : S ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hS
      omega
    obtain ⟨v₀, hv₀S, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
    have hv₀pos : 0 < H v₀ v₀ := hpos v₀ hv₀ne
    let c : ℝ := Real.sqrt (H v₀ v₀)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hv₀pos
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    let e₀ : V := c⁻¹ • v₀
    have he₀S : e₀ ∈ S := S.smul_mem c⁻¹ hv₀S
    have he₀_norm : H e₀ e₀ = 1 := by
      have h1 : H e₀ e₀ = c⁻¹ * (c⁻¹ * H v₀ v₀) := by
        simp [e₀, map_smul, smul_eq_mul]
      rw [h1]
      have hsq : c * c = H v₀ v₀ := Real.mul_self_sqrt (le_of_lt hv₀pos)
      field_simp [hc_ne]
      rw [sq]
      exact hsq.symm
    let S' : Submodule ℝ V := S ⊓ LinearMap.ker (H e₀)
    let f : S →ₗ[ℝ] ℝ := (H e₀).comp S.subtype
    have hker_f : LinearMap.ker f = S'.comap S.subtype := by
      ext ⟨x, hx⟩
      simp [f, S', LinearMap.mem_ker]
    have hker_equiv : LinearMap.ker f ≃ₗ[ℝ] S' :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrange_f : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨⟨r • e₀, S.smul_mem r he₀S⟩, ?_⟩
      change H e₀ (r • e₀) = r
      rw [map_smul, smul_eq_mul, he₀_norm, mul_one]
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange_f, finrank_top, Module.finrank_self, LinearEquiv.finrank_eq hker_equiv, hS] at hrank
    have hS'_rank : Module.finrank ℝ S' = m := by omega
    obtain ⟨b', hb'S', hb'span, hb'onb⟩ := ih S' hS'_rank
    let b : Fin (m + 1) → V := Fin.cons e₀ b'
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases he₀S (fun j => (hb'S' j).1) i
    · refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Fin.cases he₀S (fun j => (hb'S' j).1) i
      · intro x hxS
        let α : ℝ := H e₀ x
        have hyS' : x - α • e₀ ∈ S' := by
          refine ⟨S.sub_mem hxS (S.smul_mem α he₀S), ?_⟩
          have hker0 : (H e₀) (x - α • e₀) = 0 := by
            rw [(H e₀).map_sub, (H e₀).map_smul, smul_eq_mul, he₀_norm, mul_one, sub_self]
          exact hker0
        rw [← hb'span] at hyS'
        have hsub_le : Submodule.span ℝ (Set.range b') ≤ Submodule.span ℝ (Set.range b) := by
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          exact ⟨j.succ, rfl⟩
        have he₀_mem : e₀ ∈ Submodule.span ℝ (Set.range b) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hdecomp : x = α • e₀ + (x - α • e₀) := by abel
        rw [hdecomp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ α he₀_mem) (hsub_le hyS')
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [b, he₀_norm]
        · have hj' : H e₀ (b' j') = 0 := (hb'S' j').2
          simp [b, hj', Ne.symm (Fin.succ_ne_zero j')]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · have hi' : H e₀ (b' i') = 0 := (hb'S' i').2
          simp [b, hsymm (b' i') e₀, hi', Fin.succ_ne_zero i']
        · simp [b, hb'onb i' j']

private lemma part1_core {V : Type u} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (ε : ℝ) (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (C : V →ₗ[ℝ] V)
    (hε : ε ^ 2 = 1)
    (hpar : ∀ u v : V, Q v u = ε * Q u v)
    (hC2 : ∀ v : V, C (C v) = ε • v)
    (hCQ : ∀ u v : V, Q (C u) (C v) = Q u v)
    (hpos : ∀ v : V, v ≠ 0 → 0 < Q (C v) v) :
    ((∀ u v : V, Q (C u) v = Q (C v) u) ∧
     (∀ u v : V, Q (C (C u)) (C v) = Q (C u) v) ∧
     (∃ b : Fin (Module.finrank ℝ V) → V,
        Submodule.span ℝ (Set.range b) = ⊤ ∧
        ∀ i j : Fin (Module.finrank ℝ V),
          Q (C (b i)) (b j) = if i = j then 1 else 0)) ∧
    ∀ (I : Submodule ℝ V), (∀ u ∈ I, C u ∈ I) →
      I ⊓ rightOrtho Q I = ⊥ ∧
      rightOrtho Q I = rightOrtho (Q.comp C) I ∧
      IsCompl I (rightOrtho Q I) ∧
      ∃ e : V →ₗ[ℝ] V,
        (∀ e' : V →ₗ[ℝ] V,
          e'.comp e' = e' →
          LinearMap.range e' = I →
          LinearMap.ker e' = rightOrtho Q I →
          e' = e) ∧
        e.comp e = e ∧
        LinearMap.range e = I ∧
        LinearMap.ker e = rightOrtho Q I ∧
        e.comp C = C.comp e ∧
        (∀ u v : V, Q (C (e u)) v = Q (C u) (e v)) ∧
        LinearMap.trace ℝ V e = (Module.finrank ℝ I : ℝ) ∧
        (∀ (n : ℕ) (b : Fin n → V),
          Submodule.span ℝ (Set.range b) = ⊤ →
          (∀ i j : Fin n, Q (C (b i)) (b j) = if i = j then 1 else 0) →
          ∑ i : Fin n, ∑ j : Fin n, (Q (C (b i)) (e (b j))) ^ 2 =
            (Module.finrank ℝ I : ℝ)) ∧
        (∀ (d : ℕ) (P : Fin d → V),
          LinearIndependent ℝ P →
          Submodule.span ℝ (Set.range P) = I →
          IsUnit (gramMatrix Q P).det ∧
          ∀ M_inv : Matrix (Fin d) (Fin d) ℝ,
            M_inv * gramMatrix Q P = 1 →
            ∀ w : V, e w = gramProjectorFun Q P M_inv w) := by
  have ⟨hsymm, horth⟩ := hodge_symm ε Q C hε hpar hC2 hCQ
  have hε_ne : ε ≠ 0 := by
    intro h0
    rw [h0] at hε
    norm_num at hε
  have honb_ex : ∃ b : Fin (Module.finrank ℝ V) → V,
      Submodule.span ℝ (Set.range b) = ⊤ ∧
      ∀ i j : Fin (Module.finrank ℝ V),
        Q (C (b i)) (b j) = if i = j then 1 else 0 := by
    obtain ⟨b, _, hspan, honb⟩ :=
      exists_onb_submodule (Q.comp C) hsymm hpos (Module.finrank ℝ V) ⊤ (finrank_top ℝ V)
    exact ⟨b, hspan, honb⟩
  refine ⟨⟨hsymm, horth, honb_ex⟩, ?_⟩
  intro I hCI
  have hortho_eq : rightOrtho Q I = rightOrtho (Q.comp C) I := by
    ext w
    rw [mem_rightOrtho, mem_rightOrtho]
    constructor
    · intro hw u hu
      exact hw (C u) (hCI u hu)
    · intro hw u hu
      have hCu : Q (C (C u)) w = 0 := hw (C u) (hCI u hu)
      rw [hC2 u, map_smul, LinearMap.smul_apply, smul_eq_mul] at hCu
      exact (mul_eq_zero.mp hCu).resolve_left hε_ne
  have hdisj : I ⊓ rightOrtho Q I = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxI, hxO⟩
    change x = 0
    by_contra hxne
    have hxO' : x ∈ rightOrtho (Q.comp C) I := hortho_eq ▸ hxO
    rw [mem_rightOrtho] at hxO'
    have h0 : Q (C x) x = 0 := hxO' x hxI
    linarith [hpos x hxne]
  have hcompl : IsCompl I (rightOrtho Q I) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨hdisj, ?_⟩
    let Φ : V →ₗ[ℝ] (I →ₗ[ℝ] ℝ) :=
      { toFun := fun w =>
          { toFun := fun u => Q u.1 w
            map_add' := fun u₁ u₂ => by simp
            map_smul' := fun r u => by simp }
        map_add' := fun w₁ w₂ => by ext u; simp
        map_smul' := fun r w => by ext u; simp }
    have hkerΦ : LinearMap.ker Φ = rightOrtho Q I := by
      ext w
      rw [LinearMap.mem_ker, mem_rightOrtho]
      constructor
      · intro hw u hu
        have := LinearMap.congr_fun hw ⟨u, hu⟩
        exact this
      · intro hw
        ext ⟨u, hu⟩
        exact hw u hu
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hkerΦ] at hrank
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ I := by
      calc
        Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (I →ₗ[ℝ] ℝ) :=
          Submodule.finrank_le _
        _ = Module.finrank ℝ I := Subspace.dual_finrank_eq
    have hsum : Module.finrank ℝ ↥(I ⊔ rightOrtho Q I) +
        Module.finrank ℝ ↥(I ⊓ rightOrtho Q I) =
        Module.finrank ℝ I + Module.finrank ℝ (rightOrtho Q I) :=
      Submodule.finrank_sup_add_finrank_inf_eq I (rightOrtho Q I)
    rw [hdisj, finrank_bot, add_zero] at hsum
    have hge : Module.finrank ℝ V ≤ Module.finrank ℝ ↥(I ⊔ rightOrtho Q I) := by omega
    have hle_top : Module.finrank ℝ ↥(I ⊔ rightOrtho Q I) ≤ Module.finrank ℝ V :=
      Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (le_antisymm hle_top hge)
  let proj : V →ₗ[ℝ] I := I.projectionOnto (rightOrtho Q I) hcompl
  let e : V →ₗ[ℝ] V := I.subtype.comp proj
  have he_fix : ∀ u ∈ I, e u = u := by
    intro u hu
    have h1 : proj (I.subtype ⟨u, hu⟩) = ⟨u, hu⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨u, hu⟩
    exact congrArg Subtype.val h1
  have he_kill : ∀ w ∈ rightOrtho Q I, e w = 0 := by
    intro w hw
    have h1 : proj ((rightOrtho Q I).subtype ⟨w, hw⟩) = 0 :=
      Submodule.projectionOnto_apply_right hcompl ⟨w, hw⟩
    exact congrArg Subtype.val h1
  have he_range : LinearMap.range e = I := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact (proj v).2
    · intro u hu
      exact ⟨u, he_fix u hu⟩
  have he_ker : LinearMap.ker e = rightOrtho Q I := by
    refine le_antisymm ?_ ?_
    · intro v hv
      have hv0 : e v = 0 := hv
      have hmem_sup : v ∈ I ⊔ rightOrtho Q I := by
        rw [hcompl.codisjoint.eq_top]
        trivial
      rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, w, hw, rfl⟩
      have hu0 : u = 0 := by
        rw [map_add, he_fix u hu, he_kill w hw, add_zero] at hv0
        exact hv0
      rw [hu0, zero_add]
      exact hw
    · intro w hw
      exact he_kill w hw
  have he_idem : e.comp e = e := by
    ext v
    exact he_fix (e v) ((proj v).2)
  have he_idem_app : ∀ v : V, e (e v) = e v := fun v => LinearMap.congr_fun he_idem v
  have he_uniq : ∀ e' : V →ₗ[ℝ] V,
      e'.comp e' = e' → LinearMap.range e' = I → LinearMap.ker e' = rightOrtho Q I → e' = e := by
    intro e' he'_idem he'_range he'_ker
    ext v
    have hv_split : v = e v + (v - e v) := by abel
    have h1 : e v ∈ I := (proj v).2
    have h2 : v - e v ∈ rightOrtho Q I := by
      rw [← he_ker, LinearMap.mem_ker, map_sub, he_idem_app v, sub_self]
    have he'1 : e' (e v) = e v := by
      rw [← he'_range] at h1
      rcases h1 with ⟨y, hy⟩
      rw [← hy]
      exact LinearMap.congr_fun he'_idem y
    have he'2 : e' (v - e v) = 0 := by
      rw [← he'_ker] at h2
      exact h2
    calc
      e' v = e' (e v + (v - e v)) := by rw [← hv_split]
      _ = e' (e v) + e' (v - e v) := map_add e' _ _
      _ = e v := by rw [he'1, he'2, add_zero]
  have hC_ortho : ∀ w ∈ rightOrtho Q I, C w ∈ rightOrtho Q I := by
    intro w hw
    rw [mem_rightOrtho] at hw ⊢
    intro u hu
    calc
      Q u (C w) = Q (C u) (C (C w)) := (hCQ u (C w)).symm
      _ = Q (C u) (ε • w) := by rw [hC2 w]
      _ = ε * Q (C u) w := by rw [map_smul, smul_eq_mul]
      _ = 0 := by rw [hw (C u) (hCI u hu), mul_zero]
  have he_C : e.comp C = C.comp e := by
    ext v
    have hv_split : v = e v + (v - e v) := by abel
    have h1 : e v ∈ I := (proj v).2
    have h2 : v - e v ∈ rightOrtho Q I := by
      rw [← he_ker, LinearMap.mem_ker, map_sub, he_idem_app v, sub_self]
    calc
      (e.comp C) v = e (C (e v + (v - e v))) := by rw [← hv_split]; rfl
      _ = e (C (e v)) + e (C (v - e v)) := by rw [map_add, map_add]
      _ = C (e v) + 0 := by rw [he_fix _ (hCI _ h1), he_kill _ (hC_ortho _ h2)]
      _ = (C.comp e) v := by rw [add_zero]; rfl
  have he_sa : ∀ u v : V, Q (C (e u)) v = Q (C u) (e v) := by
    intro u v
    have hu_split : u = e u + (u - e u) := by abel
    have hv_split : v = e v + (v - e v) := by abel
    have hu1 : e u ∈ I := (proj u).2
    have hv1 : e v ∈ I := (proj v).2
    have hu2 : u - e u ∈ rightOrtho (Q.comp C) I := by
      rw [← hortho_eq, ← he_ker, LinearMap.mem_ker, map_sub, he_idem_app u, sub_self]
    have hv2 : v - e v ∈ rightOrtho (Q.comp C) I := by
      rw [← hortho_eq, ← he_ker, LinearMap.mem_ker, map_sub, he_idem_app v, sub_self]
    rw [mem_rightOrtho] at hu2 hv2
    have h_l : Q (C (e u)) (v - e v) = 0 := hv2 (e u) hu1
    have h_r : Q (C (u - e u)) (e v) = 0 := by
      rw [hsymm (u - e u) (e v)]
      exact hu2 (e v) hv1
    calc
      Q (C (e u)) v = Q (C (e u)) (e v + (v - e v)) := by rw [← hv_split]
      _ = Q (C (e u)) (e v) + Q (C (e u)) (v - e v) := map_add _ _ _
      _ = Q (C (e u)) (e v) := by rw [h_l, add_zero]
      _ = Q (C (e u)) (e v) + Q (C (u - e u)) (e v) := by rw [h_r, add_zero]
      _ = Q (C (e u + (u - e u))) (e v) := by simp only [map_add, LinearMap.add_apply]
      _ = Q (C u) (e v) := by rw [← hu_split]
  have he_trace : LinearMap.trace ℝ V e = (Module.finrank ℝ I : ℝ) := by
    let bI := Module.finBasis ℝ I
    let bK := Module.finBasis ℝ (rightOrtho Q I)
    let eSum : (I × rightOrtho Q I) ≃ₗ[ℝ] V := Submodule.prodEquivOfIsCompl I (rightOrtho Q I) hcompl
    let B : Module.Basis (Fin (Module.finrank ℝ I) ⊕ Fin (Module.finrank ℝ (rightOrtho Q I))) ℝ V :=
      (bI.prod bK).map eSum
    rw [LinearMap.trace_eq_matrix_trace ℝ B e, Matrix.trace]
    rw [Fintype.sum_sum_type]
    have hleft : ∀ i : Fin (Module.finrank ℝ I), LinearMap.toMatrix B B e (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hBi : B (Sum.inl i) = (bI i : V) := by
        simp [B, eSum, Module.Basis.map_apply, Module.Basis.prod_apply]
      have heBi : e (B (Sum.inl i)) = B (Sum.inl i) := by
        rw [hBi]
        exact he_fix (bI i : V) (bI i).2
      rw [heBi, B.repr_self, Finsupp.single_eq_same]
    have hright : ∀ j : Fin (Module.finrank ℝ (rightOrtho Q I)),
        LinearMap.toMatrix B B e (Sum.inr j) (Sum.inr j) = 0 := by
      intro j
      rw [LinearMap.toMatrix_apply]
      have hBj : B (Sum.inr j) = (bK j : V) := by
        simp [B, eSum, Module.Basis.map_apply, Module.Basis.prod_apply]
      have heBj : e (B (Sum.inr j)) = 0 := by
        rw [hBj]
        exact he_kill (bK j : V) (bK j).2
      rw [heBj, map_zero, Finsupp.zero_apply]
    simp [Matrix.diag, hleft, hright]
  have he_frob : ∀ (n : ℕ) (b : Fin n → V),
      Submodule.span ℝ (Set.range b) = ⊤ →
      (∀ i j : Fin n, Q (C (b i)) (b j) = if i = j then 1 else 0) →
      ∑ i : Fin n, ∑ j : Fin n, (Q (C (b i)) (e (b j))) ^ 2 = (Module.finrank ℝ I : ℝ) := by
    intro n b hspan honb
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : Q (C (b i)) (∑ j : Fin n, g j • b j) = 0 := by rw [hg, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul, honb] at h0
      simpa using h0
    let B : Module.Basis (Fin n) ℝ V := Module.Basis.mk hli (le_of_eq hspan.symm)
    have hB_apply : ∀ i : Fin n, B i = b i := fun i => Module.Basis.mk_apply hli _ i
    have hB_repr : ∀ (v : V) (i : Fin n), B.repr v i = Q (C (b i)) v := by
      intro v i
      have hv : v = ∑ k : Fin n, B.repr v k • b k := by
        conv_lhs => rw [← B.sum_repr v]
        exact Finset.sum_congr rfl fun k _ => by rw [hB_apply k]
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul, smul_eq_mul, honb]
      simp
    have hparseval : ∀ u v : V, Q (C u) v = ∑ i : Fin n, Q (C (b i)) u * Q (C (b i)) v := by
      intro u v
      have hu : u = ∑ i : Fin n, Q (C (b i)) u • b i := by
        conv_lhs => rw [← B.sum_repr u]
        exact Finset.sum_congr rfl fun i _ => by rw [hB_repr u i, hB_apply i]
      conv_lhs => rw [hu]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin n, ∑ j : Fin n, (Q (C (b i)) (e (b j))) ^ 2
        = ∑ j : Fin n, ∑ i : Fin n, Q (C (b i)) (e (b j)) * Q (C (b i)) (e (b j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _
      _ = ∑ j : Fin n, Q (C (e (b j))) (e (b j)) := by
            refine Finset.sum_congr rfl fun j _ => (hparseval (e (b j)) (e (b j))).symm
      _ = ∑ j : Fin n, Q (C (b j)) (e (e (b j))) := by
            refine Finset.sum_congr rfl fun j _ => he_sa (b j) (e (b j))
      _ = ∑ j : Fin n, Q (C (b j)) (e (b j)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [he_idem_app (b j)]
      _ = ∑ j : Fin n, LinearMap.toMatrix B B e j j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [LinearMap.toMatrix_apply, hB_apply j, hB_repr]
      _ = LinearMap.trace ℝ V e := by
            rw [LinearMap.trace_eq_matrix_trace ℝ B e, Matrix.trace]
            rfl
      _ = (Module.finrank ℝ I : ℝ) := he_trace
  have he_gram : ∀ (d : ℕ) (P : Fin d → V),
      LinearIndependent ℝ P →
      Submodule.span ℝ (Set.range P) = I →
      IsUnit (gramMatrix Q P).det ∧
      ∀ M_inv : Matrix (Fin d) (Fin d) ℝ,
        M_inv * gramMatrix Q P = 1 →
        ∀ w : V, e w = gramProjectorFun Q P M_inv w := by
    intro d P hPli hPspan
    have hdet : IsUnit (gramMatrix Q P).det := by
      have hinj : Function.Injective (Matrix.mulVecLin (gramMatrix Q P)) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        let w : V := ∑ β : Fin d, c β • P β
        have hwI : w ∈ I := by
          rw [← hPspan]
          exact Submodule.sum_mem _ fun β _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
        have hwO : w ∈ rightOrtho Q I := by
          rw [mem_rightOrtho]
          intro u hu
          rw [← hPspan] at hu
          refine Submodule.span_induction ?_ (by simp)
            (fun x y _ _ hx hy => by simp [hx, hy])
            (fun r x _ hx => by simp [hx]) hu
          rintro _ ⟨α, rfl⟩
          have hα : ((gramMatrix Q P).mulVec c) α = 0 := congrFun hc α
          change Q (P α) (∑ β : Fin d, c β • P β) = 0
          simp only [map_sum, map_smul, smul_eq_mul]
          simpa [Matrix.mulVec, dotProduct, gramMatrix, mul_comm] using hα
        have hw0 : w = 0 := by
          have : w ∈ (⊥ : Submodule ℝ V) := hdisj ▸ ⟨hwI, hwO⟩
          exact this
        exact funext (Fintype.linearIndependent_iff.mp hPli c hw0)
      have hbi : Function.Bijective (Matrix.mulVecLin (gramMatrix Q P)) :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let eLin := LinearEquiv.ofBijective (Matrix.mulVecLin (gramMatrix Q P)) hbi
      let N : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' eLin.symm.toLinearMap
      have hNM : N * gramMatrix Q P = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        have hN : Matrix.toLin' N = eLin.symm.toLinearMap :=
          Matrix.toLin'_toMatrix' eLin.symm.toLinearMap
        rw [hN]
        apply LinearMap.ext
        intro x
        exact eLin.symm_apply_apply x
      have hdet_mul : N.det * (gramMatrix Q P).det = 1 := by
        rw [← Matrix.det_mul, hNM, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (fun h0 => by
        rw [h0, mul_zero] at hdet_mul
        exact zero_ne_one hdet_mul)
    refine ⟨hdet, ?_⟩
    intro M_inv hinv w
    have hg_fix : ∀ γ : Fin d, gramProjectorFun Q P M_inv (P γ) = P γ := by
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
    have hg_lin_add : ∀ u₁ u₂ : V,
        gramProjectorFun Q P M_inv (u₁ + u₂) =
          gramProjectorFun Q P M_inv u₁ + gramProjectorFun Q P M_inv u₂ := by
      intro u₁ u₂
      simp only [gramProjectorFun, map_add, mul_add, add_smul, Finset.sum_add_distrib]
    have hg_lin_smul : ∀ (r : ℝ) (u : V),
        gramProjectorFun Q P M_inv (r • u) = r • gramProjectorFun Q P M_inv u := by
      intro r u
      simp only [gramProjectorFun, map_smul, smul_eq_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [smul_smul]
      congr 1
      ring
    have hg_fix_I : ∀ u ∈ I, gramProjectorFun Q P M_inv u = u := by
      intro u hu
      rw [← hPspan] at hu
      refine Submodule.span_induction ?_
        (by simp [gramProjectorFun])
        (fun x y _ _ hx hy => by rw [hg_lin_add, hx, hy])
        (fun r x _ hx => by rw [hg_lin_smul, hx]) hu
      rintro _ ⟨γ, rfl⟩
      exact hg_fix γ
    have hg_kill : ∀ z ∈ rightOrtho Q I, gramProjectorFun Q P M_inv z = 0 := by
      intro z hz
      rw [mem_rightOrtho] at hz
      refine Finset.sum_eq_zero fun α _ => ?_
      have hPαI : P α ∈ I := by
        rw [← hPspan]
        exact Submodule.subset_span ⟨α, rfl⟩
      simp [hz (P α) hPαI]
    have hw_split : w = e w + (w - e w) := by abel
    have h1 : e w ∈ I := (proj w).2
    have h2 : w - e w ∈ rightOrtho Q I := by
      rw [← he_ker, LinearMap.mem_ker, map_sub, he_idem_app w, sub_self]
    conv_rhs => rw [hw_split, hg_lin_add, hg_fix_I _ h1, hg_kill _ h2, add_zero]
  exact ⟨hdisj, hortho_eq, hcompl,
    ⟨e, he_uniq, he_idem, he_range, he_ker, he_C, he_sa, he_trace, he_frob, he_gram⟩⟩

private lemma part2_core {ι : Type u} {G_amb : Type v} [Group G_amb] (G : Subgroup G_amb)
    (W : ι → Type w) [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    [∀ j, Module.Finite ℝ (W j)]
    (act : ∀ j, G_amb →* Module.End ℝ (W j))
    (ev : ∀ j, W j →ₗ[ℝ] (G_amb → ℝ))
    (ε : ι → ℝ) (Q : ∀ j, W j →ₗ[ℝ] W j →ₗ[ℝ] ℝ) (C : ∀ j, W j →ₗ[ℝ] W j)
    (hε : ∀ j, (ε j) ^ 2 = 1)
    (hpar : ∀ j (u v : W j), Q j v u = ε j * Q j u v)
    (hC2 : ∀ j (v : W j), C j (C j v) = ε j • v)
    (hCQ : ∀ j (u v : W j), Q j (C j u) (C j v) = Q j u v)
    (hpos : ∀ j (v : W j), v ≠ 0 → 0 < Q j (C j v) v)
    (hev : ∀ j (g : G_amb) (u : W j) (x : G_amb), ev j (act j g u) x = ev j u (g⁻¹ * x))
    (hCI : ∀ j (u : W j), u ∈ vanishingSubspace G (ev j) → C j u ∈ vanishingSubspace G (ev j))
    (hGQ : ∀ g ∈ G, ∀ j, ∃ c : ℝ, c ≠ 0 ∧
      ∀ u v : W j, Q j (act j g u) (act j g v) = c * Q j u v)
    (hcut : ∀ x : G_amb, (∀ j (u : W j), u ∈ vanishingSubspace G (ev j) → ev j u x = 0) → x ∈ G) :
    ∃ e : ∀ j, W j →ₗ[ℝ] W j,
      (∀ j, (∀ e' : W j →ₗ[ℝ] W j,
              e'.comp e' = e' →
              LinearMap.range e' = vanishingSubspace G (ev j) →
              LinearMap.ker e' = rightOrtho (Q j) (vanishingSubspace G (ev j)) →
              e' = e j) ∧
            (e j).comp (e j) = e j ∧
            LinearMap.range (e j) = vanishingSubspace G (ev j) ∧
            LinearMap.ker (e j) = rightOrtho (Q j) (vanishingSubspace G (ev j)) ∧
            (e j).comp (C j) = (C j).comp (e j) ∧
            LinearMap.trace ℝ (W j) (e j) =
              (Module.finrank ℝ (vanishingSubspace G (ev j)) : ℝ)) ∧
      (∀ g : G_amb, (∀ j, (act j g).comp (e j) = (e j).comp (act j g)) ↔ g ∈ G) := by
  have hproj : ∀ j : ι, ∃ e : W j →ₗ[ℝ] W j,
      (∀ e' : W j →ₗ[ℝ] W j,
        e'.comp e' = e' →
        LinearMap.range e' = vanishingSubspace G (ev j) →
        LinearMap.ker e' = rightOrtho (Q j) (vanishingSubspace G (ev j)) →
        e' = e) ∧
      e.comp e = e ∧
      LinearMap.range e = vanishingSubspace G (ev j) ∧
      LinearMap.ker e = rightOrtho (Q j) (vanishingSubspace G (ev j)) ∧
      e.comp (C j) = (C j).comp e ∧
      LinearMap.trace ℝ (W j) e = (Module.finrank ℝ (vanishingSubspace G (ev j)) : ℝ) := by
    intro j
    have hp := (part1_core (ε j) (Q j) (C j) (hε j) (hpar j) (hC2 j) (hCQ j) (hpos j)).2
      (vanishingSubspace G (ev j)) (hCI j)
    rcases hp.2.2.2 with ⟨ej, huniq, hidem, hrange, hker, hC, _, htr, _, _⟩
    exact ⟨ej, huniq, hidem, hrange, hker, hC, htr⟩
  choose e he using hproj
  refine ⟨e, he, ?_⟩
  intro g
  constructor
  · intro hcomm
    have hginv : g⁻¹ ∈ G := by
      apply hcut g⁻¹
      intro j u hu
      have ⟨_, hidem, hrange, _, _, _⟩ := he j
      have hu_range : u ∈ LinearMap.range (e j) := hrange.symm ▸ hu
      rcases hu_range with ⟨y, rfl⟩
      have hgu_mem : act j g (e j y) ∈ vanishingSubspace G (ev j) := by
        rw [← hrange]
        refine ⟨act j g y, ?_⟩
        exact (LinearMap.congr_fun (hcomm j) y).symm
      rw [mem_vanishingSubspace] at hgu_mem
      have h1 : ev j (act j g (e j y)) 1 = 0 := hgu_mem 1 G.one_mem
      rw [hev j g (e j y) 1, mul_one] at h1
      exact h1
    simpa using G.inv_mem hginv
  · intro hg j
    have ⟨_, hidem, hrange, hker, _, _⟩ := he j
    have hG_I : ∀ g' ∈ G, ∀ u ∈ vanishingSubspace G (ev j),
        act j g' u ∈ vanishingSubspace G (ev j) := by
      intro g' hg' u hu
      rw [mem_vanishingSubspace] at hu ⊢
      intro h hh
      rw [hev j g' u h]
      exact hu (g'⁻¹ * h) (G.mul_mem (G.inv_mem hg') hh)
    have hfixI : ∀ u ∈ vanishingSubspace G (ev j), e j u = u := by
      intro u hu
      rw [← hrange] at hu
      rcases hu with ⟨y, rfl⟩
      exact LinearMap.congr_fun hidem y
    have hpres_ker : ∀ w ∈ LinearMap.ker (e j), act j g w ∈ LinearMap.ker (e j) := by
      intro w hw
      rw [hker, mem_rightOrtho] at hw ⊢
      intro u hu
      rcases hGQ g hg j with ⟨c, _, hQc⟩
      have hu' : act j g⁻¹ u ∈ vanishingSubspace G (ev j) := hG_I g⁻¹ (G.inv_mem hg) u hu
      have hact_id : act j g (act j g⁻¹ u) = u := by
        have h1 : (act j g).comp (act j g⁻¹) = act j (g * g⁻¹) := (map_mul (act j) g g⁻¹).symm
        rw [mul_inv_cancel, map_one] at h1
        exact LinearMap.congr_fun h1 u
      rw [← hact_id, hQc, hw (act j g⁻¹ u) hu', mul_zero]
    ext v
    have hv_split : v = e j v + (v - e j v) := by abel
    have h1 : e j v ∈ vanishingSubspace G (ev j) := by rw [← hrange]; exact ⟨v, rfl⟩
    have h2 : v - e j v ∈ LinearMap.ker (e j) := by
      have hid : e j (e j v) = e j v := LinearMap.congr_fun hidem v
      rw [LinearMap.mem_ker, map_sub, hid, sub_self]
    have hg1 : act j g (e j v) ∈ vanishingSubspace G (ev j) := hG_I g hg (e j v) h1
    have hg2 : act j g (v - e j v) ∈ LinearMap.ker (e j) := hpres_ker (v - e j v) h2
    calc
      ((act j g).comp (e j)) v = act j g (e j v) := rfl
      _ = e j (act j g (e j v)) + e j (act j g (v - e j v)) := by
          rw [hfixI _ hg1, hg2, add_zero]
      _ = e j (act j g (e j v + (v - e j v))) := by rw [map_add, map_add]
      _ = ((e j).comp (act j g)) v := by rw [← hv_split]; rfl

private lemma part3_core {G : Type u} {K : Type v} [Group G] [Field K] {r q : ℕ}
    (t : G →* Kˣ) (c₀ : G)
    (hc₀_central : ∀ g : G, c₀ * g = g * c₀)
    (hc₀_sim : (t c₀ : K) ≠ 1) :
    (∀ (H : Set (G × (Fin r → K))),
      ((1 : G), (0 : Fin r → K)) ∈ H →
      (∀ x ∈ H, ∀ y ∈ H, semidirectMul t x y ∈ H) →
      (∀ x ∈ H, semidirectInv t x ∈ H) →
      (∀ g : G, ∃ η : Fin r → K, (g, η) ∈ H) →
      ∀ (U : Submodule K (Fin r → K)),
        (∀ η : Fin r → K, ((1 : G), η) ∈ H ↔ η ∈ U) →
        (∃ r_tor : Fin r → K,
          ∀ (g : G) (η : Fin r → K),
            (g, η) ∈ H ↔ η - ((t g : K) - 1) • r_tor ∈ U) ∧
        (∀ r₁ r₂ : Fin r → K,
          (∀ (g : G) (η : Fin r → K), (g, η) ∈ H ↔ η - ((t g : K) - 1) • r₁ ∈ U) →
          (∀ (g : G) (η : Fin r → K), (g, η) ∈ H ↔ η - ((t g : K) - 1) • r₂ ∈ U) →
          r₁ - r₂ ∈ U)) ∧
    (∀ (φ : G → (Fin q → K)),
      (∀ g g' : G, φ (g * g') = φ g + (t g : K) • φ g') →
      ∃! v₀ : Fin q → K, ∀ g : G, φ g = ((t g : K) - 1) • v₀) := by
  have hden : (t c₀ : K) - 1 ≠ 0 := sub_ne_zero.mpr hc₀_sim
  constructor
  · intro H _ hmul hinv hsurj U hU
    obtain ⟨v₀, hv₀⟩ := hsurj c₀
    let r_tor : Fin r → K := ((t c₀ : K) - 1)⁻¹ • v₀
    have hfwd : ∀ (g : G) (η : Fin r → K), (g, η) ∈ H → η - ((t g : K) - 1) • r_tor ∈ U := by
      intro g η hx
      let y₀ : G × (Fin r → K) := (c₀, v₀)
      let x : G × (Fin r → K) := (g, η)
      have hcomm : semidirectMul t (semidirectMul t y₀ x) (semidirectInv t (semidirectMul t x y₀)) ∈ H :=
        hmul _ (hmul _ hv₀ _ hx) _ (hinv _ (hmul _ hx _ hv₀))
      have hcomm_eq :
          semidirectMul t (semidirectMul t y₀ x) (semidirectInv t (semidirectMul t x y₀)) =
            ((1 : G), ((t c₀ : K) - 1) • η - ((t g : K) - 1) • v₀) := by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change (c₀ * g) * (g * c₀)⁻¹ = 1
          rw [hc₀_central g, mul_inv_cancel]
        · change (v₀ i + (t c₀ : K) * η i) +
              (t (c₀ * g) : K) * (-((t ((g * c₀)⁻¹) : K) * (η i + (t g : K) * v₀ i))) =
              ((t c₀ : K) - 1) * η i - ((t g : K) - 1) * v₀ i
          have hts : (t (c₀ * g) : K) * (t ((g * c₀)⁻¹) : K) = 1 := by
            rw [hc₀_central g, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          calc
            (v₀ i + (t c₀ : K) * η i) +
                (t (c₀ * g) : K) * (-((t ((g * c₀)⁻¹) : K) * (η i + (t g : K) * v₀ i)))
              = (v₀ i + (t c₀ : K) * η i) -
                  ((t (c₀ * g) : K) * (t ((g * c₀)⁻¹) : K)) * (η i + (t g : K) * v₀ i) := by ring
            _ = (v₀ i + (t c₀ : K) * η i) - 1 * (η i + (t g : K) * v₀ i) := by rw [hts]
            _ = ((t c₀ : K) - 1) * η i - ((t g : K) - 1) * v₀ i := by ring
      rw [hcomm_eq] at hcomm
      have hmemU : ((t c₀ : K) - 1) • η - ((t g : K) - 1) • v₀ ∈ U := (hU _).mp hcomm
      have hscaled := U.smul_mem ((t c₀ : K) - 1)⁻¹ hmemU
      have heq : ((t c₀ : K) - 1)⁻¹ • (((t c₀ : K) - 1) • η - ((t g : K) - 1) • v₀) =
          η - ((t g : K) - 1) • r_tor := by
        ext i
        simp only [r_tor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [hden]
      rwa [heq] at hscaled
    refine ⟨⟨r_tor, fun g η => ⟨hfwd g η, ?_⟩⟩, ?_⟩
    · intro hmem
      obtain ⟨w, hw⟩ := hsurj g
      have hwU : w - ((t g : K) - 1) • r_tor ∈ U := hfwd g w hw
      have hdiffU : η - w ∈ U := by
        have hsub := U.sub_mem hmem hwU
        have hrew : (η - ((t g : K) - 1) • r_tor) - (w - ((t g : K) - 1) • r_tor) = η - w := by abel
        rwa [hrew] at hsub
      have hdiffH : ((1 : G), η - w) ∈ H := (hU _).mpr hdiffU
      have hprod := hmul _ hdiffH _ hw
      have hprod_eq : semidirectMul t ((1 : G), η - w) (g, w) = (g, η) := by
        refine Prod.ext (one_mul g) (funext fun i => ?_)
        change (η i - w i) + ((t 1 : K) * w i) = η i
        simp
      rwa [hprod_eq] at hprod
    · intro r₁ r₂ hr₁ hr₂
      have h1 : v₀ - ((t c₀ : K) - 1) • r₁ ∈ U := (hr₁ c₀ v₀).mp hv₀
      have h2 : v₀ - ((t c₀ : K) - 1) • r₂ ∈ U := (hr₂ c₀ v₀).mp hv₀
      have hsub := U.sub_mem h2 h1
      have hrew : (v₀ - ((t c₀ : K) - 1) • r₂) - (v₀ - ((t c₀ : K) - 1) • r₁) =
          ((t c₀ : K) - 1) • (r₁ - r₂) := by
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrew] at hsub
      have hsc := U.smul_mem ((t c₀ : K) - 1)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ hden, one_smul] at hsc
  · intro φ hφ
    refine ⟨((t c₀ : K) - 1)⁻¹ • φ c₀, ?_, ?_⟩
    · intro g
      have h1 : φ (c₀ * g) = φ c₀ + (t c₀ : K) • φ g := hφ c₀ g
      have h2 : φ (g * c₀) = φ g + (t g : K) • φ c₀ := hφ g c₀
      rw [hc₀_central g] at h1
      have h3 : φ c₀ + (t c₀ : K) • φ g = φ g + (t g : K) • φ c₀ := h1.symm.trans h2
      ext i
      have hi := congrFun h3 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hden]
      linear_combination hi
    · intro v₁ hv₁
      have h1 := hv₁ c₀
      ext i
      have hi := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hden]
      linear_combination -hi

/-- Main standalone comparison theorem: Weil-polarized orthogonal Hodge projectors
with unconditional Gram invertibility, explicit Gram-inverse formula, and exact
Hodge norm (`Theorem 3.3(1)–(2)` and `Theorem 3.4(2)`), exact common-centralizer
reconstruction from equivariant vanishing subspaces (`Theorem 3.3(2)–(3)`), and
exact bidirectional semidirect similitude splitting with `1`-cocycle coboundary
rigidity (`Theorem 3.4(3)` and `Theorem 6.5`). -/
theorem polarized_projector_stabilizer_and_similitude_splitting :
    (∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
        (ε : ℝ) (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (C : V →ₗ[ℝ] V),
        ε ^ 2 = 1 →
        (∀ u v : V, Q v u = ε * Q u v) →
        (∀ v : V, C (C v) = ε • v) →
        (∀ u v : V, Q (C u) (C v) = Q u v) →
        (∀ v : V, v ≠ 0 → 0 < Q (C v) v) →
        ((∀ u v : V, Q (C u) v = Q (C v) u) ∧
         (∀ u v : V, Q (C (C u)) (C v) = Q (C u) v) ∧
         (∃ b : Fin (Module.finrank ℝ V) → V,
            Submodule.span ℝ (Set.range b) = ⊤ ∧
            ∀ i j : Fin (Module.finrank ℝ V),
              Q (C (b i)) (b j) = if i = j then 1 else 0)) ∧
        ∀ (I : Submodule ℝ V), (∀ u ∈ I, C u ∈ I) →
          I ⊓ rightOrtho Q I = ⊥ ∧
          rightOrtho Q I = rightOrtho (Q.comp C) I ∧
          IsCompl I (rightOrtho Q I) ∧
          ∃ e : V →ₗ[ℝ] V,
            (∀ e' : V →ₗ[ℝ] V,
              e'.comp e' = e' →
              LinearMap.range e' = I →
              LinearMap.ker e' = rightOrtho Q I →
              e' = e) ∧
            e.comp e = e ∧
            LinearMap.range e = I ∧
            LinearMap.ker e = rightOrtho Q I ∧
            e.comp C = C.comp e ∧
            (∀ u v : V, Q (C (e u)) v = Q (C u) (e v)) ∧
            LinearMap.trace ℝ V e = (Module.finrank ℝ I : ℝ) ∧
            (∀ (n : ℕ) (b : Fin n → V),
              Submodule.span ℝ (Set.range b) = ⊤ →
              (∀ i j : Fin n, Q (C (b i)) (b j) = if i = j then 1 else 0) →
              ∑ i : Fin n, ∑ j : Fin n, (Q (C (b i)) (e (b j))) ^ 2 =
                (Module.finrank ℝ I : ℝ)) ∧
            (∀ (d : ℕ) (P : Fin d → V),
              LinearIndependent ℝ P →
              Submodule.span ℝ (Set.range P) = I →
              IsUnit (gramMatrix Q P).det ∧
              ∀ M_inv : Matrix (Fin d) (Fin d) ℝ,
                M_inv * gramMatrix Q P = 1 →
                ∀ w : V, e w = gramProjectorFun Q P M_inv w)) ∧
    (∀ {ι : Type u} {G_amb : Type v} [Group G_amb] (G : Subgroup G_amb)
        (W : ι → Type w) [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
        [∀ j, Module.Finite ℝ (W j)]
        (act : ∀ j, G_amb →* Module.End ℝ (W j))
        (ev : ∀ j, W j →ₗ[ℝ] (G_amb → ℝ))
        (ε : ι → ℝ) (Q : ∀ j, W j →ₗ[ℝ] W j →ₗ[ℝ] ℝ) (C : ∀ j, W j →ₗ[ℝ] W j),
        (∀ j, (ε j) ^ 2 = 1) →
        (∀ j (u v : W j), Q j v u = ε j * Q j u v) →
        (∀ j (v : W j), C j (C j v) = ε j • v) →
        (∀ j (u v : W j), Q j (C j u) (C j v) = Q j u v) →
        (∀ j (v : W j), v ≠ 0 → 0 < Q j (C j v) v) →
        (∀ j (g : G_amb) (u : W j) (x : G_amb), ev j (act j g u) x = ev j u (g⁻¹ * x)) →
        (∀ j (u : W j), u ∈ vanishingSubspace G (ev j) →
          C j u ∈ vanishingSubspace G (ev j)) →
        (∀ g ∈ G, ∀ j, ∃ c : ℝ, c ≠ 0 ∧
          ∀ u v : W j, Q j (act j g u) (act j g v) = c * Q j u v) →
        (∀ x : G_amb, (∀ j (u : W j), u ∈ vanishingSubspace G (ev j) → ev j u x = 0) →
          x ∈ G) →
        ∃ e : ∀ j, W j →ₗ[ℝ] W j,
          (∀ j, (∀ e' : W j →ₗ[ℝ] W j,
                  e'.comp e' = e' →
                  LinearMap.range e' = vanishingSubspace G (ev j) →
                  LinearMap.ker e' = rightOrtho (Q j) (vanishingSubspace G (ev j)) →
                  e' = e j) ∧
                (e j).comp (e j) = e j ∧
                LinearMap.range (e j) = vanishingSubspace G (ev j) ∧
                LinearMap.ker (e j) = rightOrtho (Q j) (vanishingSubspace G (ev j)) ∧
                (e j).comp (C j) = (C j).comp (e j) ∧
                LinearMap.trace ℝ (W j) (e j) =
                  (Module.finrank ℝ (vanishingSubspace G (ev j)) : ℝ)) ∧
          (∀ g : G_amb, (∀ j, (act j g).comp (e j) = (e j).comp (act j g)) ↔ g ∈ G)) ∧
    (∀ {G : Type u} {K : Type v} [Group G] [Field K] {r q : ℕ}
        (t : G →* Kˣ) (c₀ : G),
        (∀ g : G, c₀ * g = g * c₀) →
        (t c₀ : K) ≠ 1 →
        (∀ (H : Set (G × (Fin r → K))),
          ((1 : G), (0 : Fin r → K)) ∈ H →
          (∀ x ∈ H, ∀ y ∈ H, semidirectMul t x y ∈ H) →
          (∀ x ∈ H, semidirectInv t x ∈ H) →
          (∀ g : G, ∃ η : Fin r → K, (g, η) ∈ H) →
          ∀ (U : Submodule K (Fin r → K)),
            (∀ η : Fin r → K, ((1 : G), η) ∈ H ↔ η ∈ U) →
            (∃ r_tor : Fin r → K,
              ∀ (g : G) (η : Fin r → K),
                (g, η) ∈ H ↔ η - ((t g : K) - 1) • r_tor ∈ U) ∧
            (∀ r₁ r₂ : Fin r → K,
              (∀ (g : G) (η : Fin r → K), (g, η) ∈ H ↔ η - ((t g : K) - 1) • r₁ ∈ U) →
              (∀ (g : G) (η : Fin r → K), (g, η) ∈ H ↔ η - ((t g : K) - 1) • r₂ ∈ U) →
              r₁ - r₂ ∈ U)) ∧
        (∀ (φ : G → (Fin q → K)),
          (∀ g g' : G, φ (g * g') = φ g + (t g : K) • φ g') →
          ∃! v₀ : Fin q → K, ∀ g : G, φ g = ((t g : K) - 1) • v₀)) :=
  ⟨fun {_} _ _ _ ε Q C hε hpar hC2 hCQ hpos => part1_core ε Q C hε hpar hC2 hCQ hpos,
   fun {_ _} _ G W _ _ _ act ev ε Q C hε hpar hC2 hCQ hpos hev hCI hGQ hcut =>
     part2_core G W act ev ε Q C hε hpar hC2 hCQ hpos hev hCI hGQ hcut,
   fun {_ _} _ _ {_ _} t c₀ hc₀_central hc₀_sim => part3_core t c₀ hc₀_central hc₀_sim⟩

end HodgeProjector
