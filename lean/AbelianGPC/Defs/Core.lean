/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

/-!
# Core Definitions and Exact Arithmetic Parameters

Pure-Mathlib definitions for the formalization of *The Grothendieck–André Generalized
Period Conjecture Holds for Abelian Varieties in All Dimensions*:
- Universal Bézout degree bound `D₀(n) = n^(2n²)` and classical Shimura dimension functions.
- Level-4 congruence predicates for scalars and matrices.
- Ambient similitude semidirect product `AmbElem G K r` modeling `M ⋉ G_a^r` with group law
  `(g, η) · (g', η') = (g g', η + t(g) • η')`, plus `1`-cocycles for the similitude action.
- Conormal subspace `conormalSubmodule T`, Gram matrix `gramMatrix`, explicit `Q`-orthogonal
  projector `gramProjector`, and right orthogonal complement `rightOrthoSubmodule`.
- `ThreeGradedLie K L`, modeling a `3`-graded Lie algebra `L = g_{-1} ⊕ g_0 ⊕ g_{+1}` with
  abelian `g_{±1}`, Killing pairing implication, `[g_{-1}, g_{+1}] = g_0`, and trivial center,
  plus the concrete `3`-dimensional Lie algebra `Sl2 K` (simple in characteristic zero;
  the general type also allows characteristic `2`).
-/

namespace AbelianGPC

/-! ### 1. Universal Bézout Degree Bound and Shimura Dimension Functions -/

/-- Universal Bézout degree bound `D₀(n) = n^(2n²)` for Mumford–Tate closures in `End(V)`. -/
def bezoutBound (n : ℕ) : ℕ := n ^ (2 * n ^ 2)

/-- Complex dimension `g(g + 1)/2` of the Siegel upper half-space `H_g`. -/
def siegelDim (g : ℕ) : ℕ := g * (g + 1) / 2

/-- Dimension `g(2g + 1)` of `Sp_{2g}` and of Fonseca's higher-Ramanujan space `B_g`. -/
def spDim (g : ℕ) : ℕ := g * (2 * g + 1)

/-- Dimension `1 + g(2g + 1)` of `GSp_{2g}`. -/
def gspDim (g : ℕ) : ℕ := 1 + spDim g

/-- Ambient dimension `1 + (5g² + 3g)/2` of `A¹ × (Sym_g × B_g)`. -/
def ramanujanAmbientDim (g : ℕ) : ℕ := 1 + (5 * g ^ 2 + 3 * g) / 2

/-- Total number of upper-triangular nomes `N_nome = ∑_k g_k(g_k + 1)/2`. -/
def multiNomeCount (gs : List ℕ) : ℕ := (gs.map siegelDim).sum

/-- Total symplectic derived dimension `∑_k g_k(2g_k + 1)`. -/
def multiSpDim (gs : List ℕ) : ℕ := (gs.map spDim).sum

/-- Total multi-point higher-Ramanujan ambient dimension `1 + ∑_k (5g_k² + 3g_k)/2`. -/
def multiAmbientDim (gs : List ℕ) : ℕ :=
  1 + (gs.map (fun g => (5 * g ^ 2 + 3 * g) / 2)).sum

/-- Hilbert Shimura family (`[F : Q] = g`) dimension functions. -/
def hilbertDim (g : ℕ) : ℕ := g
def hilbertGeff (g : ℕ) : ℕ := 3 * g
def hilbertFullDim (g : ℕ) : ℕ := 3 * g + 1

/-- Quaternionic Shimura family (`d` places, `s` split, central dimension `c`) dimension functions. -/
def quatDim (s : ℕ) : ℕ := s
def quatGeff (s : ℕ) : ℕ := 3 * s
def quatTwoJetPlus (s : ℕ) : ℕ := 3 * s + 1
def quatFullDim (d c : ℕ) : ℕ := 3 * d + c

/-- Picard ball `B^d` (`d ≥ 2`) and split `(1,1)` disk (`d = 1`) dimension functions. -/
def picardDim (d : ℕ) : ℕ := d
def picardGeff (d : ℕ) : ℕ := d ^ 2 + 2 * d
def picardTwoJetPlus (d : ℕ) : ℕ := (d + 1) ^ 2
def picardFullDim (d : ℕ) : ℕ := if d ≤ 1 then 4 else (d + 1) ^ 2 + 1

/-- Orthogonal / K3 Shimura family `GSpin(2, d)` dimension functions. -/
def orthoDim (d : ℕ) : ℕ := d
def orthoGeff (d : ℕ) : ℕ := Nat.choose (d + 2) 2
def orthoFullDim (d : ℕ) : ℕ := 1 + Nat.choose (d + 2) 2

/-- Mumford fourfold family (`g = 4`, cubic `F`, `d = 3, s = 1, c = 1`) dimension constants. -/
def mumfordDim : ℕ := 1
def mumfordGeff : ℕ := 3
def mumfordTwoJetPlus : ℕ := 4
def mumfordFullDim : ℕ := 10

/-! ### 2. Level-4 Congruence Predicates -/

/-- Element congruent to `1 (mod 4)` inside a commutative ring `R`. -/
def IsLevelFourElement {R : Type*} [CommRing R] (x : R) : Prop :=
  ∃ m : R, x = 1 + 4 * m

/-- Matrix congruent to `I_n (mod 4)` inside `M_n(R)`. -/
def IsLevelFourMatrix {n : Type*} [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix n n R) : Prop :=
  ∃ M : Matrix n n R, A = 1 + (4 : R) • M

/-! ### 3. Ambient Similitude Semidirect Product `M ⋉ G_a^r` -/

/-- Element of the ambient semidirect product `M_amb = G ⋉ G_a^r` with similitude action
`(g, η) · (g', η') = (g * g', η + t(g) • η')`. -/
@[ext]
structure AmbElem (G : Type*) (K : Type*) (r : ℕ) where
  pure : G
  trans : Fin r → K

/-- Multiplication on `AmbElem G K r` induced by a similitude character `t : G →* Kˣ`. -/
def ambMul {G K : Type*} [Group G] [Field K] {r : ℕ} (t : G →* Kˣ)
    (x y : AmbElem G K r) : AmbElem G K r :=
  ⟨x.pure * y.pure, x.trans + (t x.pure : K) • y.trans⟩

/-- Identity element `(1, 0)` of `AmbElem G K r`. -/
def ambOne {G K : Type*} [Group G] [Field K] {r : ℕ} : AmbElem G K r :=
  ⟨1, 0⟩

/-- Inverse `(g⁻¹, -t(g)⁻¹ • η)` in `AmbElem G K r`. -/
def ambInv {G K : Type*} [Group G] [Field K] {r : ℕ} (t : G →* Kˣ)
    (x : AmbElem G K r) : AmbElem G K r :=
  ⟨x.pure⁻¹, -((t x.pure⁻¹ : K) • x.trans)⟩

/-- Subgroup predicate inside `AmbElem G K r` under the similitude semidirect law. -/
structure IsAmbSubgroup {G K : Type*} [Group G] [Field K] {r : ℕ} (t : G →* Kˣ)
    (S : Set (AmbElem G K r)) : Prop where
  one_mem : ambOne ∈ S
  mul_mem : ∀ {x y}, x ∈ S → y ∈ S → ambMul t x y ∈ S
  inv_mem : ∀ {x}, x ∈ S → ambInv t x ∈ S

/-- A `1`-cocycle `φ : G → (Fin q → K)` for the similitude action `t : G →* Kˣ`. -/
def IsSimilitudeCocycle {G K : Type*} [Group G] [Field K] {q : ℕ}
    (t : G →* Kˣ) (φ : G → (Fin q → K)) : Prop :=
  ∀ g g' : G, φ (g * g') = φ g + (t g : K) • φ g'

/-! ### 4. Conormal Space & Explicit Gram-Matrix Orthogonal Projector -/

/-- Conormal subspace `T^⊥ = {f : V →ₗ[K] K | ∀ t ∈ T, f t = 0}` of a subspace `T ≤ V`. -/
def conormalSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Submodule K V) : Submodule K (V →ₗ[K] K) where
  carrier := {f : V →ₗ[K] K | ∀ t ∈ T, f t = 0}
  add_mem' {f g} hf hg t ht := by simp [hf t ht, hg t ht]
  zero_mem' _ _ := rfl
  smul_mem' c f hf t ht := by simp [hf t ht]

/-- Gram matrix `M_{αβ} = Q(P_α, P_β)` of a tuple `P : Fin d → V` under a bilinear form `Q`. -/
def gramMatrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V →ₗ[K] V →ₗ[K] K) {d : ℕ} (P : Fin d → V) : Matrix (Fin d) (Fin d) K :=
  fun α β => Q (P α) (P β)

/-- Explicit `Q`-orthogonal projector `e(w) = ∑_{α,β} (M⁻¹)_{βα} Q(P_α, w) P_β`
valid for both symmetric and skew-symmetric bilinear forms `Q`. -/
def gramProjector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V →ₗ[K] V →ₗ[K] K) {d : ℕ} (P : Fin d → V)
    (M_inv : Matrix (Fin d) (Fin d) K) : V →ₗ[K] V where
  toFun w := ∑ α : Fin d, ∑ β : Fin d, (M_inv β α * Q (P α) w) • P β
  map_add' w₁ w₂ := by
    simp only [map_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    congr 1
    ext α
    congr 1
    ext β
    rw [smul_smul]
    congr 1
    ring

/-- Right `Q`-orthogonal complement `I^{⊥_Q} = {w | ∀ α, Q(P_α, w) = 0}` of `span(P)`. -/
def rightOrthoSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : V →ₗ[K] V →ₗ[K] K) {d : ℕ} (P : Fin d → V) : Submodule K V where
  carrier := {w : V | ∀ α : Fin d, Q (P α) w = 0}
  add_mem' {u v} hu hv α := by simp [hu α, hv α]
  zero_mem' α := by simp
  smul_mem' c u hu α := by simp [hu α]

/-! ### 5. Three-Graded Adjoint Lie Algebra & Concrete `sl₂(K)` -/

/-- A `3`-graded Lie algebra `L = g_{-1} ⊕ g_0 ⊕ g_{+1}` with abelian `g_{±1}`,
Killing-duality implication (`[H, g_{-1}] = 0 → [H, g_{+1}] = 0` for `H ∈ g_0`),
generation `g_0 = span [g_{-1}, g_{+1}]`, and trivial center `Z(L) = 0` (excluding
degree-zero abelian summands). -/
structure ThreeGradedLie (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] where
  gNeg : Submodule K L
  gZero : Submodule K L
  gPos : Submodule K L
  decomp : ∀ x : L, ∃ xNeg ∈ gNeg, ∃ xZero ∈ gZero, ∃ xPos ∈ gPos, x = xNeg + xZero + xPos
  neg_abelian : ∀ X ∈ gNeg, ∀ Y ∈ gNeg, ⁅X, Y⁆ = 0
  pos_abelian : ∀ Z₁ ∈ gPos, ∀ Z₂ ∈ gPos, ⁅Z₁, Z₂⁆ = 0
  bracket_neg_pos : ∀ X ∈ gNeg, ∀ Z ∈ gPos, ⁅X, Z⁆ ∈ gZero
  bracket_zero_neg : ∀ H ∈ gZero, ∀ X ∈ gNeg, ⁅H, X⁆ ∈ gNeg
  bracket_zero_pos : ∀ H ∈ gZero, ∀ Z ∈ gPos, ⁅H, Z⁆ ∈ gPos
  killing_duality : ∀ H ∈ gZero, (∀ X ∈ gNeg, ⁅H, X⁆ = 0) → ∀ Z ∈ gPos, ⁅H, Z⁆ = 0
  zero_generated : ∀ H ∈ gZero, H ∈ Submodule.span K {x : L | ∃ U ∈ gNeg, ∃ V ∈ gPos, x = ⁅U, V⁆}
  center_trivial : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → x = 0

/-- Concrete `3`-dimensional Lie algebra `sl₂(K)` (`e E + h H + f F` with
`[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`; simple when `CharZero K`, while the general
type also allows characteristic `2`), used in consistency witnesses. -/
@[ext]
structure Sl2 (K : Type*) where
  e : K
  h : K
  f : K

instance {K : Type*} [Field K] : Zero (Sl2 K) := ⟨⟨0, 0, 0⟩⟩
instance {K : Type*} [Field K] : Add (Sl2 K) := ⟨fun x y => ⟨x.e + y.e, x.h + y.h, x.f + y.f⟩⟩
instance {K : Type*} [Field K] : Neg (Sl2 K) := ⟨fun x => ⟨-x.e, -x.h, -x.f⟩⟩
instance {K : Type*} [Field K] : Sub (Sl2 K) := ⟨fun x y => ⟨x.e - y.e, x.h - y.h, x.f - y.f⟩⟩
instance {K : Type*} [Field K] : SMul K (Sl2 K) := ⟨fun c x => ⟨c * x.e, c * x.h, c * x.f⟩⟩
instance {K : Type*} [Field K] : Bracket (Sl2 K) (Sl2 K) :=
  ⟨fun x y => ⟨2 * (x.h * y.e - x.e * y.h), x.e * y.f - x.f * y.e, 2 * (x.f * y.h - x.h * y.f)⟩⟩

@[simp] lemma Sl2.zero_e {K : Type*} [Field K] : (0 : Sl2 K).e = 0 := rfl
@[simp] lemma Sl2.zero_h {K : Type*} [Field K] : (0 : Sl2 K).h = 0 := rfl
@[simp] lemma Sl2.zero_f {K : Type*} [Field K] : (0 : Sl2 K).f = 0 := rfl
@[simp] lemma Sl2.add_e {K : Type*} [Field K] (x y : Sl2 K) : (x + y).e = x.e + y.e := rfl
@[simp] lemma Sl2.add_h {K : Type*} [Field K] (x y : Sl2 K) : (x + y).h = x.h + y.h := rfl
@[simp] lemma Sl2.add_f {K : Type*} [Field K] (x y : Sl2 K) : (x + y).f = x.f + y.f := rfl
@[simp] lemma Sl2.neg_e {K : Type*} [Field K] (x : Sl2 K) : (-x).e = -x.e := rfl
@[simp] lemma Sl2.neg_h {K : Type*} [Field K] (x : Sl2 K) : (-x).h = -x.h := rfl
@[simp] lemma Sl2.neg_f {K : Type*} [Field K] (x : Sl2 K) : (-x).f = -x.f := rfl
@[simp] lemma Sl2.sub_e {K : Type*} [Field K] (x y : Sl2 K) : (x - y).e = x.e - y.e := rfl
@[simp] lemma Sl2.sub_h {K : Type*} [Field K] (x y : Sl2 K) : (x - y).h = x.h - y.h := rfl
@[simp] lemma Sl2.sub_f {K : Type*} [Field K] (x y : Sl2 K) : (x - y).f = x.f - y.f := rfl
@[simp] lemma Sl2.smul_e {K : Type*} [Field K] (c : K) (x : Sl2 K) : (c • x).e = c * x.e := rfl
@[simp] lemma Sl2.smul_h {K : Type*} [Field K] (c : K) (x : Sl2 K) : (c • x).h = c * x.h := rfl
@[simp] lemma Sl2.smul_f {K : Type*} [Field K] (c : K) (x : Sl2 K) : (c • x).f = c * x.f := rfl
@[simp] lemma Sl2.bracket_e {K : Type*} [Field K] (x y : Sl2 K) :
    ⁅x, y⁆.e = 2 * (x.h * y.e - x.e * y.h) := rfl
@[simp] lemma Sl2.bracket_h {K : Type*} [Field K] (x y : Sl2 K) :
    ⁅x, y⁆.h = x.e * y.f - x.f * y.e := rfl
@[simp] lemma Sl2.bracket_f {K : Type*} [Field K] (x y : Sl2 K) :
    ⁅x, y⁆.f = 2 * (x.f * y.h - x.h * y.f) := rfl

instance {K : Type*} [Field K] : AddCommGroup (Sl2 K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp <;> ring

instance {K : Type*} [Field K] : Module K (Sl2 K) where
  one_smul x := by ext <;> simp
  mul_smul c₁ c₂ x := by ext <;> simp <;> ring
  smul_zero c := by ext <;> simp
  smul_add c x y := by ext <;> simp <;> ring
  add_smul c₁ c₂ x := by ext <;> simp <;> ring
  zero_smul x := by ext <;> simp

instance {K : Type*} [Field K] : LieRing (Sl2 K) where
  add_lie x y z := by ext <;> simp <;> ring
  lie_add x y z := by ext <;> simp <;> ring
  lie_self x := by ext <;> simp [mul_comm]
  leibniz_lie x y z := by ext <;> simp <;> ring

instance {K : Type*} [Field K] : LieAlgebra K (Sl2 K) where
  lie_smul c x y := by ext <;> simp <;> ring

end AbelianGPC
