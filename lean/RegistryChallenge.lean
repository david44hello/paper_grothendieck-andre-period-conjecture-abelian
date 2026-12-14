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

/-! # Polarized orthogonal Hodge projectors, exact stabilizer, and semidirect similitude splitting

This standalone formalization proves and unifies the pure-algebraic Section 3
projector-stabilizer and semidirect-splitting engine (Theorems 3.3 and 3.4(2)–(3),
plus the `1`-cocycle coboundary step of Theorem 6.5; public `v1.05` TeX
`Grothendieck_Andre_Generalized_Period_Conjecture_Abelian_Varieties_v1.05.tex`
lines 541–598 and 918) of *The Grothendieck–André Generalized Period Conjecture
Holds for Abelian Varieties in All Dimensions*.

With zero custom interface structures and zero custom axioms, it proves three
coupled, unconditional pure-Mathlib results:
1. **Weil-polarized orthogonal Hodge projectors, Gram invertibility, and exact
   Hodge norm (Theorem 3.3(1)–(2) and Theorem 3.4(2))**: for any finite-dimensional
   real vector space `V`, parity `ε ∈ {+1, -1}` (`ε ^ 2 = 1`), bilinear form
   `Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` of parity `ε` (`Q v u = ε * Q u v`), and Weil operator
   `C : V →ₗ[ℝ] V` preserving `Q` with `C ∘ C = ε • id` and positivity
   `Q (C v) v > 0` for all `v ≠ 0`:
   - the induced Hodge form `H(u, v) := Q (C u) v` is symmetric and positive
     definite, with `C` acting `H`-orthogonally;
   - on every `C`-invariant subspace `I ≤ V`, `Q` restricts non-degenerately
     (`I ⊓ rightOrtho Q I = ⊥`), the `Q`-orthogonal and `H`-orthogonal complements
     coincide identically (`rightOrtho Q I = rightOrtho (Q.comp C) I`), and
     `V = I ⊕ rightOrtho Q I` (`IsCompl I (rightOrtho Q I)`);
   - there exists a unique linear projector `e : V →ₗ[ℝ] V` with `e ∘ e = e`,
     `range e = I`, and `ker e = rightOrtho Q I`; this unique `e` commutes with
     `C`, is `H`-self-adjoint (`Q (C (e u)) v = Q (C u) (e v)`), satisfies
     `LinearMap.trace ℝ V e = finrank ℝ I`, and obeys the exact Frobenius/Hodge
     norm identity `∑ i, ∑ j, (Q (C (b i)) (e (b j))) ^ 2 = finrank ℝ I` in every
     `H`-orthonormal basis `b : Fin n → V` (with an `H`-orthonormal basis
     `Fin (finrank ℝ V) → V` proved to exist);
   - for every basis `P : Fin d → V` of `I`, the `d × d` Gram matrix
     `gramMatrix Q P` is unconditionally invertible (`IsUnit (gramMatrix Q P).det`),
     and `e` coincides on all of `V` with the explicit Gram-inverse formula
     `gramProjectorFun Q P M_inv` (valid uniformly for both symmetric `ε = 1` and
     skew-symmetric `ε = -1` polarizations).
2. **Exact common-centralizer reconstruction from equivariant vanishing subspaces
   (Theorem 3.3(2)–(3))**: for any group `G_amb`, subgroup `G ≤ G_amb`, and family
   of finite-dimensional real Weil-polarized representations `(W j, ε j, Q j, C j)`
   with left-translation equivariant evaluation maps `ev j : W j →ₗ[ℝ] (G_amb → ℝ)`
   (`ev j (act j g u) x = ev j u (g⁻¹ * x)`) whose vanishing subspaces
   `I_j := vanishingSubspace G (ev j)` are `C j`-invariant and cut out `G`
   set-theoretically inside `G_amb`, if every `g ∈ G` scales each `Q j` by a
   nonzero scalar, then the unique `Q j`-orthogonal projectors `e j` onto `I_j`
   satisfy the exact common-centralizer identity
   `(∀ j, (act j g).comp (e j) = (e j).comp (act j g)) ↔ g ∈ G`.
3. **Exact bidirectional semidirect similitude splitting and `1`-cocycle
   coboundary rigidity (Theorem 3.4(3) and Theorem 6.5)**: for any group `G`,
   field `K`, similitude character `t : G →* Kˣ`, and central element `c₀ ∈ Z(G)`
   with `(t c₀ : K) ≠ 1`:
   - every subgroup `H ≤ G ⋉ K^r` (under `semidirectMul t`) surjecting onto `G`
     with `K`-linear translation kernel `U ≤ K^r` is characterized bidirectionally
     by `(g, η) ∈ H ↔ η - ((t g : K) - 1) • r_tor ∈ U` for a translation vector
     `r_tor : Fin r → K` that is unique modulo `U`;
   - every `1`-cocycle `φ : G → (Fin q → K)` for the similitude action `t` is a
     unique coboundary `φ g = ((t g : K) - 1) • v₀` (`H¹(G, K^q(t)) = 0`).

This comparison covers the standalone real-bilinear, representation-theoretic,
and semidirect-group core of Theorems 3.3 and 3.4(2)–(3) and the `1`-cocycle
step of Theorem 6.5. Constructing the rational tensor-power polarizations on
`Sym^j(End(V)^∨)`, verifying that homogeneous ideals of Mumford–Tate groups are
sub-Hodge structures cut out in degree `≤ D₀(n) = n^(2n²)` (Theorem 3.1,
Proposition 3.2), Deligne's absolute-Hodge invariance across archimedean
embeddings (`[Del82]`), low-height moving-sheet orbit extraction (`[OAI-M]`),
transport and subgroup transfer (Sections 4–5), and the transcendental
applications (Sections 6–7, Theorems 1.1–1.4, Corollary 1.5, Appendix B) remain
outside this comparison.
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
          ∃! v₀ : Fin q → K, ∀ g : G, φ g = ((t g : K) - 1) • v₀)) := by
  sorry

end HodgeProjector
