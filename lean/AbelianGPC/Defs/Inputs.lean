/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import AbelianGPC.Defs.Core

@[expose] public section

/-!
# Explicit External Hypothesis and Geometric Bridge Models

Selected consequences of cited external results (`[OAI-M]`, `[OAI-MT]`, `[OAI-S]`, `[Goe26a]`,
`[Del70]`, `[Del71]`, `[Del79]`, `[Del82]`, `[And92]`, `[And96]`, `[Bor72]`, `[Mil05]`, `[Fon23]`,
`[Ful98]`, `[EGAIV3]`) together with extra paper-specific geometric assumptions enter explicitly
as fields of typed structures below (not the cited theorems verbatim). Downstream applications
(`Theorems 1.2–1.4`, `Corollary 1.5`) take a matching `GraphMonodromyModel` directly rather than
assuming `Theorem 1.1`. Note that the `§§4–5` models (`TransportSheetModel`, `SubgroupTransferModel`)
and the `§6` model (`GraphMonodromyModel`) are separate modeled deductions, with no Lean bridge
constructing a `GraphMonodromyModel` from an abelian variety or from `SubgroupTransferModel`.
Every structure below is tested for logical consistency (inhabitation) in
`AbelianGPC.Proofs.NonVacuity`.
-/

namespace AbelianGPC

/-! ### 1. Universal Bézout Degree & Moving-Sheet Orbit Extraction -/

/-- Geometric data for `Theorem 3.1`: conjugate Hodge cocharacter chain domination of
`G = MT(V) ⊂ GL(V)` (`n = 2g ≥ 2`) and refined Bézout `[Ful98, Example 8.4.6]`.
(Projective projection and Nakayama ideal generation in `Proposition 3.2` are NOT
postulated here; the linear-algebraic conormal step is proved separately in
`prop_3_2_conormal_projection_core`.) -/
structure BezoutDegreeModel where
  n : ℕ
  hn : 2 ≤ n
  dG : ℕ
  hdG_pos : 1 ≤ dG
  hdG_le : dG ≤ n ^ 2
  chainLen : ℕ
  hchain : chainLen ≤ dG
  etaleDeg : ℕ
  hetale : 1 ≤ etaleDeg
  projDeg : ℕ
  hproj_pos : 1 ≤ projDeg
  /-- Refined Bézout bound `[Ful98, Example 8.4.6]` applied to the degree-`≤ chainLen`
  dominant map `Φ₀|_Λ`. -/
  hbezout : etaleDeg * projDeg ≤ chainLen ^ dG

/-- Moving-sheet orbit extraction interface for `Theorem 3.4`: takes an explicit invertible
Gram matrix (`hGramInv`, not derived from Hodge positivity here), a central element `c₀`
with `t(c₀) ≠ 1` admitting a lift `v₀` in `H`, and linear translation kernel `U`.
(Height bounds, uniqueness, and converse subgroup membership are outside this interface.) -/
structure OrbitExtractionModel (G K : Type*) [Group G] [Field K] (r : ℕ) where
  t : G →* Kˣ
  H : Set (AmbElem G K r)
  hH : IsAmbSubgroup t H
  U : Submodule K (Fin r → K)
  hU : ∀ η : Fin r → K, (⟨1, η⟩ : AmbElem G K r) ∈ H ↔ η ∈ U
  c₀ : G
  hc₀_central : ∀ g : G, c₀ * g = g * c₀
  hc₀_sim : (t c₀ : K) ≠ 1
  hc₀_lift : ∃ v₀ : Fin r → K, (⟨c₀, v₀⟩ : AmbElem G K r) ∈ H
  /-- Degree-`j` bilinear space `(V, Q)` with an explicit Gram-matrix inverse `M_inv`. -/
  V : Type
  [instAdd : AddCommGroup V]
  [instMod : Module K V]
  Q : V →ₗ[K] V →ₗ[K] K
  d : ℕ
  basisP : Fin d → V
  M_inv : Matrix (Fin d) (Fin d) K
  hGramInv : M_inv * gramMatrix Q basisP = 1

attribute [instance] OrbitExtractionModel.instAdd OrbitExtractionModel.instMod

/-! ### 2. Trace-Matrix Moving Sections and Fine-Sheet Discrepancy Inclusion -/

/-- Gap and membership interface for `Theorem 4.4` along an unbounded sequence of scales
`scale : ℕ → ℕ`, modeling the sup-norm proximity `o(e^{-Ck})`, the low-bit root gap
(`[OAI-M, Lemma 4.1]` fed by `[Del70]`, `Lemma 4.2`, and `[Goe26a, Theorem 1.1 & Cor. 1.2]`),
and the stabilizer/translation membership criteria (not deriving the height bounds in Mathlib).
Fixed `numToricRows` accommodates padded zero rows across scales. -/
structure TransportSheetModel (G K : Type*) [Group G] [Field K] (r : ℕ) where
  t : G →* Kˣ
  /-- Unbounded sequence of scales `scale m → ∞` (not requiring positivity at early indices). -/
  scale : ℕ → ℕ
  hscale_unbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ m ≥ N, B ≤ scale m
  /-- Pure moving-sheet group `G_m` and ambient subgroup `H_m` along the scale sequence. -/
  Gm : ℕ → Set G
  Hm : ℕ → Set (AmbElem G K r)
  hHm_sub : ∀ m, IsAmbSubgroup t (Hm m)
  /-- Nonempty fine-sheet point types `S_m` (for `m ≥ mStart`) and discrepancy map `Φ_m`. -/
  SheetPt : ℕ → Type
  mStart : ℕ
  hSheetNonempty : ∀ m ≥ mStart, Nonempty (SheetPt m)
  phi : ∀ m, SheetPt m → AmbElem G K r
  /-- Fixed finite index counts of projector entries and zero-padded toric test rows. -/
  numProjEntries : ℕ
  numToricRows : ℕ
  projDefect : ∀ m, Fin numProjEntries → SheetPt m → ℝ
  toricDefect : ∀ m, Fin numToricRows → SheetPt m → ℝ
  /-- Root-gap exponent `0 < γ < 1` and super-exponential proximity constant `C > 0`. -/
  gamma : ℝ
  hgamma_pos : 0 < gamma
  hgamma_lt : gamma < 1
  proxC : ℝ
  hproxC_pos : 0 < proxC
  /-- Sup-norm proximity `≤ exp(-C * scale m)` on `S_m` for all `m ≥ mStart`. -/
  hproj_nonneg : ∀ m i w, 0 ≤ projDefect m i w
  hproj_sup : ∀ m ≥ mStart, ∀ i w, projDefect m i w ≤ Real.exp (-proxC * (scale m : ℝ))
  htoric_nonneg : ∀ m j w, 0 ≤ toricDefect m j w
  htoric_sup : ∀ m ≥ mStart, ∀ j w, toricDefect m j w ≤ Real.exp (-proxC * (scale m : ℝ))
  /-- Root-gap dichotomy interface (`[OAI-M, Lemma 4.1]` + trace/projector height bounds). -/
  hproj_gap : ∀ m ≥ mStart, ∀ i w,
    projDefect m i w = 0 ∨ Real.exp (-((scale m : ℝ) ^ gamma)) ≤ projDefect m i w
  htoric_gap : ∀ m ≥ mStart, ∀ j w,
    toricDefect m j w = 0 ∨ Real.exp (-((scale m : ℝ) ^ gamma)) ≤ toricDefect m j w
  /-- Stabilizer and translation membership interfaces (`Theorems 3.3(3)` & `3.4(3)`). -/
  hproj_mem_Gm : ∀ m w, (∀ i, projDefect m i w = 0) → (phi m w).pure ∈ Gm m
  htoric_mem_Hm : ∀ m w, (phi m w).pure ∈ Gm m →
    (∀ j, toricDefect m j w = 0) → phi m w ∈ Hm m

/-! ### 3. Constructible Subgroup Transfer on Moving Sheets -/

/-- Spreading-indexed subgroup transfer interface for `Theorem 5.5`: the fixed spreading is
chosen *after* fixing `d ≥ D` and `N₀ ≥ 1`, and all Hilbert, mean-order (`[OAI-M, Prop. 7.1]`),
and contact-deficit estimates are assumed only for `d ≥ D`, `N₀ ≥ 1`, and eventually in `k`.
Here `hF d N₀ k` models the constant (equivalently maximum/worst-case) jet-order sum across
points of `S_k` (using eventual constancy of all jet dimensions on a fine sheet), `germIncl d N₀ k`
models germ inclusion at every point of `S_k`, and `hgerm_imp_sheetInC` is indexed on an eventual
tail reindexed from zero. The final constructible-locus transfer at `x` is separated into sheet
membership, convergence to Zariski closure, and generic-point membership in a dense constructible
locus (missing algebraic geometry). -/
structure SubgroupTransferModel where
  eta₀ : ℝ
  heta₀_pos : 0 < eta₀
  D : ℕ
  hD_pos : 1 ≤ D
  dimMamb : ℕ
  hdimMamb_pos : 1 ≤ dimMamb
  K₀ : ℕ
  hK₀_pos : 1 ≤ K₀
  /-- Sheet quantities indexed by spreading parameters `(d, N₀)` and scale step `k`. -/
  hk : ℕ → ℕ → ℕ → ℕ
  qk : ℕ → ℕ → ℕ → ℕ
  hF : ℕ → ℕ → ℕ → ℕ
  germIncl : ℕ → ℕ → ℕ → Prop
  /-- Eventual estimates on the spreading chosen for `(d, N₀)` (`d ≥ D`, `N₀ ≥ 1`):
  group dimension `1 ≤ hk ≤ dimMamb`, Hilbert bound `C(d + hk, hk) ≤ qk`, uniform
  mean-order bound (`[OAI-M, Prop. 7.1]` + constant-rank spreading), and contact deficit
  whenever `¬ germIncl d N₀ k`. -/
  hspreading_eventual : ∀ (d : ℕ), D ≤ d → ∀ (N₀ : ℕ), 1 ≤ N₀ → ∃ k₀ : ℕ, ∀ k ≥ k₀,
    1 ≤ hk d N₀ k ∧
    hk d N₀ k ≤ dimMamb ∧
    Nat.choose (d + hk d N₀ k) (hk d N₀ k) ≤ qk d N₀ k ∧
    ((hF d N₀ k : ℝ) / (qk d N₀ k : ℝ)) ≤ ((3 - eta₀) / eta₀) * (d : ℝ) ∧
    (¬ germIncl d N₀ k →
      ∃ δ₀ : ℕ, 1 ≤ δ₀ ∧ δ₀ ≤ K₀ ∧
        (N₀ : ℝ) * (qk d N₀ k : ℝ) -
          ∑ j ∈ Finset.Icc 1 N₀,
            ((Nat.choose (j + hk d N₀ k - 1) (hk d N₀ k) -
              Nat.choose (j - δ₀ + hk d N₀ k - 1) (hk d N₀ k) : ℕ) : ℝ)
          ≤ (hF d N₀ k : ℝ))
  /-- Separated constructible-locus transfer steps (`Lemma 5.2(3)` / `[EGAIV3, Thm. 13.1.3]`). -/
  sheetInC : ℕ → ℕ → ℕ → Prop
  xInClosureC : Prop
  xInConstructibleC : Prop
  hgerm_imp_sheetInC : ∀ (d : ℕ), D ≤ d → ∀ (N₀ : ℕ), 1 ≤ N₀ → ∀ k,
    germIncl d N₀ k → sheetInC d N₀ k
  hconvergence_closure : ∀ (d : ℕ), D ≤ d → ∀ (N₀ : ℕ), 1 ≤ N₀ →
    (∃ k₀ : ℕ, ∀ k ≥ k₀, sheetInC d N₀ k) → xInClosureC
  hgeneric_constructible : xInClosureC → xInConstructibleC

/-! ### 4. Graph Monodromy, Fixed Quotient `M/N`, and Theorem 1.1 -/

/-- Exact-sequence, per-factor graph-monodromy, toric residue lift, and factored fixed-point
period data for `Lemmas 6.2 & 6.4`, `Theorem 6.5`, and `Theorem 1.1`.
Neither `nSub ≤ Ax`, `kTor ≤ Ax`, `qCocycle = 0`, nor the image rank bound `dimQ + r₀ ≤ dim dΠ(Ax)`
is postulated: all four are derived in Lean from the separated structural steps below.
(The underlying complex-analytic graph geometry, `[Bor72]`, `[Del71]`, `[And92]`, normal
projective-model residue extraction, `[OAI-M, Thm. 7.3]`, `[OAI-MT, Thm. 1.2]`, and `[And96]`
enter through these separated interfaces.) -/
structure GraphMonodromyModel (K E F M₀ : Type*) [Field K]
    [AddCommGroup E] [Module K E] [Module.Finite K E]
    [AddCommGroup F] [Module K F] [Module.Finite K F]
    [Group M₀] where
  dimM : ℕ
  dimN : ℕ
  dimQ : ℕ
  dimM₀ : ℕ
  r : ℕ
  r₀ : ℕ
  hdimM_split : dimM = dimN + dimQ
  hdimQ_le_M₀ : dimQ ≤ dimM₀
  hr₀_le : r₀ ≤ r
  /-- Ambient Lie algebra dimension `dim Lie(M_amb)_C = dim M + r`. -/
  hdimE : Module.finrank K E = dimM + r
  /-- Differential quotient `dΠ₁ : Lie(M_amb)_C → Lie(Q_const)_C`. -/
  dPi : E →ₗ[K] F
  /-- Discrepancy image `A_x = ω_x(T_x W) ≤ Lie(M_amb)_C`. -/
  Ax : Submodule K E
  /-- Moving `Q`-simple ideals `gAlpha α` generating `nSub = ⨆ α, gAlpha α`,
  and toric kernel `kTor` inside `ker(dΠ₁)`. -/
  ι_mov : Type
  gAlpha : ι_mov → Submodule K E
  commJ : ι_mov → Submodule K E
  dSub : ι_mov → Submodule K E
  nSub : Submodule K E
  kTor : Submodule K E
  hnSub_eq : nSub = ⨆ α : ι_mov, gAlpha α
  hker_split : LinearMap.ker dPi = nSub ⊔ kTor
  hker_dim : Module.finrank K (LinearMap.ker dPi) = dimN + (r - r₀)
  /-- Per-factor graph-monodromy chain (missing analytic graph geometry + `[Bor72]`, `[Del71]`,
  `[And92]`): each moving simple ideal satisfies `gAlpha α ≤ [Lie J_α, Lie J_α] ≤ d_α ≤ A_x`. -/
  hgAlpha_le_commJ : ∀ α : ι_mov, gAlpha α ≤ commJ α
  hcommJ_le_dSub : ∀ α : ι_mov, commJ α ≤ dSub α
  hdSub_le_Ax : ∀ α : ι_mov, dSub α ≤ Ax
  /-- Toric residue lift interface (missing projective-model residue geometry): any linear
  functional killing `kTor ⊓ Ax` and nonvanishing on `kTor` yields a residue vector `m ∈ kTor`
  with `lam m ≠ 0` whose `Q_amb`-projection lifts from `Ax` modulo `nSub` (`m = a + n`). -/
  hresidue_lift : ∀ lam : E →ₗ[K] K,
    (∀ w ∈ kTor ⊓ Ax, lam w = 0) →
    (∃ v ∈ kTor, lam v ≠ 0) →
    ∃ m ∈ kTor, lam m ≠ 0 ∧ ∃ a ∈ Ax, ∃ n ∈ nSub, m = a + n
  /-- `1`-cocycle valued in the quotient `G_a^{r₀} / K` of its own dimension `qCocycle`,
  with image dimension `dimCocycleImg` satisfying `1 + qCocycle ≤ dimCocycleImg`
  (surjectivity onto `G_m ⋉ G_a^{r₀}`) and `dimCocycleImg ≤ 1` once the cocycle is a coboundary. -/
  qCocycle : ℕ
  dimCocycleImg : ℕ
  t₀ : M₀ →* Kˣ
  cocycle : M₀ → (Fin qCocycle → K)
  hcocycle : IsSimilitudeCocycle t₀ cocycle
  c₀ : M₀
  hc₀_central : ∀ g : M₀, c₀ * g = g * c₀
  hc₀_sim : (t₀ c₀ : K) ≠ 1
  hsurj_dim : 1 + qCocycle ≤ dimCocycleImg
  hcoboundary_dim :
    (∃ v₀ : Fin qCocycle → K, ∀ g : M₀, cocycle g = ((t₀ g : K) - 1) • v₀) →
    dimCocycleImg ≤ 1
  /-- Factored fixed-quotient period chain at an algebraic point `w₀ ∈ W(E₀)`:
  (1) fixed-point period degree (`[OAI-M, Thm. 7.3]` + `[OAI-MT, Thm. 1.2]` once `qCocycle = 0`),
  (2) projection fiber loss `≤ dimM₀ - dimQ` (`Lemma 6.3` + `Lemma 2.2`),
  (3) smooth differential comparison `trdegQ = finrank (Ax.map dPi)`. -/
  trdegFixed : ℕ
  trdegQ : ℕ
  hOAI_fixed : qCocycle = 0 → dimM₀ + r₀ ≤ trdegFixed
  hproj_loss : trdegFixed ≤ trdegQ + (dimM₀ - dimQ)
  hdiff_comp : trdegQ = Module.finrank K (Submodule.map dPi Ax)
  /-- Smoothness of `W` at the `Q̄`-generic point `x`: `finrank Ax ≤ trdegFull`. -/
  trdegFull : ℕ
  htrdeg_ge_Ax : Module.finrank K Ax ≤ trdegFull
  /-- Motivic Galois dimension equality (`[And96, Thm. 0.6.2]`) and finitely-generated field
  comparison `trdeg_Q̄ Q̄(b, P, 2πi, z, e^z) ≤ trdeg_Q̄ K(P_A, z, e^z)`. -/
  dimGmot : ℕ
  trdegMotField : ℕ
  hGmot_eq : dimGmot = dimM
  hmot_field_le : trdegFull ≤ trdegMotField

/-- Cited `m = 0` exponential Schanuel input (`[OAI-S, Theorem 1.5]` / `[OAI-S, Theorem 1.1]`),
recorded explicitly as an external numerical input rather than a new proof. -/
structure PureExpModel where
  r : ℕ
  trdegExp : ℕ
  hOAI_S : 1 + r ≤ trdegExp

/-! ### 5. Shimura Modular Schanuel, 2-Jet MSCD, Higher-Ramanujan, Algebraic Nomes -/

/-- Field-tower and torsor-fiber interface for `Theorems 1.2` and `1.3`.
Does NOT assume `Theorem 1.1`: the period-field bound `dimM + r ≤ trdegL` is supplied by
a matching `GraphMonodromyModel` via `thm_6_5_full_differential_rank`.
(Missing algebraic geometry: Deligne `P_M`-torsor & algebraic-`τ` field comparison,
parabolic `2`-jet stabilizer geometry beyond `Lemma 7.1`, and special-subvariety upper bound.) -/
structure ShimuraPeriodModel (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] where
  dimM : ℕ
  dimD : ℕ
  dimGeff : ℕ
  r : ℕ
  hdimM_pos : 1 ≤ dimM
  hdimD_le : dimD ≤ dimM
  hdimGeff_le : dimGeff ≤ dimM
  /-- Total period-field degree `trdeg_Q̄ Q̄(b, P, 2πi, z, e^z)` (matched to a
  `GraphMonodromyModel` in the theorem statements). -/
  trdegL : ℕ
  /-- Derivative-free joint field `K = Q̄(τ, b, z, e^z)`, moduli-only field `Q̄(b)`, and
  relative degree `trdeg_K L`. -/
  trdegK : ℕ
  trdegB : ℕ
  trdegL_over_K : ℕ
  htower_K : trdegL = trdegK + trdegL_over_K
  /-- `P_M`-torsor fiber dimension bound `trdeg_K L ≤ dim M - dim D_M` (missing torsor geometry). -/
  hfiber_K : trdegL_over_K ≤ dimM - dimD
  /-- Algebraic-`τ` transfer (`r = 0` and `τ` algebraic equate `Q̄(τ, b)` and `Q̄(b)`) and
  special-subvariety upper bound `trdeg_Q̄ Q̄(b) ≤ dim D_M`. -/
  tauAlg : Prop
  halg_tau_transfer : r = 0 → tauAlg → trdegB = trdegK
  hspecial_upper : tauAlg → trdegB ≤ dimD
  /-- `2`-jet fields `K₂ = Q̄(τ, J²_τ(φ), z, e^z)` and `K₂π = K₂(2πi)`. -/
  trdegK2 : ℕ
  trdegL_over_K2 : ℕ
  htower_K2 : trdegL = trdegK2 + trdegL_over_K2
  trdegK2pi : ℕ
  trdegL_over_K2pi : ℕ
  htower_K2pi : trdegL = trdegK2pi + trdegL_over_K2pi
  /-- `3`-graded effective complex adjoint Lie algebra `g_eff`. -/
  graded : ThreeGradedLie K L
  hdimGeff_zero_of_dimD_zero : dimD = 0 → dimGeff = 0
  hdimGeff_succ_le_of_pos : 0 < dimD → dimGeff + 1 ≤ dimM
  /-- Parabolic `2`-jet fiber bounds (missing parabolic stabilizer geometry beyond `Lemma 7.1`);
  in the `dimD = 0` branch (`dimGeff = 0`), fixing the similitude `t(g) = 1` supplies the
  relative fiber bound `trdegL_over_K2pi ≤ dimM - 1`, which is then combined with `Theorem 1.1`. -/
  hfiber_K2 :
    ((∀ H ∈ graded.gZero, (∀ X ∈ graded.gNeg, ⁅H, X⁆ = 0) → H = 0) ∧
     (∀ Z ∈ graded.gPos, (∀ X ∈ graded.gNeg, ⁅X, ⁅X, Z⁆⁆ = 0) → Z = 0)) →
    trdegL_over_K2 ≤ dimM - dimGeff
  hfiber_K2pi_pos : 0 < dimD →
    ((∀ H ∈ graded.gZero, (∀ X ∈ graded.gNeg, ⁅H, X⁆ = 0) → H = 0) ∧
     (∀ Z ∈ graded.gPos, (∀ X ∈ graded.gNeg, ⁅X, ⁅X, Z⁆⁆ = 0) → Z = 0)) →
    trdegL_over_K2pi ≤ dimM - (dimGeff + 1)
  hfiber_K2pi_zero : dimD = 0 → trdegL_over_K2pi ≤ dimM - 1

/-- Separate Fonseca comparison for a principally polarized Siegel abelian variety `X_τ`
(`τ ∈ H_g`, `[Fon23, Theorems 0.8, 12.3]`): finite algebraic extension equates the
higher-Ramanujan field degree to the period-field degree (matched to a `GraphMonodromyModel`). -/
structure FonsecaSiegelComparison where
  g : ℕ
  hg : 1 ≤ g
  dimMT : ℕ
  r : ℕ
  trdegPeriod : ℕ
  trdegFonseca : ℕ
  hFonseca_eq : trdegFonseca = trdegPeriod

/-- Multi-point algebraic-nome interface for `Theorem 1.4` (`gs ≠ []`, `g_k ≥ 1`).
Does NOT assume `dimD = multiNomeCount gs` or `Theorem 1.1`: `dimD = multiNomeCount gs` is
derived from the squeeze `1 + N ≤ trdegThetaTau ≤ 1 + dimD ≤ 1 + N`, Lie saturation `mDer = ⊤`
is derived via `helper_three_graded_full_subalgebra`, and the lower bound is supplied by a
matching `GraphMonodromyModel` via `thm_6_5_full_differential_rank` plus `[Fon23, Thm. 12.3]`.
(Note: Lie saturation models the Lie-algebraic step; formal non-isogeny and Zariski genericity
are outside this algebraic interface.) -/
structure AlgebraicNomeModel (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] where
  gs : List ℕ
  hgs_nonempty : gs ≠ []
  hgs_pos : ∀ g ∈ gs, 1 ≤ g
  /-- Ambient `3`-graded Lie algebra `⊕_k sp_{2g_k, C}` and derived MT subalgebra `mDer`. -/
  ambient : ThreeGradedLie K L
  mDer : LieSubalgebra K L
  /-- Squeeze inputs: `[OAI-S, Thm. 1.5]` (`1 + N_nome ≤ trdegThetaTau`), compact dual upper
  bound (`trdegThetaTau ≤ 1 + dimD`), and ambient Siegel bound (`dimD ≤ N_nome`). -/
  dimD : ℕ
  trdegThetaTau : ℕ
  hOAI_S_nome : 1 + multiNomeCount gs ≤ trdegThetaTau
  hcompact_dual_upper : trdegThetaTau ≤ 1 + dimD
  hdimD_le_nome : dimD ≤ multiNomeCount gs
  /-- Full horizontal dimension `dimD = N_nome` forces `g_{-1}, g_{+1} ⊆ mDer`. -/
  hm_neg : dimD = multiNomeCount gs → ∀ X ∈ ambient.gNeg, X ∈ mDer
  hm_pos : dimD = multiNomeCount gs → ∀ Z ∈ ambient.gPos, Z ∈ mDer
  /-- Lie saturation `mDer = ⊤` yields `dimM = 1 + ∑ g_k(2g_k + 1)`. -/
  dimM : ℕ
  hdimM_of_full : (∀ x : L, x ∈ mDer) → dimM = 1 + multiSpDim gs
  /-- Fonseca principally polarized product comparison (`[Fon23, Thms. 0.2, 12.3]`): finite
  extension equates `trdegTotal` to `trdegPeriod`, bounded above by `multiAmbientDim gs`. -/
  trdegTotal : ℕ
  trdegPeriod : ℕ
  hFonseca_eq : trdegTotal = trdegPeriod
  hupper : trdegTotal ≤ multiAmbientDim gs

/-- Abelian-type Shimura lift interface for `Corollary 1.5` (`[Del79, §2.3]`,
`[Mil05, Theorem 5.16, Remark 13.8]`): common finite étale cover over `Q̄` equates
joint moduli, moduli-only, and `2`-jet transcendence degrees with a Hodge-type lift. -/
structure AbelianTypeLiftModel (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] where
  lift : ShimuraPeriodModel K L
  trdegK_orig : ℕ
  trdegB_orig : ℕ
  trdegK2_orig : ℕ
  trdegK2pi_orig : ℕ
  hK_eq : trdegK_orig = lift.trdegK
  hB_eq : trdegB_orig = lift.trdegB
  hK2_eq : trdegK2_orig = lift.trdegK2
  hK2pi_eq : trdegK2pi_orig = lift.trdegK2pi

end AbelianGPC
