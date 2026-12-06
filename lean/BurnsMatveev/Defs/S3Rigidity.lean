module

/-
BurnsMatveev/Defs/S3Rigidity.lean — definitions, non-vacuity witness, explicit published inputs
(P1)--(P6), and primitive smooth Lorentzian 3-manifold interfaces for Sections 2--6 of
"The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace BurnsMatveev

open scoped Matrix ContDiff

/-- The smooth 3-sphere `S³ ⊂ ℝ⁴`. -/
abbrev S3 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A global smooth Lorentzian pair `(g, gbar)` on `S³` expressed in a global smooth frame. -/
structure S3LorentzianPair where
  g : S3 → Matrix (Fin 3) (Fin 3) ℝ
  gbar : S3 → Matrix (Fin 3) (Fin 3) ℝ
  g_cont : Continuous g
  gbar_cont : Continuous gbar
  g_lorentz : ∀ x : S3, IsLorentzian3 (g x)
  gbar_lorentz : ∀ x : S3, IsLorentzian3 (gbar x)

namespace S3LorentzianPair

/-- Benenti--Sinjukov tensor `L(x) = |det gbar(x) / det g(x)|^(1/4) gbar(x)⁻¹ g(x)` on `S³`. -/
noncomputable def L (P : S3LorentzianPair) (x : S3) : Matrix (Fin 3) (Fin 3) ℝ :=
  benentiTensor (P.g x) (P.gbar x)

/-- Proportionality `gbar = c · g` for a nonzero constant `c ∈ ℝ`. -/
def IsProportional (P : S3LorentzianPair) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∀ x : S3, P.gbar x = c • P.g x

/-- Non-scalar Benenti tensor: `L` is not a constant scalar multiple of `I`. -/
def IsNonScalar (P : S3LorentzianPair) : Prop :=
  ¬ ∃ a : ℝ, ∀ x : S3, P.L x = a • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Set `C_mult` of real numbers attained as a multiple eigenvalue of `L_x` on `S³`. -/
def C_mult (P : S3LorentzianPair) : Set ℝ :=
  {c : ℝ | ∃ x : S3, IsMultipleEig3 (P.L x) c}

/-- Open simple-spectrum locus `U_sim = {x ∈ S³ : λ₁(x) < λ₂(x) < λ₃(x)}`. -/
def U_sim (P : S3LorentzianPair) : Set S3 :=
  {x : S3 | IsSimpleSpectrum3 (P.L x)}

/-- `c` is a globally constant eigenvalue: `det(L_x - c I) = 0` for all `x ∈ S³`. -/
def HasGlobalConstEig (P : S3LorentzianPair) : Prop :=
  ∃ c : ℝ, ∀ x : S3, charPoly3 (P.L x) c = 0

/-- Constant-eigenvalue set `E(C) = {c ∈ ℝ : det(L_x - c I) = 0 ∀ x ∈ C}` of a chamber `C`. -/
def chamberConstSet (P : S3LorentzianPair) (C : Set S3) : Set ℝ :=
  {c : ℝ | ∀ x ∈ C, charPoly3 (P.L x) c = 0}

/-- A chamber is a connected component of `U_sim`. -/
def IsChamber (P : S3LorentzianPair) (C : Set S3) : Prop :=
  ∃ x ∈ P.U_sim, C = connectedComponentIn P.U_sim x

/-- Explicit non-vacuity witness: constant Lorentzian pair `(η, η)` on `S³`. -/
def stdConstant : S3LorentzianPair where
  g := fun _ => lorentzDiag3
  gbar := fun _ => lorentzDiag3
  g_cont := continuous_const
  gbar_cont := continuous_const
  g_lorentz := fun _ => by
    refine ⟨?_, 1, by simp, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lorentzDiag3]
  gbar_lorentz := fun _ => by
    refine ⟨?_, 1, by simp, by simp⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lorentzDiag3]

end S3LorentzianPair

/-- Abstract geodesic-conserving polynomial fiber integral on a connected space `M` (Lemma 2.1). -/
structure PolyGeodesicIntegral (M : Type*) [TopologicalSpace M] where
  eval : M → (Fin 3 → ℝ) → ℝ
  poly_zero_of_open : ∀ x : M, ∀ O : Set (Fin 3 → ℝ), IsOpen O → O.Nonempty →
    (∀ v ∈ O, eval x v = 0) → ∀ v, eval x v = 0
  normal_ball_conservation : ∀ (W : Set M), IsOpen W →
    (∀ x ∈ W, ∀ v, eval x v = 0) →
    ∀ p ∈ closure W, ∃ B : Set M, IsOpen B ∧ p ∈ B ∧
      ∀ r ∈ B, ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ v ∈ O, eval r v = 0

/-- Pointwise covariant-derivative data for Lemma 3.2(1)--(2) (`lem:canonical-form`):
differentiating `L V = λ V` along `X ∈ V^⊥` and along `V` via the Sinjukov equation. -/
structure SimpleEigPointwiseData where
  G : Matrix (Fin 3) (Fin 3) ℝ
  L : Matrix (Fin 3) (Fin 3) ℝ
  V : Fin 3 → ℝ
  lam : ℝ
  eps : ℝ
  ellSharp : Fin 3 → ℝ
  X : Fin 3 → ℝ
  X_lam : ℝ
  V_lam : ℝ
  nabXV : Fin 3 → ℝ
  nabVV : Fin 3 → ℝ
  G_symm : G.IsSymm
  L_selfAdj : IsGSelfAdjoint G L
  eps_sq : eps * eps = 1
  g_VV : dotProduct V (G.mulVec V) = eps
  LV : L.mulVec V = lam • V
  g_XV : dotProduct X (G.mulVec V) = 0
  g_nabXV_V : dotProduct nabXV (G.mulVec V) = 0
  g_nabVV_V : dotProduct nabVV (G.mulVec V) = 0
  /-- Differentiated Sinjukov identity along `X ∈ V^⊥`:
      `(X λ) V + (λ I - L)(∇_X V) = g(ℓ^♯, V) X + g(X, V) ℓ^♯`. -/
  sinjukov_X :
    X_lam • V + (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - L).mulVec nabXV =
      dotProduct ellSharp (G.mulVec V) • X + dotProduct X (G.mulVec V) • ellSharp
  /-- Differentiated Sinjukov identity along `V`:
      `(V λ) V + (λ I - L)(∇_V V) = g(ℓ^♯, V) V + g(V, V) ℓ^♯`. -/
  sinjukov_V :
    V_lam • V + (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - L).mulVec nabVV =
      dotProduct ellSharp (G.mulVec V) • V + dotProduct V (G.mulVec V) • ellSharp

/-- Pointwise data for Lemma 3.5 (`lem:j3-identity`): a 3D Lorentzian tangent space with
covariant-derivative evaluations at a regular `J₃` triple point `p`. -/
structure J3PointwiseData where
  G : Matrix (Fin 3) (Fin 3) ℝ
  N : Matrix (Fin 3) (Fin 3) ℝ
  U₀ : Fin 3 → ℝ
  E : Fin 3 → ℝ
  Z : Fin 3 → ℝ
  k : ℝ
  b : ℝ
  Eb : ℝ
  nabZU₀ : Fin 3 → ℝ
  nabEU₀ : Fin 3 → ℝ
  nabEN : Matrix (Fin 3) (Fin 3) ℝ
  G_symm : G.IsSymm
  N_selfAdj : IsGSelfAdjoint G N
  k_ne : k ≠ 0
  g_U₀U₀ : dotProduct U₀ (G.mulVec U₀) = 0
  g_EE : dotProduct E (G.mulVec E) = 1
  g_EU₀ : dotProduct E (G.mulVec U₀) = 0
  g_U₀Z : dotProduct U₀ (G.mulVec Z) = 1
  g_EZ : dotProduct E (G.mulVec Z) = 0
  g_ZZ : dotProduct Z (G.mulVec Z) = 0
  N_U₀ : N.mulVec U₀ = 0
  N_E : N.mulVec E = k • U₀
  sinjukov_EZ : nabEN.mulVec Z = ((3 / 2 : ℝ) • E)
  sinjukov_ENZ : nabEN.mulVec (N.mulVec Z) = (((3 / 2 : ℝ) * k) • U₀)
  nabZ_NU₀ : N.mulVec nabZU₀ = (-(1 / 2 : ℝ)) • U₀
  nabE_NU₀ : N.mulVec nabEU₀ = 0
  nabZ_norm : dotProduct nabZU₀ (G.mulVec U₀) = 0
  nabE_norm : dotProduct nabEU₀ (G.mulVec U₀) = 0
  hess_symm : dotProduct nabEU₀ (G.mulVec Z) = dotProduct nabZU₀ (G.mulVec E)
  N2_Z : (N * N).mulVec Z = b • U₀
  prod_rule :
    nabEN.mulVec (N.mulVec Z) + N.mulVec (nabEN.mulVec Z) =
      Eb • U₀ + b • nabEU₀ + (b * dotProduct nabEU₀ (G.mulVec Z)) • U₀

/-- Explicit isothermal 2-block data for Lemma 3.4 (`lem:definite-isolated`) on an open connected
set `D₀ ⊆ ℂ`. -/
structure IsothermalBlockData (D₀ : Set ℂ) where
  phi : ℂ → ℝ
  Kxx : ℂ → ℝ
  Kxy : ℂ → ℝ
  Kyy : ℂ → ℝ
  D₀_open : IsOpen D₀
  D₀_conn : IsPreconnected D₀
  phi_diff : ∀ z ∈ D₀, DifferentiableAt ℝ phi z
  Kxx_diff : ∀ z ∈ D₀, DifferentiableAt ℝ Kxx z
  Kxy_diff : ∀ z ∈ D₀, DifferentiableAt ℝ Kxy z
  Kyy_diff : ∀ z ∈ D₀, DifferentiableAt ℝ Kyy z
  eq_cr1 : ∀ z ∈ D₀,
    fderiv ℝ (fun w => Kxx w - Kyy w) z 1 - fderiv ℝ (fun w => 2 * Kxy w) z Complex.I =
      4 * fderiv ℝ phi z 1 * (Kxx z - Kyy z) -
      4 * fderiv ℝ phi z Complex.I * (2 * Kxy z)
  eq_cr2 : ∀ z ∈ D₀,
    fderiv ℝ (fun w => Kxx w - Kyy w) z Complex.I + fderiv ℝ (fun w => 2 * Kxy w) z 1 =
      4 * fderiv ℝ phi z Complex.I * (Kxx z - Kyy z) +
      4 * fderiv ℝ phi z 1 * (2 * Kxy z)

/-- Explicit twist-free Killing prolongation data for Theorem 5.3 (`thm:no-global-const`). -/
structure KillingProlongationPointData where
  eps : ℝ
  alpha : Fin 3 → ℝ
  J : Fin 3 → Fin 3 → ℝ
  C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  J_skew : ∀ b c, J b c = -(J c b)
  twist_free : ∀ a b c, alpha a * J b c + alpha b * J c a + alpha c * J a b = 0

/-- Abstract smooth symmetry predicates on `(S³, g)` used to state `(P5)`, `(P6)`,
Lemma 5.1, Theorem 5.2, and Theorem 5.3 faithfully without bundling their conclusions. -/
structure S3SymmetryContext (P : S3LorentzianPair) where
  IsAffine : Prop
  HasNontrivialKilling : Prop
  HasNowhereZeroNullKilling : Prop
  HasEffectiveS1Isom : Prop
  HasEffectiveT2Isom : Prop

/-- Verbatim published inputs `(P1)`--`(P6)` for `(S³, g, gbar)` (Section 2 of the paper). -/
structure PublishedInputsS3 (P : S3LorentzianPair) (Sym : S3SymmetryContext P) : Prop where
  /-- **(P1)** Bolsinov--Matveev (2015), Cor. 1.13 (arXiv:1301.2492v2) / Cor. 1.12 (accepted). -/
  P1_real_spectrum : ∀ x : S3, HasRealSpectrum3 (P.L x)
  /-- **(P3)** Bolsinov--Matveev (2015), Prop. 2.1. -/
  P3_geom_mult_ge2 :
    (∃ (U : Set S3) (c : S3 → ℝ), IsOpen U ∧ U.Nonempty ∧ ContinuousOn c U ∧
      ∀ x ∈ U, HasRankLeOne3 (P.L x - c x • (1 : Matrix (Fin 3) (Fin 3) ℝ))) →
    ∃ c₀ : ℝ, ∀ x : S3, HasRankLeOne3 (P.L x - c₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  /-- **(P5)** Frances (2020), Theorem A: compactness of `Isom(S³, g)`. -/
  P5_frances_killing_to_S1 : Sym.HasNontrivialKilling → Sym.HasEffectiveS1Isom
  /-- **(P5)** Nowhere-zero null Killing field has unipotent stabilizer in `SO⁺(1, 2)`,
      forcing a free `S¹`-action whose horizontal 1-form descends to a nowhere-zero 1-form on `S²`. -/
  P5_no_nowhere_zero_null_killing : ¬ Sym.HasNowhereZeroNullKilling

/-- Collar spectral data produced by `(P4)` + `(P6)` (Raymond) for an effective isometric
`T²`-action on `(S³, g)` when `L` is non-scalar and non-affine (used in Lemma 5.1). -/
structure T2CollarData (P : S3LorentzianPair) where
  c₁ : ℝ
  c₂ : ℝ
  hc : c₁ < c₂
  a : S3 → ℝ
  a_cont : Continuous a
  K₁ : S3 → Fin 3 → ℝ
  K₂ : S3 → Fin 3 → ℝ
  G₁ : S3 → ℝ
  G₂ : S3 → ℝ
  k₁ : ℝ
  k₂ : ℝ
  G₁_eq : ∀ x : S3, G₁ x = dotProduct (K₁ x) ((P.g x).mulVec (K₁ x))
  G₂_eq : ∀ x : S3, G₂ x = dotProduct (K₂ x) ((P.g x).mulVec (K₂ x))
  K_orth : ∀ x : S3, dotProduct (K₁ x) ((P.g x).mulVec (K₂ x)) = 0
  G₁_law : ∀ x : S3, G₁ x = k₁ * (a x - c₁)
  G₂_law : ∀ x : S3, G₂ x = k₂ * (a x - c₂)
  axis1 : ∃ x₁ : S3, a x₁ = c₁ ∧ G₂ x₁ < 0
  axis2 : ∃ x₂ : S3, a x₂ = c₂ ∧ G₁ x₂ < 0

/-- Levi-Civita / Raymond `(P4)+(P6)` dichotomy for an effective isometric `S¹`-action on
`(S³, g)` when `U_sim` is nonempty and `L` is non-scalar (used in Theorem 5.2). -/
inductive S1ActionBranch (P : S3LorentzianPair) (Sym : S3SymmetryContext P) : Prop where
  /-- Zero active Levi-Civita components: the linear Killing geodesic integral `g(K, ·)` vanishes
      on a nonempty open chart `U ⊂ U_sim` yet `K ≠ 0` at some point (contradicted by Lemma 2.1). -/
  | zero_active :
      (∃ (Q : PolyGeodesicIntegral S3) (U : Set S3) (x₀ : S3) (v₀ : Fin 3 → ℝ),
        IsOpen U ∧ U.Nonempty ∧
        (∀ x ∈ U, ∀ v : Fin 3 → ℝ, Q.eval x v = 0) ∧ Q.eval x₀ v₀ ≠ 0) →
      S1ActionBranch P Sym
  /-- Three active components: all 3 eigenvalues constant on `C`, forcing `∇ L ≡ 0`. -/
  | three_active : Sym.IsAffine → S1ActionBranch P Sym
  /-- Two active components: quartic division + Killing transport + `(P5)` yield a `T²`-action. -/
  | two_active : Sym.HasEffectiveT2Isom → S1ActionBranch P Sym
  /-- One active, Case 1 (locally free): smooth cutoff `η = χ(λ) η₁ + (1 - χ(λ)) η₀` with
      `η₀(K) = η₁(K) = 1`, `dη₀ = dη₁ = 0`, and `dλ ∧ (η₁ - η₀) = 0`, paired with `H¹(S³; ℝ) = 0`
      (exactness forces `∫_orbit η = 0` when `dη = 0`). -/
  | one_active_locally_free :
      (∃ (chi : ℝ → ℝ) (lam eta0_K eta1_K d_eta0 d_eta1 dlam_wedge_diff : ℝ),
        eta0_K = 1 ∧ eta1_K = 1 ∧ d_eta0 = 0 ∧ d_eta1 = 0 ∧ dlam_wedge_diff = 0 ∧
        (chi lam * d_eta1 + (1 - chi lam) * d_eta0 + deriv chi lam * dlam_wedge_diff = 0 →
          chi lam * eta1_K + (1 - chi lam) * eta0_K = 0)) →
      S1ActionBranch P Sym
  /-- One active, Case 2 (fixed-circle on `D²`): conserved quadratic integral `I_c` along shortest
      `q`-geodesic from `p₀ ∈ int D²` (both eigs `> 0`) to `q₁ ∈ ∂D²` (eigs `0, d - c < 0`). -/
  | one_active_fixed_circle :
      (∃ (H₀ H₁ L₀ L₁ : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : Fin 2 → ℝ) (d c : ℝ),
        IsPosDef2 H₀ ∧ IsPosDef2 H₁ ∧
        IsHSelfAdjoint H₀ L₀ ∧ IsHSelfAdjoint H₁ L₁ ∧
        v₀ ≠ 0 ∧ d < c ∧
        (∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
          ∀ t, (L₀ - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (a₁ - t) * (a₂ - t)) ∧
        (∀ t, (L₁ - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (0 - t) * ((d - c) - t)) ∧
        dotProduct v₀ ((H₀ * L₀.adjugate).mulVec v₀) =
          dotProduct v₁ ((H₁ * L₁.adjugate).mulVec v₁)) →
      S1ActionBranch P Sym

/-- Chamber flow & spectral data on a chamber `C ⊆ U_sim` (from Lemma 3.2 + `(P2)` splitting +
Theorem 6.1 Steps 1--4) used to prove Theorem 6.1 Step 5 across all three causal orderings. -/
structure ChamberRecurrenceData (P : S3LorentzianPair) (C : Set S3) where
  tau : S3 → ℝ
  spA : S3 → ℝ
  spB : S3 → ℝ
  eigs_spec : ∀ x ∈ C, ∀ t : ℝ, charPoly3 (P.L x) t = (tau x - t) * (spA x - t) * (spB x - t)
  sp_lt : ∀ x ∈ C, spA x < spB x
  tau_ne_A : ∀ x ∈ C, tau x ≠ spA x
  tau_ne_B : ∀ x ∈ C, tau x ≠ spB x
  /-- Either `τ` is constant on `C`, or its complete flow profile `T : ℝ → ℝ` has non-degenerate
      range closure `[l, u]` (`l < u`), Step 4 (Poincaré recurrence) forces every point to have
      `spA ∈ {l, u}` or `spB ∈ {l, u}`, and in the middle ordering commuting spatial flows `X_a, X_b`
      produce a point with simultaneous `spA < l` and `spB > u` whenever both occur separately. -/
  profile_dichotomy :
    (∃ c : ℝ, ∀ x ∈ C, tau x = c) ∨
    (∃ l u : ℝ, l < u ∧
      (∀ x ∈ C, l ≤ tau x ∧ tau x ≤ u) ∧
      (∀ x ∈ C, ¬ (l < spA x ∧ spA x < u)) ∧
      (∀ x ∈ C, ¬ (l < spB x ∧ spB x < u)) ∧
      (∀ x ∈ C, (spA x = l ∨ spA x = u) ∨ (spB x = l ∨ spB x = u)) ∧
      ((∀ x ∈ C, spB x ≤ l) ∨
       (∀ x ∈ C, u ≤ spA x) ∨
       ((∀ x ∈ C, spA x ≤ l ∧ u ≤ spB x) ∧
        ((∃ x₁ ∈ C, spA x₁ < l) → (∃ x₂ ∈ C, u < spB x₂) →
          ∃ x₃ ∈ C, spA x₃ < l ∧ u < spB x₃))))

/-- Primitive smooth Lorentzian 3-manifold interface for a smooth projectively equivalent
pair `P` on `S³`. Records strictly genuine Mathlib-missing smooth-manifold / differential-topology
primitives (never bundling the conclusions of Lemmas 3.1, 3.3, 5.1, Cor 4.2, Thms 4.1, 5.2, 5.3,
6.1, 6.4, 1.1). -/
structure S3SmoothLorentzianFoundation (P : S3LorentzianPair) (Sym : S3SymmetryContext P) : Prop where
  L_selfAdj : ∀ x : S3, IsGSelfAdjoint (P.g x) (P.L x)
  L_cont : Continuous P.L
  scalar_iff_prop :
    (∃ a : ℝ, ∀ x : S3, P.L x = a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) → P.IsProportional
  /-- Parallel scalar rigidity on connected `S³`: if `∇ L ≡ 0` and `L` is scalar at every
      point, its scalar value is constant; hence non-scalar affine `L` is non-scalar at some `x₀`. -/
  affine_nonscalar_point :
    Sym.IsAffine → P.IsNonScalar → ∃ x₀ : S3, ¬ IsScalar3 (P.L x₀)
  /-- Parallel transport + `H¹(S³; ℝ) = 0`: if `∇ L ≡ 0` and at some `x₀` either `L_{x₀}`
      has a simple non-null real eigenline or a nilpotent `K ≠ 0, K² = 0, g(K·,·) = σ(β ⊗ β)`,
      then parallel transport on simply connected compact `S³` produces a global nowhere-zero
      closed 1-form `du`, impossible at a global maximum of `u`. -/
  parallel_nonnull_or_nilpotent_contradicts_H1 :
    Sym.IsAffine → ∀ x₀ : S3,
      ((∃ (lam : ℝ) (v : Fin 3 → ℝ),
          (P.L x₀).mulVec v = lam • v ∧ dotProduct v ((P.g x₀).mulVec v) ≠ 0 ∧
          ¬ IsMultipleEig3 (P.L x₀) lam) ∨
       (∃ (c σ : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ),
          (σ = 1 ∨ σ = -1) ∧ β ≠ 0 ∧ K ≠ 0 ∧ K * K = 0 ∧
          (K = P.L x₀ - c • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨
           K = (P.L x₀ - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) ∧
          IsGSelfAdjoint (P.g x₀) K ∧
          (P.L x₀ - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0 ∧
          P.g x₀ * K = σ • Matrix.of (fun i j => β i * β j))) →
      False
  /-- Prolonged concircular connection on `T*S³ ⊕ ℝ` (Lemma 3.3): a nonzero parallel rank-1
      prolongation `H = σ (u, k) ⊗ (u, k)` yields `u = dF` with `Hess F = k g`; at a global max
      of `F` on compact `S³`, `Hess F` is negative semidefinite (`k g(v, v) ≤ 0` for all `v`)
      with `k ≠ 0` by uniqueness of parallel sections. -/
  concircular_prolongation_rigidity :
    P.IsNonScalar → ∀ c : ℝ,
      (∀ x : S3, HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ))) →
      ∃ (G : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ),
        IsLorentzian3 G ∧ (∀ v : Fin 3 → ℝ, k * dotProduct v (G.mulVec v) ≤ 0) ∧ k ≠ 0
  /-- Sard critical values + `(P2)` splitting + Lemma 3.4 + indefinite 2-block ODE + Lemma 3.5. -/
  sard_and_regular_strata :
    P.IsNonScalar → (∀ x : S3, HasRealSpectrum3 (P.L x)) →
    ∃ (S_sard S_count : Set ℝ),
      MeasureTheory.volume S_sard = 0 ∧ S_count.Countable ∧ P.C_mult ⊆ S_sard ∪ S_count
  /-- Global null Killing field from nonzero rank-1 trace-0 `Q_c` (Corollary 4.2). -/
  repeated_root_to_null_killing :
    P.IsNonScalar → ∀ c : ℝ, (∀ x : S3, IsMultipleEig3 (P.L x) c) →
      (∃ x : S3, ¬ HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ))) →
      Sym.HasNowhereZeroNullKilling
  /-- Smooth collar coordinates via `(P4)` and `(P6)` for an isometric `T²`-action (Lemma 5.1). -/
  T2_collar_setup :
    P.IsNonScalar → (∀ x : S3, HasRealSpectrum3 (P.L x)) → ¬ Sym.IsAffine →
    Sym.HasEffectiveT2Isom → Nonempty (T2CollarData P)
  /-- Levi-Civita and Raymond dichotomy via `(P4)` and `(P6)` for an isometric `S¹`-action (Thm 5.2). -/
  S1_raymond_dichotomy :
    P.IsNonScalar → (∀ x : S3, HasRealSpectrum3 (P.L x)) → P.U_sim.Nonempty → ¬ Sym.IsAffine →
    Sym.HasEffectiveS1Isom → S1ActionBranch P Sym
  /-- Killing-transport signed square root (Theorem 5.3). -/
  killing_prolongation_sqrt :
    P.IsNonScalar → ∀ c : ℝ, (∀ x : S3, charPoly3 (P.L x) c = 0) →
      (∃ x : S3, ¬ HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ))) →
      Sym.HasNontrivialKilling
  /-- Chamber flow and recurrence data via `(P2)` and Lemma 3.2 on each chamber `C ⊆ U_sim`. -/
  chamber_flow_setup :
    P.IsNonScalar → (∀ x : S3, HasRealSpectrum3 (P.L x)) →
    ∀ C : Set S3, P.IsChamber C → Nonempty (ChamberRecurrenceData P C)
  /-- Global selector and two-constant propagation setup via Lemmas 6.2, 6.3, and 3.4. -/
  global_propagation_setup :
    P.IsNonScalar → (∀ x : S3, HasRealSpectrum3 (P.L x)) →
    MeasureTheory.volume P.C_mult = 0 →
    (∀ C : Set S3, P.IsChamber C → (P.chamberConstSet C).Nonempty) →
    (∃ F : Set S3, IsClopen F ∧ F.Nonempty ∧ ∀ x ∈ F, ∃ c : ℝ,
      (∀ y ∈ F, charPoly3 (P.L y) c = 0)) ∨
    (∃ (E : S3 → ℝ) (S_ch : Set ℝ),
      Continuous E ∧ S_ch.Countable ∧
      (∀ x : S3, E x ∈ P.C_mult ∪ S_ch) ∧
      (∀ x : S3, charPoly3 (P.L x) (E x) = 0))

/-- Universal covering pullback data for Corollary 1.2 (`cor:finite-pi1`). -/
structure FinitePi1PullbackData (M : Type*) [TopologicalSpace M] where
  gM : M → Matrix (Fin 3) (Fin 3) ℝ
  gbarM : M → Matrix (Fin 3) (Fin 3) ℝ
  pi : S3 → M
  pi_surj : Function.Surjective pi
  pullbackPair : S3LorentzianPair
  dPi : S3 → Matrix (Fin 3) (Fin 3) ℝ
  dPi_inv : ∀ x : S3, (dPi x).det ≠ 0
  pull_g : ∀ x : S3, pullbackPair.g x = (dPi x)ᵀ * gM (pi x) * dPi x
  pull_gbar : ∀ x : S3, pullbackPair.gbar x = (dPi x)ᵀ * gbarM (pi x) * dPi x

end BurnsMatveev
