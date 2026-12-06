module

/-
BurnsMatveev/Paper/Statements.lean — theorem statements for
"The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import BurnsMatveev.Defs.SolCounterexample
public import BurnsMatveev.Defs.NoncompactSwitching
public import BurnsMatveev.Defs.S3Rigidity
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import BurnsMatveev.Proofs.LorentzianCore
import BurnsMatveev.Proofs.HolomorphicAndODE
import BurnsMatveev.Proofs.DynamicsAndMeasure
import BurnsMatveev.Proofs.S3GlobalRigidity
import BurnsMatveev.Proofs.Prop13Noncompact
import BurnsMatveev.Proofs.SwitchingProfile
import BurnsMatveev.Proofs.SwitchingArmEquation
import BurnsMatveev.Proofs.SwitchingCollars
import BurnsMatveev.Proofs.SwitchingTopology
import BurnsMatveev.Proofs.SwitchingSharpness
import BurnsMatveev.Proofs.Prop14Sol
import BurnsMatveev.Proofs.SolFlatAndTopology
import BurnsMatveev.Proofs.SolDescent
import BurnsMatveev.Proofs.SolGeodesicComplete
import BurnsMatveev.Proofs.SolDiscreteSymmetry
import BurnsMatveev.Proofs.SolSharp
import BurnsMatveev.Proofs.WarpedMetrics
import BurnsMatveev.Proofs.Remarks7

@[expose] public section

namespace BurnsMatveev.Paper

open scoped Matrix ContDiff
open BurnsMatveev

/-! ### Non-vacuity witness for the S³ rigidity interface -/

/-- Non-vacuity: the constant proportional Lorentzian pair `S3LorentzianPair.stdConstant`
satisfies `PublishedInputsS3` and `S3SmoothLorentzianFoundation`. -/
theorem nonvacuity_s3_stdConstant :
    ∃ (Sym : S3SymmetryContext S3LorentzianPair.stdConstant),
      PublishedInputsS3 S3LorentzianPair.stdConstant Sym ∧
      S3SmoothLorentzianFoundation S3LorentzianPair.stdConstant Sym :=
  BurnsMatveev.Proofs.nonvacuity_s3_stdConstant_proved

/-! ### Section 2: Lemma 2.1 (Identity principle for polynomial geodesic integrals) -/

/-- **Lemma 2.1 (Identity principle for polynomial geodesic integrals)**:
On a connected manifold `M`, a geodesic-conserving polynomial fiber integral `P` that
vanishes identically on a nonempty open subset `U ⊆ M` vanishes identically on `M`. -/
theorem lem_2_1_id_principle {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (P : PolyGeodesicIntegral M)
    (U : Set M) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_zero : ∀ x ∈ U, ∀ v : Fin 3 → ℝ, P.eval x v = 0) :
    ∀ x : M, ∀ v : Fin 3 → ℝ, P.eval x v = 0 :=
  BurnsMatveev.Proofs.lem_2_1_id_principle_proved P U hU_open hU_ne hU_zero

/-! ### Section 3: Local and Elementary Global Obstructions (Lemmas 3.1--3.5) -/

/-- **Lemma 3.1 (Linear-algebra core)**: A non-scalar `G`-self-adjoint `3 × 3` matrix `L` in
Lorentzian signature `(-, +, +)` with real spectrum either has an algebraically simple
non-null real eigenline, or `L = c I + N` with `N ≠ 0` nilpotent whose last nonzero power
`K ∈ {N, N²}` satisfies `K ≠ 0`, `K² = 0`, `IsGSelfAdjoint G K`, and `G * K = σ (β ⊗ β)`
for some `σ ∈ {-1, 1}` and nonzero covector `β`. -/
theorem lem_3_1_no_affine_linalg
    (G L : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsLorentzian3 G) (hL : IsGSelfAdjoint G L)
    (hreal : HasRealSpectrum3 L) (hns : ¬ IsScalar3 L) :
    (∃ (lam : ℝ) (v : Fin 3 → ℝ),
      L.mulVec v = lam • v ∧ dotProduct v (G.mulVec v) ≠ 0 ∧
      ¬ IsMultipleEig3 L lam) ∨
    (∃ (c σ : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ),
      (σ = 1 ∨ σ = -1) ∧ β ≠ 0 ∧ K ≠ 0 ∧ K * K = 0 ∧
      (K = L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨
       K = (L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) ∧
      IsGSelfAdjoint G K ∧
      (L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0 ∧
      G * K = σ • Matrix.of (fun i j => β i * β j)) :=
  BurnsMatveev.Proofs.lem_3_1_no_affine_linalg_proved G L hG hL hreal hns

/-- **Lemma 3.1 (No affine pairs)**: For a non-scalar real-spectrum smooth projectively
equivalent Lorentzian pair on `S³`, `∇ L ≢ 0` (the pair is non-affine). -/
theorem lem_3_1_no_affine
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.IsAffine :=
  BurnsMatveev.Proofs.lem_3_1_no_affine_proved P Sym hPub hFnd hns

/-- **Lemma 3.2 (Non-nullness of a simple real eigenline)**: An algebraically simple real
eigenvalue `λ` of a `G`-self-adjoint `3 × 3` matrix `L` in Lorentzian signature has a
non-null eigenvector `v` (`g(v, v) ≠ 0`). -/
theorem lem_3_2_canonical_form_nonnull
    (G L : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) (v : Fin 3 → ℝ)
    (hG : IsLorentzian3 G) (hL : IsGSelfAdjoint G L)
    (hv_ne : v ≠ 0) (hv_eig : L.mulVec v = lam • v)
    (hsimple : ¬ IsMultipleEig3 L lam) :
    dotProduct v (G.mulVec v) ≠ 0 :=
  BurnsMatveev.Proofs.lem_3_2_canonical_form_nonnull_proved G L lam v hG hL hv_ne hv_eig hsimple

/-- **Lemma 3.2(1)--(2) (Pointwise derivative identities)**:
Along `X ∈ V^⊥` we have `X(λ) = 0` and `(λ I - L)(∇_X V) = ℓ(V) X`; along `V` we have
`V(λ) = 2 ℓ(V)` and `(λ I - L)(∇_V V) = ε (ℓ^♯ - ε ℓ(V) V)`. -/
theorem lem_3_2_canonical_form_derivs (D : SimpleEigPointwiseData) :
    D.X_lam = 0 ∧
    (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabXV =
      dotProduct D.ellSharp (D.G.mulVec D.V) • D.X ∧
    D.V_lam = 2 * dotProduct D.ellSharp (D.G.mulVec D.V) ∧
    (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabVV =
      D.eps • D.ellSharp - dotProduct D.ellSharp (D.G.mulVec D.V) • D.V :=
  BurnsMatveev.Proofs.lem_3_2_canonical_form_derivs_proved D

/-- **Lemma 3.3 (No rank-≤ 1 shift and no open geometric multiplicity ≥ 2)**:
For every `c ∈ ℝ`, `rank(L - c I) ≤ 1` cannot hold everywhere on `S³`; in particular,
no eigenvalue of `L` has geometric multiplicity `≥ 2` on any nonempty open subset of `S³`. -/
theorem lem_3_3_no_rank1
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    (∀ c : ℝ, ¬ ∀ x : S3, HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
    ¬ ∃ (U : Set S3) (c : S3 → ℝ), IsOpen U ∧ U.Nonempty ∧ ContinuousOn c U ∧
        ∀ x ∈ U, HasRankLeOne3 (P.L x - c x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  BurnsMatveev.Proofs.lem_3_3_no_rank1_proved P Sym hPub hFnd hns

/-- **Lemma 3.4 (Isolated scalar points in definite 2-blocks)**:
In isothermal coordinates on a connected open disk `D₀ ⊆ ℂ`, the Sinjukov PDE makes
`f(z) = e^{-4 φ(z)} ((K_xx - K_yy) + i · 2 K_xy)` holomorphic on `D₀`; hence unless
`K_xx = K_yy` and `K_xy = 0` identically on `D₀`, every scalar point `z₀ ∈ D₀` is isolated. -/
theorem lem_3_4_definite_isolated
    (D₀ : Set ℂ) (D : IsothermalBlockData D₀)
    (hns : ∃ z ∈ D₀, D.Kxx z ≠ D.Kyy z ∨ D.Kxy z ≠ 0) :
    ∀ z₀ ∈ D₀, D.Kxx z₀ = D.Kyy z₀ → D.Kxy z₀ = 0 →
      ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ D₀ ∧
        ∀ z ∈ U, z ≠ z₀ → (D.Kxx z ≠ D.Kyy z ∨ D.Kxy z ≠ 0) :=
  BurnsMatveev.Proofs.lem_3_4_definite_isolated_proved D₀ D hns

/-- **Lemma 3.5 (Pointwise derivative identity at a regular `J₃` point)**:
Under the covariant-derivative hypotheses at a regular `J₃` triple point `p`,
`b = k²` and `E(b)|_p = 4 k ≠ 0`. -/
theorem lem_3_5_j3_identity (D : J3PointwiseData) :
    D.b = D.k ^ 2 ∧ D.Eb = 4 * D.k ∧ D.Eb ≠ 0 :=
  BurnsMatveev.Proofs.lem_3_5_j3_identity_proved D

/-! ### Section 4: Measure-Zero Multiple Values and Nonempty Simple Spectrum -/

/-- **Theorem 4.1 (Indefinite 2-block bounded ODE engine)**:
If `s : ℝ → ℝ` is differentiable and bounded on all of `ℝ` and solves `s'(t) = 2 - 2 k s(t)`
for a constant `k ∈ ℝ`, then `k ≠ 0` and `s(t) = 1 / k` for all `t ∈ ℝ`. -/
theorem thm_4_1_indef_ode
    (s : ℝ → ℝ) (k : ℝ)
    (hdiff : ∀ t : ℝ, HasDerivAt s (2 - 2 * k * s t) t)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |s t| ≤ M) :
    k ≠ 0 ∧ ∀ t : ℝ, s t = 1 / k :=
  BurnsMatveev.Proofs.thm_4_1_indef_ode_proved s k hdiff hbdd

/-- **Theorem 4.1 (Triple-point eigenvalue bound)**:
For any traceless `3 × 3` real matrix `N` with real spectrum,
`(|N.det|)^2 ≤ (1 / 54) * ((N * N).trace)^3`. -/
theorem thm_4_1_triple_bound
    (N : Matrix (Fin 3) (Fin 3) ℝ)
    (htr : N.trace = 0) (hreal : HasRealSpectrum3 N) :
    N.det ^ 2 ≤ (1 / 54 : ℝ) * (N * N).trace ^ 3 :=
  BurnsMatveev.Proofs.thm_4_1_triple_bound_proved N htr hreal

/-- **Theorem 4.1 (3D Cayley--Hamilton adjugate identity)**:
For every `3 × 3` real matrix `A`, `adj(A) = A² - (tr A) A + σ₂(A) I`. -/
theorem thm_4_1_cayley_hamilton_adj (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.adjugate =
      A * A - A.trace • A + sigma2_3 A • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  BurnsMatveev.Proofs.thm_4_1_cayley_hamilton_adj_proved A

/-- **Theorem 4.1 (Measure-zero multiple values)**:
The set `C_mult` of multiple eigenvalues of `L` on `S³` is compact and has Lebesgue measure zero. -/
theorem thm_4_1_measure_zero
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    IsCompact P.C_mult ∧ MeasureTheory.volume P.C_mult = 0 :=
  BurnsMatveev.Proofs.thm_4_1_measure_zero_proved P Sym hPub hFnd hns

/-- **Corollary 4.2 (Simple spectrum occurs)**:
The open simple-spectrum locus `U_sim = {x ∈ S³ : λ₁(x) < λ₂(x) < λ₃(x)}` is nonempty. -/
theorem cor_4_2_simple_nonempty
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    P.U_sim.Nonempty :=
  BurnsMatveev.Proofs.cor_4_2_simple_nonempty_proved P Sym hPub hFnd hns

/-! ### Section 5: Exclusion of Isometric `T²`-Actions, `S¹`-Actions, and Global Constant Eigenvalues -/

/-- **Lemma 5.1 (Collar ODE engine)**:
If `(a(r) - c) G'(r) = a'(r) G(r)` with `a(r) ≠ c` on an open interval `(r₁, r₂)`,
then `G(r) / (a(r) - c)` is constant on `(r₁, r₂)`. -/
theorem lem_5_1_collar_ode
    (a G : ℝ → ℝ) (c r₁ r₂ : ℝ)
    (ha : ∀ r ∈ Set.Ioo r₁ r₂, DifferentiableAt ℝ a r)
    (hG : ∀ r ∈ Set.Ioo r₁ r₂, DifferentiableAt ℝ G r)
    (hne : ∀ r ∈ Set.Ioo r₁ r₂, a r ≠ c)
    (hode : ∀ r ∈ Set.Ioo r₁ r₂, (a r - c) * deriv G r = deriv a r * G r) :
    ∃ k : ℝ, ∀ r ∈ Set.Ioo r₁ r₂, G r = k * (a r - c) :=
  BurnsMatveev.Proofs.lem_5_1_collar_ode_proved a G c r₁ r₂ ha hG hne hode

/-- **Lemma 5.1 (No effective isometric `T²`-action)**:
`(S³, g)` admits no effective smooth `T²`-action by isometries. -/
theorem lem_5_1_no_T2
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.HasEffectiveT2Isom :=
  BurnsMatveev.Proofs.lem_5_1_no_T2_proved P Sym hPub hFnd hns

/-- **Theorem 5.2 (Quartic division engine, 2-active case)**:
If a nonzero linear form `β` and symmetric bilinear forms `P, Q` on `ℝ³` satisfy
`(β(v)² + P(v) - Q(v))² = 4 β(v)² P(v)` for all `v ∈ ℝ³`, then there exists a linear form
`γ` on `ℝ³` such that `P(v) = γ(v)²` and `Q(v) = (β(v) - γ(v))²` for all `v ∈ ℝ³`. -/
theorem thm_5_2_quartic_division
    (β : Fin 3 → ℝ) (P Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hβ : β ≠ 0) (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hquart : ∀ v : Fin 3 → ℝ,
      ((dotProduct β v) ^ 2 + dotProduct v (P.mulVec v) - dotProduct v (Q.mulVec v)) ^ 2 =
        4 * (dotProduct β v) ^ 2 * dotProduct v (P.mulVec v)) :
    ∃ γ : Fin 3 → ℝ,
      (∀ v : Fin 3 → ℝ, dotProduct v (P.mulVec v) = (dotProduct γ v) ^ 2) ∧
      (∀ v : Fin 3 → ℝ, dotProduct v (Q.mulVec v) = (dotProduct (β - γ) v) ^ 2) :=
  BurnsMatveev.Proofs.thm_5_2_quartic_division_proved β P Q hβ hP hQ hquart

/-- **Theorem 5.2 (Axis complex-eigenvalue obstruction, Case 2)**:
For `λ₀ ≠ 0`, the Lorentzian `2 × 2` matrix `A = [[0, λ₀], [-λ₀, 0]]` representing
`X ⊗ ℓ + ℓ^♯ ⊗ X^♭` on Lorentzian `span(X, T)` has characteristic polynomial `μ² + λ₀² > 0`
and hence no real eigenvalues. -/
theorem thm_5_2_axis_nonreal (lam₀ : ℝ) (hlam : lam₀ ≠ 0) :
    ∀ μ : ℝ, (!![0, lam₀; -lam₀, 0] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 :=
  BurnsMatveev.Proofs.thm_5_2_axis_nonreal_proved lam₀ hlam

/-- **Theorem 5.2 (No effective isometric `S¹`-action)**:
`(S³, g)` admits no effective smooth `S¹`-action by isometries. -/
theorem thm_5_2_no_S1
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.HasEffectiveS1Isom :=
  BurnsMatveev.Proofs.thm_5_2_no_S1_proved P Sym hPub hFnd hns

/-- **Theorem 5.3 (Twist-free Killing prolongation algebra)**:
Given `Q_{ab} = ε α_a α_b`, skew-symmetric `J_{bc} = ∇_b α_c`, and twist-free identity
`α_a J_{bc} + α_b J_{ca} + α_c J_{ab} = 0`, the prolonged block tensors
`M_{a;bc} = (1/3)(∇_b Q_{ca} - ∇_c Q_{ba})` and `N_{da;bc} = ∇_d M_{a;bc} - C_{dbc}^i Q_{ai}`
satisfy `M_{a;bc} = ε α_a J_{bc}` and `N_{da;bc} = ε J_{da} J_{bc}` identically. -/
theorem thm_5_3_prolongation_algebra (D : KillingProlongationPointData) :
    (∀ a b c : Fin 3,
      (1 / 3 : ℝ) *
        (D.eps * (D.J b c * D.alpha a + D.alpha c * D.J b a) -
         D.eps * (D.J c b * D.alpha a + D.alpha b * D.J c a)) =
      D.eps * D.alpha a * D.J b c) ∧
    (∀ d a b c : Fin 3,
      (D.eps * (D.J d a * D.J b c + D.alpha a * ∑ i : Fin 3, D.C d b c i * D.alpha i)) -
        ∑ i : Fin 3, D.C d b c i * (D.eps * D.alpha a * D.alpha i) =
      D.eps * D.J d a * D.J b c) :=
  BurnsMatveev.Proofs.thm_5_3_prolongation_algebra_proved D

/-- **Theorem 5.3 (No globally constant eigenvalue)**:
There is no constant `c ∈ ℝ` such that `det(L_x - c I) = 0` for all `x ∈ S³`. -/
theorem thm_5_3_no_global_const
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ P.HasGlobalConstEig :=
  BurnsMatveev.Proofs.thm_5_3_no_global_const_proved P Sym hPub hFnd hns

/-! ### Section 6: Chamber Recurrence, Global Propagation, and Proof of Theorem 1.1 & Corollary 1.2 -/

/-- **Theorem 6.1 (Step 1 Grönwall finite-time collision exclusion)**:
If `x : ℝ → ℝ` is differentiable and satisfies `|x'(t)| ≤ C |x(t) - x₀|` for all `t ∈ ℝ`
with `C ≥ 0` and `x(0) ≠ x₀`, then `x(t) ≠ x₀` for all `t ∈ ℝ`. -/
theorem thm_6_1_gronwall_no_collision
    (x : ℝ → ℝ) (x₀ C : ℝ) (hC : 0 ≤ C)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ x t)
    (hbound : ∀ t : ℝ, |deriv x t| ≤ C * |x t - x₀|)
    (hinit : x 0 ≠ x₀) :
    ∀ t : ℝ, x t ≠ x₀ :=
  BurnsMatveev.Proofs.thm_6_1_gronwall_no_collision_proved x x₀ C hC hdiff hbound hinit

/-- **Theorem 6.1 (Step 4 Poincaré recurrence engine via Mathlib `MeasurePreserving.conservative`)**:
For any measure-preserving map `Φ` on a finite-measure second-countable space `X` with
`[OpensMeasurableSpace X]` and any measurable set `U` of positive measure, there exists `p ∈ U`
returning to every neighborhood of `p` along arbitrarily large iterates `n`. -/
theorem thm_6_1_poincare_recurrence
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure μ]
    {Φ : X → X} (hΦ : MeasureTheory.MeasurePreserving Φ μ μ)
    (U : Set X) (hU_meas : MeasurableSet U) (hU_pos : μ U ≠ 0) :
    ∃ p ∈ U, ∀ V ∈ nhds p, ∀ N : ℕ, ∃ n ≥ N, Φ^[n] p ∈ V :=
  BurnsMatveev.Proofs.thm_6_1_poincare_recurrence_proved hΦ U hU_meas hU_pos

/-- **Theorem 6.1 (Every chamber has a constant eigenvalue)**:
For every connected component (chamber) `C ⊆ U_sim`, there exists `c ∈ ℝ` such that
`det(L_x - c I) = 0` for all `x ∈ C`. -/
theorem thm_6_1_chamber_const
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ∀ C : Set S3, P.IsChamber C → (P.chamberConstSet C).Nonempty :=
  BurnsMatveev.Proofs.thm_6_1_chamber_const_proved P Sym hPub hFnd hns

/-- **Lemma 6.2 (`L¹(ℝ)` + uniformly bounded derivative decay engine)**:
If `T : ℝ → ℝ` has `T - d ∈ L¹(ℝ)` and `|T'(s)| ≤ M` for all `s ∈ ℝ`, then
`lim_{s → ±∞} T(s) = d`; in particular, if `l < u`, `d ∈ {l, u}`, and
`closure (Set.range T) = Set.Icc l u`, then the opposite endpoint `e ∈ {l, u} \ {d}` is
attained by `T` at some finite time `s_* ∈ ℝ`. -/
theorem lem_6_2_L1_decay_and_attainment
    (T : ℝ → ℝ) (d l u M : ℝ) (hlu : l < u) (hM : 0 ≤ M)
    (hd : d = l ∨ d = u)
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ T s)
    (hderiv : ∀ s : ℝ, |deriv T s| ≤ M)
    (hL1 : MeasureTheory.Integrable (fun s : ℝ => T s - d) MeasureTheory.volume)
    (hrange : closure (Set.range T) = Set.Icc l u) :
    Filter.Tendsto T Filter.atTop (nhds d) ∧
    Filter.Tendsto T Filter.atBot (nhds d) ∧
    ∃ s_star : ℝ, T s_star = if d = l then u else l :=
  BurnsMatveev.Proofs.lem_6_2_L1_decay_and_attainment_proved T d l u M hlu hM hd hdiff hderiv hL1 hrange

/-- **Lemma 6.3 (Topological clopenness engine for `G_i(c)`)**:
Any nonempty open and closed subset `G` of a connected topological space `W` equals `W`. -/
theorem lem_6_3_Gic_clopen
    {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    (G : Set W) (hopen : IsOpen G) (hclosed : IsClosed G) (hne : G.Nonempty) :
    G = Set.univ :=
  BurnsMatveev.Proofs.lem_6_3_Gic_clopen_proved G hopen hclosed hne

/-- **Theorem 6.4 (Global constant eigenvalue)**:
There exists a real constant `c_* ∈ ℝ` such that `det(L_x - c_* I) = 0` for all `x ∈ S³`. -/
theorem thm_6_4_global_const
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    P.HasGlobalConstEig :=
  BurnsMatveev.Proofs.thm_6_4_global_const_proved P Sym hPub hFnd hns

/-- **Theorem 1.1 (Negative answer to Burns--Matveev Question 12.0.5)**:
Any two smooth (`C^∞`) projectively equivalent Lorentzian metrics `g, gbar` on `S³` are
constant nonzero multiples of one another: `gbar = c · g` for some `c ≠ 0`. -/
theorem thm_1_1_burns_matveev_negative
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym) :
    P.IsProportional :=
  BurnsMatveev.Proofs.thm_1_1_burns_matveev_negative_proved P Sym hPub hFnd

/-- **Corollary 1.2 (Finite fundamental group)**:
Every closed connected smooth 3-manifold `M` with finite fundamental group (covered by `S³`)
is Lorentzian projectively rigid: any smooth projectively equivalent Lorentzian pair `(g, gbar)`
on `M` satisfies `gbar = c · g` for a nonzero real constant `c`. -/
theorem cor_1_2_finite_pi1
    {M : Type*} [TopologicalSpace M]
    (data : FinitePi1PullbackData M)
    (Sym : S3SymmetryContext data.pullbackPair)
    (hPub : PublishedInputsS3 data.pullbackPair Sym)
    (hFnd : S3SmoothLorentzianFoundation data.pullbackPair Sym) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ m : M, data.gbarM m = c • data.gM m :=
  BurnsMatveev.Proofs.cor_1_2_finite_pi1_proved data Sym hPub hFnd

/-! ### Section 7: Sharpness Counterexamples (Propositions 1.3 & 1.4 and Remarks 7.1--7.2) -/

/-- **Proposition 1.3 (Flat bump smoothness)**:
The one-sided bump `b(v) = exp(-1/v²)` (`v < 0`), `0` (`v ≥ 0`) is `C^∞` on all of `ℝ`. -/
theorem prop_1_3_flatBump_smooth :
    ContDiff ℝ ∞ flatBump :=
  BurnsMatveev.Proofs.prop_1_3_flatBump_smooth

/-- **Proposition 1.3 (Central profile `τ` properties)**:
`switchingTau : ℝ → ℝ` is `C^∞`, strictly increasing (`0 < deriv switchingTau T`), takes
values in `(0, 1)`, equals `2 e^{2T}` for `T ≤ -2`, and equals `1 - 2 e^{-2T}` for `T ≥ 2`. -/
theorem prop_1_3_tau_properties :
    ContDiff ℝ ∞ switchingTau ∧
    (∀ T : ℝ, 0 < deriv switchingTau T) ∧
    (∀ T : ℝ, 0 < switchingTau T ∧ switchingTau T < 1) ∧
    (∀ T : ℝ, T ≤ -switchingT0 → switchingTau T = 2 * Real.exp (2 * T)) ∧
    (∀ T : ℝ, switchingT0 ≤ T → switchingTau T = 1 - 2 * Real.exp (-2 * T)) :=
  BurnsMatveev.Proofs.prop_1_3_tau_properties

/-- **Proposition 1.3 (Sinjukov equations on central slab `M₀` and switching box `U_e`)**:
Both `(switchG0, switchL0)` on `ℝ³` and `(switchGe, switchLe)` (and `(switchGe, switchLeRight)`)
on `SwitchingBoxSet` satisfy the 3D Sinjukov compatibility equation directly, and the 2D
switching functions satisfy `a_y = F_x` and `a_x = y² F_y + y F`. -/
theorem prop_1_3_sinjukov_verified :
    SatisfiesSinjukovCoords switchG0 switchL0 Set.univ ∧
    SatisfiesSinjukovCoords switchGe switchLe SwitchingBoxSet ∧
    SatisfiesSinjukovCoords switchGe switchLeRight SwitchingBoxSet ∧
    (∀ x y : ℝ,
      partialDeriv2 (fun p => switchA (p 0) (p 1)) 1 ![x, y] =
        partialDeriv2 (fun p => switchF (p 0) (p 1)) 0 ![x, y] ∧
      partialDeriv2 (fun p => switchA (p 0) (p 1)) 0 ![x, y] =
        y ^ 2 * partialDeriv2 (fun p => switchF (p 0) (p 1)) 1 ![x, y] +
          y * switchF x y) :=
  BurnsMatveev.Proofs.prop_1_3_sinjukov_verified

/-- **Proposition 1.3 (Smooth collar transition diffeomorphisms and pullbacks)**:
On `SwitchingBoxSet ∩ {y > 0}`, `collarLeft` and `collarRight` are smooth diffeomorphisms
onto their images (with smooth inverses `collarLeftInv`, `collarRightInv` and nonvanishing
Jacobian) pulling `(switchG0, switchL0)` and `switchGbar0` back identically to the arm pairs. -/
theorem prop_1_3_collar_pullbacks :
    ContDiffOn ℝ ∞ collarLeft {p | 0 < p 1} ∧
    ContDiffOn ℝ ∞ collarRight {p | 0 < p 1} ∧
    ContDiff ℝ ∞ collarLeftInv ∧
    ContDiff ℝ ∞ collarRightInv ∧
    (∀ p ∈ SwitchingBoxSet, 0 < p 1 →
      let JL := Matrix.of (fun i j => partialDeriv3 (fun q => collarLeft q i) j p)
      let JR := Matrix.of (fun i j => partialDeriv3 (fun q => collarRight q i) j p)
      collarLeftInv (collarLeft p) = p ∧
      collarRightInv (collarRight p) = p ∧
      JL.det ≠ 0 ∧ JR.det ≠ 0 ∧
      JLᵀ * switchG0 (collarLeft p) * JL = switchGe p ∧
      JL⁻¹ * switchL0 (collarLeft p) * JL = switchLe p ∧
      JLᵀ * switchGbar0 (collarLeft p) * JL = switchGbarLeft p ∧
      JRᵀ * switchG0 (collarRight p) * JR = switchGe p ∧
      JR⁻¹ * switchL0 (collarRight p) * JR = switchLeRight p ∧
      JRᵀ * switchGbar0 (collarRight p) * JR = switchGbarRight p) :=
  BurnsMatveev.Proofs.prop_1_3_collar_pullbacks

/-- **Proposition 1.3 (Topology of `SwitchingManifold`)**:
The glued manifold `SwitchingManifold = U_- ∪ M₀ ∪ U_+` is Hausdorff, noncompact, and
simply connected. -/
theorem prop_1_3_manifold_topology :
    T2Space SwitchingManifold ∧
    ¬ CompactSpace SwitchingManifold ∧
    SimplyConnectedSpace SwitchingManifold :=
  BurnsMatveev.Proofs.prop_1_3_manifold_topology

/-- **Proposition 1.3 (Sharpness: compactness is essential)**:
On the Hausdorff, noncompact, simply connected manifold `SwitchingManifold`, the explicit
metrics `(g, gbar)` on `U_-`, `M₀`, `U_+` are `C^∞`, Lorentzian, non-proportional,
projectively equivalent with real-spectrum Benenti tensor `A = L + 2I` everywhere; the
simple-spectrum locus decomposes into the three exact connected chambers
`switchingChamberLeft`, `switchingChamberMid`, `switchingChamberRight` with constant-eigenvalue
sets `{3}`, `{2, 3}`, `{2}` (empty global intersection); and every smooth global common
Killing field vanishes identically. -/
theorem prop_1_3_noncompact_sharpness :
    (T2Space SwitchingManifold ∧
      ¬ CompactSpace SwitchingManifold ∧
      SimplyConnectedSpace SwitchingManifold) ∧
    (∀ i j : Fin 3,
      ContDiff ℝ ∞ (fun p => switchG0 p i j) ∧
      ContDiff ℝ ∞ (fun p => switchGbar0 p i j) ∧
      ContDiffOn ℝ ∞ (fun p => switchGe p i j) SwitchingBoxSet ∧
      ContDiffOn ℝ ∞ (fun p => switchGbarLeft p i j) SwitchingBoxSet ∧
      ContDiffOn ℝ ∞ (fun p => switchGbarRight p i j) SwitchingBoxSet) ∧
    (¬ ∃ c : ℝ, ∀ p : Fin 3 → ℝ, switchGbar0 p = c • switchG0 p) ∧
    (∀ p : Fin 3 → ℝ, IsLorentzian3 (switchG0 p) ∧ IsLorentzian3 (switchGbar0 p) ∧
      benentiTensor (switchG0 p) (switchGbar0 p) = switchA0 p ∧
      HasRealSpectrum3 (switchA0 p)) ∧
    (∀ p ∈ SwitchingBoxSet,
      IsLorentzian3 (switchGe p) ∧
      IsLorentzian3 (switchGbarLeft p) ∧ IsLorentzian3 (switchGbarRight p) ∧
      benentiTensor (switchGe p) (switchGbarLeft p) = switchAeLeft p ∧
      benentiTensor (switchGe p) (switchGbarRight p) = switchAeRight p ∧
      HasRealSpectrum3 (switchAeLeft p) ∧ HasRealSpectrum3 (switchAeRight p)) ∧
    IsProjectivelyEquivCoords switchG0 switchGbar0 Set.univ ∧
    IsProjectivelyEquivCoords switchGe switchGbarLeft SwitchingBoxSet ∧
    IsProjectivelyEquivCoords switchGe switchGbarRight SwitchingBoxSet ∧
    (switchingSimpleLocus =
      switchingChamberLeft ∪ switchingChamberMid ∪ switchingChamberRight) ∧
    (Disjoint switchingChamberLeft switchingChamberMid ∧
      Disjoint switchingChamberLeft switchingChamberRight ∧
      Disjoint switchingChamberMid switchingChamberRight) ∧
    (IsOpen switchingChamberLeft ∧ IsConnected switchingChamberLeft ∧
      IsOpen switchingChamberMid ∧ IsConnected switchingChamberMid ∧
      IsOpen switchingChamberRight ∧ IsConnected switchingChamberRight) ∧
    ({c : ℝ | ∀ x ∈ switchingChamberLeft, switchingIsEigenvalue x c} = {3}) ∧
    ({c : ℝ | ∀ x ∈ switchingChamberMid, switchingIsEigenvalue x c} = {2, 3}) ∧
    ({c : ℝ | ∀ x ∈ switchingChamberRight, switchingIsEigenvalue x c} = {2}) ∧
    (¬ ∃ c : ℝ, ∀ x : SwitchingManifold, switchingIsEigenvalue x c) ∧
    (∀ (X₀ XL XR : (Fin 3 → ℝ) → Fin 3 → ℝ),
      ContDiff ℝ ∞ X₀ → ContDiffOn ℝ ∞ XL SwitchingBoxSet → ContDiffOn ℝ ∞ XR SwitchingBoxSet →
      IsKillingFieldCoords switchG0 X₀ Set.univ →
      IsKillingFieldCoords switchGbar0 X₀ Set.univ →
      IsKillingFieldCoords switchGe XL SwitchingBoxSet →
      IsKillingFieldCoords switchGbarLeft XL SwitchingBoxSet →
      IsKillingFieldCoords switchGe XR SwitchingBoxSet →
      IsKillingFieldCoords switchGbarRight XR SwitchingBoxSet →
      (∀ p ∈ SwitchingBoxSet, 0 < p 1 →
        (Matrix.of (fun i j => partialDeriv3 (fun q => collarLeft q i) j p)).mulVec (XL p) =
          X₀ (collarLeft p)) →
      (∀ p ∈ SwitchingBoxSet, 0 < p 1 →
        (Matrix.of (fun i j => partialDeriv3 (fun q => collarRight q i) j p)).mulVec (XR p) =
          X₀ (collarRight p)) →
      (∀ q : Fin 3 → ℝ, X₀ q = 0) ∧
      (∀ p ∈ SwitchingBoxSet, XL p = 0 ∧ XR p = 0)) :=
  BurnsMatveev.Proofs.prop_1_3_noncompact_sharpness

/-- **Proposition 1.4 (Sol matrix & deck-group algebra)**:
`P ∈ SL(2, ℤ)` preserves `solH` and its future cone; `B₀, B₁` are integral `solH`-isometries
of determinant `-1` preserving the future cone; `B₁ = P B₀ P⁻¹`; `A = B₁ B₀ = P²`;
`B₁ v₀ + v₁ = (10, 7) ∈ ℤ²`; and `SolPi1` acts freely on `ℝ × ℝ²`. -/
theorem prop_1_4_sol_matrices :
    solP.det = 1 ∧
    solP * solPInv = 1 ∧
    solB0.det = -1 ∧
    solB1.det = -1 ∧
    solB1 = solP * solB0 * solPInv ∧
    solA = solB1 * solB0 ∧
    solA = solP * solP ∧
    (matIntToReal solP)ᵀ * solH * (matIntToReal solP) = solH ∧
    (matIntToReal solB0)ᵀ * solH * (matIntToReal solB0) = solH ∧
    (matIntToReal solB1)ᵀ * solH * (matIntToReal solB1) = solH ∧
    solFutureCone ((matIntToReal solP).mulVec ![1, 0]) ∧
    (∀ v : Fin 2 → ℝ, solFutureCone v → solFutureCone ((matIntToReal solB0).mulVec v)) ∧
    (∀ v : Fin 2 → ℝ, solFutureCone v → solFutureCone ((matIntToReal solB1).mulVec v)) ∧
    ((matIntToReal solB1).mulVec solV0 + solV1 = ![10, 7]) ∧
    (∀ γ ∈ SolPi1, γ ≠ 1 → ∀ p : ℝ × (Fin 2 → ℝ), γ p ≠ p) :=
  BurnsMatveev.Proofs.prop_1_4_sol_matrices

/-- **Proposition 1.4 (Universal covering, topology, `b₁(M) = 0`, infinite `π₁`, and non-Seifert)**:
`Quotient.mk solPi1Setoid : ℝ × ℝ² → SolSemiBundle` is a quotient covering map with deck
group `SolPi1` from contractible `ℝ × ℝ²`; `SolSemiBundle` is compact and Hausdorff;
`SolPi1` is infinite; `Hom(SolPi1, ℝ) = 0` (`b₁(M) = 0`); and `SolIndexTwoPi1 ≅ ℤ² ⋊_A ℤ`
has no normal infinite cyclic subgroup. -/
theorem prop_1_4_sol_topology_and_cohomology :
    IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
    SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
    CompactSpace SolSemiBundle ∧
    T2Space SolSemiBundle ∧
    Infinite SolPi1 ∧
    (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a * b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
    (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) :=
  BurnsMatveev.Proofs.prop_1_4_sol_topology_and_cohomology

/-- **Proposition 1.4 (Explicit Lorentzian metrics, full `SolPi1`-invariance, orientation, and
non-affine projective equivalence)**:
`solG` and `solGbar` are `C^∞`, Lorentzian everywhere, invariant under every deck transformation
`γ ∈ SolPi1` (each having orientation-preserving Jacobian `det(dγ) = +1` and preserving the
horizontal future cone), projectively equivalent, non-affinely equivalent, and have Benenti
tensor `solL`. -/
theorem prop_1_4_sol_projective_nonaffine :
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solG x i j)) ∧
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solGbar x i j)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (solG x) ∧ IsLorentzian3 (solGbar x)) ∧
    (∀ x : Fin 3 → ℝ, benentiTensor (solG x) (solGbar x) = solL x) ∧
    IsProjectivelyEquivCoords solG solGbar Set.univ ∧
    ¬ IsAffinelyEquivCoords solG solGbar Set.univ ∧
    (∀ γ ∈ SolPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧
      Jᵀ * solG (solDeckCoords γ x) * J = solG x ∧
      Jᵀ * solGbar (solDeckCoords γ x) * J = solGbar x ∧
      (∀ v : Fin 2 → ℝ, solFutureCone v →
        solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1, J 2 1 * v 0 + J 2 2 * v 1])) :=
  BurnsMatveev.Proofs.prop_1_4_sol_projective_nonaffine

/-- **Proposition 1.4 (Geodesic completeness of `solG` and `solGbar`)**:
Every initial condition `(x₀, v₀)` extends to a global affinely parametrized geodesic defined
for all `s ∈ ℝ`, for both `solG` and `solGbar`. -/
theorem prop_1_4_sol_geodesic_complete :
    IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar :=
  BurnsMatveev.Proofs.prop_1_4_sol_geodesic_complete

/-- **Proposition 1.4 (Discrete common isometry group)**:
Every smooth `SolIndexTwoPi1`-invariant common Killing vector field `X` of `(solG, solGbar)`
vanishes identically on `ℝ³`. -/
theorem prop_1_4_sol_discrete_symmetry :
    ∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ X →
      IsKillingFieldCoords solG X Set.univ →
      IsKillingFieldCoords solGbar X Set.univ →
      (∀ (x : Fin 3 → ℝ) (m : Fin 2 → ℤ),
        X ![x 0, x 1 + (m 0 : ℝ), x 2 + (m 1 : ℝ)] = X x) →
      (∀ x : Fin 3 → ℝ,
        let JA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 17, 24; 0, 12, 17]
        X ![x 0 + 2, 17 * x 1 + 24 * x 2, 12 * x 1 + 17 * x 2] = JA.mulVec (X x)) →
      ∀ x : Fin 3 → ℝ, X x = 0 :=
  BurnsMatveev.Proofs.prop_1_4_sol_discrete_symmetry

/-- **Proposition 1.4 (Sharpness: finite `π₁` cannot be weakened to `b₁ = 0`)**:
Combined global statement on `SolSemiBundle` bundling the universal covering map with deck
group `SolPi1`, topology (`CompactSpace`, `T2Space`, `Infinite SolPi1`, `b₁ = 0`, non-Seifert),
`C^∞` Lorentzian metrics `(solG, solGbar)` with full orientation- and time-orientation-preserving
`SolPi1`-invariance, non-affine projective equivalence, geodesic completeness, and zero common
Killing fields. -/
theorem prop_1_4_sol_sharp :
    (IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
      SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
      CompactSpace SolSemiBundle ∧
      T2Space SolSemiBundle ∧
      Infinite SolPi1 ∧
      (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a * b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
      (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ))) ∧
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solG x i j) ∧ ContDiff ℝ ∞ (fun x => solGbar x i j)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (solG x) ∧ IsLorentzian3 (solGbar x)) ∧
    (∀ γ ∈ SolPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧
      Jᵀ * solG (solDeckCoords γ x) * J = solG x ∧
      Jᵀ * solGbar (solDeckCoords γ x) * J = solGbar x ∧
      (∀ v : Fin 2 → ℝ, solFutureCone v →
        solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1, J 2 1 * v 0 + J 2 2 * v 1])) ∧
    IsProjectivelyEquivCoords solG solGbar Set.univ ∧
    ¬ IsAffinelyEquivCoords solG solGbar Set.univ ∧
    (IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar) ∧
    (∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ X →
      IsKillingFieldCoords solG X Set.univ →
      IsKillingFieldCoords solGbar X Set.univ →
      (∀ (x : Fin 3 → ℝ) (m : Fin 2 → ℤ),
        X ![x 0, x 1 + (m 0 : ℝ), x 2 + (m 1 : ℝ)] = X x) →
      (∀ x : Fin 3 → ℝ,
        let JA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 17, 24; 0, 12, 17]
        X ![x 0 + 2, 17 * x 1 + 24 * x 2, 12 * x 1 + 17 * x 2] = JA.mulVec (X x)) →
      ∀ x : Fin 3 → ℝ, X x = 0) :=
  BurnsMatveev.Proofs.sol_sharp_of_complete_and_killing
    BurnsMatveev.Proofs.prop_1_4_sol_geodesic_complete
    BurnsMatveev.Proofs.prop_1_4_sol_discrete_symmetry

/-- **Remark 7.1 (Flat Sol torus bundle `N`)**:
The index-two Sol torus bundle `SolIndexTwoBundle` is compact and Hausdorff with universal
covering deck group `SolIndexTwoPi1` (having no normal infinite cyclic subgroup); the flat
Lorentzian pair `(dt² + h, 2 dt² + h)` is `SolIndexTwoPi1`-invariant, non-proportional,
affinely equivalent, and geodesically complete. -/
theorem rem_7_1_flat_sol :
    IsQuotientCoveringMap (Quotient.mk solIndexTwoSetoid) SolIndexTwoPi1 ∧
    CompactSpace SolIndexTwoBundle ∧
    T2Space SolIndexTwoBundle ∧
    (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (flatSolG x) ∧ IsLorentzian3 (flatSolGbar x)) ∧
    (∀ γ ∈ SolIndexTwoPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧
      Jᵀ * flatSolG (solDeckCoords γ x) * J = flatSolG x ∧
      Jᵀ * flatSolGbar (solDeckCoords γ x) * J = flatSolGbar x) ∧
    (¬ ∃ c : ℝ, ∀ x : Fin 3 → ℝ, flatSolGbar x = c • flatSolG x) ∧
    IsAffinelyEquivCoords flatSolG flatSolGbar Set.univ ∧
    IsGeodesicallyCompleteCoords flatSolG ∧
    IsGeodesicallyCompleteCoords flatSolGbar :=
  BurnsMatveev.Proofs.rem_7_1_flat_sol

/-- **Remark 7.2 (Warped product family on `ℝ × Σ`)**:
For any constant positive-definite surface metric `H₀` and smooth nonconstant `f : ℝ → ℝ`
with `f(t) > 1` everywhere, the warped Lorentzian pair `(warpedProdG f H₀, warpedProdGbar f H₀)`
is Lorentzian, projectively equivalent, and non-affinely equivalent. -/
theorem rem_7_2_warped_product
    (f : ℝ → ℝ) (H₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_gt : ∀ t : ℝ, 1 < f t)
    (hf_nc : ∃ t₀ : ℝ, deriv f t₀ ≠ 0)
    (hH₀ : IsPosDef2 H₀) :
    (∀ x : Fin 3 → ℝ,
      IsLorentzian3 (warpedProdG f (fun _ => H₀) x) ∧
      IsLorentzian3 (warpedProdGbar f (fun _ => H₀) x)) ∧
    IsProjectivelyEquivCoords (warpedProdG f (fun _ => H₀)) (warpedProdGbar f (fun _ => H₀)) Set.univ ∧
    ¬ IsAffinelyEquivCoords (warpedProdG f (fun _ => H₀)) (warpedProdGbar f (fun _ => H₀)) Set.univ :=
  BurnsMatveev.Proofs.rem_7_2_warped_product f H₀ hf_smooth hf_gt hf_nc hH₀

/-- **Remark 7.2 (Heisenberg Nil Minkowski diffeomorphism, left-invariance, and completeness)**:
The global diffeomorphism `heisDiffeo(x, y, z) = (x, y - x²/2, z - x³/6)` has inverse
`heisDiffeoInv`, pulls Minkowski metric `2 dX dZ + dY²` back identically to `heisG`, and
`(heisG, heisGbar)` is a left-invariant (descending to cocompact quotients `Γ \ Heis₃(ℝ)`),
non-proportional, affinely equivalent, geodesically complete Lorentzian pair. -/
theorem rem_7_2_heisenberg_nil :
    (∀ p : Fin 3 → ℝ, heisDiffeoInv (heisDiffeo p) = p ∧ heisDiffeo (heisDiffeoInv p) = p) ∧
    (∀ p : Fin 3 → ℝ,
      let J := Matrix.of (fun i j => partialDeriv3 (fun q => heisDiffeo q i) j p)
      Jᵀ * minkG * J = heisG p) ∧
    (∀ a b c : ℝ, ∀ p : Fin 3 → ℝ,
      let JL := Matrix.of (fun i j => partialDeriv3 (fun q => heisLeftMul a b c q i) j p)
      JLᵀ * heisG (heisLeftMul a b c p) * JL = heisG p ∧
      JLᵀ * heisGbar (heisLeftMul a b c p) * JL = heisGbar p) ∧
    (∀ p : Fin 3 → ℝ, IsLorentzian3 (heisG p) ∧ IsLorentzian3 (heisGbar p)) ∧
    (¬ ∃ c : ℝ, ∀ p : Fin 3 → ℝ, heisGbar p = c • heisG p) ∧
    IsAffinelyEquivCoords heisG heisGbar Set.univ ∧
    IsGeodesicallyCompleteCoords heisG ∧
    IsGeodesicallyCompleteCoords heisGbar :=
  BurnsMatveev.Proofs.rem_7_2_heisenberg_nil

end BurnsMatveev.Paper
