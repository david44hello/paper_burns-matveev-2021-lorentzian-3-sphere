module

/-
Palomar Registry Solution — Burns–Matveev (2021) Lorentzian 3-Sphere Problem

Proves all 13 standalone Switching and Sol counterexample declarations of `RegistryChallenge`
from the verified `BurnsMatveev` library using Lean's three standard kernel foundations
(`propext`, `Classical.choice`, `Quot.sound`), with zero open proof holes and zero custom
declarations.

Copyright (C) Dave Goel 2026--now.
SPDX-License-Identifier: Apache-2.0
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Covering.Quotient
import BurnsMatveev

set_option backward.proofsInPublic true

@[expose] public section

namespace BurnsMatveevRegistry

open scoped Matrix ContDiff

/-! ## Core Lorentzian Linear Algebra and Coordinate Differential Geometry -/

/-- Standard 3D Lorentzian signature matrix `diag(-1, 1, 1)`. -/
def lorentzDiag3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

/-- A `3 × 3` real symmetric matrix has Lorentzian signature `(-, +, +)`. -/
def IsLorentzian3 (G : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  G.IsSymm ∧ ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P.det ≠ 0 ∧ Pᵀ * G * P = lorentzDiag3

/-- Characteristic polynomial `χ(L, t) = det(L - t I)`. -/
def charPoly3 (L : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  (L - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det

/-- `L` has three real eigenvalues `l₁ ≤ l₂ ≤ l₃`. -/
def HasRealSpectrum3 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, l₁ ≤ l₂ ∧ l₂ ≤ l₃ ∧
    ∀ t : ℝ, charPoly3 L t = (l₁ - t) * (l₂ - t) * (l₃ - t)

/-- `L` has three distinct real eigenvalues `l₁ < l₂ < l₃`. -/
def IsSimpleSpectrum3 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, l₁ < l₂ ∧ l₂ < l₃ ∧
    ∀ t : ℝ, charPoly3 L t = (l₁ - t) * (l₂ - t) * (l₃ - t)

/-- Benenti--Sinjukov tensor `L = |det gbar / det g|^(1/4) gbar⁻¹ g`. -/
noncomputable def benentiTensor (G Gbar : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |Gbar.det / G.det| ^ ((1 : ℝ) / 4) • (Gbar⁻¹ * G)

/-- Converse metric `gbar(X, Y) = |det L|⁻¹ g(L⁻¹ X, Y)` from a Benenti tensor `L`. -/
noncomputable def metricFromBenenti (G L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |L.det|⁻¹ • (G * L⁻¹)

/-- Coordinate partial derivative `∂_i f(x)` on `Fin 3 → ℝ`. -/
noncomputable def partialDeriv3 (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Coordinate partial derivative `∂_i f(x)` on `Fin 2 → ℝ`. -/
noncomputable def partialDeriv2 (f : (Fin 2 → ℝ) → ℝ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}` in coordinates on `Fin 3 → ℝ`. -/
noncomputable def christoffel3 (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin 3, (g x)⁻¹ k m *
    (partialDeriv3 (fun y => g y j m) i x +
     partialDeriv3 (fun y => g y i m) j x -
     partialDeriv3 (fun y => g y i j) m x)

/-- Weyl projective equivalence in coordinates: `gbar^k_{ij} - g^k_{ij} = δ^k_i ψ_j + δ^k_j ψ_i`. -/
def IsProjectivelyEquivCoords (g gbar : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Set (Fin 3 → ℝ)) : Prop :=
  ∃ ψ : (Fin 3 → ℝ) → Fin 3 → ℝ,
    ∀ x ∈ U, ∀ k i j : Fin 3,
      christoffel3 gbar x k i j - christoffel3 g x k i j =
        (if k = i then ψ x j else 0) + (if k = j then ψ x i else 0)

/-- Affine equivalence in coordinates: `gbar^k_{ij} = g^k_{ij}`. -/
def IsAffinelyEquivCoords (g gbar : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ k i j : Fin 3, christoffel3 gbar x k i j = christoffel3 g x k i j

/-- Covariant derivative `(∇_k L)^i_j` of a `(1,1)`-tensor in coordinates on `Fin 3 → ℝ`. -/
noncomputable def covDerivEndo3 (g L : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  partialDeriv3 (fun y => L y i j) k x +
    ∑ m : Fin 3, christoffel3 g x i k m * L x m j -
    ∑ m : Fin 3, christoffel3 g x m k j * L x i m

/-- Gradient covector `ℓ_j = (1/2) ∂_j (tr L)` in coordinates. -/
noncomputable def sinjukovEll3 (L : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * partialDeriv3 (fun y => (L y).trace) j x

/-- Raised vector `(ℓ^♯)^i = ∑_m g^{im} ℓ_m` in coordinates. -/
noncomputable def sinjukovEllSharp3 (g L : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ m : Fin 3, (g x)⁻¹ i m * sinjukovEll3 L x m

/-- Sinjukov compatibility equation `(∇_k L)^i_j = ℓ_j δ^i_k + g_{kj} (ℓ^♯)^i` on `U`. -/
def SatisfiesSinjukovCoords (g L : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ k i j : Fin 3,
    covDerivEndo3 g L x k i j =
      sinjukovEll3 L x j * (if i = k then 1 else 0) +
      g x k j * sinjukovEllSharp3 g L x i

/-- Coordinate Killing equation `(L_X g)_{ij} = 0` on `U`. -/
def IsKillingFieldCoords (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (X : (Fin 3 → ℝ) → Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ i j : Fin 3,
    (∑ m : Fin 3, X x m * partialDeriv3 (fun y => g y i j) m x) +
    (∑ m : Fin 3, g x m j * partialDeriv3 (fun y => X y m) i x) +
    (∑ m : Fin 3, g x i m * partialDeriv3 (fun y => X y m) j x) = 0

/-- Affinely parametrized geodesic equation in coordinates on `I ⊆ ℝ`. -/
def IsGeodesicCoords (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (γ : ℝ → Fin 3 → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 γ I ∧
  ∀ s ∈ I, ∀ k : Fin 3,
    deriv (fun t => deriv (fun u => γ u k) t) s +
      ∑ i : Fin 3, ∑ j : Fin 3,
        christoffel3 g (γ s) k i j *
          deriv (fun u => γ u i) s * deriv (fun u => γ u j) s = 0

/-- Global geodesic completeness in coordinates on `Fin 3 → ℝ`. -/
def IsGeodesicallyCompleteCoords (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (x₀ v₀ : Fin 3 → ℝ),
    ∃ γ : ℝ → Fin 3 → ℝ,
      IsGeodesicCoords g γ Set.univ ∧
      γ 0 = x₀ ∧
      (∀ k : Fin 3, deriv (fun u => γ u k) 0 = v₀ k)

/-! ## Proposition 1.3 Definitions (Noncompact Simply Connected Switching Counterexample) -/

/-- One-sided flat smooth bump `b(v) = exp(-1/v²)` for `v < 0` and `0` for `v ≥ 0`. -/
noncomputable def flatBump (v : ℝ) : ℝ :=
  if v < 0 then Real.exp (-(1 / v ^ 2)) else 0

/-- Concrete collar threshold `T₀ = 2 > 1` for Proposition 1.3. -/
def switchingT0 : ℝ := 2

/-- Concrete box half-width `δ = 1/200` for Proposition 1.3. -/
noncomputable def switchingDelta : ℝ := 1 / 200

/-- Smooth left cutoff `ρ_L(t)`: `1` on `(-∞, -2]` and `0` on `[-1, ∞)`. -/
noncomputable def switchRhoL (t : ℝ) : ℝ :=
  expNegInvGlue (-1 - t) / (expNegInvGlue (-1 - t) + expNegInvGlue (t + 2))

/-- Smooth right cutoff `ρ_R(t)`: `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
noncomputable def switchRhoR (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1) / (expNegInvGlue (t - 1) + expNegInvGlue (2 - t))

/-- Strictly positive smooth base derivative matching `(2 e^{2t})'` on `t ≤ -2` and `(1 - 2 e^{-2t})'` on `t ≥ 2`. -/
noncomputable def switchBaseDeriv (t : ℝ) : ℝ :=
  switchRhoL t * (4 * Real.exp (2 * t)) +
  switchRhoR t * (4 * Real.exp (-2 * t)) +
  (1 - switchRhoL t - switchRhoR t) * (1 / 100 : ℝ)

/-- Compactly supported smooth bump on `(-1, 1)`. -/
noncomputable def switchBump (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t ^ 2)

/-- Positive scaling constant matching the integral of `switchTauDeriv` over `[-2, 2]`. -/
noncomputable def switchBumpCoeff : ℝ :=
  ((1 - 4 * Real.exp (-4)) - ∫ t in (-2 : ℝ)..(2 : ℝ), switchBaseDeriv t) /
    (∫ t in (-1 : ℝ)..(1 : ℝ), switchBump t)

/-- Smooth strictly positive derivative of `switchingTau`. -/
noncomputable def switchTauDeriv (t : ℝ) : ℝ :=
  switchBaseDeriv t + switchBumpCoeff * switchBump t

/-- Smooth strictly increasing `τ : ℝ → (0, 1)`. -/
noncomputable def switchingTau (T : ℝ) : ℝ :=
  2 * Real.exp (-4) + ∫ t in (-2 : ℝ)..T, switchTauDeriv t

/-- Central slab metric `g₀ = τ dr² - τ(1 - τ) dT² + (1 - τ) ds²`. -/
noncomputable def switchG0 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let τ := switchingTau (p 1)
  Matrix.diagonal ![τ, -(τ * (1 - τ)), 1 - τ]

/-- Central slab Benenti tensor `L₀ = diag(0, τ(T), 1)`. -/
noncomputable def switchL0 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, switchingTau (p 1), 1]

/-- Switching block function `F(x, y) = e^x + (1/2) e^{-x} b(y e^{-x})`. -/
noncomputable def switchF (x y : ℝ) : ℝ :=
  Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) * flatBump (y * Real.exp (-x))

/-- Switching block function `a(x, y) = y e^x - (1/2) y e^{-x} b(y e^{-x})`. -/
noncomputable def switchA (x y : ℝ) : ℝ :=
  y * Real.exp x - (1 / 2 : ℝ) * y * Real.exp (-x) * flatBump (y * Real.exp (-x))

/-- Open box `U_e = {|x| < 1, |y| < δ, |w| < 1}` in coordinates `(x, y, w)`. -/
def SwitchingBoxSet : Set (Fin 3 → ℝ) :=
  {p | |p 0| < 1 ∧ |p 1| < switchingDelta ∧ |p 2| < 1}

/-- Subtype of points in `U_e`. -/
abbrev SwitchingBox : Type :=
  {p : Fin 3 → ℝ // p ∈ SwitchingBoxSet}

/-- 3D glued arm metric `g_e = h((B - I)·, ·) ⊕ det(B - I) dw²`. -/
noncomputable def switchGe (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  let y := p 1
  !![F ^ 2 * y ^ 2, F * (a - 1), 0;
     F * (a - 1), F ^ 2, 0;
     0, 0, (a - 1) ^ 2 - F ^ 2 * y ^ 2]

/-- 3D glued arm endomorphism `L_e = B ⊕ 1`. -/
noncomputable def switchLe (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  let y := p 1
  !![a, F, 0;
     F * y ^ 2, a, 0;
     0, 0, 1]

/-- Reflected arm endomorphism `I - L_e` on the right arm `U_+`. -/
noncomputable def switchLeRight (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) - switchLe p

/-- Shifted invertible positive-spectrum Benenti tensors `A = L + 2I` on each chart. -/
noncomputable def switchA0 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  switchL0 p + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

noncomputable def switchAeLeft (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  switchLe p + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

noncomputable def switchAeRight (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  switchLeRight p + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Second projectively equivalent Lorentzian metric `gbar = |det A|⁻¹ g(A⁻¹ ·, ·)` on each chart. -/
noncomputable def switchGbar0 (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  metricFromBenenti (switchG0 p) (switchA0 p)

noncomputable def switchGbarLeft (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  metricFromBenenti (switchGe p) (switchAeLeft p)

noncomputable def switchGbarRight (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  metricFromBenenti (switchGe p) (switchAeRight p)

/-- Left collar map `(x, y, w) ↦ ((x - log y)/2, (x + log y)/2, w)` for `y > 0`. -/
noncomputable def collarLeft (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(p 0 - Real.log (p 1)) / 2, (p 0 + Real.log (p 1)) / 2, p 2]

/-- Smooth inverse of `collarLeft`. -/
noncomputable def collarLeftInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 + q 1, Real.exp (q 1 - q 0), q 2]

/-- Right collar map `(x, y, w) ↦ (w, -(x + log y)/2, (x - log y)/2)` for `y > 0`. -/
noncomputable def collarRight (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 2, -((p 0 + Real.log (p 1)) / 2), (p 0 - Real.log (p 1)) / 2]

/-- Smooth inverse of `collarRight`. -/
noncomputable def collarRightInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 2 - q 1, Real.exp (-q 1 - q 2), q 0]

/-- Disjoint union of the three charts `U_- ⊔ M₀ ⊔ U_+`. -/
abbrev SwitchingPreSpace : Type :=
  SwitchingBox ⊕ (Fin 3 → ℝ) ⊕ SwitchingBox

/-- Direct gluing relation on `U_- ⊔ M₀ ⊔ U_+`. -/
def switchingRel (a b : SwitchingPreSpace) : Prop :=
  a = b ∨
  (∃ p : SwitchingBox, 0 < p.1 1 ∧
    ((a = Sum.inl p ∧ b = Sum.inr (Sum.inl (collarLeft p.1))) ∨
     (b = Sum.inl p ∧ a = Sum.inr (Sum.inl (collarLeft p.1))))) ∨
  (∃ p : SwitchingBox, 0 < p.1 1 ∧
    ((a = Sum.inr (Sum.inr p) ∧ b = Sum.inr (Sum.inl (collarRight p.1))) ∨
     (b = Sum.inr (Sum.inr p) ∧ a = Sum.inr (Sum.inl (collarRight p.1)))))

/-- Equivalence closure of `switchingRel`. -/
def switchingSetoid : Setoid SwitchingPreSpace :=
  ⟨Relation.EqvGen switchingRel, Relation.EqvGen.is_equivalence switchingRel⟩

/-- The glued noncompact simply connected switching manifold `M = U_- ∪ M₀ ∪ U_+`. -/
def SwitchingManifold : Type :=
  Quotient switchingSetoid

instance : TopologicalSpace SwitchingManifold :=
  inferInstanceAs (TopologicalSpace (Quotient switchingSetoid))

/-- Chart inclusions into `SwitchingManifold`. -/
def inclLeft (p : SwitchingBox) : SwitchingManifold :=
  Quotient.mk switchingSetoid (Sum.inl p)

def inclMid (q : Fin 3 → ℝ) : SwitchingManifold :=
  Quotient.mk switchingSetoid (Sum.inr (Sum.inl q))

def inclRight (p : SwitchingBox) : SwitchingManifold :=
  Quotient.mk switchingSetoid (Sum.inr (Sum.inr p))

/-- The three simple-spectrum chambers in `SwitchingManifold`. -/
def switchingChamberLeft : Set SwitchingManifold :=
  {x | ∃ p : SwitchingBox, p.1 1 < 0 ∧ x = inclLeft p}

def switchingChamberMid : Set SwitchingManifold :=
  Set.range inclMid

def switchingChamberRight : Set SwitchingManifold :=
  {x | ∃ p : SwitchingBox, p.1 1 < 0 ∧ x = inclRight p}

/-- Chart-wise characteristic polynomial root predicate for `A = L + 2I`. -/
def switchingIsEigenvalue (x : SwitchingManifold) (c : ℝ) : Prop :=
  (∃ p : SwitchingBox, x = inclLeft p ∧ charPoly3 (switchAeLeft p.1) c = 0) ∨
  (∃ q : Fin 3 → ℝ, x = inclMid q ∧ charPoly3 (switchA0 q) c = 0) ∨
  (∃ p : SwitchingBox, x = inclRight p ∧ charPoly3 (switchAeRight p.1) c = 0)

/-- The simple-spectrum locus `U_sim ⊆ SwitchingManifold` of `A`. -/
def switchingSimpleLocus : Set SwitchingManifold :=
  {x | (∃ p : SwitchingBox, x = inclLeft p ∧ IsSimpleSpectrum3 (switchAeLeft p.1)) ∨
       (∃ q : Fin 3 → ℝ, x = inclMid q ∧ IsSimpleSpectrum3 (switchA0 q)) ∨
       (∃ p : SwitchingBox, x = inclRight p ∧ IsSimpleSpectrum3 (switchAeRight p.1))}

/-! ## Proposition 1.4 & Remark 7.1 Definitions (Sol Semi-Bundle & Flat Sol Torus Bundle) -/

/-- Flat Lorentzian metric `h = -dx^2 + 2 dy^2` on `ℝ^2` / `T^2`. -/
def solH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, 2]

/-- Future timelike cone `{x > 0, -x^2 + 2 y^2 < 0}` of `solH`. -/
def solFutureCone (v : Fin 2 → ℝ) : Prop :=
  0 < v 0 ∧ dotProduct v (solH.mulVec v) < 0

/-- Hyperbolic unimodular matrix `P = [[3, 4], [2, 3]] ∈ SL(2, ℤ)`. -/
def solP : Matrix (Fin 2) (Fin 2) ℤ := !![3, 4; 2, 3]

/-- Inverse `P⁻¹ = [[3, -4], [-2, 3]]`. -/
def solPInv : Matrix (Fin 2) (Fin 2) ℤ := !![3, -4; -2, 3]

/-- Reflection matrix `B₀ = diag(1, -1)`. -/
def solB0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- Conjugated reflection matrix `B₁ = P B₀ P⁻¹ = [[17, -24], [12, -17]]`. -/
def solB1 : Matrix (Fin 2) (Fin 2) ℤ := !![17, -24; 12, -17]

/-- Monodromy matrix `A = B₁ B₀ = P² = [[17, 24], [12, 17]]`. -/
def solA : Matrix (Fin 2) (Fin 2) ℤ := !![17, 24; 12, 17]

/-- Half-translation vector `v₀ = (1/2, 0)`. -/
noncomputable def solV0 : Fin 2 → ℝ := ![1 / 2, 0]

/-- Conjugated translation vector `v₁ = P v₀ = (3/2, 1)`. -/
noncomputable def solV1 : Fin 2 → ℝ := ![3 / 2, 1]

/-- Cast a `2 × 2` integer matrix to `ℝ`. -/
def matIntToReal (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.map (Int.cast : ℤ → ℝ)

/-- Lift of the torus involution `s₀` to universal cover `ℝ × ℝ²`: `s̃₀(t, z) = (-t, B₀ z + v₀)`. -/
noncomputable def solS0Lift : Equiv.Perm (ℝ × (Fin 2 → ℝ)) :=
  let hsq : solB0 * solB0 = 1 :=
    Matrix.ext fun i j =>
      Fin.cases (Fin.cases rfl (Fin.cases rfl (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) j)
        (Fin.cases (Fin.cases rfl (Fin.cases rfl (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) j)
          (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) i
  let hinvol : matIntToReal solB0 * matIntToReal solB0 = 1 :=
    (Matrix.map_mul (L := solB0) (M := solB0) (f := Int.castRingHom ℝ)).symm.trans
      ((congrArg (Matrix.map · (Int.castRingHom ℝ)) hsq).trans
        (Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)))
  { toFun := fun p => (-p.1, (matIntToReal solB0).mulVec p.2 + solV0)
    invFun := fun p => (-p.1, (matIntToReal solB0).mulVec (p.2 - solV0))
    left_inv := fun p => Prod.ext (neg_neg p.1)
      ((congrArg (matIntToReal solB0).mulVec (add_sub_cancel_right _ _)).trans
        ((Matrix.mulVec_mulVec p.2 (matIntToReal solB0) (matIntToReal solB0)).trans
          ((congrFun (congrArg Matrix.mulVec hinvol) p.2).trans
            (Matrix.one_mulVec p.2))))
    right_inv := fun p => Prod.ext (neg_neg p.1)
      ((congrArg (· + solV0)
        ((Matrix.mulVec_mulVec (p.2 - solV0) (matIntToReal solB0) (matIntToReal solB0)).trans
          ((congrFun (congrArg Matrix.mulVec hinvol) (p.2 - solV0)).trans
            (Matrix.one_mulVec (p.2 - solV0))))).trans
        (sub_add_cancel p.2 solV0)) }

/-- Lift of the torus involution `s₁` to universal cover `ℝ × ℝ²`: `s̃₁(t, z) = (2 - t, B₁ z + v₁)`. -/
noncomputable def solS1Lift : Equiv.Perm (ℝ × (Fin 2 → ℝ)) :=
  let hsq : solB1 * solB1 = 1 :=
    Matrix.ext fun i j =>
      Fin.cases (Fin.cases rfl (Fin.cases rfl (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) j)
        (Fin.cases (Fin.cases rfl (Fin.cases rfl (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) j)
          (fun k => False.elim (Nat.not_lt_zero k.1 k.2))) i
  let hinvol : matIntToReal solB1 * matIntToReal solB1 = 1 :=
    (Matrix.map_mul (L := solB1) (M := solB1) (f := Int.castRingHom ℝ)).symm.trans
      ((congrArg (Matrix.map · (Int.castRingHom ℝ)) hsq).trans
        (Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)))
  { toFun := fun p => (2 - p.1, (matIntToReal solB1).mulVec p.2 + solV1)
    invFun := fun p => (2 - p.1, (matIntToReal solB1).mulVec (p.2 - solV1))
    left_inv := fun p => Prod.ext (sub_sub_cancel 2 p.1)
      ((congrArg (matIntToReal solB1).mulVec (add_sub_cancel_right _ _)).trans
        ((Matrix.mulVec_mulVec p.2 (matIntToReal solB1) (matIntToReal solB1)).trans
          ((congrFun (congrArg Matrix.mulVec hinvol) p.2).trans
            (Matrix.one_mulVec p.2))))
    right_inv := fun p => Prod.ext (sub_sub_cancel 2 p.1)
      ((congrArg (· + solV1)
        ((Matrix.mulVec_mulVec (p.2 - solV1) (matIntToReal solB1) (matIntToReal solB1)).trans
          ((congrFun (congrArg Matrix.mulVec hinvol) (p.2 - solV1)).trans
            (Matrix.one_mulVec (p.2 - solV1))))).trans
        (sub_add_cancel p.2 solV1)) }

/-- Integer lattice shift `(t, z) ↦ (t, z + m)` on `ℝ × ℝ²`. -/
def solShift (m : Fin 2 → ℤ) : Equiv.Perm (ℝ × (Fin 2 → ℝ)) where
  toFun p := (p.1, fun i => p.2 i + (m i : ℝ))
  invFun p := (p.1, fun i => p.2 i - (m i : ℝ))
  left_inv p := Prod.ext rfl (funext fun i => add_sub_cancel_right (p.2 i) (m i : ℝ))
  right_inv p := Prod.ext rfl (funext fun i => sub_add_cancel (p.2 i) (m i : ℝ))

/-- Universal-cover deck group `π₁(M)` of the Sol torus semi-bundle acting on `ℝ × ℝ²`. -/
def SolPi1 : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ))) :=
  Subgroup.closure ({solS0Lift, solS1Lift} ∪ Set.range solShift)

/-- Index-two translation subgroup `π₁(N) ≅ ℤ² ⋊_A ℤ` acting on `ℝ × ℝ²`. -/
def SolIndexTwoPi1 : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ))) :=
  Subgroup.closure ({solS1Lift * solS0Lift} ∪ Set.range solShift)

/-- Orbit equivalence relations and quotient manifolds `SolSemiBundle` and `SolIndexTwoBundle`. -/
def solPi1Setoid : Setoid (ℝ × (Fin 2 → ℝ)) := MulAction.orbitRel SolPi1 (ℝ × (Fin 2 → ℝ))
def solIndexTwoSetoid : Setoid (ℝ × (Fin 2 → ℝ)) := MulAction.orbitRel SolIndexTwoPi1 (ℝ × (Fin 2 → ℝ))
def SolSemiBundle : Type := Quotient solPi1Setoid
instance : TopologicalSpace SolSemiBundle := inferInstanceAs (TopologicalSpace (Quotient solPi1Setoid))
def SolIndexTwoBundle : Type := Quotient solIndexTwoSetoid
instance : TopologicalSpace SolIndexTwoBundle := inferInstanceAs (TopologicalSpace (Quotient solIndexTwoSetoid))

/-- Coordinate conversions and deck action on `Fin 3 → ℝ`. -/
def solCoord (p : ℝ × (Fin 2 → ℝ)) : Fin 3 → ℝ := ![p.1, p.2 0, p.2 1]
def solUncoord (x : Fin 3 → ℝ) : ℝ × (Fin 2 → ℝ) := (x 0, ![x 1, x 2])
def solDeckCoords (γ : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (x : Fin 3 → ℝ) : Fin 3 → ℝ := solCoord (γ (solUncoord x))
noncomputable def solDeckJac (γ : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => partialDeriv3 (fun y => solDeckCoords γ y i) j x)

/-- Smooth periodic eigenvalue and warping functions `λ(t) = 3 + cos(π t)`, `a = λ - 1`, `b = a / λ`. -/
noncomputable def solLambda (t : ℝ) : ℝ := 3 + Real.cos (Real.pi * t)
noncomputable def solAfn (t : ℝ) : ℝ := solLambda t - 1
noncomputable def solBfn (t : ℝ) : ℝ := solAfn t / solLambda t

/-- Proposition 1.4 Sol Lorentzian metrics and Benenti tensor on `ℝ³`. -/
noncomputable def solG (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solAfn (x 0) ^ 2, -(solAfn (x 0)), 2 * solAfn (x 0)]
noncomputable def solGbar (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solBfn (x 0) ^ 2, -(solBfn (x 0)), 2 * solBfn (x 0)]
noncomputable def solL (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solLambda (x 0), 1, 1]

/-- Remark 7.1 flat Sol pair `(dt² + h, 2 dt² + h)`. -/
def flatSolG (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 2]
def flatSolGbar (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, -1, 2]

/-! ## Private Bridge to Verified `BurnsMatveev` Library -/

private theorem solS0Lift_eq : solS0Lift = BurnsMatveev.solS0Lift :=
  Equiv.ext fun _ => rfl

private theorem solS1Lift_eq : solS1Lift = BurnsMatveev.solS1Lift :=
  Equiv.ext fun _ => rfl

private theorem solShift_eq : solShift = BurnsMatveev.solShift :=
  funext fun _ => Equiv.ext fun _ => rfl

private theorem SolPi1_eq : SolPi1 = BurnsMatveev.SolPi1 := by
  unfold SolPi1 BurnsMatveev.SolPi1
  rw [solS0Lift_eq, solS1Lift_eq, solShift_eq]

private theorem SolIndexTwoPi1_eq : SolIndexTwoPi1 = BurnsMatveev.SolIndexTwoPi1 := by
  unfold SolIndexTwoPi1 BurnsMatveev.SolIndexTwoPi1
  rw [solS0Lift_eq, solS1Lift_eq, solShift_eq]

/-! ## Proved Switching & Sol Counterexample Targets (13 Theorems) -/

theorem prop_1_3_flatBump_smooth :
    ContDiff ℝ ∞ flatBump :=
  BurnsMatveev.Paper.prop_1_3_flatBump_smooth

theorem prop_1_3_tau_properties :
    ContDiff ℝ ∞ switchingTau ∧
    (∀ T : ℝ, 0 < deriv switchingTau T) ∧
    (∀ T : ℝ, 0 < switchingTau T ∧ switchingTau T < 1) ∧
    (∀ T : ℝ, T ≤ -switchingT0 → switchingTau T = 2 * Real.exp (2 * T)) ∧
    (∀ T : ℝ, switchingT0 ≤ T → switchingTau T = 1 - 2 * Real.exp (-2 * T)) :=
  BurnsMatveev.Paper.prop_1_3_tau_properties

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
  BurnsMatveev.Paper.prop_1_3_sinjukov_verified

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
  BurnsMatveev.Paper.prop_1_3_collar_pullbacks

theorem prop_1_3_manifold_topology :
    T2Space SwitchingManifold ∧
    ¬ CompactSpace SwitchingManifold ∧
    SimplyConnectedSpace SwitchingManifold :=
  BurnsMatveev.Paper.prop_1_3_manifold_topology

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
  BurnsMatveev.Paper.prop_1_3_noncompact_sharpness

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
    (∀ γ ∈ SolPi1, γ ≠ 1 → ∀ p : ℝ × (Fin 2 → ℝ), γ p ≠ p) := by
  rw [SolPi1_eq]
  exact BurnsMatveev.Paper.prop_1_4_sol_matrices

private theorem sol_topology_bridge :
    IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
    SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
    CompactSpace SolSemiBundle ∧
    T2Space SolSemiBundle ∧
    Infinite SolPi1 ∧
    (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a * b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
    (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) := by
  have h := BurnsMatveev.Paper.prop_1_4_sol_topology_and_cohomology
  dsimp only [SolSemiBundle]
  have h1 : ∀ (G₁ G₂ : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ)))) (hG : G₁ = G₂),
      IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G₂ (ℝ × (Fin 2 → ℝ)))) G₂ →
      SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) →
      CompactSpace (Quotient (MulAction.orbitRel G₂ (ℝ × (Fin 2 → ℝ)))) →
      T2Space (Quotient (MulAction.orbitRel G₂ (ℝ × (Fin 2 → ℝ)))) →
      Infinite G₂ →
      (∀ φ : G₂ → ℝ, (∀ a b : G₂, φ (a * b) = φ a + φ b) → ∀ g : G₂, φ g = 0) →
      IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G₁ (ℝ × (Fin 2 → ℝ)))) G₁ ∧
      SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
      CompactSpace (Quotient (MulAction.orbitRel G₁ (ℝ × (Fin 2 → ℝ)))) ∧
      T2Space (Quotient (MulAction.orbitRel G₁ (ℝ × (Fin 2 → ℝ)))) ∧
      Infinite G₁ ∧
      (∀ φ : G₁ → ℝ, (∀ a b : G₁, φ (a * b) = φ a + φ b) → ∀ g : G₁, φ g = 0) := by
    intro G₁ G₂ hG a b c d e f
    subst hG
    exact ⟨a, b, c, d, e, f⟩
  have h2 : ∀ (K₁ K₂ : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ)))) (hK : K₁ = K₂),
      (¬ ∃ (H : Subgroup K₂), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) →
      (¬ ∃ (H : Subgroup K₁), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) := by
    intro K₁ K₂ hK hno
    subst hK
    exact hno
  obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := h
  obtain ⟨ha', hb', hc', hd', he', hf'⟩ := h1 SolPi1 BurnsMatveev.SolPi1 SolPi1_eq ha hb hc hd he hf
  exact ⟨ha', hb', hc', hd', he', hf', h2 SolIndexTwoPi1 BurnsMatveev.SolIndexTwoPi1 SolIndexTwoPi1_eq hg⟩

theorem prop_1_4_sol_topology_and_cohomology :
    IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
    SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
    CompactSpace SolSemiBundle ∧
    T2Space SolSemiBundle ∧
    Infinite SolPi1 ∧
    (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a * b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
    (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) :=
  sol_topology_bridge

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
        solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1, J 2 1 * v 0 + J 2 2 * v 1])) := by
  rw [SolPi1_eq]
  exact BurnsMatveev.Paper.prop_1_4_sol_projective_nonaffine

theorem prop_1_4_sol_geodesic_complete :
    IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar :=
  BurnsMatveev.Paper.prop_1_4_sol_geodesic_complete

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
  BurnsMatveev.Paper.prop_1_4_sol_discrete_symmetry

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
      ∀ x : Fin 3 → ℝ, X x = 0) := by
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := prop_1_4_sol_projective_nonaffine
  exact ⟨prop_1_4_sol_topology_and_cohomology, fun i j => ⟨h1 i j, h2 i j⟩, h3, h7, h5, h6,
    prop_1_4_sol_geodesic_complete, prop_1_4_sol_discrete_symmetry⟩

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
    IsGeodesicallyCompleteCoords flatSolGbar := by
  have h := BurnsMatveev.Paper.rem_7_1_flat_sol
  dsimp only [SolIndexTwoBundle]
  have hb : ∀ (K₁ K₂ : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ)))) (hK : K₁ = K₂),
      (IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel K₂ (ℝ × (Fin 2 → ℝ)))) K₂ ∧
       CompactSpace (Quotient (MulAction.orbitRel K₂ (ℝ × (Fin 2 → ℝ)))) ∧
       T2Space (Quotient (MulAction.orbitRel K₂ (ℝ × (Fin 2 → ℝ)))) ∧
       (¬ ∃ (H : Subgroup K₂), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) ∧
       (∀ x : Fin 3 → ℝ, IsLorentzian3 (flatSolG x) ∧ IsLorentzian3 (flatSolGbar x)) ∧
       (∀ γ ∈ K₂, ∀ x : Fin 3 → ℝ,
         let J := solDeckJac γ x
         J.det = 1 ∧
         Jᵀ * flatSolG (solDeckCoords γ x) * J = flatSolG x ∧
         Jᵀ * flatSolGbar (solDeckCoords γ x) * J = flatSolGbar x) ∧
       (¬ ∃ c : ℝ, ∀ x : Fin 3 → ℝ, flatSolGbar x = c • flatSolG x) ∧
       IsAffinelyEquivCoords flatSolG flatSolGbar Set.univ ∧
       IsGeodesicallyCompleteCoords flatSolG ∧
       IsGeodesicallyCompleteCoords flatSolGbar) →
      (IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel K₁ (ℝ × (Fin 2 → ℝ)))) K₁ ∧
       CompactSpace (Quotient (MulAction.orbitRel K₁ (ℝ × (Fin 2 → ℝ)))) ∧
       T2Space (Quotient (MulAction.orbitRel K₁ (ℝ × (Fin 2 → ℝ)))) ∧
       (¬ ∃ (H : Subgroup K₁), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) ∧
       (∀ x : Fin 3 → ℝ, IsLorentzian3 (flatSolG x) ∧ IsLorentzian3 (flatSolGbar x)) ∧
       (∀ γ ∈ K₁, ∀ x : Fin 3 → ℝ,
         let J := solDeckJac γ x
         J.det = 1 ∧
         Jᵀ * flatSolG (solDeckCoords γ x) * J = flatSolG x ∧
         Jᵀ * flatSolGbar (solDeckCoords γ x) * J = flatSolGbar x) ∧
       (¬ ∃ c : ℝ, ∀ x : Fin 3 → ℝ, flatSolGbar x = c • flatSolG x) ∧
       IsAffinelyEquivCoords flatSolG flatSolGbar Set.univ ∧
       IsGeodesicallyCompleteCoords flatSolG ∧
       IsGeodesicallyCompleteCoords flatSolGbar) := by
    intro K₁ K₂ hK hres
    subst hK
    exact hres
  exact hb SolIndexTwoPi1 BurnsMatveev.SolIndexTwoPi1 SolIndexTwoPi1_eq h

end BurnsMatveevRegistry
