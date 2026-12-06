module

/-
BurnsMatveev/Defs/LorentzianAlgebra.lean — core pointwise Lorentzian linear algebra,
Benenti--Sinjukov tensor definitions, and coordinate differential-geometric definitions for
"The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace BurnsMatveev

open scoped Matrix ContDiff

/-- Standard 3D Lorentzian signature matrix `diag(-1, 1, 1)`. -/
def lorentzDiag3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

/-- Standard 2D Lorentzian signature matrix `diag(-1, 1)`. -/
def lorentzDiag2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, 1]

/-- A `3 × 3` real symmetric matrix has Lorentzian signature `(-, +, +)`. -/
def IsLorentzian3 (G : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  G.IsSymm ∧ ∃ P : Matrix (Fin 3) (Fin 3) ℝ, P.det ≠ 0 ∧ Pᵀ * G * P = lorentzDiag3

/-- A `2 × 2` real symmetric matrix has Lorentzian signature `(-, +)`. -/
def IsLorentzian2 (H : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  H.IsSymm ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ Pᵀ * H * P = lorentzDiag2

/-- A `2 × 2` real symmetric matrix is positive definite. -/
def IsPosDef2 (H : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  H.IsSymm ∧ ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)

/-- `L` is `G`-self-adjoint: `g(L X, Y) = g(X, L Y)`. -/
def IsGSelfAdjoint (G L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (G * L).IsSymm

/-- `B` is `H`-self-adjoint in dimension 2. -/
def IsHSelfAdjoint (H B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (H * B).IsSymm

/-- Characteristic polynomial `χ(L, t) = det(L - t I)` (leading term `-t^3`). -/
def charPoly3 (L : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  (L - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det

/-- `L` has three real eigenvalues `l₁ ≤ l₂ ≤ l₃`. -/
def HasRealSpectrum3 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, l₁ ≤ l₂ ∧ l₂ ≤ l₃ ∧
    ∀ t : ℝ, charPoly3 L t = (l₁ - t) * (l₂ - t) * (l₃ - t)

/-- `c` is an eigenvalue of `L` of algebraic multiplicity at least 2. -/
def IsMultipleEig3 (L : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  ∃ d : ℝ, ∀ t : ℝ, charPoly3 L t = (c - t) ^ 2 * (d - t)

/-- `c` is a triple eigenvalue of `L`. -/
def IsTripleEig3 (L : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : Prop :=
  ∀ t : ℝ, charPoly3 L t = (c - t) ^ 3

/-- `L` has three distinct real eigenvalues `l₁ < l₂ < l₃`. -/
def IsSimpleSpectrum3 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ l₁ l₂ l₃ : ℝ, l₁ < l₂ ∧ l₂ < l₃ ∧
    ∀ t : ℝ, charPoly3 L t = (l₁ - t) * (l₂ - t) * (l₃ - t)

/-- `L` is a scalar multiple of the identity `I`. -/
def IsScalar3 (L : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ c : ℝ, L = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- `A` has rank at most 1 (outer product `u ⊗ v`). -/
def HasRankLeOne3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ u v : Fin 3 → ℝ, A = Matrix.of (fun i j => u i * v j)

/-- Second elementary symmetric invariant `σ₂(A)` of a `3 × 3` matrix. -/
def sigma2_3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- Benenti--Sinjukov tensor `L = |det gbar / det g|^(1/4) gbar⁻¹ g`. -/
noncomputable def benentiTensor (G Gbar : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |Gbar.det / G.det| ^ ((1 : ℝ) / 4) • (Gbar⁻¹ * G)

/-- Converse metric `gbar(X, Y) = |det L|⁻¹ g(L⁻¹ X, Y)` from a Benenti tensor `L`. -/
noncomputable def metricFromBenenti (G L : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |L.det|⁻¹ • (G * L⁻¹)

/-- Adjugate quadratic Killing tensor `Q_t(X, Y) = g(adj(L - t I) X, Y)`. -/
def killingTensorQ (G L : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  G * (L - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)).adjugate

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

/-- Global geodesic completeness in coordinates on `Fin 3 → ℝ`: every initial condition
`(x₀, v₀)` extends to a global affinely parametrized geodesic defined on all of `ℝ`. -/
def IsGeodesicallyCompleteCoords (g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (x₀ v₀ : Fin 3 → ℝ),
    ∃ γ : ℝ → Fin 3 → ℝ,
      IsGeodesicCoords g γ Set.univ ∧
      γ 0 = x₀ ∧
      (∀ k : Fin 3, deriv (fun u => γ u k) 0 = v₀ k)

end BurnsMatveev
