module

/-
BurnsMatveev/Defs/SolCounterexample.lean — explicit definitions for Proposition 1.4
(Sol torus semi-bundle rational homology 3-sphere) and Remarks 7.1--7.2 of
"The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

namespace BurnsMatveev

open scoped Matrix ContDiff

/-- Flat Lorentzian metric `h = -dx^2 + 2 dy^2` on `ℝ^2` / `T^2`. -/
def solH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, 2]

/-- Future timelike cone `{x > 0, -x^2 + 2 y^2 < 0}` of `solH`. -/
def solFutureCone (v : Fin 2 → ℝ) : Prop :=
  0 < v 0 ∧ dotProduct v (solH.mulVec v) < 0

/-- Hyperbolic unimodular matrix `P = [[3, 4], [2, 3]] ∈ SL(2, ℤ)`. -/
def solP : Matrix (Fin 2) (Fin 2) ℤ :=
  !![3, 4; 2, 3]

/-- Inverse `P⁻¹ = [[3, -4], [-2, 3]]`. -/
def solPInv : Matrix (Fin 2) (Fin 2) ℤ :=
  !![3, -4; -2, 3]

/-- Reflection matrix `B₀ = diag(1, -1)`. -/
def solB0 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 0, -1]

/-- Conjugated reflection matrix `B₁ = P B₀ P⁻¹ = [[17, -24], [12, -17]]`. -/
def solB1 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![17, -24; 12, -17]

/-- Monodromy matrix `A = B₁ B₀ = P² = [[17, 24], [12, 17]]`. -/
def solA : Matrix (Fin 2) (Fin 2) ℤ :=
  !![17, 24; 12, 17]

/-- Inverse monodromy `A⁻¹ = [[17, -24], [-12, 17]]`. -/
def solAInv : Matrix (Fin 2) (Fin 2) ℤ :=
  !![17, -24; -12, 17]

/-- Half-translation vector `v₀ = (1/2, 0)`. -/
noncomputable def solV0 : Fin 2 → ℝ :=
  ![1 / 2, 0]

/-- Conjugated translation vector `v₁ = P v₀ = (3/2, 1)`. -/
noncomputable def solV1 : Fin 2 → ℝ :=
  ![3 / 2, 1]

/-- Cast a `2 × 2` integer matrix to `ℝ`. -/
def matIntToReal (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.map (Int.cast : ℤ → ℝ)

/-- Lift of the torus involution `s₀` to universal cover `ℝ × ℝ²`: `s̃₀(t, z) = (-t, B₀ z + v₀)`.
Its square on `ℝ × ℝ²` is the lattice translation `(t, z) ↦ (t, z + (1, 0))`. -/
noncomputable def solS0Lift : Equiv.Perm (ℝ × (Fin 2 → ℝ)) where
  toFun p := (-p.1, (matIntToReal solB0).mulVec p.2 + solV0)
  invFun p := (-p.1, (matIntToReal solB0).mulVec (p.2 - solV0))
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;>
        simp [matIntToReal, solB0, solV0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecHead, Matrix.vecTail]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;>
        simp [matIntToReal, solB0, solV0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply]

/-- Lift of the torus involution `s₁` to universal cover `ℝ × ℝ²`: `s̃₁(t, z) = (2 - t, B₁ z + v₁)`.
Its square on `ℝ × ℝ²` is the lattice translation `(t, z) ↦ (t, z + (3, 2))`. -/
noncomputable def solS1Lift : Equiv.Perm (ℝ × (Fin 2 → ℝ)) where
  toFun p := (2 - p.1, (matIntToReal solB1).mulVec p.2 + solV1)
  invFun p := (2 - p.1, (matIntToReal solB1).mulVec (p.2 - solV1))
  left_inv p := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;>
        simp [matIntToReal, solB1, solV1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecHead, Matrix.vecTail] <;> ring
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      fin_cases i <;>
        simp [matIntToReal, solB1, solV1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.vecHead, Matrix.vecTail, Matrix.mul_apply] <;> ring

/-- Integer lattice shift `(t, z) ↦ (t, z + m)` on `ℝ × ℝ²`. -/
def solShift (m : Fin 2 → ℤ) : Equiv.Perm (ℝ × (Fin 2 → ℝ)) where
  toFun p := (p.1, fun i => p.2 i + (m i : ℝ))
  invFun p := (p.1, fun i => p.2 i - (m i : ℝ))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Universal-cover deck group `π₁(M)` of the Sol torus semi-bundle acting on `ℝ × ℝ²`. -/
def SolPi1 : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ))) :=
  Subgroup.closure ({solS0Lift, solS1Lift} ∪ Set.range solShift)

/-- Index-two translation subgroup `π₁(N) ≅ ℤ² ⋊_A ℤ` acting on `ℝ × ℝ²`. -/
def SolIndexTwoPi1 : Subgroup (Equiv.Perm (ℝ × (Fin 2 → ℝ))) :=
  Subgroup.closure ({solS1Lift * solS0Lift} ∪ Set.range solShift)

/-- Orbit equivalence relation of `SolPi1` on `ℝ × ℝ²`. -/
def solPi1Setoid : Setoid (ℝ × (Fin 2 → ℝ)) :=
  MulAction.orbitRel SolPi1 (ℝ × (Fin 2 → ℝ))

/-- Orbit equivalence relation of `SolIndexTwoPi1` on `ℝ × ℝ²`. -/
def solIndexTwoSetoid : Setoid (ℝ × (Fin 2 → ℝ)) :=
  MulAction.orbitRel SolIndexTwoPi1 (ℝ × (Fin 2 → ℝ))

/-- The closed Sol torus semi-bundle `M = (ℝ × T²) / Γ ≅ (ℝ × ℝ²) / SolPi1`. -/
def SolSemiBundle : Type :=
  Quotient solPi1Setoid

instance : TopologicalSpace SolSemiBundle :=
  inferInstanceAs (TopologicalSpace (Quotient solPi1Setoid))

/-- The index-two Sol torus mapping torus `N = (ℝ × T²) / ⟨s₁ s₀⟩ ≅ (ℝ × ℝ²) / SolIndexTwoPi1`. -/
def SolIndexTwoBundle : Type :=
  Quotient solIndexTwoSetoid

instance : TopologicalSpace SolIndexTwoBundle :=
  inferInstanceAs (TopologicalSpace (Quotient solIndexTwoSetoid))

/-- Convert `(t, z) : ℝ × (Fin 2 → ℝ)` to coordinate triple `Fin 3 → ℝ`. -/
def solCoord (p : ℝ × (Fin 2 → ℝ)) : Fin 3 → ℝ :=
  ![p.1, p.2 0, p.2 1]

/-- Convert coordinate triple `Fin 3 → ℝ` to `(t, z) : ℝ × (Fin 2 → ℝ)`. -/
def solUncoord (x : Fin 3 → ℝ) : ℝ × (Fin 2 → ℝ) :=
  (x 0, ![x 1, x 2])

/-- Action of a deck transformation `γ` on `Fin 3 → ℝ`. -/
def solDeckCoords (γ : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  solCoord (γ (solUncoord x))

/-- Jacobian matrix `dγ(x)` of a deck transformation `γ` in `Fin 3 → ℝ` coordinates. -/
noncomputable def solDeckJac (γ : Equiv.Perm (ℝ × (Fin 2 → ℝ)))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => partialDeriv3 (fun y => solDeckCoords γ y i) j x)

/-- Smooth periodic eigenvalue function `λ(t) = 3 + cos(π t)`. -/
noncomputable def solLambda (t : ℝ) : ℝ :=
  3 + Real.cos (Real.pi * t)

/-- Smooth warping factor `a(t) = λ(t) - 1`. -/
noncomputable def solAfn (t : ℝ) : ℝ :=
  solLambda t - 1

/-- Dual warping factor `b(t) = a(t) / λ(t)`. -/
noncomputable def solBfn (t : ℝ) : ℝ :=
  solAfn t / solLambda t

/-- First Lorentzian metric `g = a(t)² dt² + a(t) h` on `ℝ³` (descending to `SolSemiBundle`). -/
noncomputable def solG (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solAfn (x 0) ^ 2, -(solAfn (x 0)), 2 * solAfn (x 0)]

/-- Second Lorentzian metric `gbar = (a(t)/λ(t))² dt² + (a(t)/λ(t)) h` on `ℝ³`. -/
noncomputable def solGbar (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solBfn (x 0) ^ 2, -(solBfn (x 0)), 2 * solBfn (x 0)]

/-- Benenti tensor `L = diag(λ(t), 1, 1)` of `(solG, solGbar)`. -/
noncomputable def solL (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![solLambda (x 0), 1, 1]

/-- Flat Sol pair `(dt² + h, 2 dt² + h)` of Remark 7.1. -/
def flatSolG (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 2]

/-- Second flat Sol metric `2 dt² + h` of Remark 7.1. -/
def flatSolGbar (_ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, -1, 2]

/-- Warped product pair on `ℝ × Σ` of Remark 7.2 for a surface metric `H` and `f(t) > 1`. -/
noncomputable def warpedProdG (f : ℝ → ℝ) (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := f (x 0) - 1
  let Hxy := H ![x 1, x 2]
  !![-(a ^ 2), 0, 0;
     0, a * Hxy 0 0, a * Hxy 0 1;
     0, a * Hxy 1 0, a * Hxy 1 1]

/-- Second warped product metric `-(a/f)² dt² + (a/f) H` of Remark 7.2. -/
noncomputable def warpedProdGbar (f : ℝ → ℝ) (H : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let b := (f (x 0) - 1) / f (x 0)
  let Hxy := H ![x 1, x 2]
  !![-(b ^ 2), 0, 0;
     0, b * Hxy 0 0, b * Hxy 0 1;
     0, b * Hxy 1 0, b * Hxy 1 1]

/-- Left translation `(a, b, c) · (x, y, z) = (x + a, y + b, z + c + a y)` in `Heis₃(ℝ)`. -/
def heisLeftMul (a b c : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + a, p 1 + b, p 2 + c + a * p 1]

/-- Global diffeomorphism `(x, y, z) ↦ (x, y - x²/2, z - x³/6)` of Remark 7.2 (Heisenberg Nil). -/
noncomputable def heisDiffeo (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1 - (1 / 2 : ℝ) * (p 0) ^ 2, p 2 - (1 / 6 : ℝ) * (p 0) ^ 3]

/-- Inverse of `heisDiffeo`: `(X, Y, Z) ↦ (X, Y + X²/2, Z + X³/6)`. -/
noncomputable def heisDiffeoInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0, q 1 + (1 / 2 : ℝ) * (q 0) ^ 2, q 2 + (1 / 6 : ℝ) * (q 0) ^ 3]

/-- Constant Minkowski metric `2 dX dZ + dY²` on `ℝ³`. -/
def minkG : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1;
     0, 1, 0;
     1, 0, 0]

/-- Heisenberg Nil metric `g = 2 dx (dz - x dy) + dy²` of Remark 7.2. -/
def heisG (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -(p 0), 1;
     -(p 0), 1, 0;
     1, 0, 0]

/-- Second Heisenberg Nil metric `gbar = g + dx²` of Remark 7.2. -/
def heisGbar (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -(p 0), 1;
     -(p 0), 1, 0;
     1, 0, 0]

end BurnsMatveev
