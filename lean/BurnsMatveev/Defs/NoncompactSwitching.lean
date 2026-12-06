module

/-
BurnsMatveev/Defs/NoncompactSwitching.lean — explicit definitions for Proposition 1.3
(simply connected noncompact switching counterexample) of
"The Burns--Matveev (2021) Lorentzian 3-sphere problem has a negative answer" (Dave Goel).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace BurnsMatveev

open scoped Matrix ContDiff

/-- One-sided flat smooth bump `b(v) = exp(-1/v²)` for `v < 0` and `0` for `v ≥ 0`. -/
noncomputable def flatBump (v : ℝ) : ℝ :=
  if v < 0 then Real.exp (-(1 / v ^ 2)) else 0

/-- Concrete collar threshold `T₀ = 2 > 1` for Proposition 1.3. -/
def switchingT0 : ℝ := 2

/-- Concrete box half-width `δ = 1/200` for Proposition 1.3. -/
noncomputable def switchingDelta : ℝ := 1 / 200

/-- Smooth left cutoff `ρ_L(t)`: `1` on `(-∞, -2]` and `0` on `[-1, ∞)`. -/
noncomputable def switchRhoL (t : ℝ) : ℝ :=
  expNegInvGlue (-1 - t) /
    (expNegInvGlue (-1 - t) + expNegInvGlue (t + 2))

/-- Smooth right cutoff `ρ_R(t)`: `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
noncomputable def switchRhoR (t : ℝ) : ℝ :=
  expNegInvGlue (t - 1) /
    (expNegInvGlue (t - 1) + expNegInvGlue (2 - t))

/-- Strictly positive smooth base derivative matching `(2 e^{2t})'` on `t ≤ -2`
and `(1 - 2 e^{-2t})'` on `t ≥ 2`. -/
noncomputable def switchBaseDeriv (t : ℝ) : ℝ :=
  switchRhoL t * (4 * Real.exp (2 * t)) +
  switchRhoR t * (4 * Real.exp (-2 * t)) +
  (1 - switchRhoL t - switchRhoR t) * (1 / 100 : ℝ)

/-- Compactly supported smooth bump on `(-1, 1)`. -/
noncomputable def switchBump (t : ℝ) : ℝ :=
  expNegInvGlue (1 - t ^ 2)

/-- Positive scaling constant matching the integral of `switchTauDeriv` over `[-2, 2]`
to `(1 - 2 e^{-4}) - 2 e^{-4} = 1 - 4 e^{-4}`. -/
noncomputable def switchBumpCoeff : ℝ :=
  ((1 - 4 * Real.exp (-4)) - ∫ t in (-2 : ℝ)..(2 : ℝ), switchBaseDeriv t) /
    (∫ t in (-1 : ℝ)..(1 : ℝ), switchBump t)

/-- Smooth strictly positive derivative of `switchingTau`. -/
noncomputable def switchTauDeriv (t : ℝ) : ℝ :=
  switchBaseDeriv t + switchBumpCoeff * switchBump t

/-- Smooth strictly increasing `τ : ℝ → (0, 1)` with `τ(T) = 2 e^{2T}` for `T ≤ -2`
and `τ(T) = 1 - 2 e^{-2T}` for `T ≥ 2`. -/
noncomputable def switchingTau (T : ℝ) : ℝ :=
  2 * Real.exp (-4) + ∫ t in (-2 : ℝ)..T, switchTauDeriv t

/-- Central slab metric `g₀ = τ dr² - τ(1 - τ) dT² + (1 - τ) ds²` in coordinates `(r, T, s)`. -/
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

/-- 2D Lorentzian switching block metric `h = 2 F dx dy`. -/
noncomputable def switchH (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, switchF x y;
     switchF x y, 0]

/-- 2D switching block endomorphism `B = [[a, F], [F y², a]]`. -/
noncomputable def switchB (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![switchA x y, switchF x y;
     switchF x y * y ^ 2, switchA x y]

/-- Open box `U_e = {|x| < 1, |y| < δ, |w| < 1}` in coordinates `(x, y, w)`. -/
def SwitchingBoxSet : Set (Fin 3 → ℝ) :=
  {p | |p 0| < 1 ∧ |p 1| < switchingDelta ∧ |p 2| < 1}

/-- Subtype of points in `U_e`. -/
abbrev SwitchingBox : Type :=
  {p : Fin 3 → ℝ // p ∈ SwitchingBoxSet}

/-- 3D glued arm metric `g_e = h((B - I)·, ·) ⊕ det(B - I) dw²` in coordinates `(x, y, w)`. -/
noncomputable def switchGe (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  let y := p 1
  !![F ^ 2 * y ^ 2, F * (a - 1), 0;
     F * (a - 1), F ^ 2, 0;
     0, 0, (a - 1) ^ 2 - F ^ 2 * y ^ 2]

/-- 3D glued arm endomorphism `L_e = B ⊕ 1` in coordinates `(x, y, w)`. -/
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

/-- Left collar map `(x, y, w) ↦ (r, T, s) = ((x - log y)/2, (x + log y)/2, w)` for `y > 0`. -/
noncomputable def collarLeft (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(p 0 - Real.log (p 1)) / 2, (p 0 + Real.log (p 1)) / 2, p 2]

/-- Smooth inverse of `collarLeft`: `(r, T, s) ↦ (r + T, exp(T - r), s)`. -/
noncomputable def collarLeftInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 + q 1, Real.exp (q 1 - q 0), q 2]

/-- Right collar map `(x, y, w) ↦ (r, T, s) = (w, -(x + log y)/2, (x - log y)/2)` for `y > 0`. -/
noncomputable def collarRight (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 2, -((p 0 + Real.log (p 1)) / 2), (p 0 - Real.log (p 1)) / 2]

/-- Smooth inverse of `collarRight`: `(r, T, s) ↦ (s - T, exp(-T - s), r)`. -/
noncomputable def collarRightInv (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 2 - q 1, Real.exp (-q 1 - q 2), q 0]

/-- Disjoint union of the three charts `U_- ⊔ M₀ ⊔ U_+`. -/
abbrev SwitchingPreSpace : Type :=
  SwitchingBox ⊕ (Fin 3 → ℝ) ⊕ SwitchingBox

/-- Direct gluing relation on `U_- ⊔ M₀ ⊔ U_+`: identifies `U_- ∩ {y > 0}` with its `collarLeft`
image in `M₀` (`T < -2`) and `U_+ ∩ {y > 0}` with its `collarRight` image in `M₀` (`T > 2`). -/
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

/-- Chart-wise characteristic polynomial `χ(A_x, t)` of the global Benenti tensor `A = L + 2I`
at a point `x ∈ SwitchingManifold`. -/
def switchingIsEigenvalue (x : SwitchingManifold) (c : ℝ) : Prop :=
  (∃ p : SwitchingBox, x = inclLeft p ∧ charPoly3 (switchAeLeft p.1) c = 0) ∨
  (∃ q : Fin 3 → ℝ, x = inclMid q ∧ charPoly3 (switchA0 q) c = 0) ∨
  (∃ p : SwitchingBox, x = inclRight p ∧ charPoly3 (switchAeRight p.1) c = 0)

/-- The simple-spectrum locus `U_sim ⊆ SwitchingManifold` of the global Benenti tensor `A`. -/
def switchingSimpleLocus : Set SwitchingManifold :=
  {x | (∃ p : SwitchingBox, x = inclLeft p ∧ IsSimpleSpectrum3 (switchAeLeft p.1)) ∨
       (∃ q : Fin 3 → ℝ, x = inclMid q ∧ IsSimpleSpectrum3 (switchA0 q)) ∨
       (∃ p : SwitchingBox, x = inclRight p ∧ IsSimpleSpectrum3 (switchAeRight p.1))}

end BurnsMatveev
