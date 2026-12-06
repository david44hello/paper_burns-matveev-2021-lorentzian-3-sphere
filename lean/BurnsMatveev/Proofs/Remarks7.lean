module

/-
The flat left-invariant Lorentzian pair on the Heisenberg group.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.SolCounterexample
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped ContDiff Matrix

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private def heisMetric (d : ℝ) (p : V) : M :=
  !![d, -p 0, 1; -p 0, 1, 0; 1, 0, 0]

private theorem hLor (d : ℝ) (p : V) : IsLorentzian3 (heisMetric d p) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨!![1,0,1; 0,1,0; -(1+d)/2,p 0,(1-d)/2], ?_, ?_⟩
    · simp [Matrix.det_fin_three]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, heisMetric, lorentzDiag3, Matrix.diagonal] <;> ring

private theorem heisInv (d : ℝ) (p : V) :
    (heisMetric d p)⁻¹ = !![0,0,1; 0,1,p 0; 1,p 0,(p 0)^2-d] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [heisMetric, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem fd_coord (p : V) (i : Fin 3) :
    fderiv ℝ (fun q : V => q i) p = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply i p).fderiv

private theorem heisGamma (d : ℝ) (p : V) (k i j : Fin 3) :
    christoffel3 (heisMetric d) p k i j =
      if i = 0 ∧ j = 0 then ![0, -1, -p 0] k else 0 := by
  unfold christoffel3
  rw [heisInv]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_three, partialDeriv3, heisMetric, fd_coord,
      fderiv_fun_neg, Pi.single_apply] <;> ring

private noncomputable def heisLine (p v : V) (s : ℝ) : V :=
  ![p 0 + v 0*s,
    p 1 + v 1*s + (v 0)^2*s^2/2,
    p 2 + v 2*s + p 0*(v 0)^2*s^2/2 + (v 0)^3*s^3/6]

private noncomputable def heisSpeed (p v : V) (s : ℝ) : V :=
  ![v 0, v 1 + (v 0)^2*s, v 2 + p 0*(v 0)^2*s + (v 0)^3*s^2/2]

private theorem line_deriv (p v : V) (i : Fin 3) :
    deriv (fun s => heisLine p v s i) = fun s => heisSpeed p v s i := by
  funext s
  fin_cases i <;>
    simp (disch := fun_prop) [heisLine, heisSpeed, div_eq_mul_inv, deriv_fun_add, deriv_fun_mul,
      deriv_fun_pow] <;> ring

private theorem heis_complete (d : ℝ) : IsGeodesicallyCompleteCoords (heisMetric d) := by
  intro p v
  refine ⟨heisLine p v, ⟨?_, ?_⟩, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [heisLine] <;> fun_prop
  · intro s _ k
    simp only [line_deriv, heisGamma, Fin.sum_univ_three]
    fin_cases k <;>
      simp (disch := fun_prop) [heisSpeed, heisLine, deriv_fun_add, deriv_fun_mul,
        deriv_fun_pow, div_eq_mul_inv] <;> ring
  · funext i
    fin_cases i <;> simp [heisLine]
  · intro k
    rw [line_deriv]
    fin_cases k <;> simp [heisSpeed]

private theorem heis_jac (p : V) :
    Matrix.of (fun i j => partialDeriv3 (fun q => heisDiffeo q i) j p) =
      !![1,0,0; -p 0,1,0; -(p 0)^2/2,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [partialDeriv3, heisDiffeo, fderiv_fun_pow,
      fderiv_fun_sub, fderiv_fun_mul, fd_coord, Pi.single_apply] <;> ring

private theorem heis_left_jac (a b c : ℝ) (p : V) :
    Matrix.of (fun i j => partialDeriv3 (fun q => heisLeftMul a b c q i) j p) =
      !![1,0,0; 0,1,0; 0,a,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [partialDeriv3, heisLeftMul, fderiv_fun_add,
      fderiv_fun_mul, fd_coord, Pi.single_apply]

theorem rem_7_2_heisenberg_nil :
    (∀ p : Fin 3 → ℝ, heisDiffeoInv (heisDiffeo p) = p ∧ heisDiffeo (heisDiffeoInv p) = p) ∧
    (∀ p : Fin 3 → ℝ,
      let J := Matrix.of (fun i j => partialDeriv3 (fun q => heisDiffeo q i) j p)
      Jᵀ * minkG * J = heisG p) ∧
    (∀ a b c : ℝ, ∀ p : Fin 3 → ℝ,
      let J := Matrix.of (fun i j => partialDeriv3 (fun q => heisLeftMul a b c q i) j p)
      Jᵀ * heisG (heisLeftMul a b c p) * J = heisG p ∧
      Jᵀ * heisGbar (heisLeftMul a b c p) * J = heisGbar p) ∧
    (∀ p : Fin 3 → ℝ, IsLorentzian3 (heisG p) ∧ IsLorentzian3 (heisGbar p)) ∧
    (¬ ∃ c : ℝ, ∀ p : Fin 3 → ℝ, heisGbar p = c • heisG p) ∧
    IsAffinelyEquivCoords heisG heisGbar Set.univ ∧
    IsGeodesicallyCompleteCoords heisG ∧ IsGeodesicallyCompleteCoords heisGbar := by
  refine ⟨?_, ?_, ?_, fun p => ⟨hLor 0 p, hLor 1 p⟩, ?_, ?_, heis_complete 0, heis_complete 1⟩
  · intro p
    constructor <;> ext i <;> fin_cases i <;> simp [heisDiffeo, heisDiffeoInv]
  · intro p
    dsimp only
    rw [heis_jac]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [heisG, minkG, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · intro a b c p
    dsimp only
    rw [heis_left_jac]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [heisLeftMul, heisG, heisGbar, Matrix.mul_apply, Fin.sum_univ_three]
  · rintro ⟨c, h⟩
    have he := congrArg (fun G : M => G 0 0) (h 0)
    simp [heisG, heisGbar] at he
  · intro p _ k i j
    exact (heisGamma 1 p k i j).trans (heisGamma 0 p k i j).symm

end BurnsMatveev.Proofs
