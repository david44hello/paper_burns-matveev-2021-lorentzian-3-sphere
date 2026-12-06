module

/-
Transition maps and pullbacks for the switching construction.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.SwitchingProfile
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped ContDiff Matrix

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private theorem coord_deriv (i : Fin 3) (p : V) :
    fderiv ℝ (fun q : V => q i) p = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply i p).fderiv

private noncomputable def jac (f : V → V) (p : V) : M :=
  Matrix.of (fun i j => partialDeriv3 (fun q => f q i) j p)

private noncomputable def leftJac (y : ℝ) : M :=
  !![1/2, -(1/y)/2, 0; 1/2, (1/y)/2, 0; 0, 0, 1]

private noncomputable def rightJac (y : ℝ) : M :=
  !![0, 0, 1; -1/2, -(1/y)/2, 0; 1/2, -(1/y)/2, 0]

private theorem collar_jac (p : V) (hy : 0 < p 1) :
    jac collarLeft p = leftJac (p 1) ∧ jac collarRight p = rightJac (p 1) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp (disch := first | exact hy.ne' | fun_prop (disch := exact hy.ne'))
      [jac, partialDeriv3, collarLeft, collarRight, leftJac, rightJac, div_eq_mul_inv,
       fderiv_mul_const, fderiv_fun_sub, fderiv_fun_add, fderiv_fun_neg, fderiv.log,
       coord_deriv, ContinuousLinearMap.proj_apply, Pi.single_apply] <;> ring

private theorem collar_profiles (p : V) (hp : p ∈ SwitchingBoxSet) (hy : 0 < p 1) :
    switchingTau ((collarLeft p) 1) = 2 * Real.exp (p 0) * p 1 ∧
    switchingTau ((collarRight p) 1) = 1 - 2 * Real.exp (p 0) * p 1 := by
  obtain ⟨hx, hw, _⟩ := hp
  have h5 : Real.exp 5 < 200 := by
    have e : Real.exp 1 < 11/4 := by linarith [Real.exp_one_lt_d9]
    have he5 : Real.exp (5:ℝ) = Real.exp 1 ^ 5 := by simp
    rw [he5]
    calc
      _ ≤ ((11/4 : ℝ)^5) := by gcongr
      _ < 200 := by norm_num
  have hlog : Real.log (p 1) < -5 := by
    apply (Real.log_lt_iff_lt_exp hy).mpr
    rw [Real.exp_neg]
    apply lt_trans ((le_abs_self _).trans_lt hw)
    change (1:ℝ)/200 < _
    rw [one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr h5
  have hT : (p 0 + Real.log (p 1)) / 2 ≤ -2 := by linarith [(abs_lt.mp hx).2]
  change switchingTau ((p 0 + Real.log (p 1)) / 2) = _ ∧
    switchingTau (-((p 0 + Real.log (p 1)) / 2)) = _
  rw [prop_1_3_tau_properties.2.2.2.1 _ hT,
    prop_1_3_tau_properties.2.2.2.2 _ (show (2:ℝ) ≤ -((p 0 + Real.log (p 1))/2) by linarith)]
  rw [show 2 * ((p 0 + Real.log (p 1))/2) = p 0 + Real.log (p 1) by ring,
    show -2 * -((p 0 + Real.log (p 1))/2) = p 0 + Real.log (p 1) by ring,
    Real.exp_add, Real.exp_log hy]
  constructor <;> ring

private theorem pullback_dual (J G H A B : M) (hJ : J.det ≠ 0)
    (hg : Jᵀ * G * J = H) (hA : J⁻¹ * A * J = B) :
    Jᵀ * metricFromBenenti G A * J = metricFromBenenti H B := by
  subst H B
  have hJu := isUnit_iff_ne_zero.mpr hJ
  have hd : (J⁻¹ * A * J).det = A.det := by
    simp only [Matrix.det_mul]
    rw [mul_right_comm, J.det_nonsing_inv_mul_det hJu, one_mul]
  unfold metricFromBenenti
  rw [hd]
  simp only [Matrix.mul_inv_rev, J.nonsing_inv_nonsing_inv hJu,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, J.mul_nonsing_inv_cancel_left _ hJu]

private theorem conjugate_shift (J L B : M) (hJ : J.det ≠ 0) (hL : J⁻¹ * L * J = B) :
    J⁻¹ * (L + (2:ℝ) • 1) * J = B + (2:ℝ) • 1 := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    J.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hJ), hL]


private theorem collar_tensors (p : V) (hp : p ∈ SwitchingBoxSet) (hy : 0 < p 1) :
    let JL := leftJac (p 1)
    let JR := rightJac (p 1)
    JL.det ≠ 0 ∧ JR.det ≠ 0 ∧
    JLᵀ * switchG0 (collarLeft p) * JL = switchGe p ∧
    JL⁻¹ * switchL0 (collarLeft p) * JL = switchLe p ∧
    JRᵀ * switchG0 (collarRight p) * JR = switchGe p ∧
    JR⁻¹ * switchL0 (collarRight p) * JR = switchLeRight p := by
  obtain ⟨hL, hR⟩ := collar_profiles p hp hy
  have hF : switchF (p 0) (p 1) = Real.exp (p 0) := by
    simp [switchF, flatBump, not_lt.mpr (mul_nonneg hy.le (Real.exp_pos _).le)]
  have ha : switchA (p 0) (p 1) = p 1 * Real.exp (p 0) := by
    simp [switchA, flatBump, not_lt.mpr (mul_nonneg hy.le (Real.exp_pos _).le)]
  have hdetL : (leftJac (p 1)).det ≠ 0 := by
    simp [leftJac, Matrix.det_fin_three]
    field_simp [hy.ne']
    norm_num
  have hdetR : (rightJac (p 1)).det ≠ 0 := by
    simp [rightJac, Matrix.det_fin_three]
    field_simp [hy.ne']
    norm_num
  have conj (J L B : M) (hj : J.det ≠ 0) (h : L * J = J * B) : J⁻¹ * L * J = B := by
    rw [Matrix.mul_assoc, h, J.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr hj)]
  refine ⟨hdetL, hdetR, ?_, conj _ _ _ hdetL ?_, ?_, conj _ _ _ hdetR ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, leftJac, rightJac, switchG0, switchL0,
      switchGe, switchLeRight, switchLe, hL, hR, hF, ha, Matrix.diagonal, Matrix.one_apply] <;>
    field_simp [hy.ne'] <;> ring

theorem prop_1_3_collar_pullbacks :
    ContDiffOn ℝ ∞ collarLeft {p | 0 < p 1} ∧
    ContDiffOn ℝ ∞ collarRight {p | 0 < p 1} ∧
    ContDiff ℝ ∞ collarLeftInv ∧
    ContDiff ℝ ∞ collarRightInv ∧
    (∀ p ∈ SwitchingBoxSet, 0 < p 1 →
      let JL := Matrix.of (fun i j => partialDeriv3 (fun q => collarLeft q i) j p)
      let JR := Matrix.of (fun i j => partialDeriv3 (fun q => collarRight q i) j p)
      collarLeftInv (collarLeft p) = p ∧ collarRightInv (collarRight p) = p ∧
      JL.det ≠ 0 ∧ JR.det ≠ 0 ∧
      JLᵀ * switchG0 (collarLeft p) * JL = switchGe p ∧
      JL⁻¹ * switchL0 (collarLeft p) * JL = switchLe p ∧
      JLᵀ * switchGbar0 (collarLeft p) * JL = switchGbarLeft p ∧
      JRᵀ * switchG0 (collarRight p) * JR = switchGe p ∧
      JR⁻¹ * switchL0 (collarRight p) * JR = switchLeRight p ∧
      JRᵀ * switchGbar0 (collarRight p) * JR = switchGbarRight p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simp [collarLeft] <;> fun_prop (disch := intro x hx; exact hx.ne')
  · apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simp [collarRight] <;> fun_prop (disch := intro x hx; exact hx.ne')
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [collarLeftInv] <;> fun_prop
  · apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [collarRightInv] <;> fun_prop
  · intro p hp hy
    dsimp only
    obtain ⟨hJL,hJR⟩ := collar_jac p hy
    unfold jac at hJL hJR
    rw [hJL, hJR]
    obtain ⟨hdL, hdR, hgL, hLL, hgR, hLR⟩ := collar_tensors p hp hy
    refine ⟨?_, ?_, hdL, hdR, hgL, hLL,
      pullback_dual _ _ _ _ _ hdL hgL (conjugate_shift _ _ _ hdL hLL),
      hgR, hLR, pullback_dual _ _ _ _ _ hdR hgR (conjugate_shift _ _ _ hdR hLR)⟩ <;>
      funext i <;> fin_cases i <;>
      simp [collarLeft, collarLeftInv, collarRight, collarRightInv] <;>
      ring_nf <;> simp [Real.exp_log hy]

end BurnsMatveev.Proofs
