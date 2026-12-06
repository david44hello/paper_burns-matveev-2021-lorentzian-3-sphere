module

/-
The smooth increasing profile connecting the two exponential collars.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.NoncompactSwitching
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped ContDiff
open MeasureTheory Set intervalIntegral

private theorem rhoL_eq (t : ℝ) : switchRhoL t = Real.smoothTransition (-1 - t) := by
  simp only [switchRhoL, Real.smoothTransition]
  rw [show 1 - (-1 - t) = t + 2 by ring]

private theorem rhoR_eq (t : ℝ) : switchRhoR t = Real.smoothTransition (t - 1) := by
  simp only [switchRhoR, Real.smoothTransition]
  rw [show 1 - (t - 1) = 2 - t by ring]

private theorem rhoL_zero {t : ℝ} (h : -1 ≤ t) : switchRhoL t = 0 :=
  (rhoL_eq _).trans (Real.smoothTransition.zero_of_nonpos (by linarith))

private theorem rhoR_zero {t : ℝ} (h : t ≤ 1) : switchRhoR t = 0 :=
  (rhoR_eq _).trans (Real.smoothTransition.zero_of_nonpos (by linarith))

private theorem baseSmooth : ContDiff ℝ ∞ switchBaseDeriv := by
  unfold switchBaseDeriv
  simp only [rhoL_eq, rhoR_eq]
  fun_prop

private theorem bumpSmooth : ContDiff ℝ ∞ switchBump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem tauDerivSmooth : ContDiff ℝ ∞ switchTauDeriv :=
  baseSmooth.add (contDiff_const.mul bumpSmooth)

private theorem base_pos (t : ℝ) : 0 < switchBaseDeriv t := by
  have blend {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      0 < r * a + (1 - r) * (1 / 100 : ℝ) := by
    rcases eq_or_lt_of_le hr with h | h
    · simp [← h]
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (by positivity)
  rcases le_total t 0 with ht | ht
  · simp only [switchBaseDeriv, rhoR_zero (by linarith : t ≤ 1), rhoL_eq, zero_mul, add_zero, sub_zero]
    exact blend (by positivity) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · simp only [switchBaseDeriv, rhoL_zero (by linarith : -1 ≤ t), rhoR_eq, zero_mul, zero_add, sub_zero]
    exact blend (by positivity) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private theorem bumpInt_pos : 0 < ∫ t in (-1 : ℝ)..1, switchBump t := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (bumpSmooth.continuous.intervalIntegrable _ _)
  · intro t ht
    apply expNegInvGlue.pos_of_pos
    nlinarith [ht.1, ht.2, mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  · norm_num

private theorem exp_integral (k a b : ℝ) (hk : k ≠ 0) :
    (∫ t in a..b, 4 * Real.exp (k*t)) = (4/k) * Real.exp (k*b) - (4/k) * Real.exp (k*a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (4/k) * Real.exp (k*t))
  · intro t _
    convert (((hasDerivAt_id t).const_mul k).exp.const_mul (4/k)) using 1
    all_goals dsimp
    field_simp
  · apply Continuous.intervalIntegrable
    fun_prop

private theorem baseInt_bound :
    (∫ t in (-2 : ℝ)..2, switchBaseDeriv t) < 1 - 4 * Real.exp (-4) := by
  let I (a b : ℝ) := ∫ t in a..b, switchBaseDeriv t
  have addI (a b c : ℝ) : I a b + I b c = I a c :=
    intervalIntegral.integral_add_adjacent_intervals
      (baseSmooth.continuous.intervalIntegrable _ _) (baseSmooth.continuous.intervalIntegrable _ _)
  have envelope {a b k : ℝ} (hab : a ≤ b) (hk : k ≠ 0)
      (h : ∀ t ∈ Icc a b, switchBaseDeriv t ≤ 4 * Real.exp (k*t) + 1/100) :
      I a b ≤ (4/k) * Real.exp (k*b) - (4/k) * Real.exp (k*a) + (b-a)/100 := by
    have hcont : Continuous (fun t : ℝ => 4 * Real.exp (k*t)) := by fun_prop
    have hb := intervalIntegral.integral_mono_on (μ := volume) hab
      (baseSmooth.continuous.intervalIntegrable _ _) ((hcont.add continuous_const).intervalIntegrable _ _) h
    simp only [Pi.add_apply] at hb
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      exp_integral _ _ _ hk, intervalIntegral.integral_const] at hb
    simpa [I, smul_eq_mul, div_eq_mul_inv] using hb
  have hL := envelope (a := -2) (b := -1) (k := 2) (by norm_num) (by norm_num) (by
    intro t ht
    simp only [switchBaseDeriv, rhoR_zero (show t ≤ 1 by linarith [ht.2]), rhoL_eq,
      zero_mul, add_zero, sub_zero]
    have h := Real.smoothTransition.le_one (-1 - t)
    have h' := Real.smoothTransition.nonneg (-1 - t)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (2*t)).le])
  have hR := envelope (a := 1) (b := 2) (k := -2) (by norm_num) (by norm_num) (by
    intro t ht
    simp only [switchBaseDeriv, rhoL_zero (show -1 ≤ t by linarith [ht.1]), rhoR_eq,
      zero_mul, zero_add, sub_zero]
    have h := Real.smoothTransition.le_one (t - 1)
    have h' := Real.smoothTransition.nonneg (t - 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (-2*t)).le])
  have hM : I (-1) 1 = 2/100 := by
    unfold I
    calc
      _ = ∫ _t in (-1 : ℝ)..1, (1/100 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
        intro t ht
        simp [switchBaseDeriv, rhoL_zero ht.1, rhoR_zero ht.2]
      _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]
  have he : Real.exp (-2) < 1/5 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 2) (by norm_num : (0:ℝ) < 5)]
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  norm_num at hL hR
  change I (-2) 2 < _
  linarith [addI (-2) (-1) 1, addI (-2) 1 2]


private theorem bump_off {t : ℝ} (h : t ≤ -1 ∨ 1 ≤ t) : switchBump t = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  rcases h with hl | hr
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show t + 1 ≤ 0 by linarith) (show t - 1 ≤ 0 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ t + 1 by linarith) (show 0 ≤ t - 1 by linarith)]

private theorem tauDeriv_pos (t : ℝ) : 0 < switchTauDeriv t :=
  add_pos_of_pos_of_nonneg (base_pos t)
    (mul_nonneg (div_pos (sub_pos.mpr baseInt_bound) bumpInt_pos).le (expNegInvGlue.nonneg _))

private theorem tau_hasDeriv (t : ℝ) : HasDerivAt switchingTau (switchTauDeriv t) t := by
  apply HasDerivAt.const_add (2 * Real.exp (-4))
  have hc := tauDerivSmooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem tau_at_two : switchingTau 2 = 1 - 2 * Real.exp (-4) := by
  let B (a b : ℝ) := ∫ t in a..b, switchBump t
  have addB (a b c : ℝ) : B a b + B b c = B a c :=
    intervalIntegral.integral_add_adjacent_intervals
      (bumpSmooth.continuous.intervalIntegrable _ _) (bumpSmooth.continuous.intervalIntegrable _ _)
  have off (a b : ℝ) (hab : a ≤ b) (hh : b ≤ -1 ∨ 1 ≤ a) : B a b = 0 := by
    change (∫ t in a..b, switchBump t) = 0
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro t ht
        exact bump_off (hh.imp (fun h => ht.2.trans h) (fun h => h.trans ht.1))
      _ = _ := by simp
  have same : B (-2) 2 = B (-1) 1 := by
    linarith [addB (-2) (-1) 1, addB (-2) 1 2,
      off (-2) (-1) (by norm_num) (Or.inl (by norm_num)), off 1 2 (by norm_num) (Or.inr le_rfl)]
  unfold switchingTau switchTauDeriv
  rw [intervalIntegral.integral_add (baseSmooth.continuous.intervalIntegrable _ _)
    ((bumpSmooth.continuous.const_mul switchBumpCoeff).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  change 2 * _ + ((∫ t in (-2 : ℝ)..2, switchBaseDeriv t) + switchBumpCoeff * B (-2) 2) = _
  rw [same]
  dsimp [B, switchBumpCoeff]
  rw [div_mul_cancel₀ _ bumpInt_pos.ne']
  ring

private theorem tau_left {T : ℝ} (hT : T ≤ -2) : switchingTau T = 2 * Real.exp (2*T) := by
  have eqInt : (∫ t in (-2 : ℝ)..T, switchTauDeriv t) = ∫ t in (-2 : ℝ)..T, 4 * Real.exp (2*t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hT]
    intro t ht
    have hl : switchRhoL t = 1 := (rhoL_eq _).trans (Real.smoothTransition.one_of_one_le (by linarith [ht.2]))
    simp [switchTauDeriv, switchBaseDeriv, hl, rhoR_zero (show t ≤ 1 by linarith [ht.2]),
      bump_off (Or.inl (show t ≤ -1 by linarith [ht.2]))]
  rw [switchingTau, eqInt, exp_integral _ _ _ (by norm_num)]
  norm_num

private theorem tau_right {T : ℝ} (hT : 2 ≤ T) : switchingTau T = 1 - 2 * Real.exp (-2*T) := by
  have eqInt : (∫ t in (2 : ℝ)..T, switchTauDeriv t) = ∫ t in (2 : ℝ)..T, 4 * Real.exp (-2*t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    have hr : switchRhoR t = 1 := (rhoR_eq _).trans (Real.smoothTransition.one_of_one_le (by linarith [ht.1]))
    simp [switchTauDeriv, switchBaseDeriv, hr, rhoL_zero (show -1 ≤ t by linarith [ht.1]),
      bump_off (Or.inr (show 1 ≤ t by linarith [ht.1]))]
  have hs := intervalIntegral.integral_add_adjacent_intervals
      (tauDerivSmooth.continuous.intervalIntegrable (-2 : ℝ) 2)
      (tauDerivSmooth.continuous.intervalIntegrable 2 T) (μ := volume)
  rw [eqInt, exp_integral _ _ _ (by norm_num)] at hs
  have h2 := tau_at_two
  unfold switchingTau at h2 ⊢
  norm_num at hs
  rw [neg_mul]
  linarith

theorem prop_1_3_tau_properties :
    ContDiff ℝ ∞ switchingTau ∧
    (∀ T : ℝ, 0 < deriv switchingTau T) ∧
    (∀ T : ℝ, 0 < switchingTau T ∧ switchingTau T < 1) ∧
    (∀ T : ℝ, T ≤ -switchingT0 → switchingTau T = 2 * Real.exp (2*T)) ∧
    (∀ T : ℝ, switchingT0 ≤ T → switchingTau T = 1 - 2 * Real.exp (-2*T)) := by
  have hder : deriv switchingTau = switchTauDeriv := funext fun x => (tau_hasDeriv x).deriv
  have hpos (x : ℝ) : 0 < deriv switchingTau x := hder ▸ tauDeriv_pos x
  have hmono := (strictMono_of_deriv_pos hpos).monotone
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (tau_hasDeriv x).differentiableAt, hder ▸ tauDerivSmooth⟩,
    hpos, ?_, fun _ => tau_left, fun _ => tau_right⟩
  intro T
  constructor
  · apply lt_of_lt_of_le _ (hmono (min_le_right (-2) T))
    rw [tau_left (min_le_left _ _)]
    positivity
  · apply lt_of_le_of_lt (hmono (le_max_right 2 T))
    rw [tau_right (le_max_left _ _)]
    linarith [Real.exp_pos (-2 * max 2 T)]

end BurnsMatveev.Proofs
