module

/-
BurnsMatveev/Proofs/SwitchingSharpness.lean — proof of `prop_1_3_noncompact_sharpness`
(compactness is essential in Theorem 1.1: smooth non-proportional projectively equivalent
Lorentzian pair on the Hausdorff, noncompact, simply connected `SwitchingManifold`, with
exact three-chamber decomposition, constant-eigenvalue sets `{3}`, `{2, 3}`, `{2}`, and zero
smooth global common Killing fields).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.NoncompactSwitching
public import BurnsMatveev.Proofs.Prop13Noncompact
public import BurnsMatveev.Proofs.SwitchingProfile
public import BurnsMatveev.Proofs.SwitchingArmEquation
public import BurnsMatveev.Proofs.SwitchingCollars
public import BurnsMatveev.Proofs.SwitchingTopology
public import BurnsMatveev.Proofs.SwitchingProjective
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff
open Set Filter Topology

/-! ### Part 1: Characteristic polynomials, spectrum, and strict monotonicity -/

private lemma charPoly3_switchA0 (q : Fin 3 → ℝ) (t : ℝ) :
    charPoly3 (switchA0 q) t = (2 - t) * (switchingTau (q 1) + 2 - t) * (3 - t) := by
  unfold charPoly3 switchA0 switchL0
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero, sub_zero]
  change (0 + 2 - t) * (switchingTau (q 1) + 2 - t) * (1 + 2 - t) - 0 * (1 + 2 - t) = _
  ring

private lemma charPoly3_switchAeLeft (p : Fin 3 → ℝ) (t : ℝ) :
    charPoly3 (switchAeLeft p) t =
      (2 + 2 * p 1 * Real.exp (p 0) - t) *
      (2 - p 1 * Real.exp (-(p 0)) * flatBump (p 1 * Real.exp (-(p 0))) - t) *
      (3 - t) := by
  unfold charPoly3 switchAeLeft switchLe
  rw [Matrix.det_fin_three]
  simp
  have h1 := switchLamPlus_eq (p 0) (p 1)
  have h2 := switchLamMinus_eq (p 0) (p 1)
  have hprod : (switchA (p 0) (p 1) + 2 - t) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 =
      (2 + (switchA (p 0) (p 1) + switchF (p 0) (p 1) * p 1) - t) *
      (2 + (switchA (p 0) (p 1) - switchF (p 0) (p 1) * p 1) - t) := by ring
  rw [h1, h2] at hprod
  linarith [show (switchA (p 0) (p 1) + 2 - t) * ((switchA (p 0) (p 1) + 2 - t) * (1 + 2 - t)) -
      switchF (p 0) (p 1) * (switchF (p 0) (p 1) * p 1 ^ 2 * (1 + 2 - t)) =
      ((switchA (p 0) (p 1) + 2 - t) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) * (3 - t) by ring,
    congr_arg (· * (3 - t)) hprod]

private lemma charPoly3_switchAeRight (p : Fin 3 → ℝ) (t : ℝ) :
    charPoly3 (switchAeRight p) t =
      (2 - t) *
      (3 - 2 * p 1 * Real.exp (p 0) - t) *
      (3 + p 1 * Real.exp (-(p 0)) * flatBump (p 1 * Real.exp (-(p 0))) - t) := by
  unfold charPoly3 switchAeRight switchLeRight switchLe
  rw [Matrix.det_fin_three]
  simp
  have h1 := switchLamPlus_eq (p 0) (p 1)
  have h2 := switchLamMinus_eq (p 0) (p 1)
  have hprod : (3 - switchA (p 0) (p 1) - t) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 =
      (3 - (switchA (p 0) (p 1) + switchF (p 0) (p 1) * p 1) - t) *
      (3 - (switchA (p 0) (p 1) - switchF (p 0) (p 1) * p 1) - t) := by ring
  rw [h1, h2] at hprod
  have hpoly : (1 - switchA (p 0) (p 1) + 2 - t) * (1 - switchA (p 0) (p 1) + 2 - t) * (2 - t) -
      switchF (p 0) (p 1) * (switchF (p 0) (p 1) * p 1 ^ 2) * (2 - t) =
      (2 - t) * ((3 - switchA (p 0) (p 1) - t) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) := by ring
  rw [hpoly, hprod]; ring

private lemma not_simple_of_double_root {L : Matrix (Fin 3) (Fin 3) ℝ} {c d : ℝ}
    (h : ∀ t : ℝ, charPoly3 L t = (c - t) ^ 2 * (d - t)) :
    ¬ IsSimpleSpectrum3 L := by
  rintro ⟨l₁, l₂, l₃, h12, h23, hf⟩
  have hroot : ∀ r, (r = l₁ ∨ r = l₂ ∨ r = l₃) → r = c ∨ r = d := by
    intro r hr
    have h0 : charPoly3 L r = 0 := by
      rw [hf r]; rcases hr with rfl | rfl | rfl <;> ring
    rw [h r] at h0
    rcases mul_eq_zero.mp h0 with hsq | hd
    · left; have := sq_eq_zero_iff.mp hsq; linarith
    · right; linarith
  rcases hroot l₁ (Or.inl rfl) with rfl | rfl <;>
  rcases hroot l₂ (Or.inr (Or.inl rfl)) with h2 | h2 <;>
  rcases hroot l₃ (Or.inr (Or.inr rfl)) with h3 | h3 <;>
  linarith

private lemma neg_mul_flatBump_strictAnti {v₁ v₂ : ℝ} (hv₁ : v₁ < v₂) (hv₂ : v₂ < 0) :
    -v₂ * flatBump v₂ < -v₁ * flatBump v₁ := by
  unfold flatBump
  rw [ite_eq_left_iff.mpr fun h => absurd (lt_trans hv₁ hv₂) h,
    ite_eq_left_iff.mpr fun h => absurd hv₂ h]
  have h1 : 0 < -v₂ := by linarith
  have h2 : -v₂ < -v₁ := by linarith
  have hsq : v₂ ^ 2 < v₁ ^ 2 := by nlinarith
  have hinv : 1 / v₁ ^ 2 < 1 / v₂ ^ 2 := one_div_lt_one_div_of_lt (sq_pos_of_neg hv₂) hsq
  have hexp : Real.exp (-(1 / v₂ ^ 2)) < Real.exp (-(1 / v₁ ^ 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(1 / v₂ ^ 2)) := Real.exp_pos _
  nlinarith

private lemma isOpen_switchingBoxSet' : IsOpen SwitchingBoxSet := by
  unfold SwitchingBoxSet
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const

/-! ### Part 2: Smoothness, non-proportionality, Lorentzian/Benenti/spectrum, and projective equivalence -/

private lemma switching_metrics_props :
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
    IsProjectivelyEquivCoords switchGe switchGbarRight SwitchingBoxSet := by
  have hτ_cd := prop_1_3_tau_properties.1
  have hτ_rng := prop_1_3_tau_properties.2.2.1
  have hb_cd : ContDiff ℝ ∞ flatBump := prop_1_3_flatBump_smooth
  have hF_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchF (q 0) (q 1)) := by
    unfold switchF; fun_prop
  have ha_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchA (q 0) (q 1)) := by
    unfold switchA; fun_prop
  have hτ1_cd : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => switchingTau (p 1)) :=
    hτ_cd.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of all 5 metrics
    intro i j
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [switchG0, Matrix.diagonal] <;> fun_prop
    · have hfn : (fun p : Fin 3 → ℝ => switchGbar0 p i j) =
          fun p => Matrix.diagonal ![switchingTau (p 1) / (12 * (switchingTau (p 1) + 2)),
            -(switchingTau (p 1) * (1 - switchingTau (p 1))) / (6 * (switchingTau (p 1) + 2) ^ 2),
            (1 - switchingTau (p 1)) / (18 * (switchingTau (p 1) + 2))] i j := by
        funext p; rw [switchGbar0_eq]
      rw [hfn]
      have hne : ∀ p : Fin 3 → ℝ, switchingTau (p 1) + 2 ≠ 0 := fun p => by
        linarith [(hτ_rng (p 1)).1]
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte]
      · change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ =>
            switchingTau (p 1) / (12 * (switchingTau (p 1) + 2)))
        exact hτ1_cd.div (contDiff_const.mul (hτ1_cd.add contDiff_const))
          (fun p => mul_ne_zero (by norm_num) (hne p))
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ =>
            -(switchingTau (p 1) * (1 - switchingTau (p 1))) / (6 * (switchingTau (p 1) + 2) ^ 2))
        exact (hτ1_cd.mul (contDiff_const.sub hτ1_cd)).neg.div
          (contDiff_const.mul ((hτ1_cd.add contDiff_const).pow 2))
          (fun p => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hne p)))
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
      · change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ =>
            (1 - switchingTau (p 1)) / (18 * (switchingTau (p 1) + 2)))
        exact (contDiff_const.sub hτ1_cd).div (contDiff_const.mul (hτ1_cd.add contDiff_const))
          (fun p => mul_ne_zero (by norm_num) (hne p))
    · fin_cases i <;> fin_cases j <;> simp [switchGe]
      all_goals exact (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
    · have hdL_cd : ContDiffOn ℝ ∞ (fun p : Fin 3 → ℝ =>
          (switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) SwitchingBoxSet :=
        (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
      have hdL_ne : ∀ p ∈ SwitchingBoxSet,
          (switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 ≠ 0 :=
        fun p hp => (switchDL_pos hp).ne'
      fin_cases i <;> fin_cases j
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 /
              ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (hdL_cd.pow 2)
            (fun p hp => pow_ne_zero 2 (hdL_ne p hp)))
          (fun p hp => by rw [switchGbarLeft_eq hp]; rfl)
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            (switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (switchA (p 0) (p 1) + 2) -
              switchF (p 0) (p 1) ^ 3 * p 1 ^ 2) /
              (3 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul (hdL_cd.pow 2))
            (fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hdL_ne p hp))))
          (fun p hp => by rw [switchGbarLeft_eq hp]; rfl)
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarLeft_eq hp]; rfl
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            (switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (switchA (p 0) (p 1) + 2) -
              switchF (p 0) (p 1) ^ 3 * p 1 ^ 2) /
              (3 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul (hdL_cd.pow 2))
            (fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hdL_ne p hp))))
          (fun p hp => by rw [switchGbarLeft_eq hp]; rfl)
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            switchF (p 0) (p 1) ^ 2 /
              ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (hdL_cd.pow 2)
            (fun p hp => pow_ne_zero 2 (hdL_ne p hp)))
          (fun p hp => by rw [switchGbarLeft_eq hp]; rfl)
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarLeft_eq hp]; rfl
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarLeft_eq hp]; rfl
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarLeft_eq hp]; rfl
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            ((switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) /
              (9 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2)))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul hdL_cd)
            (fun p hp => mul_ne_zero (by norm_num) (hdL_ne p hp)))
          (fun p hp => by rw [switchGbarLeft_eq hp]; rfl)
    · have hdR_cd : ContDiffOn ℝ ∞ (fun p : Fin 3 → ℝ =>
          (3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) SwitchingBoxSet :=
        (by fun_prop : ContDiff ℝ ∞ _).contDiffOn
      have hdR_ne : ∀ p ∈ SwitchingBoxSet,
          (3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 ≠ 0 :=
        fun p hp => (switchDR_pos hp).ne'
      fin_cases i <;> fin_cases j
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 /
              ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (hdR_cd.pow 2)
            (fun p hp => pow_ne_zero 2 (hdR_ne p hp)))
          (fun p hp => by rw [switchGbarRight_eq hp]; rfl)
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            (switchF (p 0) (p 1) ^ 3 * p 1 ^ 2 +
              switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (3 - switchA (p 0) (p 1))) /
              (2 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul (hdR_cd.pow 2))
            (fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hdR_ne p hp))))
          (fun p hp => by rw [switchGbarRight_eq hp]; rfl)
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarRight_eq hp]; rfl
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            (switchF (p 0) (p 1) ^ 3 * p 1 ^ 2 +
              switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (3 - switchA (p 0) (p 1))) /
              (2 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul (hdR_cd.pow 2))
            (fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hdR_ne p hp))))
          (fun p hp => by rw [switchGbarRight_eq hp]; rfl)
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            switchF (p 0) (p 1) ^ 2 /
              ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (hdR_cd.pow 2)
            (fun p hp => pow_ne_zero 2 (hdR_ne p hp)))
          (fun p hp => by rw [switchGbarRight_eq hp]; rfl)
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarRight_eq hp]; rfl
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarRight_eq hp]; rfl
      · exact contDiffOn_const.congr fun p hp => by rw [switchGbarRight_eq hp]; rfl
      · refine ContDiffOn.congr (f := fun p : Fin 3 → ℝ =>
            ((switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) /
              (4 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2)))
          ((by fun_prop : ContDiff ℝ ∞ _).contDiffOn.div (contDiffOn_const.mul hdR_cd)
            (fun p hp => mul_ne_zero (by norm_num) (hdR_ne p hp)))
          (fun p hp => by rw [switchGbarRight_eq hp]; rfl)
  · -- Non-proportionality on M₀
    rintro ⟨c, hc⟩
    have h00 := congr_fun (congr_fun (hc 0) 0) 0
    have h22 := congr_fun (congr_fun (hc 0) 2) 2
    rw [switchGbar0_eq] at h00 h22
    simp [switchG0, Matrix.diagonal] at h00 h22
    have hτ := hτ_rng 0
    have h1 : c = 1 / (12 * (switchingTau 0 + 2)) := by
      have : switchingTau 0 ≠ 0 := hτ.1.ne'
      field_simp [this, (by linarith [hτ.1] : switchingTau 0 + 2 ≠ 0)] at h00 ⊢
      linarith
    have h2 : c = 1 / (18 * (switchingTau 0 + 2)) := by
      have : 1 - switchingTau 0 ≠ 0 := (sub_pos.mpr hτ.2).ne'
      field_simp [this, (by linarith [hτ.1] : switchingTau 0 + 2 ≠ 0)] at h22 ⊢
      linarith
    have hτ2 : 0 < switchingTau 0 + 2 := by linarith [hτ.1]
    have hlt : 1 / (18 * (switchingTau 0 + 2)) < 1 / (12 * (switchingTau 0 + 2)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  · -- Pointwise Lorentzian, Benenti, real spectrum on M₀
    intro p
    have hτ := hτ_rng (p 1)
    have hτ0 : 0 < switchingTau (p 1) := hτ.1
    have hτ1 : 0 < 1 - switchingTau (p 1) := sub_pos.mpr hτ.2
    have hτ2 : 0 < switchingTau (p 1) + 2 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact isLorentzian3_diag_pmp (switchingTau (p 1)) (switchingTau (p 1) * (1 - switchingTau (p 1)))
        (1 - switchingTau (p 1)) hτ0 (mul_pos hτ0 hτ1) hτ1
    · rw [switchGbar0_eq]
      have heq : Matrix.diagonal ![switchingTau (p 1) / (12 * (switchingTau (p 1) + 2)),
          -(switchingTau (p 1) * (1 - switchingTau (p 1))) / (6 * (switchingTau (p 1) + 2) ^ 2),
          (1 - switchingTau (p 1)) / (18 * (switchingTau (p 1) + 2))] =
          Matrix.diagonal ![switchingTau (p 1) / (12 * (switchingTau (p 1) + 2)),
            -(switchingTau (p 1) * (1 - switchingTau (p 1)) / (6 * (switchingTau (p 1) + 2) ^ 2)),
            (1 - switchingTau (p 1)) / (18 * (switchingTau (p 1) + 2))] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, neg_div]
      rw [heq]
      exact isLorentzian3_diag_pmp _ _ _ (div_pos hτ0 (by positivity))
        (div_pos (mul_pos hτ0 hτ1) (by positivity)) (div_pos hτ1 (by positivity))
    · have hg0_det : (switchG0 p).det ≠ 0 := by
        unfold switchG0
        rw [Matrix.det_diagonal, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        exact mul_ne_zero (mul_ne_zero hτ0.ne' (neg_ne_zero.mpr (mul_pos hτ0 hτ1).ne')) hτ1.ne'
      exact benentiTensor_metricFromBenenti (switchG0 p) (switchA0 p) hg0_det (switchA0_det_pos p)
    · exact ⟨2, switchingTau (p 1) + 2, 3, by linarith [hτ.1], by linarith [hτ.2],
        fun t => charPoly3_switchA0 p t⟩
  · -- Pointwise Lorentzian, Benenti, real spectrum on SwitchingBoxSet
    intro p hp
    have hF := switchF_bounds (y := p 1) hp.1
    have hF_pos : 0 < switchF (p 0) (p 1) := by linarith [hF.1]
    have hD := switchD_pos hp
    have hdL := switchDL_pos hp
    have hdR := switchDR_pos hp
    have hg_det : (switchGe p).det ≠ 0 := by
      rw [switchGe_det]
      exact neg_ne_zero.mpr (mul_pos (sq_pos_of_pos hF_pos) (sq_pos_of_pos hD)).ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isLorentzian3_block _ _ _ _ (sq_pos_of_pos hF_pos)
        (by nlinarith [sq_pos_of_pos hF_pos, hD]) hD
    · rw [switchGbarLeft_eq hp]
      apply isLorentzian3_block
      · positivity
      · have hcalc :
            switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 / ((switchA (p 0) (p 1) + 2) ^ 2 -
              switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2 *
            (switchF (p 0) (p 1) ^ 2 / ((switchA (p 0) (p 1) + 2) ^ 2 -
              switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2) -
            ((switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (switchA (p 0) (p 1) + 2) -
              switchF (p 0) (p 1) ^ 3 * p 1 ^ 2) /
              (3 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)) ^ 2 =
            -(switchF (p 0) (p 1) ^ 2 *
              ((switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2)) /
              (9 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 3) := by
          field_simp [hdL.ne']; ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos hF_pos) hD))
          (by positivity)
      · positivity
    · rw [switchGbarRight_eq hp]
      apply isLorentzian3_block
      · positivity
      · have hcalc :
            switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 / ((3 - switchA (p 0) (p 1)) ^ 2 -
              switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2 *
            (switchF (p 0) (p 1) ^ 2 / ((3 - switchA (p 0) (p 1)) ^ 2 -
              switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2) -
            ((switchF (p 0) (p 1) ^ 3 * p 1 ^ 2 +
              switchF (p 0) (p 1) * (switchA (p 0) (p 1) - 1) * (3 - switchA (p 0) (p 1))) /
              (2 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 2)) ^ 2 =
            -(switchF (p 0) (p 1) ^ 2 *
              ((switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2)) /
              (4 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2) ^ 3) := by
          field_simp [hdR.ne']; ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos hF_pos) hD))
          (by positivity)
      · positivity
    · exact benentiTensor_metricFromBenenti (switchGe p) (switchAeLeft p) hg_det
        (by rw [switchAeLeft_det]; linarith)
    · exact benentiTensor_metricFromBenenti (switchGe p) (switchAeRight p) hg_det
        (by rw [switchAeRight_det]; linarith)
    · let e1 := 2 + 2 * p 1 * Real.exp (p 0)
      let e2 := 2 - p 1 * Real.exp (-(p 0)) * flatBump (p 1 * Real.exp (-(p 0)))
      have he1 := abs_lt.mp (switchLamPlus_abs_lt hp.1 hp.2.1)
      have he2 := abs_lt.mp (switchLamMinus_abs_lt hp.1 hp.2.1)
      refine ⟨min e1 e2, max e1 e2, 3, min_le_max, max_le (by linarith) (by linarith), fun t => ?_⟩
      rw [charPoly3_switchAeLeft]
      rcases le_total e1 e2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
    · let e1 := 3 - 2 * p 1 * Real.exp (p 0)
      let e2 := 3 + p 1 * Real.exp (-(p 0)) * flatBump (p 1 * Real.exp (-(p 0)))
      have he1 := abs_lt.mp (switchLamPlus_abs_lt hp.1 hp.2.1)
      have he2 := abs_lt.mp (switchLamMinus_abs_lt hp.1 hp.2.1)
      refine ⟨2, min e1 e2, max e1 e2, le_min (by linarith) (by linarith), min_le_max, fun t => ?_⟩
      rw [charPoly3_switchAeRight]
      rcases le_total e1 e2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]; ring
  · -- Projective equivalence on M₀
    exact sinjukov_implies_projectivelyEquiv switchG0 switchA0 Set.univ isOpen_univ
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchG0, Matrix.diagonal]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchA0, switchL0, Matrix.diagonal]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [switchG0, Matrix.diagonal])
      (fun x _ => by
        unfold switchG0; rw [Matrix.det_diagonal, Fin.prod_univ_three]
        have hτ := hτ_rng (x 1)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        exact mul_ne_zero (mul_ne_zero hτ.1.ne' (neg_ne_zero.mpr (mul_pos hτ.1 (sub_pos.mpr hτ.2)).ne'))
          (sub_pos.mpr hτ.2).ne')
      (fun x _ => switchA0_det_pos x)
      (fun x _ => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [switchG0, switchA0, switchL0, Matrix.diagonal, Matrix.mul_apply])
      (satisfiesSinjukov_add_two_one switchG0 switchL0 Set.univ
        (fun x _ i j => by
          fin_cases i <;> fin_cases j <;> simp [switchL0, Matrix.diagonal]
          all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
        prop_1_3_sinjukov_verified.1)
  · -- Projective equivalence on U_-
    exact sinjukov_implies_projectivelyEquiv switchGe switchAeLeft SwitchingBoxSet isOpen_switchingBoxSet'
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchGe]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchAeLeft, switchLe]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [switchGe])
      (fun x hx => by
        rw [switchGe_det]
        have hF := switchF_bounds (y := x 1) hx.1
        exact neg_ne_zero.mpr (mul_pos (sq_pos_of_pos (by linarith [hF.1]))
          (sq_pos_of_pos (switchD_pos hx))).ne')
      (fun x hx => by rw [switchAeLeft_det]; linarith [switchDL_pos hx])
      (fun x _ => by
        rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [switchGe, switchAeLeft, switchLe, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_three] <;> ring)
      (satisfiesSinjukov_add_two_one switchGe switchLe SwitchingBoxSet
        (fun x _ i j => by
          fin_cases i <;> fin_cases j <;> simp [switchLe]
          all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
        prop_1_3_sinjukov_verified.2.1)
  · -- Projective equivalence on U_+
    exact sinjukov_implies_projectivelyEquiv switchGe switchAeRight SwitchingBoxSet isOpen_switchingBoxSet'
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchGe]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ i j => by
        fin_cases i <;> fin_cases j <;> simp [switchAeRight, switchLeRight, switchLe]
        all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
      (fun x _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [switchGe])
      (fun x hx => by
        rw [switchGe_det]
        have hF := switchF_bounds (y := x 1) hx.1
        exact neg_ne_zero.mpr (mul_pos (sq_pos_of_pos (by linarith [hF.1]))
          (sq_pos_of_pos (switchD_pos hx))).ne')
      (fun x hx => by rw [switchAeRight_det]; linarith [switchDR_pos hx])
      (fun x _ => by
        rw [Matrix.IsSymm]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [switchGe, switchAeRight, switchLeRight, switchLe, Matrix.mul_apply, Matrix.vecMul,
            dotProduct, Fin.sum_univ_three] <;> ring)
      (satisfiesSinjukov_add_two_one switchGe switchLeRight SwitchingBoxSet
        (fun x _ i j => by
          fin_cases i <;> fin_cases j <;> simp [switchLeRight, switchLe]
          all_goals exact (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) x)
        prop_1_3_sinjukov_verified.2.2.1)

/-! ### Part 3: Chambers and constant-eigenvalue sets -/

private lemma switching_chambers_props :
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
    (¬ ∃ c : ℝ, ∀ x : SwitchingManifold, switchingIsEigenvalue x c) := by
  have hτ_dpos := prop_1_3_tau_properties.2.1
  have hτ_rng := prop_1_3_tau_properties.2.2.1
  have hchL_eq : switchingChamberLeft = inclLeft '' {p : SwitchingBox | p.1 1 < 0} := by
    ext x; simp [switchingChamberLeft, eq_comm]
  have hchR_eq : switchingChamberRight = inclRight '' {p : SwitchingBox | p.1 1 < 0} := by
    ext x; simp [switchingChamberRight, eq_comm]
  have hbox_neg_conn : IsConnected {p : SwitchingBox | p.1 1 < 0} := by
    let S : Set (Fin 3 → ℝ) := {p | |p 0| < 1 ∧ -switchingDelta < p 1 ∧ p 1 < 0 ∧ |p 2| < 1}
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      have hconv_lt : ∀ u v : ℝ, |u| < 1 → |v| < 1 → |a * u + b * v| < 1 := by
        intro u v hu hv
        have htri := abs_add_le (a * u) (b * v)
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
        have hlt : a * |u| + b * |v| < a * 1 + b * 1 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · rcases eq_or_lt_of_le hb with rfl | hb'
            · have ha1 : a = 1 := by linarith
              subst ha1; linarith
            · nlinarith
        linarith
      refine ⟨hconv_lt (x 0) (y 0) hx.1 hy.1, ?_, ?_, hconv_lt (x 2) (y 2) hx.2.2.2 hy.2.2.2⟩
      · show -switchingDelta < a * x 1 + b * y 1
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.2.1]
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith [hx.2.1]
          · have h1 : a * (-switchingDelta) < a * x 1 := mul_lt_mul_of_pos_left hx.2.1 ha'
            have h2 : b * (-switchingDelta) < b * y 1 := mul_lt_mul_of_pos_left hy.2.1 hb'
            have h3 : a * (-switchingDelta) + b * (-switchingDelta) = -switchingDelta := by
              rw [← add_mul, hab, one_mul]
            linarith
      · show a * x 1 + b * y 1 < 0
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.2.2.1]
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith [hx.2.2.1]
          · have h1 : a * x 1 < 0 := mul_neg_of_pos_of_neg ha' hx.2.2.1
            have h2 : b * y 1 < 0 := mul_neg_of_pos_of_neg hb' hy.2.2.1
            linarith
    have hS_ne : S.Nonempty := ⟨![0, -(switchingDelta / 2), 0], by
      refine ⟨by norm_num, ?_, ?_, by norm_num⟩ <;> (unfold switchingDelta; norm_num)⟩
    have hS_conn : IsConnected S := hS_conv.isConnected hS_ne
    have hsub : ∀ p ∈ S, p ∈ SwitchingBoxSet := fun p hp => by
      refine ⟨hp.1, abs_lt.mpr ⟨hp.2.1, lt_trans hp.2.2.1 (by unfold switchingDelta; norm_num)⟩,
        hp.2.2.2⟩
    let φ : {p // p ∈ S} → SwitchingBox := fun p => ⟨p.1, hsub p.1 p.2⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
    have hrange : Set.range φ = {p : SwitchingBox | p.1 1 < 0} := by
      ext p
      simp only [Set.mem_range, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨q, hq⟩, rfl⟩; exact hq.2.2.1
      · intro hp
        refine ⟨⟨p.1, ⟨p.2.1, (abs_lt.mp p.2.2.1).1, hp, p.2.2.2⟩⟩, Subtype.ext rfl⟩
    rw [← hrange]
    have : ConnectedSpace {p // p ∈ S} := isConnected_iff_connectedSpace.mp hS_conn
    exact isConnected_range hφ_cont
  have hchL_eigs : {c : ℝ | ∀ x ∈ switchingChamberLeft, switchingIsEigenvalue x c} = {3} := by
    ext c
    simp only [mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      have hp1_mem : (![0, -(1 / 400 : ℝ), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        unfold SwitchingBoxSet switchingDelta; norm_num
      have hp2_mem : (![0, -(1 / 800 : ℝ), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        unfold SwitchingBoxSet switchingDelta; norm_num
      let p1 : SwitchingBox := ⟨![0, -(1 / 400 : ℝ), 0], hp1_mem⟩
      let p2 : SwitchingBox := ⟨![0, -(1 / 800 : ℝ), 0], hp2_mem⟩
      have hroot : ∀ p : SwitchingBox, p.1 1 < 0 → charPoly3 (switchAeLeft p.1) c = 0 := by
        intro p hp
        rcases hc (inclLeft p) ⟨p, hp, rfl⟩ with ⟨p', heq, hcp⟩ | ⟨q, heq, _⟩ | ⟨p', heq, _⟩
        · have := inclLeft_injective heq; subst this; exact hcp
        · obtain ⟨hy, _⟩ := (inclLeft_eq_inclMid_iff p q).mp heq; linarith
        · exact absurd heq (inclLeft_ne_inclRight p p')
      have h1 := hroot p1 (by norm_num [p1])
      have h2 := hroot p2 (by norm_num [p2])
      rw [charPoly3_switchAeLeft] at h1 h2
      simp only [p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero,
        Real.exp_zero, mul_one] at h1 h2
      have hfb1 : 0 < flatBump (-(1 / 400 : ℝ)) := flatBump_pos_of_neg (by norm_num)
      have hfb2 : 0 < flatBump (-(1 / 800 : ℝ)) := flatBump_pos_of_neg (by norm_num)
      have hanti := neg_mul_flatBump_strictAnti (v₁ := -(1 / 400 : ℝ)) (v₂ := -(1 / 800 : ℝ))
        (by norm_num) (by norm_num)
      rcases mul_eq_zero.mp h1 with h1a | h1b
      · rcases mul_eq_zero.mp h1a with h1l | h1r
        · rcases mul_eq_zero.mp h2 with h2a | h2b
          · rcases mul_eq_zero.mp h2a with h2l | h2r
            · linarith
            · nlinarith
          · linarith
        · rcases mul_eq_zero.mp h2 with h2a | h2b
          · rcases mul_eq_zero.mp h2a with h2l | h2r
            · nlinarith
            · linarith
          · linarith
      · linarith
    · rintro rfl x ⟨p, _, rfl⟩
      refine Or.inl ⟨p, rfl, ?_⟩
      rw [charPoly3_switchAeLeft]; ring
  have hchR_eigs : {c : ℝ | ∀ x ∈ switchingChamberRight, switchingIsEigenvalue x c} = {2} := by
    ext c
    simp only [mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hc
      have hp1_mem : (![0, -(1 / 400 : ℝ), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        unfold SwitchingBoxSet switchingDelta; norm_num
      have hp2_mem : (![0, -(1 / 800 : ℝ), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        unfold SwitchingBoxSet switchingDelta; norm_num
      let p1 : SwitchingBox := ⟨![0, -(1 / 400 : ℝ), 0], hp1_mem⟩
      let p2 : SwitchingBox := ⟨![0, -(1 / 800 : ℝ), 0], hp2_mem⟩
      have hroot : ∀ p : SwitchingBox, p.1 1 < 0 → charPoly3 (switchAeRight p.1) c = 0 := by
        intro p hp
        rcases hc (inclRight p) ⟨p, hp, rfl⟩ with ⟨p', heq, _⟩ | ⟨q, heq, _⟩ | ⟨p', heq, hcp⟩
        · exact absurd heq.symm (inclLeft_ne_inclRight p' p)
        · obtain ⟨hy, _⟩ := (inclRight_eq_inclMid_iff p q).mp heq; linarith
        · have := inclRight_injective heq; subst this; exact hcp
      have h1 := hroot p1 (by norm_num [p1])
      have h2 := hroot p2 (by norm_num [p2])
      rw [charPoly3_switchAeRight] at h1 h2
      simp only [p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero,
        Real.exp_zero, mul_one] at h1 h2
      have hfb1 : 0 < flatBump (-(1 / 400 : ℝ)) := flatBump_pos_of_neg (by norm_num)
      have hfb2 : 0 < flatBump (-(1 / 800 : ℝ)) := flatBump_pos_of_neg (by norm_num)
      have hanti := neg_mul_flatBump_strictAnti (v₁ := -(1 / 400 : ℝ)) (v₂ := -(1 / 800 : ℝ))
        (by norm_num) (by norm_num)
      rcases mul_eq_zero.mp h1 with h1a | h1b
      · rcases mul_eq_zero.mp h1a with h1l | h1r
        · linarith
        · rcases mul_eq_zero.mp h2 with h2a | h2b
          · rcases mul_eq_zero.mp h2a with h2l | h2r
            · linarith
            · linarith
          · nlinarith
      · rcases mul_eq_zero.mp h2 with h2a | h2b
        · rcases mul_eq_zero.mp h2a with h2l | h2r
          · linarith
          · nlinarith
        · linarith
    · rintro rfl x ⟨p, _, rfl⟩
      refine Or.inr (Or.inr ⟨p, rfl, ?_⟩)
      rw [charPoly3_switchAeRight]; ring
  refine ⟨?_, ?_, ?_, hchL_eigs, ?_, hchR_eigs, ?_⟩
  · ext x
    simp only [switchingSimpleLocus, switchingChamberLeft, switchingChamberMid, switchingChamberRight,
      mem_union, mem_range, mem_ofPred_eq]
    constructor
    · rintro (⟨p, rfl, hsim⟩ | ⟨q, rfl, _⟩ | ⟨p, rfl, hsim⟩)
      · rcases lt_trichotomy (p.1 1) 0 with hy | hy | hy
        · exact Or.inl (Or.inl ⟨p, hy, rfl⟩)
        · exfalso
          apply not_simple_of_double_root (c := 2) (d := 3) _ hsim
          intro t; rw [charPoly3_switchAeLeft, hy]; ring
        · exact Or.inl (Or.inr ⟨collarLeft p.1,
            ((inclLeft_eq_inclMid_iff p (collarLeft p.1)).mpr ⟨hy, rfl⟩).symm⟩)
      · exact Or.inl (Or.inr ⟨q, rfl⟩)
      · rcases lt_trichotomy (p.1 1) 0 with hy | hy | hy
        · exact Or.inr ⟨p, hy, rfl⟩
        · exfalso
          apply not_simple_of_double_root (c := 3) (d := 2) _ hsim
          intro t; rw [charPoly3_switchAeRight, hy]; ring
        · exact Or.inl (Or.inr ⟨collarRight p.1,
            ((inclRight_eq_inclMid_iff p (collarRight p.1)).mpr ⟨hy, rfl⟩).symm⟩)
    · rintro ((⟨p, hy, rfl⟩ | ⟨q, rfl⟩) | ⟨p, hy, rfl⟩)
      · refine Or.inl ⟨p, rfl, ?_⟩
        have hfb : 0 < flatBump (p.1 1 * Real.exp (-(p.1 0))) :=
          flatBump_pos_of_neg (mul_neg_of_neg_of_pos hy (Real.exp_pos _))
        have he1 : 2 + 2 * p.1 1 * Real.exp (p.1 0) < 2 := by
          have : p.1 1 * Real.exp (p.1 0) < 0 := mul_neg_of_neg_of_pos hy (Real.exp_pos _)
          linarith
        have he2_lo : 2 < 2 - p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) := by
          have : p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy (Real.exp_pos _)) hfb
          linarith
        have he2_hi : 2 - p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) < 3 := by
          have := (abs_lt.mp (switchLamMinus_abs_lt p.2.1 p.2.2.1)).2
          linarith
        exact ⟨2 + 2 * p.1 1 * Real.exp (p.1 0),
          2 - p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))), 3,
          lt_trans he1 he2_lo, he2_hi, fun t => charPoly3_switchAeLeft p.1 t⟩
      · refine Or.inr (Or.inl ⟨q, rfl, ?_⟩)
        have hτ := hτ_rng (q 1)
        exact ⟨2, switchingTau (q 1) + 2, 3, by linarith [hτ.1], by linarith [hτ.2],
          fun t => charPoly3_switchA0 q t⟩
      · refine Or.inr (Or.inr ⟨p, rfl, ?_⟩)
        have hfb : 0 < flatBump (p.1 1 * Real.exp (-(p.1 0))) :=
          flatBump_pos_of_neg (mul_neg_of_neg_of_pos hy (Real.exp_pos _))
        have he1 : 3 < 3 - 2 * p.1 1 * Real.exp (p.1 0) := by
          have : p.1 1 * Real.exp (p.1 0) < 0 := mul_neg_of_neg_of_pos hy (Real.exp_pos _)
          linarith
        have he2_hi : 3 + p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) < 3 := by
          have : p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy (Real.exp_pos _)) hfb
          linarith
        have he2_lo : 2 < 3 + p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))) := by
          have := (abs_lt.mp (switchLamMinus_abs_lt p.2.1 p.2.2.1)).2
          linarith
        exact ⟨2, 3 + p.1 1 * Real.exp (-(p.1 0)) * flatBump (p.1 1 * Real.exp (-(p.1 0))),
          3 - 2 * p.1 1 * Real.exp (p.1 0), he2_lo, lt_trans he2_hi he1, fun t => by
            rw [charPoly3_switchAeRight]; ring⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨p, hy, rfl⟩ ⟨q, heq⟩
      obtain ⟨hy_pos, _⟩ := (inclLeft_eq_inclMid_iff p q).mp heq.symm
      linarith
    · rw [Set.disjoint_left]
      rintro x ⟨p, _, rfl⟩ ⟨p', _, heq⟩
      exact inclLeft_ne_inclRight p p' heq
    · rw [Set.disjoint_left]
      rintro x ⟨q, rfl⟩ ⟨p, hy, heq⟩
      obtain ⟨hy_pos, _⟩ := (inclRight_eq_inclMid_iff p q).mp heq.symm
      linarith
  · have hopen_neg : IsOpen {p : SwitchingBox | p.1 1 < 0} :=
      isOpen_lt ((continuous_apply 1).comp continuous_subtype_val) continuous_const
    refine ⟨?_, ?_, isOpenEmbedding_inclMid.isOpen_range,
      isConnected_range isOpenEmbedding_inclMid.continuous, ?_, ?_⟩
    · rw [hchL_eq]; exact isOpenEmbedding_inclLeft.isOpenMap _ hopen_neg
    · rw [hchL_eq]; exact hbox_neg_conn.image inclLeft isOpenEmbedding_inclLeft.continuous.continuousOn
    · rw [hchR_eq]; exact isOpenEmbedding_inclRight.isOpenMap _ hopen_neg
    · rw [hchR_eq]; exact hbox_neg_conn.image inclRight isOpenEmbedding_inclRight.continuous.continuousOn
  · ext c
    simp only [mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hc
      have hroot : ∀ T : ℝ, charPoly3 (switchA0 ![0, T, 0]) c = 0 := by
        intro T
        have hT0 : ∀ p : SwitchingBox, inclMid ![0, T, 0] = inclLeft p →
            charPoly3 (switchAeLeft p.1) c = charPoly3 (switchA0 ![0, T, 0]) c := by
          intro p heq
          obtain ⟨hy, hq⟩ := (inclLeft_eq_inclMid_iff p ![0, T, 0]).mp heq.symm
          have hT_le : T ≤ -switchingT0 := by
            have h1 := collarLeft_T_lt p.2 hy
            have h2 : T = collarLeft p.1 1 := congr_fun hq 1
            unfold switchingT0; linarith
          have hτ_eq := prop_1_3_tau_properties.2.2.2.1 T hT_le
          have hexp : 2 * Real.exp (2 * T) = 2 * p.1 1 * Real.exp (p.1 0) := by
            have h2 : 2 * T = p.1 0 + Real.log (p.1 1) := by
              have := congr_fun hq 1; simp [collarLeft] at this; linarith
            rw [h2, Real.exp_add, Real.exp_log hy]; ring
          rw [charPoly3_switchAeLeft, charPoly3_switchA0]
          have hT_eval : (![0, T, 0] : Fin 3 → ℝ) 1 = T := rfl
          rw [hT_eval, hτ_eq, hexp,
            flatBump_eq_zero_of_nonneg (mul_nonneg hy.le (Real.exp_pos _).le)]
          ring
        have hT1 : ∀ p : SwitchingBox, inclMid ![0, T, 0] = inclRight p →
            charPoly3 (switchAeRight p.1) c = charPoly3 (switchA0 ![0, T, 0]) c := by
          intro p heq
          obtain ⟨hy, hq⟩ := (inclRight_eq_inclMid_iff p ![0, T, 0]).mp heq.symm
          have hT_ge : switchingT0 ≤ T := by
            have h1 := collarRight_T_gt p.2 hy
            have h2 : T = collarRight p.1 1 := congr_fun hq 1
            unfold switchingT0; linarith
          have hτ_eq := prop_1_3_tau_properties.2.2.2.2 T hT_ge
          have hexp : 2 * Real.exp (-2 * T) = 2 * p.1 1 * Real.exp (p.1 0) := by
            have h2 : -2 * T = p.1 0 + Real.log (p.1 1) := by
              have := congr_fun hq 1; simp [collarRight] at this; linarith
            rw [h2, Real.exp_add, Real.exp_log hy]; ring
          rw [charPoly3_switchAeRight, charPoly3_switchA0]
          have hT_eval : (![0, T, 0] : Fin 3 → ℝ) 1 = T := rfl
          rw [hT_eval, hτ_eq, hexp,
            flatBump_eq_zero_of_nonneg (mul_nonneg hy.le (Real.exp_pos _).le)]
          ring
        rcases hc (inclMid ![0, T, 0]) ⟨![0, T, 0], rfl⟩ with ⟨p, heq, hcp⟩ | ⟨q, heq, hcp⟩ | ⟨p, heq, hcp⟩
        · rwa [hT0 p heq] at hcp
        · have := inclMid_injective heq; subst this; exact hcp
        · rwa [hT1 p heq] at hcp
      have h0 := hroot 0
      have h1 := hroot 1
      rw [charPoly3_switchA0] at h0 h1
      have h0_eval : (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
      have h1_eval : (![(0 : ℝ), 1, 0] : Fin 3 → ℝ) 1 = 1 := rfl
      rw [h0_eval] at h0
      rw [h1_eval] at h1
      have hτ01 : switchingTau 0 < switchingTau 1 := (strictMono_of_deriv_pos hτ_dpos) zero_lt_one
      rcases mul_eq_zero.mp h0 with h0a | h0b
      · rcases mul_eq_zero.mp h0a with h0l | h0r
        · left; linarith
        · rcases mul_eq_zero.mp h1 with h1a | h1b
          · rcases mul_eq_zero.mp h1a with h1l | h1r
            · left; linarith
            · linarith
          · right; linarith
      · right; linarith
    · rintro (rfl | rfl) x ⟨q, rfl⟩
      · refine Or.inr (Or.inl ⟨q, rfl, ?_⟩); rw [charPoly3_switchA0]; ring
      · refine Or.inr (Or.inl ⟨q, rfl, ?_⟩); rw [charPoly3_switchA0]; ring
  · rintro ⟨c, hc⟩
    have hcL : c ∈ {c : ℝ | ∀ x ∈ switchingChamberLeft, switchingIsEigenvalue x c} :=
      fun x _ => hc x
    have hcR : c ∈ {c : ℝ | ∀ x ∈ switchingChamberRight, switchingIsEigenvalue x c} :=
      fun x _ => hc x
    rw [hchL_eigs] at hcL
    rw [hchR_eigs] at hcR
    have h1 : c = 3 := hcL
    have h2 : c = 2 := hcR
    linarith

/-! ### Part 4: Zero smooth global common Killing fields -/

private lemma hasDerivAt_line0' (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, u, v] : Fin 3 → ℝ)) (Pi.single 0 1) t := by
  have hfun : (fun s : ℝ => (![s, u, v] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (0 : Fin 3) (1 : ℝ) + ![0, u, v] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 3) (1 : ℝ))).add_const ![0, u, v]

private lemma hasDerivAt_line1' (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![t, s, v] : Fin 3 → ℝ)) (Pi.single 1 1) u := by
  have hfun : (fun s : ℝ => (![t, s, v] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (1 : Fin 3) (1 : ℝ) + ![t, 0, v] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id u).smul_const (Pi.single (1 : Fin 3) (1 : ℝ))).add_const ![t, 0, v]

private lemma hasDerivAt_line2' (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![t, u, s] : Fin 3 → ℝ)) (Pi.single 2 1) v := by
  have hfun : (fun s : ℝ => (![t, u, s] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (2 : Fin 3) (1 : ℝ) + ![t, u, 0] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id v).smul_const (Pi.single (2 : Fin 3) (1 : ℝ))).add_const ![t, u, 0]

private lemma hasDerivAt_comp_line0' (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![s, u, v]) (partialDeriv3 f 0 ![t, u, v]) t :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line0' t u v)

private lemma hasDerivAt_comp_line1' (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![t, s, v]) (partialDeriv3 f 1 ![t, u, v]) u :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_line1' t u v)

private lemma hasDerivAt_comp_line2' (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![t, u, s]) (partialDeriv3 f 2 ![t, u, v]) v :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_line2' t u v)

private lemma fderiv_comp_apply {f : ℝ → ℝ} {f' : ℝ} {k : Fin 3} {p : Fin 3 → ℝ}
    (hf : HasDerivAt f f' (p k)) :
    fderiv ℝ (fun y : Fin 3 → ℝ => f (y k)) p = f' • ContinuousLinearMap.proj (R := ℝ) k :=
  (hf.comp_hasFDerivAt p (hasFDerivAt_apply k p)).fderiv

private lemma killing_mid_const (X₀ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX₀ : ContDiff ℝ ∞ X₀)
    (hK0 : IsKillingFieldCoords switchG0 X₀ Set.univ)
    (hKb0 : IsKillingFieldCoords switchGbar0 X₀ Set.univ) :
    ∃ cr cs : ℝ, ∀ q : Fin 3 → ℝ, X₀ q = ![cr, 0, cs] := by
  have hτ_cd := prop_1_3_tau_properties.1
  have hτ_dpos := prop_1_3_tau_properties.2.1
  have hτ_rng := prop_1_3_tau_properties.2.2.1
  have hτ_diff : Differentiable ℝ switchingTau := hτ_cd.differentiable (by decide)
  have hdiffX : Differentiable ℝ X₀ := hX₀.differentiable (by decide)
  have hdiffXc : ∀ k : Fin 3, Differentiable ℝ (fun y : Fin 3 → ℝ => X₀ y k) :=
    fun k y => (differentiableAt_pi.mp (hdiffX y)) k
  have hpd_g0 : ∀ (q : Fin 3 → ℝ) (m i j : Fin 3),
      partialDeriv3 (fun y => switchG0 y i j) m q =
        if m = 1 then
          Matrix.diagonal ![deriv switchingTau (q 1),
            -(deriv switchingTau (q 1) * (1 - 2 * switchingTau (q 1))),
            -(deriv switchingTau (q 1))] i j
        else 0 := by
    intro q m i j
    have hcomp : fderiv ℝ (fun y : Fin 3 → ℝ => switchingTau (y 1)) q =
        deriv switchingTau (q 1) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) :=
      fderiv_comp_apply (hτ_diff (q 1)).hasDerivAt
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      (simp (disch := fun_prop) [switchG0, partialDeriv3, Matrix.diagonal, hcomp,
        fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_neg, Pi.single_apply, smul_eq_mul]; try ring)
  have hpd_gb0_00 : ∀ (q : Fin 3 → ℝ) (m : Fin 3),
      partialDeriv3 (fun y => switchGbar0 y 0 0) m q =
        if m = 1 then
          deriv switchingTau (q 1) / (6 * (switchingTau (q 1) + 2) ^ 2)
        else 0 := by
    intro q m
    have hfun : (fun y : Fin 3 → ℝ => switchGbar0 y 0 0) =
        fun y => switchingTau (y 1) / (12 * (switchingTau (y 1) + 2)) := by
      funext y; rw [switchGbar0_eq]; simp [Matrix.diagonal]
    rw [hfun]
    have hτ2 : switchingTau (q 1) + 2 ≠ 0 := by linarith [(hτ_rng (q 1)).1]
    have h1d : HasDerivAt (fun t => switchingTau t / (12 * (switchingTau t + 2)))
        (deriv switchingTau (q 1) / (6 * (switchingTau (q 1) + 2) ^ 2)) (q 1) := by
      have ha := (hτ_diff (q 1)).hasDerivAt
      have hb : HasDerivAt (fun t => 12 * (switchingTau t + 2)) (12 * deriv switchingTau (q 1)) (q 1) :=
        (ha.add_const 2).const_mul 12
      have hq := ha.fun_div hb (by positivity)
      convert hq using 1
      field_simp [hτ2]; ring
    have hf := fderiv_comp_apply (k := (1 : Fin 3)) (p := q) h1d
    unfold partialDeriv3
    rw [hf]
    fin_cases m <;> simp
  have hX1_zero : ∀ q : Fin 3 → ℝ, X₀ q 1 = 0 := by
    intro q
    have h1 := hK0 q (Set.mem_univ q) 0 0
    have h2 := hKb0 q (Set.mem_univ q) 0 0
    simp only [Fin.sum_univ_three] at h1 h2
    rw [hpd_g0 q 0 0 0, hpd_g0 q 1 0 0, hpd_g0 q 2 0 0] at h1
    rw [hpd_gb0_00 q 0, hpd_gb0_00 q 1, hpd_gb0_00 q 2, switchGbar0_eq] at h2
    simp [switchG0, Matrix.diagonal] at h1 h2
    have hτ0 : 0 < switchingTau (q 1) := (hτ_rng (q 1)).1
    have hτ2 : 0 < switchingTau (q 1) + 2 := by linarith
    have hdpos : 0 < deriv switchingTau (q 1) := hτ_dpos (q 1)
    have h2' : X₀ q 1 * deriv switchingTau (q 1) * 2 +
        2 * switchingTau (q 1) * (switchingTau (q 1) + 2) *
          partialDeriv3 (fun y => X₀ y 0) 0 q = 0 := by
      field_simp [hτ2.ne'] at h2
      linarith
    have h1' : (switchingTau (q 1) + 2) *
        (X₀ q 1 * deriv switchingTau (q 1) +
          2 * switchingTau (q 1) * partialDeriv3 (fun y => X₀ y 0) 0 q) = 0 := by
      have : X₀ q 1 * deriv switchingTau (q 1) +
          2 * switchingTau (q 1) * partialDeriv3 (fun y => X₀ y 0) 0 q = 0 := by linarith
      rw [this, mul_zero]
    have hcomb : X₀ q 1 * (deriv switchingTau (q 1) * switchingTau (q 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hcomb).resolve_right (mul_pos hdpos hτ0).ne'
  have hX1_pd : ∀ (j : Fin 3) (q : Fin 3 → ℝ), partialDeriv3 (fun y => X₀ y 1) j q = 0 := by
    intro j q
    have hfn : (fun y : Fin 3 → ℝ => X₀ y 1) = fun _ => (0 : ℝ) := funext hX1_zero
    simp [partialDeriv3, hfn]
  have hred : ∀ (q : Fin 3 → ℝ) (i j : Fin 3),
      (switchG0 q 0 j * partialDeriv3 (fun y => X₀ y 0) i q +
       switchG0 q 2 j * partialDeriv3 (fun y => X₀ y 2) i q) +
      (switchG0 q i 0 * partialDeriv3 (fun y => X₀ y 0) j q +
       switchG0 q i 2 * partialDeriv3 (fun y => X₀ y 2) j q) = 0 := by
    intro q i j
    have h := hK0 q (Set.mem_univ q) i j
    simp only [Fin.sum_univ_three] at h
    rw [hpd_g0 q 0 i j, hpd_g0 q 2 i j, hX1_zero q, hX1_pd i q, hX1_pd j q] at h
    simp at h
    linarith
  have hd00 : ∀ q, partialDeriv3 (fun y => X₀ y 0) 0 q = 0 := fun q => by
    have h := hred q 0 0; simp [switchG0, Matrix.diagonal] at h
    exact h.resolve_left (hτ_rng (q 1)).1.ne'
  have hd22 : ∀ q, partialDeriv3 (fun y => X₀ y 2) 2 q = 0 := fun q => by
    have h := hred q 2 2; simp [switchG0, Matrix.diagonal] at h
    exact h.resolve_left (sub_pos.mpr (hτ_rng (q 1)).2).ne'
  have hd01 : ∀ q, partialDeriv3 (fun y => X₀ y 0) 1 q = 0 := fun q => by
    have h := hred q 1 0; simp [switchG0, Matrix.diagonal] at h
    exact h.resolve_left (hτ_rng (q 1)).1.ne'
  have hd21 : ∀ q, partialDeriv3 (fun y => X₀ y 2) 1 q = 0 := fun q => by
    have h := hred q 1 2; simp [switchG0, Matrix.diagonal] at h
    exact h.resolve_left (sub_pos.mpr (hτ_rng (q 1)).2).ne'
  have h02 : ∀ q, switchingTau (q 1) * partialDeriv3 (fun y => X₀ y 0) 2 q +
      (1 - switchingTau (q 1)) * partialDeriv3 (fun y => X₀ y 2) 0 q = 0 := fun q => by
    have h := hred q 0 2; simp [switchG0, Matrix.diagonal] at h; linarith
  have hX0_r : ∀ r T s, X₀ ![r, T, s] 0 = X₀ ![0, T, s] 0 := fun r T s =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![u, T, s] 0)
      (fun u => (hasDerivAt_comp_line0' (fun y => X₀ y 0) (hdiffXc 0) u T s).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line0' (fun y => X₀ y 0) (hdiffXc 0) u T s).deriv]
        exact hd00 ![u, T, s]) r 0
  have hX0_T : ∀ r T s, X₀ ![r, T, s] 0 = X₀ ![r, 0, s] 0 := fun r T s =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![r, u, s] 0)
      (fun u => (hasDerivAt_comp_line1' (fun y => X₀ y 0) (hdiffXc 0) r u s).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line1' (fun y => X₀ y 0) (hdiffXc 0) r u s).deriv]
        exact hd01 ![r, u, s]) T 0
  have hX2_T : ∀ r T s, X₀ ![r, T, s] 2 = X₀ ![r, 0, s] 2 := fun r T s =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![r, u, s] 2)
      (fun u => (hasDerivAt_comp_line1' (fun y => X₀ y 2) (hdiffXc 2) r u s).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line1' (fun y => X₀ y 2) (hdiffXc 2) r u s).deriv]
        exact hd21 ![r, u, s]) T 0
  have hX2_s : ∀ r T s, X₀ ![r, T, s] 2 = X₀ ![r, T, 0] 2 := fun r T s =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![r, T, u] 2)
      (fun u => (hasDerivAt_comp_line2' (fun y => X₀ y 2) (hdiffXc 2) r T u).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line2' (fun y => X₀ y 2) (hdiffXc 2) r T u).deriv]
        exact hd22 ![r, T, u]) s 0
  have hτ_strict : StrictMono switchingTau := strictMono_of_deriv_pos hτ_dpos
  have hτ01 : switchingTau 0 < switchingTau 1 := hτ_strict zero_lt_one
  have hd02_zero : ∀ r s, partialDeriv3 (fun y => X₀ y 0) 2 ![r, 0, s] = 0 ∧
      partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s] = 0 := by
    intro r s
    have hA : switchingTau 0 * partialDeriv3 (fun y => X₀ y 0) 2 ![r, 0, s] +
        (1 - switchingTau 0) * partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s] = 0 := by
      simpa using h02 ![r, 0, s]
    have hB0 : switchingTau 1 * partialDeriv3 (fun y => X₀ y 0) 2 ![r, 1, s] +
        (1 - switchingTau 1) * partialDeriv3 (fun y => X₀ y 2) 0 ![r, 1, s] = 0 := by
      simpa using h02 ![r, 1, s]
    have hpd0_eq : partialDeriv3 (fun y => X₀ y 0) 2 ![r, 1, s] =
        partialDeriv3 (fun y => X₀ y 0) 2 ![r, 0, s] := by
      rw [← (hasDerivAt_comp_line2' (fun y => X₀ y 0) (hdiffXc 0) r 1 s).deriv,
        ← (hasDerivAt_comp_line2' (fun y => X₀ y 0) (hdiffXc 0) r 0 s).deriv]
      congr 1; funext u; exact hX0_T r 1 u
    have hpd2_eq : partialDeriv3 (fun y => X₀ y 2) 0 ![r, 1, s] =
        partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s] := by
      rw [← (hasDerivAt_comp_line0' (fun y => X₀ y 2) (hdiffXc 2) r 1 s).deriv,
        ← (hasDerivAt_comp_line0' (fun y => X₀ y 2) (hdiffXc 2) r 0 s).deriv]
      congr 1; funext u; exact hX2_T u 1 s
    rw [hpd0_eq, hpd2_eq] at hB0
    have hdiff : (switchingTau 1 - switchingTau 0) *
        (partialDeriv3 (fun y => X₀ y 0) 2 ![r, 0, s] -
          partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s]) = 0 := by linarith
    have heq : partialDeriv3 (fun y => X₀ y 0) 2 ![r, 0, s] =
        partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s] := by
      have := (mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr hτ01).ne'
      linarith
    rw [heq] at hA
    have hy0 : partialDeriv3 (fun y => X₀ y 2) 0 ![r, 0, s] = 0 := by linarith
    exact ⟨heq.trans hy0, hy0⟩
  have hX0_s : ∀ s, X₀ ![0, 0, s] 0 = X₀ ![0, 0, 0] 0 := fun s =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![0, 0, u] 0)
      (fun u => (hasDerivAt_comp_line2' (fun y => X₀ y 0) (hdiffXc 0) 0 0 u).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line2' (fun y => X₀ y 0) (hdiffXc 0) 0 0 u).deriv]
        exact (hd02_zero 0 u).1) s 0
  have hX2_r : ∀ r, X₀ ![r, 0, 0] 2 = X₀ ![0, 0, 0] 2 := fun r =>
    is_const_of_deriv_eq_zero (f := fun u => X₀ ![u, 0, 0] 2)
      (fun u => (hasDerivAt_comp_line0' (fun y => X₀ y 2) (hdiffXc 2) u 0 0).differentiableAt)
      (fun u => by
        rw [(hasDerivAt_comp_line0' (fun y => X₀ y 2) (hdiffXc 2) u 0 0).deriv]
        exact (hd02_zero u 0).2) r 0
  refine ⟨X₀ ![0, 0, 0] 0, X₀ ![0, 0, 0] 2, fun q => ?_⟩
  have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  ext i
  fin_cases i
  · change X₀ q 0 = X₀ ![0, 0, 0] 0
    rw [hq, hX0_r, hX0_T, hX0_s]
  · change X₀ q 1 = 0
    exact hX1_zero q
  · change X₀ q 2 = X₀ ![0, 0, 0] 2
    rw [hq, hX2_s, hX2_T, hX2_r]

private lemma common_killing_annihilates_traces
    (g A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (X : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) {x : Fin 3 → ℝ} (hx : x ∈ U)
    (hg_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => g y i j) x)
    (hA_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => A y i j) x)
    (hg_det : (g x).det ≠ 0)
    (hA_det : ∀ y ∈ U, 0 < (A y).det)
    (hKg : IsKillingFieldCoords g X U)
    (hKgb : IsKillingFieldCoords (fun y => metricFromBenenti (g y) (A y)) X U) :
    (∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y).trace) m x = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, A x i j *
      (∑ m : Fin 3, X x m * partialDeriv3 (fun y => A y j i) m x) = 0) := by
  let gbar : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y => metricFromBenenti (g y) (A y)
  let Dg : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => ∑ m : Fin 3, X x m * partialDeriv3 (fun y => g y i j) m x
  let Dgb : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => ∑ m : Fin 3, X x m * partialDeriv3 (fun y => gbar y i j) m x
  let DA : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => ∑ m : Fin 3, X x m * partialDeriv3 (fun y => A y i j) m x
  let DX : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => partialDeriv3 (fun y => X y i) j x
  have hgu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hg_det
  have hAu : IsUnit (A x).det := isUnit_iff_ne_zero.mpr (hA_det x hx).ne'
  have hginv_mul : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hgu
  have hg_mul_inv : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hgu
  have hAinv_mul : (A x)⁻¹ * A x = 1 := Matrix.nonsing_inv_mul (A x) hAu
  have hA_mul_inv : A x * (A x)⁻¹ = 1 := Matrix.mul_nonsing_inv (A x) hAu
  have hKg_mat : Dg + DXᵀ * g x + g x * DX = 0 := by
    ext i j
    have h := hKg x hx i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Dg, DX, Matrix.of_apply]
    have hs1 : ∑ m : Fin 3, partialDeriv3 (fun y => X y m) i x * g x m j =
        ∑ m : Fin 3, g x m j * partialDeriv3 (fun y => X y m) i x :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hs1]; exact h
  have hKgb_mat : Dgb + DXᵀ * gbar x + gbar x * DX = 0 := by
    ext i j
    have h := hKgb x hx i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      Dgb, DX, Matrix.of_apply]
    have hs1 : ∑ m : Fin 3, partialDeriv3 (fun y => X y m) i x * gbar x m j =
        ∑ m : Fin 3, gbar x m j * partialDeriv3 (fun y => X y m) i x :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hs1]; exact h
  have hdetA_diff : DifferentiableAt ℝ (fun y => (A y).det) x := by
    have hdet_fn : (fun y => (A y).det) = fun y =>
        A y 0 0 * A y 1 1 * A y 2 2 - A y 0 0 * A y 1 2 * A y 2 1 -
        A y 0 1 * A y 1 0 * A y 2 2 + A y 0 1 * A y 1 2 * A y 2 0 +
        A y 0 2 * A y 1 0 * A y 2 1 - A y 0 2 * A y 1 1 * A y 2 0 := by
      funext y; rw [Matrix.det_fin_three]
    rw [hdet_fn]; fun_prop
  have hAinv_diff : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => (A y)⁻¹ a b) x := by
    intro a b
    have hev : (fun y => (A y)⁻¹ a b) =ᶠ[𝓝 x] fun y => (A y).det⁻¹ * (A y).adjugate a b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [Matrix.inv_def, Ring.inverse_eq_inv]; simp [Matrix.smul_apply, smul_eq_mul]
    apply DifferentiableAt.congr_of_eventuallyEq _ hev
    have hadj : DifferentiableAt ℝ (fun y => (A y).adjugate a b) x := by
      fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
    exact (hdetA_diff.fun_inv (hA_det x hx).ne').fun_mul hadj
  have hDAinv_mat : (Matrix.of fun a b =>
      ∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y)⁻¹ a b) m x) =
      -((A x)⁻¹ * DA * (A x)⁻¹) := by
    have hprod : A x * (Matrix.of fun a b =>
        ∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y)⁻¹ a b) m x) +
        DA * (A x)⁻¹ = 0 := by
      ext p b
      have h0 : ∀ m : Fin 3,
          ∑ q : Fin 3, (partialDeriv3 (fun y => A y p q) m x * (A x)⁻¹ q b +
            A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) m x) = 0 := by
        intro m
        have hev : (fun y => ∑ q : Fin 3, A y p q * (A y)⁻¹ q b) =ᶠ[𝓝 x]
            fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) p b := by
          filter_upwards [hU.mem_nhds hx] with y hy
          have hmul := Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.mpr (hA_det y hy).ne')
          simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul p) b
        have hd0 : partialDeriv3 (fun y => ∑ q : Fin 3, A y p q * (A y)⁻¹ q b) m x = 0 := by
          unfold partialDeriv3; rw [hev.fderiv_eq]; simp
        rw [partialDeriv3_sum Finset.univ (fun q y => A y p q * (A y)⁻¹ q b)
          (fun q _ => (hA_diff p q).fun_mul (hAinv_diff q b))] at hd0
        simpa only [partialDeriv3_mul (hA_diff p _) (hAinv_diff _ b)] using hd0
      have hsum : ∑ m : Fin 3, X x m * ∑ q : Fin 3,
          (partialDeriv3 (fun y => A y p q) m x * (A x)⁻¹ q b +
            A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) m x) = 0 := by
        simp [h0]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, DA]
      calc ∑ q : Fin 3, A x p q * ∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y)⁻¹ q b) m x +
            ∑ q : Fin 3, (∑ m : Fin 3, X x m * partialDeriv3 (fun y => A y p q) m x) * (A x)⁻¹ q b
          = ∑ m : Fin 3, X x m * ∑ q : Fin 3,
              (partialDeriv3 (fun y => A y p q) m x * (A x)⁻¹ q b +
                A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) m x) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
            rw [add_comm]
            congr 1 <;> (rw [Finset.sum_comm]; congr 1; funext m; congr 1; funext q; ring)
        _ = 0 := hsum
    have hmul := congr_arg ((A x)⁻¹ * ·) hprod
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hAinv_mul, Matrix.one_mul, Matrix.mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  let DdetA : ℝ := ∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y).det) m x
  have hDdetA_tr : DdetA = (A x).det * (DA * (A x)⁻¹).trace := by
    have hadj : ∀ s p, (A x).adjugate s p = (A x).det * (A x)⁻¹ s p := by
      intro s p
      have h1 : (A x)⁻¹ = (A x).det⁻¹ • (A x).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have h2 := congr_fun (congr_fun h1 s) p
      simp only [Matrix.smul_apply, smul_eq_mul] at h2
      rw [h2]; field_simp [(hA_det x hx).ne']
    dsimp only [DdetA]
    simp_rw [partialDeriv3_det3 A hA_diff, hadj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, DA, Matrix.of_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; funext r
    rw [Finset.sum_comm]
    congr 1; funext s
    rw [Finset.mul_sum]
    congr 1; funext m; ring
  have hDgb_mat : Dgb =
      (-(DdetA / (A x).det)) • gbar x +
      (A x).det⁻¹ • (Dg * (A x)⁻¹ - g x * (A x)⁻¹ * DA * (A x)⁻¹) := by
    ext i j
    have hev : (fun y => gbar y i j) =ᶠ[𝓝 x]
        fun y => (A y).det⁻¹ * ∑ c : Fin 3, g y i c * (A y)⁻¹ c j := by
      filter_upwards [hU.mem_nhds hx] with y hy
      unfold gbar metricFromBenenti
      rw [abs_of_pos (hA_det y hy)]
      simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => gbar y i j) m x =
        -(partialDeriv3 (fun y => (A y).det) m x) / (A x).det ^ 2 *
          (∑ c : Fin 3, g x i c * (A x)⁻¹ c j) +
        (A x).det⁻¹ * ∑ c : Fin 3, partialDeriv3 (fun y => g y i c) m x * (A x)⁻¹ c j +
        (A x).det⁻¹ * ∑ c : Fin 3, g x i c * partialDeriv3 (fun y => (A y)⁻¹ c j) m x := by
      intro m
      have h1 : partialDeriv3 (fun y => gbar y i j) m x =
          partialDeriv3 (fun y => (A y).det⁻¹ * ∑ c : Fin 3, g y i c * (A y)⁻¹ c j) m x := by
        unfold partialDeriv3; rw [hev.fderiv_eq]
      have hdiff_s : DifferentiableAt ℝ (fun y => ∑ c : Fin 3, g y i c * (A y)⁻¹ c j) x :=
        DifferentiableAt.fun_sum fun c _ => (hg_diff i c).fun_mul (hAinv_diff c j)
      rw [h1, partialDeriv3_mul (hdetA_diff.fun_inv (hA_det x hx).ne') hdiff_s,
        partialDeriv3_inv hdetA_diff (hA_det x hx).ne',
        partialDeriv3_sum Finset.univ (fun c y => g y i c * (A y)⁻¹ c j)
          (fun c _ => (hg_diff i c).fun_mul (hAinv_diff c j))]
      simp_rw [partialDeriv3_mul (hg_diff i _) (hAinv_diff _ j), Finset.sum_add_distrib, mul_add]
      ring
    have hgb_ij : gbar x i j = (A x).det⁻¹ * ∑ c : Fin 3, g x i c * (A x)⁻¹ c j := by
      unfold gbar metricFromBenenti
      rw [abs_of_pos (hA_det x hx)]
      simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hDAinv_ij : ∀ c, ∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y)⁻¹ c j) m x =
        -((A x)⁻¹ * DA * (A x)⁻¹) c j := fun c => by
      have := congr_fun (congr_fun hDAinv_mat c) j
      simpa using this
    simp only [Dgb, Matrix.of_apply, hpd, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hgb_ij]
    have hdet_ne : (A x).det ≠ 0 := (hA_det x hx).ne'
    have hA_term : ∑ m : Fin 3, X x m *
        (-(partialDeriv3 (fun y => (A y).det) m x) / (A x).det ^ 2 *
          ∑ c : Fin 3, g x i c * (A x)⁻¹ c j) =
        -(DdetA / (A x).det) * ((A x).det⁻¹ * ∑ c : Fin 3, g x i c * (A x)⁻¹ c j) := by
      dsimp only [DdetA]
      rw [Finset.sum_div, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp [hdet_ne]
    have hB_term : ∑ m : Fin 3, X x m *
        ((A x).det⁻¹ * ∑ c : Fin 3, partialDeriv3 (fun y => g y i c) m x * (A x)⁻¹ c j) =
        (A x).det⁻¹ * (Dg * (A x)⁻¹) i j := by
      simp only [Matrix.mul_apply, Dg, Matrix.of_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hC_term : ∑ m : Fin 3, X x m *
        ((A x).det⁻¹ * ∑ c : Fin 3, g x i c * partialDeriv3 (fun y => (A y)⁻¹ c j) m x) =
        -((A x).det⁻¹ * (g x * (A x)⁻¹ * DA * (A x)⁻¹) i j) := by
      have h1 : ∑ m : Fin 3, X x m *
          ((A x).det⁻¹ * ∑ c : Fin 3, g x i c * partialDeriv3 (fun y => (A y)⁻¹ c j) m x) =
          (A x).det⁻¹ * ∑ c : Fin 3, g x i c *
            (∑ m : Fin 3, X x m * partialDeriv3 (fun y => (A y)⁻¹ c j) m x) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => by ring
      rw [h1]
      simp_rw [hDAinv_ij, mul_neg, Finset.sum_neg_distrib, mul_neg]
      congr 1
      have hassoc : (g x * (A x)⁻¹ * DA * (A x)⁻¹) = g x * ((A x)⁻¹ * DA * (A x)⁻¹) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hA_term, hB_term, hC_term]
    ring
  have hgb_inv : (gbar x)⁻¹ = (A x).det • (A x * (g x)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    unfold gbar metricFromBenenti
    rw [abs_of_pos (hA_det x hx)]
    calc ((A x).det⁻¹ • (g x * (A x)⁻¹)) * ((A x).det • (A x * (g x)⁻¹))
        = ((A x).det⁻¹ * (A x).det) • (g x * ((A x)⁻¹ * A x) * (g x)⁻¹) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (A x).det]
      _ = 1 := by
          rw [inv_mul_cancel₀ (hA_det x hx).ne', one_smul, hAinv_mul, Matrix.mul_one, hg_mul_inv]
  have hgb_inv_mul : (gbar x)⁻¹ * gbar x = 1 := by
    rw [hgb_inv]
    unfold gbar metricFromBenenti
    rw [abs_of_pos (hA_det x hx)]
    calc ((A x).det • (A x * (g x)⁻¹)) * ((A x).det⁻¹ • (g x * (A x)⁻¹))
        = ((A x).det * (A x).det⁻¹) • (A x * ((g x)⁻¹ * g x) * (A x)⁻¹) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (A x).det⁻¹]
      _ = 1 := by
          rw [mul_inv_cancel₀ (hA_det x hx).ne', one_smul, hginv_mul, Matrix.mul_one, hA_mul_inv]
  have htr_g : ((g x)⁻¹ * Dg).trace = -2 * DX.trace := by
    have h1 := congr_arg (fun M => ((g x)⁻¹ * M).trace) hKg_mat
    simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.trace_add, Matrix.trace_zero] at h1
    have h2 : ((g x)⁻¹ * (DXᵀ * g x)).trace = DX.trace := by
      rw [Matrix.trace_mul_comm (g x)⁻¹, Matrix.mul_assoc, hg_mul_inv, Matrix.mul_one,
        Matrix.trace_transpose]
    have h3 : ((g x)⁻¹ * (g x * DX)).trace = DX.trace := by
      rw [← Matrix.mul_assoc, hginv_mul, Matrix.one_mul]
    rw [h2, h3] at h1; linarith
  have htr_gb : ((gbar x)⁻¹ * Dgb).trace = -2 * DX.trace := by
    have h1 := congr_arg (fun M => ((gbar x)⁻¹ * M).trace) hKgb_mat
    simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.trace_add, Matrix.trace_zero] at h1
    have hgb_mul_inv : gbar x * (gbar x)⁻¹ = 1 := by
      rw [hgb_inv]; unfold gbar metricFromBenenti; rw [abs_of_pos (hA_det x hx)]
      calc ((A x).det⁻¹ • (g x * (A x)⁻¹)) * ((A x).det • (A x * (g x)⁻¹))
          = ((A x).det⁻¹ * (A x).det) • (g x * ((A x)⁻¹ * A x) * (g x)⁻¹) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm (A x).det]
        _ = 1 := by
            rw [inv_mul_cancel₀ (hA_det x hx).ne', one_smul, hAinv_mul, Matrix.mul_one, hg_mul_inv]
    have h2 : ((gbar x)⁻¹ * (DXᵀ * gbar x)).trace = DX.trace := by
      rw [Matrix.trace_mul_comm (gbar x)⁻¹, Matrix.mul_assoc, hgb_mul_inv, Matrix.mul_one,
        Matrix.trace_transpose]
    have h3 : ((gbar x)⁻¹ * (gbar x * DX)).trace = DX.trace := by
      rw [← Matrix.mul_assoc, hgb_inv_mul, Matrix.one_mul]
    rw [h2, h3] at h1; linarith
  have htr_gb2 : ((gbar x)⁻¹ * Dgb).trace = ((g x)⁻¹ * Dg).trace - 4 * (DdetA / (A x).det) := by
    have hprod : (gbar x)⁻¹ * Dgb =
        (-(DdetA / (A x).det)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (A x * ((g x)⁻¹ * Dg) * (A x)⁻¹ - DA * (A x)⁻¹) := by
      rw [hDgb_mat, Matrix.mul_add, Matrix.mul_smul, hgb_inv_mul, Matrix.mul_smul]
      congr 1
      rw [hgb_inv, Matrix.smul_mul, smul_smul, mul_comm (A x).det⁻¹,
        mul_inv_cancel₀ (hA_det x hx).ne', one_smul, Matrix.mul_sub]
      congr 1
      · simp [Matrix.mul_assoc]
      · calc A x * (g x)⁻¹ * (g x * (A x)⁻¹ * DA * (A x)⁻¹)
            = A x * ((g x)⁻¹ * g x) * (A x)⁻¹ * DA * (A x)⁻¹ := by simp [Matrix.mul_assoc]
          _ = (A x * (A x)⁻¹) * DA * (A x)⁻¹ := by rw [hginv_mul, Matrix.mul_one]
          _ = DA * (A x)⁻¹ := by rw [hA_mul_inv, Matrix.one_mul]
    rw [hprod, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    have hsim : (A x * ((g x)⁻¹ * Dg) * (A x)⁻¹).trace = ((g x)⁻¹ * Dg).trace := by
      rw [Matrix.trace_mul_comm (A x * ((g x)⁻¹ * Dg)), ← Matrix.mul_assoc, hAinv_mul,
        Matrix.one_mul]
    have htrDA : (DA * (A x)⁻¹).trace = DdetA / (A x).det := by
      rw [hDdetA_tr]; field_simp [(hA_det x hx).ne']
    rw [hsim, htrDA]
    simp [smul_eq_mul]; ring
  have hDdetA_zero : DdetA = 0 := by
    have h1 : DdetA / (A x).det = 0 := by linarith
    exact (div_eq_zero_iff.mp h1).resolve_right (hA_det x hx).ne'
  have hDA_comm : DA = DX * A x - A x * DX := by
    have hDg_eq : Dg = -(DXᵀ * g x + g x * DX) := eq_neg_of_add_eq_zero_left
      (by simpa [add_assoc] using hKg_mat)
    have h1 := congr_arg ((gbar x)⁻¹ * ·) hKgb_mat
    rw [hDgb_mat, hDdetA_zero, zero_div, neg_zero, zero_smul, zero_add] at h1
    simp only [Matrix.mul_add, Matrix.mul_zero] at h1
    have h2 : (gbar x)⁻¹ * ((A x).det⁻¹ • (Dg * (A x)⁻¹ - g x * (A x)⁻¹ * DA * (A x)⁻¹)) =
        A x * (g x)⁻¹ * Dg * (A x)⁻¹ - DA * (A x)⁻¹ := by
      rw [hgb_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (A x).det⁻¹,
        mul_inv_cancel₀ (hA_det x hx).ne', one_smul, Matrix.mul_sub]
      congr 1
      · simp [Matrix.mul_assoc]
      · calc A x * (g x)⁻¹ * (g x * (A x)⁻¹ * DA * (A x)⁻¹)
            = A x * ((g x)⁻¹ * g x) * (A x)⁻¹ * DA * (A x)⁻¹ := by simp [Matrix.mul_assoc]
          _ = (A x * (A x)⁻¹) * DA * (A x)⁻¹ := by rw [hginv_mul, Matrix.mul_one]
          _ = DA * (A x)⁻¹ := by rw [hA_mul_inv, Matrix.one_mul]
    have h3 : (gbar x)⁻¹ * (DXᵀ * gbar x) = A x * (g x)⁻¹ * DXᵀ * g x * (A x)⁻¹ := by
      rw [hgb_inv]
      unfold gbar metricFromBenenti; rw [abs_of_pos (hA_det x hx)]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (A x).det⁻¹,
        mul_inv_cancel₀ (hA_det x hx).ne', one_smul, Matrix.mul_assoc]
    have h4 : (gbar x)⁻¹ * (gbar x * DX) = DX := by
      rw [← Matrix.mul_assoc, hgb_inv_mul, Matrix.one_mul]
    rw [h2, h3, h4, hDg_eq] at h1
    have h5 : A x * (g x)⁻¹ * -(DXᵀ * g x + g x * DX) * (A x)⁻¹ +
        A x * (g x)⁻¹ * DXᵀ * g x * (A x)⁻¹ = -(A x * DX * (A x)⁻¹) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have hgg : A x * ((g x)⁻¹ * (g x * (DX * (A x)⁻¹))) = A x * (DX * (A x)⁻¹) := by
        rw [← Matrix.mul_assoc (g x)⁻¹, hginv_mul, Matrix.one_mul]
      rw [hgg]; abel
    have h6 : -(DA * (A x)⁻¹) - A x * DX * (A x)⁻¹ + DX = 0 := by
      have hre : -(DA * (A x)⁻¹) + (A x * (g x)⁻¹ * -(DXᵀ * g x + g x * DX) * (A x)⁻¹ +
          A x * (g x)⁻¹ * DXᵀ * g x * (A x)⁻¹) + DX = 0 := by
        rw [← h1]; abel
      rw [h5] at hre
      simpa [sub_eq_add_neg] using hre
    have h7 := congr_arg (· * A x) h6
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc, hAinv_mul,
      Matrix.mul_one, Matrix.zero_mul] at h7
    calc DA = DA + (-DA - A x * DX + DX * A x) := by rw [h7, add_zero]
      _ = DX * A x - A x * DX := by abel
  constructor
  · have htr0 : DA.trace = 0 := by
      rw [hDA_comm, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have htr_pd : ∀ m : Fin 3, partialDeriv3 (fun y => (A y).trace) m x =
        ∑ i : Fin 3, partialDeriv3 (fun y => A y i i) m x := by
      intro m
      have hfn : (fun y => (A y).trace) = fun y => ∑ i : Fin 3, A y i i := by
        funext y; simp [Matrix.trace]
      rw [hfn, partialDeriv3_sum Finset.univ (fun i y => A y i i) (fun i _ => hA_diff i i)]
    simp_rw [htr_pd]
    calc ∑ m : Fin 3, X x m * ∑ i : Fin 3, partialDeriv3 (fun y => A y i i) m x
        = ∑ i : Fin 3, ∑ m : Fin 3, X x m * partialDeriv3 (fun y => A y i i) m x := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = DA.trace := rfl
      _ = 0 := htr0
  · have htr1 : (A x * DA).trace = 0 := by
      rw [hDA_comm, Matrix.mul_sub, Matrix.trace_sub]
      have hcyc : (A x * (DX * A x)).trace = (A x * (A x * DX)).trace := by
        rw [Matrix.trace_mul_comm (A x) (DX * A x), Matrix.mul_assoc,
          Matrix.trace_mul_comm DX (A x * A x), Matrix.mul_assoc]
      rw [hcyc, sub_self]
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, DA] using htr1

private lemma arm_killing_xy_zero_of_neg
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (X : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hA_eq : A = switchAeLeft ∨ A = switchAeRight)
    (hKg : IsKillingFieldCoords switchGe X SwitchingBoxSet)
    (hKgb : IsKillingFieldCoords (fun y => metricFromBenenti (switchGe y) (A y)) X SwitchingBoxSet)
    {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) (hy : p 1 < 0) :
    X p 0 = 0 ∧ X p 1 = 0 := by
  have hb_cd : ContDiff ℝ ∞ flatBump := prop_1_3_flatBump_smooth
  have hF_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchF (q 0) (q 1)) := by
    unfold switchF; fun_prop
  have ha_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchA (q 0) (q 1)) := by
    unfold switchA; fun_prop
  have hF_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => switchF (q 0) (q 1)) p :=
    (hF_cd.differentiable (by decide)) p
  have ha_diff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ => switchA (q 0) (q 1)) p :=
    (ha_cd.differentiable (by decide)) p
  have hg_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => switchGe y i j) p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [switchGe] <;> fun_prop
  have hA_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => A y i j) p := by
    intro i j
    rcases hA_eq with rfl | rfl
    · fin_cases i <;> fin_cases j <;> simp [switchAeLeft, switchLe] <;> fun_prop
    · fin_cases i <;> fin_cases j <;> simp [switchAeRight, switchLeRight, switchLe] <;> fun_prop
  have hg_det : (switchGe p).det ≠ 0 := by
    rw [switchGe_det]
    have hF := switchF_bounds (y := p 1) hp.1
    have hD := switchD_pos hp
    exact neg_ne_zero.mpr (mul_pos (sq_pos_of_pos (by linarith [hF.1])) (sq_pos_of_pos hD)).ne'
  have hA_det : ∀ y ∈ SwitchingBoxSet, 0 < (A y).det := by
    intro y hy'
    rcases hA_eq with rfl | rfl
    · rw [switchAeLeft_det]; linarith [switchDL_pos hy']
    · rw [switchAeRight_det]; linarith [switchDR_pos hy']
  obtain ⟨htr1, htr2⟩ := common_killing_annihilates_traces switchGe A X SwitchingBoxSet
    isOpen_switchingBoxSet' hp hg_diff hA_diff hg_det hA_det hKg hKgb
  let Da : ℝ := ∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchA (y 0) (y 1)) m p
  let DF : ℝ := ∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchF (y 0) (y 1)) m p
  let DFy : ℝ := ∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1) m p
  have hDFy : DFy = DF * p 1 + switchF (p 0) (p 1) * X p 1 := by
    dsimp only [DFy, DF]
    have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1) m p =
        partialDeriv3 (fun y => switchF (y 0) (y 1)) m p * p 1 +
        switchF (p 0) (p 1) * (if m = 1 then 1 else 0) := by
      intro m
      rw [partialDeriv3_mul hF_diff ((differentiable_apply (1 : Fin 3)) p)]
      congr 2
      unfold partialDeriv3
      rw [(hasFDerivAt_apply (1 : Fin 3) p).fderiv]
      fin_cases m <;> simp
    simp_rw [hpd, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    simp [Fin.sum_univ_three]
    ring
  have hDa_zero : Da = 0 := by
    rcases hA_eq with rfl | rfl
    · have htr_fn : (fun y : Fin 3 → ℝ => (switchAeLeft y).trace) =
          fun y => 2 * switchA (y 0) (y 1) + 7 := by
        funext y; simp [Matrix.trace, Fin.sum_univ_three, switchAeLeft, switchLe]; ring
      rw [htr_fn] at htr1
      have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => 2 * switchA (y 0) (y 1) + 7) m p =
          2 * partialDeriv3 (fun y => switchA (y 0) (y 1)) m p := by
        intro m
        rw [partialDeriv3_add ((differentiableAt_const (2 : ℝ)).fun_mul ha_diff)
          (differentiableAt_const 7), partialDeriv3_const, add_zero,
          partialDeriv3_mul (differentiableAt_const (2 : ℝ)) ha_diff,
          partialDeriv3_const, zero_mul, zero_add]
      simp_rw [hpd] at htr1
      have h2Da : 2 * Da = 0 := by
        dsimp only [Da]; rw [Finset.mul_sum, ← htr1]
        exact Finset.sum_congr rfl fun m _ => by ring
      linarith
    · have htr_fn : (fun y : Fin 3 → ℝ => (switchAeRight y).trace) =
          fun y => 8 - 2 * switchA (y 0) (y 1) := by
        funext y; simp [Matrix.trace, Fin.sum_univ_three, switchAeRight, switchLeRight, switchLe]; ring
      rw [htr_fn] at htr1
      have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => 8 - 2 * switchA (y 0) (y 1)) m p =
          -(2 * partialDeriv3 (fun y => switchA (y 0) (y 1)) m p) := by
        intro m
        rw [partialDeriv3_sub (differentiableAt_const (8 : ℝ))
          ((differentiableAt_const (2 : ℝ)).fun_mul ha_diff),
          partialDeriv3_const, zero_sub,
          partialDeriv3_mul (differentiableAt_const (2 : ℝ)) ha_diff,
          partialDeriv3_const, zero_mul, zero_add]
      simp_rw [hpd] at htr1
      have h2Da : -(2 * Da) = 0 := by
        dsimp only [Da]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← htr1]
        exact Finset.sum_congr rfl fun m _ => by ring
      linarith
  have hDFy_zero : DFy = 0 := by
    have hpd_Fy2 : ∀ m : Fin 3, partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1 ^ 2) m p =
        partialDeriv3 (fun y => switchF (y 0) (y 1)) m p * p 1 ^ 2 +
        switchF (p 0) (p 1) * (2 * p 1 * (if m = 1 then 1 else 0)) := by
      intro m
      have hsq : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y 1 ^ 2) p := by fun_prop
      rw [partialDeriv3_mul hF_diff hsq]
      congr 2
      have h1 : partialDeriv3 (fun y : Fin 3 → ℝ => y 1 * y 1) m p =
          2 * p 1 * (if m = 1 then 1 else 0) := by
        rw [partialDeriv3_mul ((differentiable_apply (1 : Fin 3)) p)
          ((differentiable_apply (1 : Fin 3)) p)]
        unfold partialDeriv3
        rw [(hasFDerivAt_apply (1 : Fin 3) p).fderiv]
        fin_cases m <;> (simp; try ring)
      simpa [sq] using h1
    have hDFy2 : ∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1 ^ 2) m p =
        DF * p 1 ^ 2 + 2 * switchF (p 0) (p 1) * p 1 * X p 1 := by
      simp_rw [hpd_Fy2, mul_add, Finset.sum_add_distrib]
      dsimp only [DF]
      simp [Fin.sum_univ_three]
      ring
    have hF_pos : 0 < switchF (p 0) (p 1) := by linarith [(switchF_bounds (y := p 1) hp.1).1]
    rcases hA_eq with rfl | rfl
    · have hpd_a2 : ∀ m, partialDeriv3 (fun y => switchA (y 0) (y 1) + 2) m p =
          partialDeriv3 (fun y => switchA (y 0) (y 1)) m p := fun m => by
        rw [partialDeriv3_add ha_diff (differentiableAt_const 2), partialDeriv3_const, add_zero]
      have htr2' : (switchA (p 0) (p 1) + 2) * Da +
          switchF (p 0) (p 1) *
            (∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1 ^ 2) m p) +
          switchF (p 0) (p 1) * p 1 ^ 2 * DF +
          (switchA (p 0) (p 1) + 2) * Da = 0 := by
        simp [Fin.sum_univ_three, switchAeLeft, switchLe, hpd_a2, partialDeriv3_const] at htr2
        dsimp only [Da, DF]
        simp only [Fin.sum_univ_three] at htr2 ⊢
        linarith
      rw [hDa_zero, hDFy2] at htr2'
      have hfac : 2 * switchF (p 0) (p 1) * p 1 * DFy = 0 := by rw [hDFy]; linarith
      have hne : 2 * switchF (p 0) (p 1) * p 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hF_pos.ne') hy.ne
      exact (mul_eq_zero.mp hfac).resolve_left hne
    · have hpd_3a : ∀ m, partialDeriv3 (fun y => 1 - switchA (y 0) (y 1) + 2) m p =
          -partialDeriv3 (fun y => switchA (y 0) (y 1)) m p := fun m => by
        have hfn : (fun y : Fin 3 → ℝ => 1 - switchA (y 0) (y 1) + 2) =
            fun y => 3 - switchA (y 0) (y 1) := by funext y; ring
        rw [hfn, partialDeriv3_sub (differentiableAt_const 3) ha_diff, partialDeriv3_const, zero_sub]
      have hpd_nF : ∀ m, partialDeriv3 (fun y => -switchF (y 0) (y 1)) m p =
          -partialDeriv3 (fun y => switchF (y 0) (y 1)) m p := fun m => by
        have hfn : (fun y : Fin 3 → ℝ => -switchF (y 0) (y 1)) =
            fun y => 0 - switchF (y 0) (y 1) := by funext y; ring
        rw [hfn, partialDeriv3_sub (differentiableAt_const 0) hF_diff, partialDeriv3_const, zero_sub]
      have hpd_nFy2 : ∀ m, partialDeriv3 (fun y => -(switchF (y 0) (y 1) * y 1 ^ 2)) m p =
          -partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1 ^ 2) m p := fun m => by
        have hfn : (fun y : Fin 3 → ℝ => -(switchF (y 0) (y 1) * y 1 ^ 2)) =
            fun y => 0 - switchF (y 0) (y 1) * y 1 ^ 2 := by funext y; ring
        rw [hfn, partialDeriv3_sub (differentiableAt_const 0) (hF_diff.fun_mul (by fun_prop)),
          partialDeriv3_const, zero_sub]
      have htr2' : (1 - switchA (p 0) (p 1) + 2) * (-Da) +
          (-switchF (p 0) (p 1)) *
            (-(∑ m : Fin 3, X p m * partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1 ^ 2) m p)) +
          (-(switchF (p 0) (p 1) * p 1 ^ 2)) * (-DF) +
          (1 - switchA (p 0) (p 1) + 2) * (-Da) = 0 := by
        simp [Fin.sum_univ_three, switchAeRight, switchLeRight, switchLe, hpd_3a, hpd_nF,
          hpd_nFy2, partialDeriv3_const] at htr2
        dsimp only [Da, DF]
        simp only [Fin.sum_univ_three] at htr2 ⊢
        linarith
      rw [hDa_zero, hDFy2] at htr2'
      have hfac : 2 * switchF (p 0) (p 1) * p 1 * DFy = 0 := by rw [hDFy]; linarith
      have hne : 2 * switchF (p 0) (p 1) * p 1 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hF_pos.ne') hy.ne
      exact (mul_eq_zero.mp hfac).resolve_left hne
  have hD_lp : ∑ m : Fin 3, X p m * partialDeriv3 (fun y => 2 * y 1 * Real.exp (y 0)) m p = 0 := by
    have hfn : (fun y : Fin 3 → ℝ => 2 * y 1 * Real.exp (y 0)) =
        fun y => switchA (y 0) (y 1) + switchF (y 0) (y 1) * y 1 := by
      funext y; exact (switchLamPlus_eq (y 0) (y 1)).symm
    rw [hfn]
    have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => switchA (y 0) (y 1) + switchF (y 0) (y 1) * y 1) m p =
        partialDeriv3 (fun y => switchA (y 0) (y 1)) m p +
        partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1) m p := fun m =>
      partialDeriv3_add ha_diff (hF_diff.fun_mul ((differentiable_apply (1 : Fin 3)) p))
    simp_rw [hpd, mul_add, Finset.sum_add_distrib]
    change Da + DFy = 0
    rw [hDa_zero, hDFy_zero, add_zero]
  have hD_lm : ∑ m : Fin 3, X p m *
      partialDeriv3 (fun y => -(y 1 * Real.exp (-(y 0))) * flatBump (y 1 * Real.exp (-(y 0)))) m p = 0 := by
    have hfn : (fun y : Fin 3 → ℝ => -(y 1 * Real.exp (-(y 0))) * flatBump (y 1 * Real.exp (-(y 0)))) =
        fun y => switchA (y 0) (y 1) - switchF (y 0) (y 1) * y 1 := by
      funext y; have := switchLamMinus_eq (y 0) (y 1); linarith
    rw [hfn]
    have hpd : ∀ m : Fin 3, partialDeriv3 (fun y => switchA (y 0) (y 1) - switchF (y 0) (y 1) * y 1) m p =
        partialDeriv3 (fun y => switchA (y 0) (y 1)) m p -
        partialDeriv3 (fun y => switchF (y 0) (y 1) * y 1) m p := fun m =>
      partialDeriv3_sub ha_diff (hF_diff.fun_mul ((differentiable_apply (1 : Fin 3)) p))
    simp_rw [hpd, mul_sub, Finset.sum_sub_distrib]
    change Da - DFy = 0
    rw [hDa_zero, hDFy_zero, sub_self]
  have hEq1 : p 1 * X p 0 + X p 1 = 0 := by
    have hpd : ∀ m : Fin 3, partialDeriv3 (fun y : Fin 3 → ℝ => 2 * y 1 * Real.exp (y 0)) m p =
        if m = 0 then 2 * p 1 * Real.exp (p 0)
        else if m = 1 then 2 * Real.exp (p 0)
        else 0 := by
      intro m
      have hexp : fderiv ℝ (fun y : Fin 3 → ℝ => Real.exp (y 0)) p =
          Real.exp (p 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) :=
        fderiv_comp_apply (Real.hasDerivAt_exp (p 0))
      have h1 : fderiv ℝ (fun y : Fin 3 → ℝ => y 1) p = ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) :=
        (hasFDerivAt_apply (1 : Fin 3) p).fderiv
      fin_cases m <;>
        (simp (disch := fun_prop) [partialDeriv3, fderiv_fun_mul, hexp, h1, Pi.single_apply,
          smul_eq_mul]; try ring)
    simp only [Fin.sum_univ_three, hpd, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero] at hD_lp
    have hexp_pos : 0 < 2 * Real.exp (p 0) := by positivity
    nlinarith
  have hEq2 : -p 1 * X p 0 + X p 1 = 0 := by
    let v : ℝ := p 1 * Real.exp (-(p 0))
    have hv_neg : v < 0 := mul_neg_of_neg_of_pos hy (Real.exp_pos _)
    have h1d : HasDerivAt (fun u : ℝ => -u * flatBump u)
        (-Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2)) v := by
      have hev : (fun u : ℝ => -u * flatBump u) =ᶠ[𝓝 v] fun u => -u * Real.exp (-(1 / u ^ 2)) := by
        filter_upwards [Iio_mem_nhds hv_neg] with u hu
        have hu' : u < 0 := hu
        simp [flatBump, ite_eq_left_iff.mpr fun h => absurd hu' h]
      apply HasDerivAt.congr_of_eventuallyEq _ hev
      have hd_inv : HasDerivAt (fun u : ℝ => -(1 / u ^ 2)) (2 / v ^ 3) v := by
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * v) v := by
          simpa using (hasDerivAt_id v).fun_pow 2
        have h2 := (hasDerivAt_const v (1 : ℝ)).fun_div h1 (sq_pos_of_neg hv_neg).ne'
        convert h2.neg using 1
        field_simp [hv_neg.ne]; ring
      have hd_exp := hd_inv.exp
      have hd_neg : HasDerivAt (fun u : ℝ => -u) (-1) v := hasDerivAt_neg v
      convert hd_neg.fun_mul hd_exp using 1
      field_simp [hv_neg.ne]; ring
    have hv_fderiv : HasFDerivAt (fun y : Fin 3 → ℝ => y 1 * Real.exp (-(y 0)))
        (Real.exp (-(p 0)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) -
          (p 1 * Real.exp (-(p 0))) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) p := by
      have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)) p := hasFDerivAt_apply (1 : Fin 3) p
      have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (-(y 0)))
          ((-Real.exp (-(p 0))) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) p := by
        have hd : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-(p 0))) (p 0) := by
          have h := (Real.hasDerivAt_exp (-(p 0))).comp (p 0) (hasDerivAt_neg (p 0))
          have hval : Real.exp (-(p 0)) * (-1) = -Real.exp (-(p 0)) := by ring
          rwa [hval] at h
        change HasFDerivAt ((fun t : ℝ => Real.exp (-t)) ∘ fun y : Fin 3 → ℝ => y 0) _ p
        exact hd.comp_hasFDerivAt p (hasFDerivAt_apply (0 : Fin 3) p)
      have hmul := h1.fun_mul h0
      convert hmul using 1
      ext w
      simp [sub_eq_add_neg]; ring
    have hcomp : HasFDerivAt
        ((fun u : ℝ => -u * flatBump u) ∘ fun y : Fin 3 → ℝ => y 1 * Real.exp (-(y 0)))
        ((-Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2)) •
          (Real.exp (-(p 0)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) -
            (p 1 * Real.exp (-(p 0))) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3))) p :=
      h1d.comp_hasFDerivAt p hv_fderiv
    have hpd : ∀ m : Fin 3,
        partialDeriv3 (fun y : Fin 3 → ℝ => -(y 1 * Real.exp (-(y 0))) * flatBump (y 1 * Real.exp (-(y 0)))) m p =
        (-Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2)) *
          (Real.exp (-(p 0)) * (if m = 1 then 1 else 0) - p 1 * Real.exp (-(p 0)) * (if m = 0 then 1 else 0)) := by
      intro m
      change (fderiv ℝ ((fun u : ℝ => -u * flatBump u) ∘
        fun y : Fin 3 → ℝ => y 1 * Real.exp (-(y 0))) p) (Pi.single m 1) = _
      rw [hcomp.fderiv]
      fin_cases m <;> simp [smul_eq_mul]
    simp only [Fin.sum_univ_three, hpd, ↓reduceIte, Fin.reduceEq, mul_zero, mul_one,
      sub_zero, zero_sub, mul_neg, sub_self, add_zero] at hD_lm
    have hfac_pos : 0 < Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2) * Real.exp (-(p 0)) := by
      positivity
    have hfac_neg : -Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2) * Real.exp (-(p 0)) < 0 := by
      linarith
    have hprod : (-Real.exp (-(1 / v ^ 2)) * (1 + 2 / v ^ 2) * Real.exp (-(p 0))) *
        (-p 1 * X p 0 + X p 1) = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left hfac_neg.ne
  have hX1 : X p 1 = 0 := by linarith
  have hX0 : X p 0 = 0 := by
    have : p 1 * X p 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hy.ne
  exact ⟨hX0, hX1⟩

private lemma switching_killing_zero :
    ∀ (X₀ XL XR : (Fin 3 → ℝ) → Fin 3 → ℝ),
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
      (∀ p ∈ SwitchingBoxSet, XL p = 0 ∧ XR p = 0) := by
  intro X₀ XL XR hX₀ hXL hXR hKg0 hKgb0 hKgL hKgbL hKgR hKgbR hMatchL hMatchR
  have hb_cd : ContDiff ℝ ∞ flatBump := prop_1_3_flatBump_smooth
  have hF_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchF (q 0) (q 1)) := by
    unfold switchF; fun_prop
  have ha_cd : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => switchA (q 0) (q 1)) := by
    unfold switchA; fun_prop
  obtain ⟨cr, cs, hX0_eq⟩ := killing_mid_const X₀ hX₀ hKg0 hKgb0
  have hJL_apply : ∀ (p : Fin 3 → ℝ), 0 < p 1 →
      (Matrix.of (fun i j => partialDeriv3 (fun q => collarLeft q i) j p)) =
      !![(1 / 2 : ℝ), -(1 / (2 * p 1)), 0;
         (1 / 2 : ℝ), 1 / (2 * p 1), 0;
         0, 0, 1] := by
    intro p hy
    let e0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let e1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let e2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have hlog : HasFDerivAt (fun q : Fin 3 → ℝ => Real.log (q 1)) ((p 1)⁻¹ • e1) p := by
      change HasFDerivAt (Real.log ∘ fun q : Fin 3 → ℝ => q 1) _ p
      exact (Real.hasDerivAt_log hy.ne').comp_hasFDerivAt p (hasFDerivAt_apply (1 : Fin 3) p)
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) e0 p := hasFDerivAt_apply (0 : Fin 3) p
    have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2) e2 p := hasFDerivAt_apply (2 : Fin 3) p
    have hd0 : HasFDerivAt (fun q : Fin 3 → ℝ => (q 0 - Real.log (q 1)) / 2)
        ((1 / 2 : ℝ) • (e0 - (p 1)⁻¹ • e1)) p := by
      have h := (h0.fun_sub hlog).const_mul (1 / 2 : ℝ)
      have hfn : (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * (q 0 - Real.log (q 1))) =
          fun q => (q 0 - Real.log (q 1)) / 2 := by funext q; ring
      rwa [hfn] at h
    have hd1 : HasFDerivAt (fun q : Fin 3 → ℝ => (q 0 + Real.log (q 1)) / 2)
        ((1 / 2 : ℝ) • (e0 + (p 1)⁻¹ • e1)) p := by
      have h := (h0.fun_add hlog).const_mul (1 / 2 : ℝ)
      have hfn : (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * (q 0 + Real.log (q 1))) =
          fun q => (q 0 + Real.log (q 1)) / 2 := by funext q; ring
      rwa [hfn] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [collarLeft, partialDeriv3, hd0.fderiv, hd1.fderiv, h2.fderiv, e0, e1, e2];
        try field_simp [hy.ne'])
  have hJR_apply : ∀ (p : Fin 3 → ℝ), 0 < p 1 →
      (Matrix.of (fun i j => partialDeriv3 (fun q => collarRight q i) j p)) =
      !![0, 0, 1;
         -(1 / 2 : ℝ), -(1 / (2 * p 1)), 0;
         (1 / 2 : ℝ), -(1 / (2 * p 1)), 0] := by
    intro p hy
    let e0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let e1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    let e2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
    have hlog : HasFDerivAt (fun q : Fin 3 → ℝ => Real.log (q 1)) ((p 1)⁻¹ • e1) p := by
      change HasFDerivAt (Real.log ∘ fun q : Fin 3 → ℝ => q 1) _ p
      exact (Real.hasDerivAt_log hy.ne').comp_hasFDerivAt p (hasFDerivAt_apply (1 : Fin 3) p)
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) e0 p := hasFDerivAt_apply (0 : Fin 3) p
    have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2) e2 p := hasFDerivAt_apply (2 : Fin 3) p
    have hd1 : HasFDerivAt (fun q : Fin 3 → ℝ => -((q 0 + Real.log (q 1)) / 2))
        (-((1 / 2 : ℝ) • (e0 + (p 1)⁻¹ • e1))) p := by
      have h := ((h0.fun_add hlog).const_mul (1 / 2 : ℝ)).fun_neg
      have hfn : (fun q : Fin 3 → ℝ => -((1 / 2 : ℝ) * (q 0 + Real.log (q 1)))) =
          fun q => -((q 0 + Real.log (q 1)) / 2) := by funext q; ring
      rwa [hfn] at h
    have hd2 : HasFDerivAt (fun q : Fin 3 → ℝ => (q 0 - Real.log (q 1)) / 2)
        ((1 / 2 : ℝ) • (e0 - (p 1)⁻¹ • e1)) p := by
      have h := (h0.fun_sub hlog).const_mul (1 / 2 : ℝ)
      have hfn : (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * (q 0 - Real.log (q 1))) =
          fun q => (q 0 - Real.log (q 1)) / 2 := by funext q; ring
      rwa [hfn] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [collarRight, partialDeriv3, hd1.fderiv, hd2.fderiv, h2.fderiv, e0, e1, e2];
        try field_simp [hy.ne'])
  have hXL_pos : ∀ p ∈ SwitchingBoxSet, 0 < p 1 →
      XL p 0 = cr ∧ XL p 1 = -cr * p 1 ∧ XL p 2 = cs := by
    intro p hp hy
    have hm := hMatchL p hp hy
    rw [hJL_apply p hy, hX0_eq] at hm
    have h0 := congr_fun hm 0
    have h1 := congr_fun hm 1
    have h2 := congr_fun hm 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    have hxl0 : XL p 0 = cr := by linarith
    have hxl1 : XL p 1 = -cr * p 1 := by
      have hmul := congr_arg (· * (2 * p 1)) h1
      rw [hxl0] at hmul
      field_simp [hy.ne'] at hmul
      linarith
    exact ⟨hxl0, hxl1, h2⟩
  have hXR_pos : ∀ p ∈ SwitchingBoxSet, 0 < p 1 →
      XR p 0 = cs ∧ XR p 1 = -cs * p 1 ∧ XR p 2 = cr := by
    intro p hp hy
    have hm := hMatchR p hp hy
    rw [hJR_apply p hy, hX0_eq] at hm
    have h0 := congr_fun hm 0
    have h1 := congr_fun hm 1
    have h2 := congr_fun hm 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    have hxr0 : XR p 0 = cs := by linarith
    have hxr1 : XR p 1 = -cs * p 1 := by
      have hmul := congr_arg (· * (2 * p 1)) h1
      rw [hxr0] at hmul
      field_simp [hy.ne'] at hmul
      linarith
    exact ⟨hxr0, hxr1, h0⟩
  have hXL_neg : ∀ p ∈ SwitchingBoxSet, p 1 < 0 → XL p 0 = 0 ∧ XL p 1 = 0 :=
    fun p hp hy => arm_killing_xy_zero_of_neg switchAeLeft XL (Or.inl rfl) hKgL hKgbL hp hy
  have hXR_neg : ∀ p ∈ SwitchingBoxSet, p 1 < 0 → XR p 0 = 0 ∧ XR p 1 = 0 :=
    fun p hp hy => arm_killing_xy_zero_of_neg switchAeRight XR (Or.inr rfl) hKgR hKgbR hp hy
  have h0_mem : (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
    unfold SwitchingBoxSet switchingDelta; norm_num
  have hconst_zero_of_signs : ∀ (X : (Fin 3 → ℝ) → Fin 3 → ℝ) (c : ℝ),
      ContDiffOn ℝ ∞ X SwitchingBoxSet →
      (∀ p ∈ SwitchingBoxSet, 0 < p 1 → X p 0 = c) →
      (∀ p ∈ SwitchingBoxSet, p 1 < 0 → X p 0 = 0) →
      c = 0 := by
    intro X c hX_cd hpos hneg
    have hcont : ContinuousAt (fun t : ℝ => X ![0, t, 0] 0) 0 := by
      have h1 : ContinuousAt (fun y : Fin 3 → ℝ => X y 0) ![0, 0, 0] :=
        (continuous_apply (0 : Fin 3)).continuousAt.comp
          (hX_cd.continuousOn.continuousAt (isOpen_switchingBoxSet'.mem_nhds h0_mem))
      have h2 : ContinuousAt (fun t : ℝ => (![0, t, 0] : Fin 3 → ℝ)) 0 :=
        (hasDerivAt_line1' 0 0 0).continuousAt
      exact ContinuousAt.comp (g := fun y : Fin 3 → ℝ => X y 0)
        (f := fun t : ℝ => (![0, t, 0] : Fin 3 → ℝ)) h1 h2
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (200 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (200 : ℝ) * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop h1
    have htend_pos : Tendsto (fun n : ℕ => X ![0, 1 / (200 * ((n : ℝ) + 2)), 0] 0)
        atTop (𝓝 (X ![0, 0, 0] 0)) := hcont.tendsto.comp hseq
    have htend_neg : Tendsto (fun n : ℕ => X ![0, -(1 / (200 * ((n : ℝ) + 2))), 0] 0)
        atTop (𝓝 (X ![0, 0, 0] 0)) := hcont.tendsto.comp (by simpa using hseq.neg)
    have hval_pos : ∀ n : ℕ, X ![0, 1 / (200 * ((n : ℝ) + 2)), 0] 0 = c := by
      intro n
      have hε : (0 : ℝ) < 1 / (200 * ((n : ℝ) + 2)) := by positivity
      have hlt : 1 / (200 * ((n : ℝ) + 2)) < switchingDelta := by
        unfold switchingDelta
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem : (![0, 1 / (200 * ((n : ℝ) + 2)), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        refine ⟨by norm_num, ?_, by norm_num⟩
        change |1 / (200 * ((n : ℝ) + 2))| < switchingDelta
        rwa [abs_of_pos hε]
      exact hpos _ hmem (by simpa using hε)
    have hval_neg : ∀ n : ℕ, X ![0, -(1 / (200 * ((n : ℝ) + 2))), 0] 0 = 0 := by
      intro n
      have hε : (0 : ℝ) < 1 / (200 * ((n : ℝ) + 2)) := by positivity
      have hlt : 1 / (200 * ((n : ℝ) + 2)) < switchingDelta := by
        unfold switchingDelta
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem : (![0, -(1 / (200 * ((n : ℝ) + 2))), 0] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        refine ⟨by norm_num, ?_, by norm_num⟩
        change |-(1 / (200 * ((n : ℝ) + 2)))| < switchingDelta
        rwa [abs_neg, abs_of_pos hε]
      exact hneg _ hmem (by simp; linarith)
    simp_rw [hval_pos] at htend_pos
    simp_rw [hval_neg] at htend_neg
    have h1 : c = X ![0, 0, 0] 0 := tendsto_nhds_unique tendsto_const_nhds htend_pos
    have h2 : (0 : ℝ) = X ![0, 0, 0] 0 := tendsto_nhds_unique tendsto_const_nhds htend_neg
    linarith
  have hcr_zero : cr = 0 :=
    hconst_zero_of_signs XL cr hXL (fun p hp hy => (hXL_pos p hp hy).1)
      (fun p hp hy => (hXL_neg p hp hy).1)
  have hcs_zero : cs = 0 :=
    hconst_zero_of_signs XR cs hXR (fun p hp hy => (hXR_pos p hp hy).1)
      (fun p hp hy => (hXR_neg p hp hy).1)
  have harm_vanish : ∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiffOn ℝ ∞ X SwitchingBoxSet →
      IsKillingFieldCoords switchGe X SwitchingBoxSet →
      (∀ p ∈ SwitchingBoxSet, 0 < p 1 → X p = 0) →
      (∀ p ∈ SwitchingBoxSet, p 1 < 0 → X p 0 = 0 ∧ X p 1 = 0) →
      ∀ p ∈ SwitchingBoxSet, X p = 0 := by
    intro X hX_cd hKX hpos hneg
    have h01 : ∀ p ∈ SwitchingBoxSet, X p 0 = 0 ∧ X p 1 = 0 := by
      intro p hp
      rcases lt_trichotomy (p 1) 0 with hy | hy | hy
      · exact hneg p hp hy
      · have hp_eq : ![p 0, 0, p 2] = p := by ext i; fin_cases i <;> simp [hy]
        have hcont : ContinuousAt (fun t : ℝ => X ![p 0, t, p 2]) 0 := by
          have h1 : ContinuousAt X ![p 0, 0, p 2] := by
            rw [hp_eq]
            exact hX_cd.continuousOn.continuousAt (isOpen_switchingBoxSet'.mem_nhds hp)
          have h2 : ContinuousAt (fun t : ℝ => (![p 0, t, p 2] : Fin 3 → ℝ)) 0 :=
            (hasDerivAt_line1' (p 0) 0 (p 2)).continuousAt
          exact ContinuousAt.comp (g := X) (f := fun t : ℝ => (![p 0, t, p 2] : Fin 3 → ℝ)) h1 h2
        have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (200 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (200 : ℝ) * ((n : ℝ) + 2)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
          exact tendsto_const_nhds.div_atTop h1
        have htend : Tendsto (fun n : ℕ => X ![p 0, 1 / (200 * ((n : ℝ) + 2)), p 2])
            atTop (𝓝 (X p)) := by
          rw [← hp_eq]
          exact hcont.tendsto.comp hseq
        have hval : ∀ n : ℕ, X ![p 0, 1 / (200 * ((n : ℝ) + 2)), p 2] = 0 := by
          intro n
          have hε : (0 : ℝ) < 1 / (200 * ((n : ℝ) + 2)) := by positivity
          have hlt : 1 / (200 * ((n : ℝ) + 2)) < switchingDelta := by
            unfold switchingDelta
            exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hmem : (![p 0, 1 / (200 * ((n : ℝ) + 2)), p 2] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
            refine ⟨by simpa using hp.1, ?_, by simpa using hp.2.2⟩
            change |1 / (200 * ((n : ℝ) + 2))| < switchingDelta
            rwa [abs_of_pos hε]
          exact hpos _ hmem (by simpa using hε)
        simp_rw [hval] at htend
        have hXp0 : X p = 0 := (tendsto_nhds_unique tendsto_const_nhds htend).symm
        simp [hXp0]
      · have := hpos p hp hy; simp [this]
    have hdX2 : ∀ p ∈ SwitchingBoxSet, ∀ j : Fin 3, partialDeriv3 (fun y => X y 2) j p = 0 := by
      intro p hp j
      have hkill := hKX p hp j 2
      have hpd_g_2 : partialDeriv3 (fun y => switchGe y j 2) 2 p = 0 := by
        fin_cases j <;> simp [switchGe, partialDeriv3]
        have hline : HasDerivAt (fun s : ℝ => (![p 0, p 1, s] : Fin 3 → ℝ)) (Pi.single 2 1) (p 2) :=
          hasDerivAt_line2' (p 0) (p 1) (p 2)
        have hdiff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ =>
            (switchA (y 0) (y 1) - 1) ^ 2 - switchF (y 0) (y 1) ^ 2 * y 1 ^ 2) p :=
          (by fun_prop : ContDiff ℝ ∞ _).differentiable (by decide) p
        have hpeq : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
        have hcomp := (hpeq ▸ hdiff.hasFDerivAt).comp_hasDerivAt (p 2) hline
        have hconst : (fun s : ℝ => (switchA (![p 0, p 1, s] 0) (![p 0, p 1, s] 1) - 1) ^ 2 -
            switchF (![p 0, p 1, s] 0) (![p 0, p 1, s] 1) ^ 2 * ![p 0, p 1, s] 1 ^ 2) =
            fun _ => (switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * p 1 ^ 2 := by
          funext s; simp
        have hd0 : deriv (fun s : ℝ => (switchA (![p 0, p 1, s] 0) (![p 0, p 1, s] 1) - 1) ^ 2 -
            switchF (![p 0, p 1, s] 0) (![p 0, p 1, s] 1) ^ 2 * ![p 0, p 1, s] 1 ^ 2) (p 2) = 0 := by
          rw [hconst, deriv_const]
        have hcomp' := hcomp.deriv
        rw [hpeq] at hcomp'
        exact hcomp'.symm.trans hd0
      have hpdX0 : ∀ r : Fin 3, partialDeriv3 (fun y => X y 0) r p = 0 := by
        intro r
        have hev : (fun y => X y 0) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_switchingBoxSet'.mem_nhds hp] with y hy; exact (h01 y hy).1
        unfold partialDeriv3; rw [hev.fderiv_eq]; simp
      have hpdX1 : ∀ r : Fin 3, partialDeriv3 (fun y => X y 1) r p = 0 := by
        intro r
        have hev : (fun y => X y 1) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_switchingBoxSet'.mem_nhds hp] with y hy; exact (h01 y hy).2
        unfold partialDeriv3; rw [hev.fderiv_eq]; simp
      simp only [Fin.sum_univ_three, (h01 p hp).1, (h01 p hp).2, hpd_g_2, hpdX0, hpdX1,
        zero_mul, mul_zero, add_zero, zero_add] at hkill
      have hD := switchD_pos hp
      fin_cases j <;> simp [switchGe] at hkill
      · exact hkill.resolve_left hD.ne'
      · exact hkill.resolve_left hD.ne'
      · exact hkill.resolve_left hD.ne'
    intro p hp
    have hX2_zero : X p 2 = 0 := by
      let g : ℝ → ℝ := fun t => X ![p 0, t, p 2] 2
      have hg_eq : g (p 1) = g (switchingDelta / 2) := by
        have hI : Convex ℝ (Ioo (-switchingDelta) switchingDelta) := convex_Ioo _ _
        have hp1_in : p 1 ∈ Ioo (-switchingDelta) switchingDelta := abs_lt.mp hp.2.1
        have hd2_in : switchingDelta / 2 ∈ Ioo (-switchingDelta) switchingDelta := by
          unfold switchingDelta; constructor <;> norm_num
        have hg_deriv : ∀ t ∈ Ioo (-switchingDelta) switchingDelta, HasDerivAt g 0 t := by
          intro t ht
          have ht_mem : (![p 0, t, p 2] : Fin 3 → ℝ) ∈ SwitchingBoxSet :=
            ⟨by simpa using hp.1, by simpa [abs_lt] using ht, by simpa using hp.2.2⟩
          have hX_diff : DifferentiableAt ℝ (fun y => X y 2) ![p 0, t, p 2] :=
            (differentiableAt_pi.mp ((hX_cd.differentiableOn (by decide)).differentiableAt
              (isOpen_switchingBoxSet'.mem_nhds ht_mem))) 2
          have hc : HasDerivAt ((fun y => X y 2) ∘ fun s => ![p 0, s, p 2])
              (partialDeriv3 (fun y => X y 2) 1 ![p 0, t, p 2]) t :=
            hX_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line1' (p 0) t (p 2))
          rw [hdX2 _ ht_mem 1] at hc
          exact hc
        exact hI.is_const_of_fderivWithin_eq_zero
          (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [fderivWithin_of_isOpen isOpen_Ioo ht, (hg_deriv t ht).hasFDerivAt.fderiv]
            simp)
          hp1_in hd2_in
      have hpeq : ![p 0, p 1, p 2] = p := by ext i; fin_cases i <;> rfl
      have hmem_d2 : (![p 0, switchingDelta / 2, p 2] : Fin 3 → ℝ) ∈ SwitchingBoxSet := by
        refine ⟨by simpa using hp.1, ?_, by simpa using hp.2.2⟩
        simp [switchingDelta]; norm_num
      have hzero_d2 : X ![p 0, switchingDelta / 2, p 2] = 0 :=
        hpos _ hmem_d2 (by simp [switchingDelta])
      dsimp only [g] at hg_eq
      rw [hpeq, hzero_d2] at hg_eq
      exact hg_eq
    ext i
    fin_cases i
    · exact (h01 p hp).1
    · exact (h01 p hp).2
    · exact hX2_zero
  refine ⟨fun q => by rw [hX0_eq q, hcr_zero, hcs_zero]; ext i; fin_cases i <;> rfl,
    fun p hp => ⟨?_, ?_⟩⟩
  · exact harm_vanish XL hXL hKgL
      (fun q hq hy => by
        obtain ⟨h0, h1, h2⟩ := hXL_pos q hq hy
        ext i; fin_cases i <;> simp [h0, h1, h2, hcr_zero, hcs_zero])
      hXL_neg p hp
  · exact harm_vanish XR hXR hKgR
      (fun q hq hy => by
        obtain ⟨h0, h1, h2⟩ := hXR_pos q hq hy
        ext i; fin_cases i <;> simp [h0, h1, h2, hcr_zero, hcs_zero])
      hXR_neg p hp

/-! ### Part 5: Final assembly `prop_1_3_noncompact_sharpness` -/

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
      (∀ p ∈ SwitchingBoxSet, XL p = 0 ∧ XR p = 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := switching_metrics_props
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := switching_chambers_props
  exact ⟨prop_1_3_manifold_topology, h1, h2, h3, h4, h5, h6, h7,
    c1, c2, c3, c4, c5, c6, c7, switching_killing_zero⟩

end BurnsMatveev.Proofs
