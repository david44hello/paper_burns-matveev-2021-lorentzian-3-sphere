module

/-
BurnsMatveev/Proofs/SwitchingProjective.lean — pointwise bounds, explicit `gbar`
formulas, Lorentzian signature, Benenti tensor identity, and the general coordinate
Sinjukov-to-projective-equivalence theorem for Proposition 1.3.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.NoncompactSwitching
public import BurnsMatveev.Proofs.Prop13Noncompact
public import BurnsMatveev.Proofs.SwitchingProfile
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff
open Set Filter Topology

/-! ### Part 1: Basic bounds on `M₀` and `SwitchingBoxSet` -/

lemma flatBump_nonneg (v : ℝ) : 0 ≤ flatBump v := by
  unfold flatBump
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma flatBump_le_one (v : ℝ) : flatBump v ≤ 1 := by
  unfold flatBump
  split_ifs
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · exact zero_le_one

lemma flatBump_pos_of_neg {v : ℝ} (hv : v < 0) : 0 < flatBump v := by
  unfold flatBump
  rw [ite_eq_left_iff.mpr fun h => absurd hv h]
  exact Real.exp_pos _

lemma flatBump_eq_zero_of_nonneg {v : ℝ} (hv : 0 ≤ v) : flatBump v = 0 := by
  unfold flatBump
  exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv)

lemma exp_bound_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    1 / 3 < Real.exp x ∧ Real.exp x < 3 := by
  have hx' := abs_lt.mp hx
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hhi : Real.exp x < 3 := lt_trans (Real.exp_lt_exp.mpr hx'.2) he
  have hlo : 1 / 3 < Real.exp x := by
    have h1 : Real.exp (-1) < Real.exp x := Real.exp_lt_exp.mpr hx'.1
    rw [Real.exp_neg] at h1
    have h2 : (1 : ℝ) / 3 < (Real.exp 1)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he
    exact lt_trans h2 h1
  exact ⟨hlo, hhi⟩

lemma switchF_bounds {x y : ℝ} (hx : |x| < 1) :
    1 / 3 < switchF x y ∧ switchF x y < 5 := by
  have h1 := exp_bound_of_abs_lt_one hx
  have h2 := exp_bound_of_abs_lt_one (by rwa [abs_neg] : |-x| < 1)
  have hb0 := flatBump_nonneg (y * Real.exp (-x))
  have hb1 := flatBump_le_one (y * Real.exp (-x))
  unfold switchF
  constructor
  · have : 0 ≤ (1 / 2 : ℝ) * Real.exp (-x) * flatBump (y * Real.exp (-x)) := by positivity
    linarith
  · have : (1 / 2 : ℝ) * Real.exp (-x) * flatBump (y * Real.exp (-x)) ≤ (1 / 2 : ℝ) * 3 * 1 := by
      nlinarith [h2.2, hb0, hb1]
    linarith

lemma switchA_abs_lt {x y : ℝ} (hx : |x| < 1) (hy : |y| < switchingDelta) :
    |switchA x y| < 1 / 20 := by
  have h1 := exp_bound_of_abs_lt_one hx
  have h2 := exp_bound_of_abs_lt_one (by rwa [abs_neg] : |-x| < 1)
  have hb0 := flatBump_nonneg (y * Real.exp (-x))
  have hb1 := flatBump_le_one (y * Real.exp (-x))
  have hy' : |y| < 1 / 200 := by simpa [switchingDelta] using hy
  unfold switchA
  have htri : |y * Real.exp x - (1 / 2 : ℝ) * y * Real.exp (-x) * flatBump (y * Real.exp (-x))| ≤
      |y| * Real.exp x + (1 / 2 : ℝ) * |y| * Real.exp (-x) * flatBump (y * Real.exp (-x)) := by
    calc |y * Real.exp x - (1 / 2 : ℝ) * y * Real.exp (-x) * flatBump (y * Real.exp (-x))|
        ≤ |y * Real.exp x| + |(1 / 2 : ℝ) * y * Real.exp (-x) * flatBump (y * Real.exp (-x))| :=
          abs_sub _ _
      _ = |y| * Real.exp x + (1 / 2 : ℝ) * |y| * Real.exp (-x) * flatBump (y * Real.exp (-x)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos x), abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos (-x)),
            abs_of_nonneg hb0]
  have hA : |y| * Real.exp x < (1 / 200 : ℝ) * 3 := by nlinarith [abs_nonneg y, h1.2]
  have hB1 : (1 / 2 : ℝ) * |y| * Real.exp (-x) ≤ (1 / 2 : ℝ) * (1 / 200 : ℝ) * 3 := by
    nlinarith [abs_nonneg y, h2.2]
  have hB2 : (1 / 2 : ℝ) * |y| * Real.exp (-x) * flatBump (y * Real.exp (-x)) ≤
      (1 / 2 : ℝ) * |y| * Real.exp (-x) * 1 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * |y| * Real.exp (-x) := by positivity
    nlinarith
  linarith

lemma switchFy_abs_lt {x y : ℝ} (hx : |x| < 1) (hy : |y| < switchingDelta) :
    |switchF x y * y| < 1 / 20 := by
  have hF := switchF_bounds (y := y) hx
  have hy' : |y| < 1 / 200 := by simpa [switchingDelta] using hy
  rw [abs_mul, abs_of_pos (by linarith [hF.1])]
  nlinarith [abs_nonneg y, hF.2]

lemma switchD_pos {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) :
    0 < (switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 := by
  have ha := abs_lt.mp (switchA_abs_lt hp.1 hp.2.1)
  have hFy := abs_lt.mp (switchFy_abs_lt hp.1 hp.2.1)
  have h1 : (switchA (p 0) (p 1) - 1) ^ 2 > (19 / 20 : ℝ) ^ 2 := by nlinarith
  have h2 : switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    have : (switchF (p 0) (p 1) * p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by nlinarith
    linarith [show switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 = (switchF (p 0) (p 1) * p 1) ^ 2 by ring]
  linarith

lemma switchDL_pos {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) :
    0 < (switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 := by
  have ha := abs_lt.mp (switchA_abs_lt hp.1 hp.2.1)
  have hFy := abs_lt.mp (switchFy_abs_lt hp.1 hp.2.1)
  have h1 : (switchA (p 0) (p 1) + 2) ^ 2 > (39 / 20 : ℝ) ^ 2 := by nlinarith
  have h2 : switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    have : (switchF (p 0) (p 1) * p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by nlinarith
    linarith [show switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 = (switchF (p 0) (p 1) * p 1) ^ 2 by ring]
  linarith

lemma switchDR_pos {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) :
    0 < (3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 := by
  have ha := abs_lt.mp (switchA_abs_lt hp.1 hp.2.1)
  have hFy := abs_lt.mp (switchFy_abs_lt hp.1 hp.2.1)
  have h1 : (3 - switchA (p 0) (p 1)) ^ 2 > (59 / 20 : ℝ) ^ 2 := by nlinarith
  have h2 : switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by
    have : (switchF (p 0) (p 1) * p 1) ^ 2 < (1 / 20 : ℝ) ^ 2 := by nlinarith
    linarith [show switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 = (switchF (p 0) (p 1) * p 1) ^ 2 by ring]
  linarith

lemma switchLamPlus_eq (x y : ℝ) :
    switchA x y + switchF x y * y = 2 * y * Real.exp x := by
  unfold switchA switchF; ring

lemma switchLamMinus_eq (x y : ℝ) :
    switchA x y - switchF x y * y = -y * Real.exp (-x) * flatBump (y * Real.exp (-x)) := by
  unfold switchA switchF; ring

lemma switchLamPlus_abs_lt {x y : ℝ} (hx : |x| < 1) (hy : |y| < switchingDelta) :
    |2 * y * Real.exp x| < 1 / 10 := by
  rw [← switchLamPlus_eq]
  have h1 := switchA_abs_lt hx hy
  have h2 := switchFy_abs_lt hx hy
  linarith [abs_add_le (switchA x y) (switchF x y * y)]

lemma switchLamMinus_abs_lt {x y : ℝ} (hx : |x| < 1) (hy : |y| < switchingDelta) :
    |-y * Real.exp (-x) * flatBump (y * Real.exp (-x))| < 1 / 10 := by
  rw [← switchLamMinus_eq]
  have h1 := switchA_abs_lt hx hy
  have h2 := switchFy_abs_lt hx hy
  linarith [abs_sub (switchA x y) (switchF x y * y)]

/-! ### Part 2: Determinants, explicit formulas for `gbar`, Lorentzian signature, Benenti tensor -/

lemma switchA0_det (p : Fin 3 → ℝ) :
    (switchA0 p).det = 6 * (switchingTau (p 1) + 2) := by
  unfold switchA0 switchL0
  rw [Matrix.det_fin_three]
  simp [Matrix.diagonal]
  ring

lemma switchA0_det_pos (p : Fin 3 → ℝ) : 0 < (switchA0 p).det := by
  rw [switchA0_det]
  linarith [(prop_1_3_tau_properties.2.2.1 (p 1)).1]

lemma switchGbar0_eq (p : Fin 3 → ℝ) :
    switchGbar0 p =
      let τ := switchingTau (p 1)
      Matrix.diagonal ![τ / (12 * (τ + 2)), -(τ * (1 - τ)) / (6 * (τ + 2) ^ 2),
        (1 - τ) / (18 * (τ + 2))] := by
  have hτ0 : 0 < switchingTau (p 1) := (prop_1_3_tau_properties.2.2.1 (p 1)).1
  have hτ2 : switchingTau (p 1) + 2 ≠ 0 := by linarith
  have hinv : (switchA0 p)⁻¹ =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (switchingTau (p 1) + 2)⁻¹, (3 : ℝ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [switchA0, switchL0, Matrix.diagonal, Matrix.mul_apply] <;>
      first | (norm_num; done) | exact mul_inv_cancel₀ hτ2
  unfold switchGbar0 metricFromBenenti
  rw [switchA0_det, abs_of_pos (by linarith : 0 < 6 * (switchingTau (p 1) + 2)), hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [switchG0, Matrix.diagonal, Matrix.mul_apply] <;>
    field_simp [hτ2] <;> ring

lemma switchAeLeft_det (p : Fin 3 → ℝ) :
    (switchAeLeft p).det =
      3 * ((switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2) := by
  unfold switchAeLeft switchLe
  rw [Matrix.det_fin_three]
  simp
  ring

lemma switchAeRight_det (p : Fin 3 → ℝ) :
    (switchAeRight p).det =
      2 * ((3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2) := by
  unfold switchAeRight switchLeRight switchLe
  rw [Matrix.det_fin_three]
  simp
  ring

lemma switchGe_det (p : Fin 3 → ℝ) :
    (switchGe p).det =
      -(switchF (p 0) (p 1) ^ 2 *
        ((switchA (p 0) (p 1) - 1) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2) ^ 2) := by
  unfold switchGe
  rw [Matrix.det_fin_three]
  simp
  ring

lemma switchGbarLeft_eq {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) :
    switchGbarLeft p =
      let F := switchF (p 0) (p 1)
      let a := switchA (p 0) (p 1)
      let y := p 1
      let dL := (a + 2) ^ 2 - F ^ 2 * y ^ 2
      !![F ^ 2 * y ^ 2 / dL ^ 2,
         (F * (a - 1) * (a + 2) - F ^ 3 * y ^ 2) / (3 * dL ^ 2), 0;
         (F * (a - 1) * (a + 2) - F ^ 3 * y ^ 2) / (3 * dL ^ 2),
         F ^ 2 / dL ^ 2, 0;
         0, 0, ((a - 1) ^ 2 - F ^ 2 * y ^ 2) / (9 * dL)] := by
  have hdL : 0 < (switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 :=
    switchDL_pos hp
  have hdL_ne : (switchA (p 0) (p 1) + 2) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 ≠ 0 := hdL.ne'
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  let y := p 1
  let dL := (a + 2) ^ 2 - F ^ 2 * y ^ 2
  have hinv : (switchAeLeft p)⁻¹ =
      !![(a + 2) / dL, -F / dL, 0;
         -(F * y ^ 2) / dL, (a + 2) / dL, 0;
         0, 0, 1 / 3] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [switchAeLeft, switchLe, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try dsimp only [F, a, y, dL]) <;> field_simp [hdL_ne] <;> ring
  unfold switchGbarLeft metricFromBenenti
  rw [switchAeLeft_det, abs_of_pos (by linarith : 0 < 3 * dL), hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [switchGe] <;>
    (try dsimp only [F, a, y, dL]) <;> field_simp [hdL_ne] <;> ring

lemma switchGbarRight_eq {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) :
    switchGbarRight p =
      let F := switchF (p 0) (p 1)
      let a := switchA (p 0) (p 1)
      let y := p 1
      let dR := (3 - a) ^ 2 - F ^ 2 * y ^ 2
      !![F ^ 2 * y ^ 2 / dR ^ 2,
         (F ^ 3 * y ^ 2 + F * (a - 1) * (3 - a)) / (2 * dR ^ 2), 0;
         (F ^ 3 * y ^ 2 + F * (a - 1) * (3 - a)) / (2 * dR ^ 2),
         F ^ 2 / dR ^ 2, 0;
         0, 0, ((a - 1) ^ 2 - F ^ 2 * y ^ 2) / (4 * dR)] := by
  have hdR : 0 < (3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 :=
    switchDR_pos hp
  have hdR_ne : (3 - switchA (p 0) (p 1)) ^ 2 - switchF (p 0) (p 1) ^ 2 * (p 1) ^ 2 ≠ 0 := hdR.ne'
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  let y := p 1
  let dR := (3 - a) ^ 2 - F ^ 2 * y ^ 2
  have hinv : (switchAeRight p)⁻¹ =
      !![(3 - a) / dR, F / dR, 0;
         (F * y ^ 2) / dR, (3 - a) / dR, 0;
         0, 0, 1 / 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [switchAeRight, switchLeRight, switchLe, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try dsimp only [F, a, y, dR]) <;> field_simp [hdR_ne] <;> ring
  unfold switchGbarRight metricFromBenenti
  rw [switchAeRight_det, abs_of_pos (by linarith : 0 < 2 * dR), hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [switchGe] <;>
    (try dsimp only [F, a, y, dR]) <;> field_simp [hdR_ne] <;> ring

lemma isLorentzian3_block (p q r s : ℝ) (hr : 0 < r) (hdet : p * r - q ^ 2 < 0)
    (hs : 0 < s) :
    IsLorentzian3 !![p, q, 0; q, r, 0; 0, 0, s] := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
  let D : ℝ := (q ^ 2 - p * r) / r
  have hD : 0 < D := div_pos (by linarith) hr
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(Real.sqrt D)⁻¹, 0, 0;
       -q / (r * Real.sqrt D), (Real.sqrt r)⁻¹, 0;
       0, 0, (Real.sqrt s)⁻¹]
  have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsr0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsD0 : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hss0 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [P]
    exact ⟨⟨hsD0, hsr0⟩, hss0⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, lorentzDiag3, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp [hsD0, hr.ne']
      have hDr : D * r = q ^ 2 - p * r := by dsimp only [D]; field_simp [hr.ne']
      nlinarith [hsD, hDr]
    · field_simp [hsD0, hsr0, hr.ne']; simp
    · field_simp [hsD0, hsr0, hr.ne']; simp
    · field_simp [hsr0]; linarith [hsr]
    · field_simp [hss0]; linarith [hss]

lemma isLorentzian3_diag_pmp (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsLorentzian3 (Matrix.diagonal ![a, -b, c]) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal], ?_⟩
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, (Real.sqrt a)⁻¹, 0;
       (Real.sqrt b)⁻¹, 0, 0;
       0, 0, (Real.sqrt c)⁻¹]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [P]
    exact ⟨⟨hsa, hsb⟩, hsc⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, lorentzDiag3, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_three]
    · field_simp [hsb]; linarith [Real.sq_sqrt hb.le]
    · field_simp [hsa]; linarith [Real.sq_sqrt ha.le]
    · field_simp [hsc]; linarith [Real.sq_sqrt hc.le]

lemma benentiTensor_metricFromBenenti (G A : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : G.det ≠ 0) (hA : 0 < A.det) :
    benentiTensor G (metricFromBenenti G A) = A := by
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have hGbar_det : (metricFromBenenti G A).det = (A.det)⁻¹ ^ 4 * G.det := by
    unfold metricFromBenenti
    rw [abs_of_pos hA, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    ring
  have hroot : |(metricFromBenenti G A).det / G.det| ^ ((1 : ℝ) / 4) = (A.det)⁻¹ := by
    rw [hGbar_det, mul_div_cancel_right₀ _ hG, abs_of_pos (pow_pos (inv_pos.mpr hA) 4),
      ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hA).le]
    norm_num
  have hinv : (metricFromBenenti G A)⁻¹ = A.det • (A * G⁻¹) := by
    apply Matrix.inv_eq_right_inv
    unfold metricFromBenenti
    rw [abs_of_pos hA]
    calc (A.det⁻¹ • (G * A⁻¹)) * (A.det • (A * G⁻¹))
        = (A.det⁻¹ * A.det) • (G * (A⁻¹ * A) * G⁻¹) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm A.det]
      _ = 1 := by
          rw [inv_mul_cancel₀ hA.ne', one_smul, Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one,
            Matrix.mul_nonsing_inv G hG_unit]
  unfold benentiTensor
  rw [hroot, hinv]
  calc A.det⁻¹ • ((A.det • (A * G⁻¹)) * G)
      = (A.det⁻¹ * A.det) • (A * (G⁻¹ * G)) := by
        simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = A := by
        rw [inv_mul_cancel₀ hA.ne', one_smul, Matrix.nonsing_inv_mul G hG_unit, Matrix.mul_one]

/-! ### Part 3: Partial derivative helpers and Sinjukov ⟹ projective equivalence -/

lemma partialDeriv3_add {f₁ f₂ : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {x : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialDeriv3 (fun y => f₁ y + f₂ y) k x = partialDeriv3 f₁ k x + partialDeriv3 f₂ k x := by
  unfold partialDeriv3
  rw [fderiv_fun_add h₁ h₂]
  rfl

lemma partialDeriv3_sub {f₁ f₂ : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {x : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialDeriv3 (fun y => f₁ y - f₂ y) k x = partialDeriv3 f₁ k x - partialDeriv3 f₂ k x := by
  unfold partialDeriv3
  rw [fderiv_fun_sub h₁ h₂]
  rfl

lemma partialDeriv3_mul {f₁ f₂ : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {x : Fin 3 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialDeriv3 (fun y => f₁ y * f₂ y) k x =
      partialDeriv3 f₁ k x * f₂ x + f₁ x * partialDeriv3 f₂ k x := by
  unfold partialDeriv3
  rw [fderiv_fun_mul h₁ h₂]
  simp [mul_comm, add_comm]

lemma partialDeriv3_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    {k : Fin 3} {x : Fin 3 → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv3 (fun y => ∑ i ∈ s, f i y) k x = ∑ i ∈ s, partialDeriv3 (f i) k x := by
  unfold partialDeriv3
  rw [fderiv_fun_sum hf]
  simp

lemma partialDeriv3_const (c : ℝ) (k : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv3 (fun _ => c) k x = 0 := by
  simp [partialDeriv3]

lemma partialDeriv3_inv {f : (Fin 3 → ℝ) → ℝ} {k : Fin 3} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0) :
    partialDeriv3 (fun y => (f y)⁻¹) k x = -(partialDeriv3 f k x) / f x ^ 2 := by
  have h1 := partialDeriv3_mul hf (hf.fun_inv h0) (k := k)
  have hconst : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with y hy
    exact mul_inv_cancel₀ hy
  have hd : partialDeriv3 (fun y => f y * (f y)⁻¹) k x = 0 := by
    unfold partialDeriv3
    rw [hconst.fderiv_eq]; simp
  rw [hd] at h1
  field_simp [h0] at h1 ⊢
  linarith

lemma satisfiesSinjukov_add_two_one
    (g L : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (U : Set (Fin 3 → ℝ))
    (hL : ∀ x ∈ U, ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => L y i j) x)
    (hSinj : SatisfiesSinjukovCoords g L U) :
    SatisfiesSinjukovCoords g (fun x => L x + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) U := by
  intro x hx k i j
  have hcov : covDerivEndo3 g (fun y => L y + (2 : ℝ) • 1) x k i j = covDerivEndo3 g L x k i j := by
    unfold covDerivEndo3
    have hpd : partialDeriv3 (fun y => (L y + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) k x =
        partialDeriv3 (fun y => L y i j) k x := by
      have hfn : (fun y => (L y + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) =
          fun y => L y i j + (2 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := rfl
      rw [hfn, partialDeriv3_add (hL x hx i j) (differentiableAt_const _), partialDeriv3_const,
        add_zero]
    rw [hpd]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hell : ∀ r, sinjukovEll3 (fun y => L y + (2 : ℝ) • 1) x r = sinjukovEll3 L x r := by
    intro r
    unfold sinjukovEll3
    have htr : (fun y => (L y + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace) =
        fun y => (L y).trace + 6 := by
      funext y
      simp [Matrix.trace, Fin.sum_univ_three]
      ring
    have hdiff_tr : DifferentiableAt ℝ (fun y => (L y).trace) x := by
      have : (fun y => (L y).trace) = fun y => ∑ m : Fin 3, L y m m := by
        funext y; simp [Matrix.trace]
      rw [this]
      exact DifferentiableAt.fun_sum fun m _ => hL x hx m m
    rw [htr, partialDeriv3_add hdiff_tr (differentiableAt_const _), partialDeriv3_const, add_zero]
  have hsharp : sinjukovEllSharp3 g (fun y => L y + (2 : ℝ) • 1) x i = sinjukovEllSharp3 g L x i := by
    unfold sinjukovEllSharp3
    simp_rw [hell]
  rw [hcov, hell, hsharp]
  exact hSinj x hx k i j

lemma partialDeriv3_det3 (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    {x : Fin 3 → ℝ} (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => A y i j) x) (k : Fin 3) :
    partialDeriv3 (fun y => (A y).det) k x =
      ∑ r : Fin 3, ∑ s : Fin 3, (A x).adjugate s r * partialDeriv3 (fun y => A y r s) k x := by
  have hdet_fn : (fun y => (A y).det) = fun y =>
      A y 0 0 * A y 1 1 * A y 2 2 - A y 0 0 * A y 1 2 * A y 2 1 -
      A y 0 1 * A y 1 0 * A y 2 2 + A y 0 1 * A y 1 2 * A y 2 0 +
      A y 0 2 * A y 1 0 * A y 2 1 - A y 0 2 * A y 1 1 * A y 2 0 := by
    funext y; rw [Matrix.det_fin_three]
  rw [hdet_fn]
  have d : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x := hA
  repeat first
    | rw [partialDeriv3_add (by fun_prop) (by fun_prop)]
    | rw [partialDeriv3_sub (by fun_prop) (by fun_prop)]
    | rw [partialDeriv3_mul (by fun_prop) (by fun_prop)]
  simp [Fin.sum_univ_three, Matrix.adjugate_fin_three]
  ring

lemma sinjukov_implies_projectivelyEquiv
    (g A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (U : Set (Fin 3 → ℝ))
    (hU : IsOpen U)
    (hg_diff : ∀ x ∈ U, ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => g y i j) x)
    (hA_diff : ∀ x ∈ U, ∀ i j : Fin 3, DifferentiableAt ℝ (fun y => A y i j) x)
    (hg_symm : ∀ x ∈ U, (g x).IsSymm)
    (hg_det : ∀ x ∈ U, (g x).det ≠ 0)
    (hA_det : ∀ x ∈ U, 0 < (A x).det)
    (hA_sa : ∀ x ∈ U, (g x * A x).IsSymm)
    (hSinj : SatisfiesSinjukovCoords g A U) :
    IsProjectivelyEquivCoords g (fun x => metricFromBenenti (g x) (A x)) U := by
  let gbar : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => metricFromBenenti (g x) (A x)
  let ψ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x j => -∑ m : Fin 3, (A x)⁻¹ m j * sinjukovEll3 A x m
  refine ⟨ψ, fun x hx k i j => ?_⟩
  have hgu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hg_det x hx)
  have hAu : IsUnit (A x).det := isUnit_iff_ne_zero.mpr (hA_det x hx).ne'
  have hgs : ∀ a b, g x a b = g x b a := fun a b => by
    simpa using congr_fun (congr_fun (hg_symm x hx) b) a
  have hginv_mul : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hgu
  have hg_mul_inv : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hgu
  have hAinv_mul : (A x)⁻¹ * A x = 1 := Matrix.nonsing_inv_mul (A x) hAu
  have hA_mul_inv : A x * (A x)⁻¹ = 1 := Matrix.mul_nonsing_inv (A x) hAu
  have hgAinv_symm : (g x * (A x)⁻¹).IsSymm := by
    have h1 : (A x)ᵀ * g x = g x * A x := by
      have h := (hA_sa x hx).eq
      rwa [Matrix.transpose_mul, (hg_symm x hx).eq] at h
    have h2 : (A x)⁻¹ᵀ * g x = g x * (A x)⁻¹ := by
      have hleft : (A x)⁻¹ᵀ * (A x)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hA_mul_inv, Matrix.transpose_one]
      calc (A x)⁻¹ᵀ * g x
          = (A x)⁻¹ᵀ * (g x * (A x * (A x)⁻¹)) := by rw [hA_mul_inv, Matrix.mul_one]
        _ = (A x)⁻¹ᵀ * ((g x * A x) * (A x)⁻¹) := by rw [Matrix.mul_assoc]
        _ = (A x)⁻¹ᵀ * (((A x)ᵀ * g x) * (A x)⁻¹) := by rw [← h1]
        _ = ((A x)⁻¹ᵀ * (A x)ᵀ) * (g x * (A x)⁻¹) := by simp [Matrix.mul_assoc]
        _ = g x * (A x)⁻¹ := by rw [hleft, Matrix.one_mul]
    rw [Matrix.IsSymm, Matrix.transpose_mul, (hg_symm x hx).eq]
    exact h2
  have hgb_symm : ∀ a b, gbar x a b = gbar x b a := fun a b => by
    have hs : (gbar x).IsSymm := by
      unfold gbar metricFromBenenti
      exact hgAinv_symm.smul _
    simpa using congr_fun (congr_fun hs b) a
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
  have hdetA_diff : DifferentiableAt ℝ (fun y => (A y).det) x := by
    have hdet_fn : (fun y => (A y).det) = fun y =>
        A y 0 0 * A y 1 1 * A y 2 2 - A y 0 0 * A y 1 2 * A y 2 1 -
        A y 0 1 * A y 1 0 * A y 2 2 + A y 0 1 * A y 1 2 * A y 2 0 +
        A y 0 2 * A y 1 0 * A y 2 1 - A y 0 2 * A y 1 1 * A y 2 0 := by
      funext y; rw [Matrix.det_fin_three]
    rw [hdet_fn]
    have d := hA_diff x hx
    fun_prop
  have hAinv_diff : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => (A y)⁻¹ a b) x := by
    intro a b
    have hev : (fun y => (A y)⁻¹ a b) =ᶠ[𝓝 x] fun y => (A y).det⁻¹ * (A y).adjugate a b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      simp [Matrix.smul_apply, smul_eq_mul]
    apply DifferentiableAt.congr_of_eventuallyEq _ hev
    have hadj : DifferentiableAt ℝ (fun y => (A y).adjugate a b) x := by
      have d := hA_diff x hx
      fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
    exact (hdetA_diff.fun_inv (hA_det x hx).ne').fun_mul hadj
  have hpd_Ainv : ∀ (r a b : Fin 3),
      partialDeriv3 (fun y => (A y)⁻¹ a b) r x =
        -∑ p : Fin 3, ∑ q : Fin 3,
          (A x)⁻¹ a p * partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b := by
    intro r a b
    have hprod_d : ∀ p : Fin 3,
        ∑ q : Fin 3, (partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b +
          A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) r x) = 0 := by
      intro p
      have hev : (fun y => ∑ q : Fin 3, A y p q * (A y)⁻¹ q b) =ᶠ[𝓝 x]
          fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) p b := by
        filter_upwards [hU.mem_nhds hx] with y hy
        have hmul := Matrix.mul_nonsing_inv (A y) (isUnit_iff_ne_zero.mpr (hA_det y hy).ne')
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hmul p) b
      have hd0 : partialDeriv3 (fun y => ∑ q : Fin 3, A y p q * (A y)⁻¹ q b) r x = 0 := by
        unfold partialDeriv3
        rw [hev.fderiv_eq]; simp
      rw [partialDeriv3_sum Finset.univ (fun q y => A y p q * (A y)⁻¹ q b)
        (fun q _ => (hA_diff x hx p q).fun_mul (hAinv_diff q b))] at hd0
      simpa only [partialDeriv3_mul (hA_diff x hx p _) (hAinv_diff _ b)] using hd0
    have hcomb : ∑ p : Fin 3, (A x)⁻¹ a p *
        (∑ q : Fin 3, (partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b +
          A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) r x)) = 0 := by
      simp [hprod_d]
    have hterm2 : ∑ p : Fin 3, (A x)⁻¹ a p *
        ∑ q : Fin 3, A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) r x =
        partialDeriv3 (fun y => (A y)⁻¹ a b) r x := by
      calc ∑ p : Fin 3, (A x)⁻¹ a p * ∑ q : Fin 3, A x p q * partialDeriv3 (fun y => (A y)⁻¹ q b) r x
          = ∑ q : Fin 3, (∑ p : Fin 3, (A x)⁻¹ a p * A x p q) *
              partialDeriv3 (fun y => (A y)⁻¹ q b) r x := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ = ∑ q : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) a q *
              partialDeriv3 (fun y => (A y)⁻¹ q b) r x := by
            congr 1; funext q
            have := congr_fun (congr_fun hAinv_mul a) q
            simpa [Matrix.mul_apply] using congr_arg (· * partialDeriv3 (fun y => (A y)⁻¹ q b) r x) this
        _ = partialDeriv3 (fun y => (A y)⁻¹ a b) r x := by
            simp [Matrix.one_apply]
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib] at hcomb
    rw [hterm2] at hcomb
    have hterm1 : ∑ p : Fin 3, (A x)⁻¹ a p *
        ∑ q : Fin 3, partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b =
        ∑ p : Fin 3, ∑ q : Fin 3,
          (A x)⁻¹ a p * partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b := by
      congr 1; funext p; rw [Finset.mul_sum]; congr 1; funext q; ring
    rw [hterm1] at hcomb
    linarith
  have hmc_g : ∀ r a b : Fin 3,
      partialDeriv3 (fun y => g y a b) r x =
        ∑ m : Fin 3, christoffel3 g x m r a * g x m b +
        ∑ m : Fin 3, christoffel3 g x m r b * g x a m := by
    intro r a b
    have hsum1 : ∀ p q c : Fin 3,
        ∑ m : Fin 3, christoffel3 g x m p q * g x m c =
          (1 / 2 : ℝ) * (partialDeriv3 (fun y => g y q c) p x +
            partialDeriv3 (fun y => g y p c) q x -
            partialDeriv3 (fun y => g y p q) c x) := by
      intro p q c
      have hchr_def : ∀ m : Fin 3, christoffel3 g x m p q * g x m c =
          ∑ s : Fin 3, (1 / 2 : ℝ) * (g x)⁻¹ m s *
            (partialDeriv3 (fun y => g y q s) p x + partialDeriv3 (fun y => g y p s) q x -
              partialDeriv3 (fun y => g y p q) s x) * g x m c := by
        intro m
        unfold christoffel3
        rw [Finset.mul_sum, Finset.sum_mul]
        congr 1; funext s; ring
      simp_rw [hchr_def]
      rw [Finset.sum_comm]
      have hinner : ∀ s : Fin 3, ∑ m : Fin 3,
          (1 / 2 : ℝ) * (g x)⁻¹ m s *
            (partialDeriv3 (fun y => g y q s) p x + partialDeriv3 (fun y => g y p s) q x -
              partialDeriv3 (fun y => g y p q) s x) * g x m c =
          (1 / 2 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) c s *
            (partialDeriv3 (fun y => g y q s) p x + partialDeriv3 (fun y => g y p s) q x -
              partialDeriv3 (fun y => g y p q) s x) := by
        intro s
        have hg_inv_s : ∑ m : Fin 3, g x c m * (g x)⁻¹ m s = (1 : Matrix (Fin 3) (Fin 3) ℝ) c s := by
          simpa [Matrix.mul_apply] using congr_fun (congr_fun hg_mul_inv c) s
        have hfac : ∑ m : Fin 3, (1 / 2 : ℝ) * (g x)⁻¹ m s *
            (partialDeriv3 (fun y => g y q s) p x + partialDeriv3 (fun y => g y p s) q x -
              partialDeriv3 (fun y => g y p q) s x) * g x m c =
            (1 / 2 : ℝ) * (∑ m : Fin 3, g x c m * (g x)⁻¹ m s) *
              (partialDeriv3 (fun y => g y q s) p x + partialDeriv3 (fun y => g y p s) q x -
                partialDeriv3 (fun y => g y p q) s x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          congr 1; funext m; rw [hgs m c]; ring
        rw [hfac, hg_inv_s]
      simp_rw [hinner, Matrix.one_apply]
      simp
    have h1 := hsum1 r a b
    have h2 : ∑ m : Fin 3, christoffel3 g x m r b * g x a m =
        (1 / 2 : ℝ) * (partialDeriv3 (fun y => g y b a) r x +
          partialDeriv3 (fun y => g y r a) b x -
          partialDeriv3 (fun y => g y r b) a x) := by
      have : ∀ m, g x a m = g x m a := fun m => hgs a m
      simp_rw [this]
      exact hsum1 r b a
    rw [h1, h2]
    have hsym_pd : ∀ u v w, partialDeriv3 (fun y => g y u v) w x =
        partialDeriv3 (fun y => g y v u) w x := by
      intro u v w
      have hev : (fun y => g y u v) =ᶠ[𝓝 x] fun y => g y v u := by
        filter_upwards [hU.mem_nhds hx] with y hy
        simpa using congr_fun (congr_fun (hg_symm y hy) v) u
      unfold partialDeriv3
      rw [hev.fderiv_eq]
    rw [hsym_pd b a r, hsym_pd r a b, hsym_pd r b a]
    ring
  have hpd_det : ∀ r : Fin 3,
      partialDeriv3 (fun y => (A y).det) r x = -2 * (A x).det * ψ x r := by
    intro r
    rw [partialDeriv3_det3 A (hA_diff x hx) r]
    have hadj : ∀ s p, (A x).adjugate s p = (A x).det * (A x)⁻¹ s p := by
      intro s p
      have h1 : (A x)⁻¹ = (A x).det⁻¹ • (A x).adjugate := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have h2 := congr_fun (congr_fun h1 s) p
      simp only [Matrix.smul_apply, smul_eq_mul] at h2
      rw [h2]; field_simp [(hA_det x hx).ne']
    simp_rw [hadj]
    have hpdA : ∀ p s, partialDeriv3 (fun y => A y p s) r x =
        sinjukovEll3 A x s * (if p = r then 1 else 0) +
        g x r s * sinjukovEllSharp3 g A x p -
        ∑ m : Fin 3, christoffel3 g x p r m * A x m s +
        ∑ m : Fin 3, christoffel3 g x m r s * A x p m := by
      intro p s
      have hs := hSinj x hx r p s
      unfold covDerivEndo3 at hs
      linarith
    have htr : ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * partialDeriv3 (fun y => A y p s) r x =
        -2 * ψ x r := by
      simp_rw [hpdA]
      have hcomm : ∑ p : Fin 3, ∑ s : Fin 3,
          (A x)⁻¹ s p * (-∑ m : Fin 3, christoffel3 g x p r m * A x m s +
            ∑ m : Fin 3, christoffel3 g x m r s * A x p m) = 0 := by
        have h1 : ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p *
            ∑ m : Fin 3, christoffel3 g x p r m * A x m s =
            ∑ m : Fin 3, christoffel3 g x m r m := by
          calc ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * ∑ m : Fin 3, christoffel3 g x p r m * A x m s
              = ∑ p : Fin 3, ∑ m : Fin 3, christoffel3 g x p r m *
                  (∑ s : Fin 3, A x m s * (A x)⁻¹ s p) := by
                congr 1; funext p
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                congr 1; funext m; congr 1; funext s; ring
            _ = ∑ p : Fin 3, ∑ m : Fin 3, christoffel3 g x p r m *
                  (1 : Matrix (Fin 3) (Fin 3) ℝ) m p := by
                congr 1; funext p; congr 1; funext m
                have := congr_fun (congr_fun hA_mul_inv m) p
                simpa [Matrix.mul_apply] using congr_arg (christoffel3 g x p r m * ·) this
            _ = ∑ p : Fin 3, christoffel3 g x p r p := by simp [Matrix.one_apply]
        have h2 : ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p *
            ∑ m : Fin 3, christoffel3 g x m r s * A x p m =
            ∑ m : Fin 3, christoffel3 g x m r m := by
          calc ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * ∑ m : Fin 3, christoffel3 g x m r s * A x p m
              = ∑ s : Fin 3, ∑ m : Fin 3, christoffel3 g x m r s *
                  (∑ p : Fin 3, (A x)⁻¹ s p * A x p m) := by
                rw [Finset.sum_comm]
                congr 1; funext s
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                congr 1; funext m; congr 1; funext p; ring
            _ = ∑ s : Fin 3, ∑ m : Fin 3, christoffel3 g x m r s *
                  (1 : Matrix (Fin 3) (Fin 3) ℝ) s m := by
                congr 1; funext s; congr 1; funext m
                have := congr_fun (congr_fun hAinv_mul s) m
                simpa [Matrix.mul_apply] using congr_arg (christoffel3 g x m r s * ·) this
            _ = ∑ s : Fin 3, christoffel3 g x s r s := by simp [Matrix.one_apply]
        calc ∑ p : Fin 3, ∑ s : Fin 3,
              (A x)⁻¹ s p * (-∑ m : Fin 3, christoffel3 g x p r m * A x m s +
                ∑ m : Fin 3, christoffel3 g x m r s * A x p m)
            = -(∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p *
                ∑ m : Fin 3, christoffel3 g x p r m * A x m s) +
              (∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p *
                ∑ m : Fin 3, christoffel3 g x m r s * A x p m) := by
              simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          _ = 0 := by rw [h1, h2]; ring
      have hterm1 : ∑ p : Fin 3, ∑ s : Fin 3,
          (A x)⁻¹ s p * (sinjukovEll3 A x s * (if p = r then 1 else 0)) = -ψ x r := by
        dsimp only [ψ]
        rw [neg_neg, Finset.sum_comm]
        congr 1; funext s
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hterm2 : ∑ p : Fin 3, ∑ s : Fin 3,
          (A x)⁻¹ s p * (g x r s * sinjukovEllSharp3 g A x p) = -ψ x r := by
        have hsa_inv : ∀ p, ∑ s : Fin 3, g x r s * (A x)⁻¹ s p =
            ∑ s : Fin 3, g x p s * (A x)⁻¹ s r := by
          intro p
          have h := congr_fun (congr_fun hgAinv_symm.eq r) p
          simpa [Matrix.mul_apply] using h.symm
        calc ∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * (g x r s * sinjukovEllSharp3 g A x p)
            = ∑ p : Fin 3, (∑ s : Fin 3, g x r s * (A x)⁻¹ s p) * sinjukovEllSharp3 g A x p := by
              congr 1; funext p; rw [Finset.sum_mul]; congr 1; funext s; ring
          _ = ∑ p : Fin 3, (∑ s : Fin 3, g x p s * (A x)⁻¹ s r) * sinjukovEllSharp3 g A x p := by
              simp_rw [hsa_inv]
          _ = ∑ s : Fin 3, (A x)⁻¹ s r * (∑ p : Fin 3, g x p s * sinjukovEllSharp3 g A x p) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              congr 1; funext s; congr 1; funext p; ring
          _ = ∑ s : Fin 3, (A x)⁻¹ s r * sinjukovEll3 A x s := by
              congr 1; funext s; congr 1
              unfold sinjukovEllSharp3
              calc ∑ p : Fin 3, g x p s * ∑ m : Fin 3, (g x)⁻¹ p m * sinjukovEll3 A x m
                  = ∑ m : Fin 3, (∑ p : Fin 3, g x s p * (g x)⁻¹ p m) * sinjukovEll3 A x m := by
                    simp_rw [Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm]
                    congr 1; funext m; congr 1; funext p; rw [hgs p s]; ring
                _ = ∑ m : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) s m * sinjukovEll3 A x m := by
                    congr 1; funext m
                    have := congr_fun (congr_fun hg_mul_inv s) m
                    simpa [Matrix.mul_apply] using congr_arg (· * sinjukovEll3 A x m) this
                _ = sinjukovEll3 A x s := by simp [Matrix.one_apply]
          _ = -ψ x r := by dsimp only [ψ]; ring
      have hsplit : ∑ p : Fin 3, ∑ s : Fin 3,
          (A x)⁻¹ s p * (sinjukovEll3 A x s * (if p = r then 1 else 0) +
            g x r s * sinjukovEllSharp3 g A x p -
            ∑ m : Fin 3, christoffel3 g x p r m * A x m s +
            ∑ m : Fin 3, christoffel3 g x m r s * A x p m) =
          (∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * (sinjukovEll3 A x s * (if p = r then 1 else 0))) +
          (∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p * (g x r s * sinjukovEllSharp3 g A x p)) +
          (∑ p : Fin 3, ∑ s : Fin 3, (A x)⁻¹ s p *
            (-∑ m : Fin 3, christoffel3 g x p r m * A x m s +
              ∑ m : Fin 3, christoffel3 g x m r s * A x p m)) := by
        simp only [← Finset.sum_add_distrib]
        congr 1; funext p; congr 1; funext s; ring
      rw [hsplit, hterm1, hterm2, hcomm]; ring
    calc ∑ p : Fin 3, ∑ s : Fin 3, (A x).det * (A x)⁻¹ s p * partialDeriv3 (fun y => A y p s) r x
        = (A x).det * ∑ p : Fin 3, ∑ s : Fin 3,
            (A x)⁻¹ s p * partialDeriv3 (fun y => A y p s) r x := by
          rw [Finset.mul_sum]; congr 1; funext p; rw [Finset.mul_sum]; congr 1; funext s; ring
      _ = -2 * (A x).det * ψ x r := by rw [htr]; ring
  have hgb_def : ∀ u v, gbar x u v = (A x).det⁻¹ * ∑ c : Fin 3, g x u c * (A x)⁻¹ c v := by
    intro u v
    unfold gbar metricFromBenenti
    rw [abs_of_pos (hA_det x hx)]
    simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  have hcov_gb : ∀ r a b : Fin 3,
      partialDeriv3 (fun y => gbar y a b) r x -
        ∑ m : Fin 3, christoffel3 g x m r a * gbar x m b -
        ∑ m : Fin 3, christoffel3 g x m r b * gbar x a m =
      2 * ψ x r * gbar x a b + ψ x a * gbar x r b + ψ x b * gbar x r a := by
    intro r a b
    have hev_gb : (fun y => gbar y a b) =ᶠ[𝓝 x]
        fun y => (A y).det⁻¹ * ∑ c : Fin 3, g y a c * (A y)⁻¹ c b := by
      filter_upwards [hU.mem_nhds hx] with y hy
      unfold gbar metricFromBenenti
      rw [abs_of_pos (hA_det y hy)]
      simp [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    have hdiff_sum : DifferentiableAt ℝ (fun y => ∑ c : Fin 3, g y a c * (A y)⁻¹ c b) x :=
      DifferentiableAt.fun_sum fun c _ => (hg_diff x hx a c).fun_mul (hAinv_diff c b)
    have hpd_gb : partialDeriv3 (fun y => gbar y a b) r x =
        2 * ψ x r * gbar x a b +
        (A x).det⁻¹ * ∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b +
        (A x).det⁻¹ * ∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x := by
      have h1 : partialDeriv3 (fun y => gbar y a b) r x =
          partialDeriv3 (fun y => (A y).det⁻¹ * ∑ c : Fin 3, g y a c * (A y)⁻¹ c b) r x := by
        unfold partialDeriv3; rw [hev_gb.fderiv_eq]
      rw [h1, partialDeriv3_mul (hdetA_diff.fun_inv (hA_det x hx).ne') hdiff_sum,
        partialDeriv3_inv hdetA_diff (hA_det x hx).ne', hpd_det r,
        partialDeriv3_sum Finset.univ (fun c y => g y a c * (A y)⁻¹ c b)
          (fun c _ => (hg_diff x hx a c).fun_mul (hAinv_diff c b))]
      have hdet_ne : (A x).det ≠ 0 := (hA_det x hx).ne'
      have hpart1 : -(-2 * (A x).det * ψ x r) / (A x).det ^ 2 *
          (∑ c : Fin 3, g x a c * (A x)⁻¹ c b) = 2 * ψ x r * gbar x a b := by
        rw [hgb_def a b]; field_simp [hdet_ne]
      rw [hpart1]
      simp_rw [partialDeriv3_mul (hg_diff x hx a _) (hAinv_diff _ b), Finset.sum_add_distrib,
        mul_add]
      ring
    rw [hpd_gb]
    have hcore :
        (∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b) +
        (∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x) -
        (∑ m : Fin 3, christoffel3 g x m r a * ∑ c : Fin 3, g x m c * (A x)⁻¹ c b) -
        (∑ m : Fin 3, christoffel3 g x m r b * ∑ c : Fin 3, g x a c * (A x)⁻¹ c m) =
        -(∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p *
            (sinjukovEll3 A x q * (if p = r then 1 else 0) +
              g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b) := by
      have hsinj_mat : ∀ p q,
          sinjukovEll3 A x q * (if p = r then 1 else 0) +
            g x r q * sinjukovEllSharp3 g A x p =
          partialDeriv3 (fun y => A y p q) r x +
            ∑ m : Fin 3, christoffel3 g x p r m * A x m q -
            ∑ m : Fin 3, christoffel3 g x m r q * A x p m := fun p q => (hSinj x hx r p q).symm
      simp_rw [hsinj_mat]
      have hR1 : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p * partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b =
          -(∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x) := by
        simp_rw [hpd_Ainv r _ b, mul_neg, Finset.sum_neg_distrib, neg_neg]
        congr 1; funext c; rw [Finset.mul_sum]; congr 1; funext p; rw [Finset.mul_sum]
        congr 1; funext q; ring
      have hR2 : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x p r m * A x m q) * (A x)⁻¹ q b =
          ∑ m : Fin 3, christoffel3 g x m r b * ∑ c : Fin 3, g x a c * (A x)⁻¹ c m := by
        calc ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
              g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x p r m * A x m q) * (A x)⁻¹ q b
            = ∑ c : Fin 3, ∑ p : Fin 3, ∑ m : Fin 3,
                g x a c * (A x)⁻¹ c p * christoffel3 g x p r m *
                  (∑ q : Fin 3, A x m q * (A x)⁻¹ q b) := by
              congr 1; funext c; congr 1; funext p
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              congr 1; funext m; congr 1; funext q; ring
          _ = ∑ c : Fin 3, ∑ p : Fin 3, ∑ m : Fin 3,
                g x a c * (A x)⁻¹ c p * christoffel3 g x p r m *
                  (1 : Matrix (Fin 3) (Fin 3) ℝ) m b := by
              congr 1; funext c; congr 1; funext p; congr 1; funext m
              have := congr_fun (congr_fun hA_mul_inv m) b
              simpa [Matrix.mul_apply] using congr_arg
                (g x a c * (A x)⁻¹ c p * christoffel3 g x p r m * ·) this
          _ = ∑ c : Fin 3, ∑ p : Fin 3, g x a c * (A x)⁻¹ c p * christoffel3 g x p r b := by
              simp [Matrix.one_apply]
          _ = ∑ m : Fin 3, christoffel3 g x m r b * ∑ c : Fin 3, g x a c * (A x)⁻¹ c m := by
              rw [Finset.sum_comm]
              congr 1; funext m; rw [Finset.mul_sum]; congr 1; funext c; ring
      have hR3 : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x m r q * A x p m) * (A x)⁻¹ q b =
          ∑ q : Fin 3, (∑ m : Fin 3, christoffel3 g x m r q * g x a m) * (A x)⁻¹ q b := by
        calc ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
              g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x m r q * A x p m) * (A x)⁻¹ q b
            = ∑ c : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
                g x a c * christoffel3 g x m r q * (A x)⁻¹ q b *
                  (∑ p : Fin 3, (A x)⁻¹ c p * A x p m) := by
              congr 1; funext c
              rw [Finset.sum_comm]
              congr 1; funext q
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              congr 1; funext m; congr 1; funext p; ring
          _ = ∑ c : Fin 3, ∑ q : Fin 3, ∑ m : Fin 3,
                g x a c * christoffel3 g x m r q * (A x)⁻¹ q b *
                  (1 : Matrix (Fin 3) (Fin 3) ℝ) c m := by
              congr 1; funext c; congr 1; funext q; congr 1; funext m
              have := congr_fun (congr_fun hAinv_mul c) m
              simpa [Matrix.mul_apply] using congr_arg
                (g x a c * christoffel3 g x m r q * (A x)⁻¹ q b * ·) this
          _ = ∑ c : Fin 3, ∑ q : Fin 3, g x a c * christoffel3 g x c r q * (A x)⁻¹ q b := by
              simp [Matrix.one_apply]
          _ = ∑ q : Fin 3, (∑ m : Fin 3, christoffel3 g x m r q * g x a m) * (A x)⁻¹ q b := by
              rw [Finset.sum_comm]
              congr 1; funext q; rw [Finset.sum_mul]; congr 1; funext m; ring
      have hL1 : ∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b =
          (∑ m : Fin 3, christoffel3 g x m r a * ∑ c : Fin 3, g x m c * (A x)⁻¹ c b) +
          (∑ q : Fin 3, (∑ m : Fin 3, christoffel3 g x m r q * g x a m) * (A x)⁻¹ q b) := by
        simp_rw [hmc_g r a _, add_mul, Finset.sum_add_distrib]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; funext m; congr 1; funext c; ring
      have hRsplit : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p *
            (partialDeriv3 (fun y => A y p q) r x +
              ∑ m : Fin 3, christoffel3 g x p r m * A x m q -
              ∑ m : Fin 3, christoffel3 g x m r q * A x p m) * (A x)⁻¹ q b =
          (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * partialDeriv3 (fun y => A y p q) r x * (A x)⁻¹ q b) +
          (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x p r m * A x m q) * (A x)⁻¹ q b) -
          (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (∑ m : Fin 3, christoffel3 g x m r q * A x p m) * (A x)⁻¹ q b) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        congr 1; funext c; congr 1; funext p; congr 1; funext q; ring
      rw [hL1, hRsplit, hR1, hR2, hR3]
      ring
    have hRHS_eval :
        -(A x).det⁻¹ * (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p *
            (sinjukovEll3 A x q * (if p = r then 1 else 0) +
              g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b) =
        ψ x a * gbar x r b + ψ x b * gbar x r a := by
      have hpartA : -(A x).det⁻¹ * (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p * (sinjukovEll3 A x q * (if p = r then 1 else 0)) * (A x)⁻¹ q b) =
          ψ x b * gbar x r a := by
        have hinner : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (sinjukovEll3 A x q * (if p = r then 1 else 0)) * (A x)⁻¹ q b =
            (∑ c : Fin 3, g x a c * (A x)⁻¹ c r) * (∑ q : Fin 3, (A x)⁻¹ q b * sinjukovEll3 A x q) := by
          calc ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
                g x a c * (A x)⁻¹ c p * (sinjukovEll3 A x q * (if p = r then 1 else 0)) * (A x)⁻¹ q b
              = ∑ c : Fin 3, ∑ p : Fin 3,
                  (if p = r then g x a c * (A x)⁻¹ c p *
                    (∑ q : Fin 3, (A x)⁻¹ q b * sinjukovEll3 A x q) else 0) := by
                congr 1; funext c; congr 1; funext p
                split_ifs
                · rw [Finset.mul_sum]; congr 1; funext q; ring
                · simp
            _ = ∑ c : Fin 3, g x a c * (A x)⁻¹ c r *
                  (∑ q : Fin 3, (A x)⁻¹ q b * sinjukovEll3 A x q) := by
                simp
            _ = (∑ c : Fin 3, g x a c * (A x)⁻¹ c r) *
                  (∑ q : Fin 3, (A x)⁻¹ q b * sinjukovEll3 A x q) := by
                rw [Finset.sum_mul]
        rw [hinner, ← hgb_symm a r, hgb_def a r]
        dsimp only [ψ]; ring
      have hpartB : -(A x).det⁻¹ * (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p * (g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b) =
          ψ x a * gbar x r b := by
        have hinner1 : ∑ c : Fin 3, ∑ p : Fin 3, g x a c * (A x)⁻¹ c p * sinjukovEllSharp3 g A x p =
            -ψ x a := by
          have hsa_inv : ∀ p, ∑ c : Fin 3, g x a c * (A x)⁻¹ c p =
              ∑ c : Fin 3, g x p c * (A x)⁻¹ c a := by
            intro p
            have h := congr_fun (congr_fun hgAinv_symm.eq a) p
            simpa [Matrix.mul_apply] using h.symm
          calc ∑ c : Fin 3, ∑ p : Fin 3, g x a c * (A x)⁻¹ c p * sinjukovEllSharp3 g A x p
              = ∑ p : Fin 3, (∑ c : Fin 3, g x a c * (A x)⁻¹ c p) * sinjukovEllSharp3 g A x p := by
                rw [Finset.sum_comm]; congr 1; funext p; rw [Finset.sum_mul]
            _ = ∑ p : Fin 3, (∑ c : Fin 3, g x p c * (A x)⁻¹ c a) * sinjukovEllSharp3 g A x p := by
                simp_rw [hsa_inv]
            _ = ∑ c : Fin 3, (A x)⁻¹ c a * (∑ p : Fin 3, g x p c * sinjukovEllSharp3 g A x p) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                congr 1; funext c; congr 1; funext p; ring
            _ = ∑ c : Fin 3, (A x)⁻¹ c a * sinjukovEll3 A x c := by
                congr 1; funext c; congr 1
                unfold sinjukovEllSharp3
                calc ∑ p : Fin 3, g x p c * ∑ m : Fin 3, (g x)⁻¹ p m * sinjukovEll3 A x m
                    = ∑ m : Fin 3, (∑ p : Fin 3, g x c p * (g x)⁻¹ p m) * sinjukovEll3 A x m := by
                      simp_rw [Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      congr 1; funext m; congr 1; funext p; rw [hgs p c]; ring
                  _ = ∑ m : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) c m * sinjukovEll3 A x m := by
                      congr 1; funext m
                      have := congr_fun (congr_fun hg_mul_inv c) m
                      simpa [Matrix.mul_apply] using congr_arg (· * sinjukovEll3 A x m) this
                  _ = sinjukovEll3 A x c := by simp [Matrix.one_apply]
            _ = -ψ x a := by dsimp only [ψ]; ring
        have hinner2 : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b =
            (∑ c : Fin 3, ∑ p : Fin 3, g x a c * (A x)⁻¹ c p * sinjukovEllSharp3 g A x p) *
            (∑ q : Fin 3, g x r q * (A x)⁻¹ q b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          congr 1; funext c; congr 1; funext p; congr 1; funext q; ring
        rw [hinner2, hinner1, hgb_def r b]
        ring
      have hsplit : ∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          g x a c * (A x)⁻¹ c p *
            (sinjukovEll3 A x q * (if p = r then 1 else 0) +
              g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b =
          (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (sinjukovEll3 A x q * (if p = r then 1 else 0)) * (A x)⁻¹ q b) +
          (∑ c : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
            g x a c * (A x)⁻¹ c p * (g x r q * sinjukovEllSharp3 g A x p) * (A x)⁻¹ q b) := by
        simp only [← Finset.sum_add_distrib]
        congr 1; funext c; congr 1; funext p; congr 1; funext q; ring
      rw [hsplit, mul_add, hpartA, hpartB]; ring
    have hmul_core := congr_arg ((A x).det⁻¹ * ·) hcore
    have hcomb_eq :
        (A x).det⁻¹ * ∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b +
        (A x).det⁻¹ * ∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x -
        ∑ m : Fin 3, christoffel3 g x m r a * gbar x m b -
        ∑ m : Fin 3, christoffel3 g x m r b * gbar x a m =
        (A x).det⁻¹ * ((∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b) +
          (∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x) -
          (∑ m : Fin 3, christoffel3 g x m r a * ∑ c : Fin 3, g x m c * (A x)⁻¹ c b) -
          (∑ m : Fin 3, christoffel3 g x m r b * ∑ c : Fin 3, g x a c * (A x)⁻¹ c m)) := by
      simp_rw [hgb_def]
      have h1 : ∑ m : Fin 3, christoffel3 g x m r a *
          ((A x).det⁻¹ * ∑ c : Fin 3, g x m c * (A x)⁻¹ c b) =
          (A x).det⁻¹ * ∑ m : Fin 3, christoffel3 g x m r a *
            ∑ c : Fin 3, g x m c * (A x)⁻¹ c b := by
        rw [Finset.mul_sum]; congr 1; funext m; ring
      have h2 : ∑ m : Fin 3, christoffel3 g x m r b *
          ((A x).det⁻¹ * ∑ c : Fin 3, g x a c * (A x)⁻¹ c m) =
          (A x).det⁻¹ * ∑ m : Fin 3, christoffel3 g x m r b *
            ∑ c : Fin 3, g x a c * (A x)⁻¹ c m := by
        rw [Finset.mul_sum]; congr 1; funext m; ring
      rw [h1, h2]; ring
    have hgoal_diff :
        (A x).det⁻¹ * ∑ c : Fin 3, partialDeriv3 (fun y => g y a c) r x * (A x)⁻¹ c b +
        (A x).det⁻¹ * ∑ c : Fin 3, g x a c * partialDeriv3 (fun y => (A y)⁻¹ c b) r x -
        ∑ m : Fin 3, christoffel3 g x m r a * gbar x m b -
        ∑ m : Fin 3, christoffel3 g x m r b * gbar x a m =
        ψ x a * gbar x r b + ψ x b * gbar x r a := by
      rw [hcomb_eq, hmul_core]
      linarith [hRHS_eval]
    linarith
  have hchr_symm : ∀ m a b, christoffel3 g x m a b = christoffel3 g x m b a := by
    intro m a b
    unfold christoffel3
    congr 1; congr 1; funext s
    have hsym_pd : partialDeriv3 (fun y => g y a b) s x = partialDeriv3 (fun y => g y b a) s x := by
      have hev : (fun y => g y a b) =ᶠ[𝓝 x] fun y => g y b a := by
        filter_upwards [hU.mem_nhds hx] with y hy
        simpa using congr_fun (congr_fun (hg_symm y hy) b) a
      unfold partialDeriv3; rw [hev.fderiv_eq]
    rw [hsym_pd]; ring
  have hkoszul : ∀ s : Fin 3,
      partialDeriv3 (fun y => gbar y j s) i x +
      partialDeriv3 (fun y => gbar y i s) j x -
      partialDeriv3 (fun y => gbar y i j) s x =
      2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s +
      2 * ψ x i * gbar x j s + 2 * ψ x j * gbar x i s := by
    intro s
    have h1 := hcov_gb i j s
    have h2 := hcov_gb j i s
    have h3 := hcov_gb s i j
    have hs1 : ∑ m : Fin 3, christoffel3 g x m j i * gbar x m s =
        ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s := by
      congr 1; funext m; rw [hchr_symm m j i]
    have hs2 : ∑ m : Fin 3, christoffel3 g x m s i * gbar x m j =
        ∑ m : Fin 3, christoffel3 g x m i s * gbar x j m := by
      congr 1; funext m; rw [hchr_symm m s i, hgb_symm m j]
    have hs3 : ∑ m : Fin 3, christoffel3 g x m s j * gbar x i m =
        ∑ m : Fin 3, christoffel3 g x m j s * gbar x i m := by
      congr 1; funext m; rw [hchr_symm m s j]
    rw [hs1, hgb_symm j i] at h2
    rw [hs2, hs3, hgb_symm s j, hgb_symm s i] at h3
    linarith
  have hgb_chr : christoffel3 gbar x k i j =
      (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s *
        (2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s +
         2 * ψ x i * gbar x j s + 2 * ψ x j * gbar x i s) := by
    conv_lhs => unfold christoffel3
    congr 1; congr 1; funext s; rw [hkoszul s]
  have hterm1 : (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s *
      (2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s) = christoffel3 g x k i j := by
    calc (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s *
          (2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s)
        = ∑ m : Fin 3, christoffel3 g x m i j * ∑ s : Fin 3, (gbar x)⁻¹ k s * gbar x s m := by
          rw [Finset.mul_sum]
          simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; funext m; congr 1; funext s
          rw [hgb_symm m s]; ring
      _ = ∑ m : Fin 3, christoffel3 g x m i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k m := by
          congr 1; funext m
          have := congr_fun (congr_fun hgb_inv_mul k) m
          simpa [Matrix.mul_apply] using congr_arg (christoffel3 g x m i j * ·) this
      _ = christoffel3 g x k i j := by simp [Matrix.one_apply]
  have hterm2 : (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x i * gbar x j s) =
      if k = j then ψ x i else 0 := by
    calc (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x i * gbar x j s)
        = ψ x i * ∑ s : Fin 3, (gbar x)⁻¹ k s * gbar x s j := by
          rw [Finset.mul_sum, Finset.mul_sum]; congr 1; funext s; rw [hgb_symm j s]; ring
      _ = ψ x i * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j := by
          have := congr_fun (congr_fun hgb_inv_mul k) j
          simpa [Matrix.mul_apply] using congr_arg (ψ x i * ·) this
      _ = if k = j then ψ x i else 0 := by simp [Matrix.one_apply]
  have hterm3 : (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x j * gbar x i s) =
      if k = i then ψ x j else 0 := by
    calc (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x j * gbar x i s)
        = ψ x j * ∑ s : Fin 3, (gbar x)⁻¹ k s * gbar x s i := by
          rw [Finset.mul_sum, Finset.mul_sum]; congr 1; funext s; rw [hgb_symm i s]; ring
      _ = ψ x j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k i := by
          have := congr_fun (congr_fun hgb_inv_mul k) i
          simpa [Matrix.mul_apply] using congr_arg (ψ x j * ·) this
      _ = if k = i then ψ x j else 0 := by simp [Matrix.one_apply]
  have hsplit : (1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s *
      (2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s +
       2 * ψ x i * gbar x j s + 2 * ψ x j * gbar x i s) =
      ((1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s *
        (2 * ∑ m : Fin 3, christoffel3 g x m i j * gbar x m s)) +
      ((1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x i * gbar x j s)) +
      ((1 / 2 : ℝ) * ∑ s : Fin 3, (gbar x)⁻¹ k s * (2 * ψ x j * gbar x i s)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  change christoffel3 gbar x k i j - christoffel3 g x k i j = _
  rw [hgb_chr, hsplit, hterm1, hterm2, hterm3]
  ring

end BurnsMatveev.Proofs
