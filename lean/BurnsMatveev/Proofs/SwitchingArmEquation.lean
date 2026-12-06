module

/-
Pointwise Sinjukov equation on the two Jordan switching arms.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.SwitchingEquation
import BurnsMatveev.Proofs.Prop13Noncompact
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff
private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private theorem bump_bounds (t : ℝ) : 0 ≤ flatBump t ∧ flatBump t ≤ 1 := by
  unfold flatBump
  split_ifs
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  · norm_num

private theorem arm_positive (p : V) (hp : p ∈ SwitchingBoxSet) :
    0 < switchF (p 0) (p 1) ∧
    0 < (switchA (p 0) (p 1) - 1)^2 - switchF (p 0) (p 1)^2 * p 1^2 := by
  obtain ⟨hx,hy,_⟩ := hp
  change |p 1| < 1/200 at hy
  have ex : Real.exp (p 0) ≤ 3 :=
    (Real.exp_le_exp.mpr (abs_lt.mp hx).2.le).trans Real.exp_one_lt_three.le
  have en : Real.exp (-(p 0)) ≤ 3 :=
    (Real.exp_le_exp.mpr (show -p 0 ≤ 1 by linarith [(abs_lt.mp hx).1])).trans Real.exp_one_lt_three.le
  let b := flatBump (p 1 * Real.exp (-(p 0)))
  have hb : 0 ≤ b ∧ b ≤ 1 := bump_bounds _
  have bound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 3) :
      |p 1 * u| < 3/200 := by
    rw [abs_mul, abs_of_nonneg hu]
    calc
      _ ≤ |p 1| * 3 := by gcongr
      _ < _ := by linarith
  have bx := bound _ (Real.exp_pos _).le ex
  have bn := bound _ (mul_nonneg (Real.exp_pos _).le hb.1) (show Real.exp (-(p 0))*b ≤ 3 by
    calc _ ≤ Real.exp (-(p 0)) * 1 := by gcongr; exact hb.2
         _ ≤ 3 := by simpa using en)
  let F := switchF (p 0) (p 1)
  let a := switchA (p 0) (p 1)
  have e1 : a + F * p 1 = 2 * (p 1 * Real.exp (p 0)) := by unfold a F switchA switchF; ring
  have e2 : a - F * p 1 = -(p 1 * (Real.exp (-p 0)*b)) := by unfold a F switchA switchF b; ring
  have left : a + F * p 1 < 1 := by rw [e1]; linarith [(abs_lt.mp bx).2]
  have right : a - F * p 1 < 1 := by rw [e2]; linarith [(abs_lt.mp bn).1]
  constructor
  · unfold switchF
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (by positivity) hb.1)
  · change 0 < (a-1)^2 - F^2*p 1^2
    nlinarith [mul_pos (sub_pos.mpr left) (sub_pos.mpr right)]

private def armG (f a y : ℝ) : M :=
  !![f^2*y^2, f*(a-1),0; f*(a-1),f^2,0; 0,0,(a-1)^2-f^2*y^2]

private noncomputable def armInv (f a y : ℝ) : M :=
  let D := (a-1)^2-f^2*y^2
  !![-1/D, (a-1)/(f*D),0; (a-1)/(f*D),-y^2/D,0; 0,0,1/D]

private theorem arm_inv (f a y : ℝ) (hf : f ≠ 0) (hd : (a-1)^2-f^2*y^2 ≠ 0) :
    (armG f a y)⁻¹ = armInv f a y := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [armG, armInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hf, hd] <;> ring


private def armL (s c f a y : ℝ) : M :=
  !![s*a+c,s*f,0; s*f*y^2,s*a+c,0; 0,0,s+c]

private def dG (f a y F A Y : ℝ) : M :=
  !![2*f*F*y^2 + 2*f^2*y*Y, F*(a-1)+f*A,0;
     F*(a-1)+f*A, 2*f*F,0;
     0,0,2*(a-1)*A - 2*f*F*y^2 - 2*f^2*y*Y]

private def dL (s f y F A Y : ℝ) : M :=
  !![s*A,s*F,0; s*(F*y^2+2*f*y*Y),s*A,0; 0,0,0]

private noncomputable def gamma (I : M) (D : Fin 3 → M) (k i j : Fin 3) : ℝ :=
  (1/2 : ℝ) * ∑ m, I k m * (D i j m + D j i m - D m i j)

set_option maxHeartbeats 4500000 in
/-- Coordinate identity with independent jet variables for the null block.
The substitution for the gradient of its half-trace is the two-dimensional PDE. -/
private theorem arm_identity (s c f a y fx fy : ℝ) (hf : f ≠ 0)
    (hd : (a-1)^2-f^2*y^2 ≠ 0) (k i j : Fin 3) :
    let df : V := ![fx,fy,0]
    let da : V := ![y^2*fy+y*f,fx,0]
    let dy : V := ![0,1,0]
    let D := fun m => dG f a y (df m) (da m) (dy m)
    let Γ := gamma (armInv f a y) D
    let L := armL s c f a y
    dL s f y (df k) (da k) (dy k) i j +
      (∑ m, Γ i k m * L m j) - (∑ m, Γ m k j * L i m) =
      s * da j * (if i = k then 1 else 0) +
        armG f a y k j * (∑ m, armInv f a y i m * (s * da m)) := by
  have hd' : 1 - y^2*f^2 - a*2 + a^2 ≠ 0 := by
    intro h; apply hd; linear_combination h
  have hr := mul_inv_cancel₀ hd'
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [dL, armL, gamma, dG, armG, armInv, Fin.sum_univ_three] <;>
    field_simp [hf, hd] <;> ring_nf <;>
    first
    | linear_combination -2*y^2*s*fx * hr
    | linear_combination -2*y*s*(f+y*fy) * hr
    | linear_combination -2*y*s*f * hr


private noncomputable def af (p : V) := switchF (p 0) (p 1)
private noncomputable def aa (p : V) := switchA (p 0) (p 1)

@[local fun_prop] private theorem diffB : Differentiable ℝ flatBump :=
  prop_1_3_flatBump_smooth.differentiable (by decide)
@[local fun_prop] private theorem diffF : Differentiable ℝ af := by
  unfold af switchF
  fun_prop
@[local fun_prop] private theorem diffA : Differentiable ℝ aa := by
  unfold aa switchA
  fun_prop

private theorem proj_fd (p : V) (j : Fin 3) :
    fderiv ℝ (fun q : V => q j) p = ContinuousLinearMap.proj j :=
  (hasFDerivAt_apply j p).fderiv

private theorem bump_fd {u : V → ℝ} {p : V} (h : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun q => flatBump (u q)) p = deriv flatBump (u p) • fderiv ℝ u p :=
  ((diffB _).hasDerivAt.comp_hasFDerivAt p h.hasFDerivAt).fderiv

private theorem spectator (p : V) : partialDeriv3 af 2 p = 0 ∧ partialDeriv3 aa 2 p = 0 := by
  unfold partialDeriv3 af aa switchF switchA
  constructor <;>
    simp (disch := fun_prop) [ fderiv_fun_mul,
      fderiv_fun_add, fderiv_fun_sub, fderiv_fun_neg, fderiv_exp, bump_fd, proj_fd, Pi.single_apply]

private noncomputable def family (s c : ℝ) (p : V) : M := armL s c (af p) (aa p) (p 1)

private theorem arm_compat (s c : ℝ) : SatisfiesSinjukovCoords switchGe (family s c) SwitchingBoxSet := by
  intro p hp k i j
  let f := af p
  let a := aa p
  let y := p 1
  let fx := partialDeriv3 af 0 p
  let fy := partialDeriv3 af 1 p
  let df : V := ![fx,fy,0]
  let da : V := ![y^2*fy+y*f,fx,0]
  let dy : V := ![0,1,0]
  have pdF (k : Fin 3) : fderiv ℝ af p (Pi.single k 1) = df k := by
    fin_cases k
    · rfl
    · rfl
    · exact (spectator p).1
  have pdA (k : Fin 3) : fderiv ℝ aa p (Pi.single k 1) = da k := by
    fin_cases k
    · exact (switching_block_pde p).2
    · exact (switching_block_pde p).1
    · exact (spectator p).2
  have pdY (k : Fin 3) : (Pi.single k (1:ℝ) : V) 1 = dy k := by fin_cases k <;> rfl
  have hG (k i j : Fin 3) :
      partialDeriv3 (fun q => switchGe q i j) k p = dG f a y (df k) (da k) (dy k) i j := by
    change partialDeriv3 (fun q => armG (af q) (aa q) (q 1) i j) k p = _
    fin_cases i <;> fin_cases j <;>
      simp (disch := fun_prop) [partialDeriv3, armG, dG, fderiv_fun_mul, fderiv_fun_pow,
        fderiv_fun_sub, proj_fd, pdF, pdA, pdY, f, a, y, smul_eq_mul] <;> ring
  have hL (k i j : Fin 3) : partialDeriv3 (fun q => family s c q i j) k p =
      dL s f y (df k) (da k) (dy k) i j := by
    fin_cases i <;> fin_cases j <;>
      simp (disch := fun_prop) [partialDeriv3, family, armL, dL, fderiv_fun_mul, fderiv_fun_pow,
        proj_fd, pdF, pdA, pdY, f, y, smul_eq_mul]
    ring
  have ell (k : Fin 3) : sinjukovEll3 (family s c) p k = s * da k := by
    simp (disch := fun_prop) [sinjukovEll3, partialDeriv3, Matrix.trace_fin_three, family, armL,
      fderiv_fun_add, fderiv_fun_mul, pdA, smul_eq_mul]
    ring
  obtain ⟨hF, hD⟩ := arm_positive p hp
  have hinv : (switchGe p)⁻¹ = armInv f a y := arm_inv _ _ _ hF.ne' hD.ne'
  simp only [covDerivEndo3, christoffel3, sinjukovEllSharp3, hG, hL, ell, hinv]
  exact arm_identity s c f a y fx fy hF.ne' hD.ne' k i j

theorem prop_1_3_sinjukov_verified :
    SatisfiesSinjukovCoords switchG0 switchL0 Set.univ ∧
    SatisfiesSinjukovCoords switchGe switchLe SwitchingBoxSet ∧
    SatisfiesSinjukovCoords switchGe switchLeRight SwitchingBoxSet ∧
    (∀ x y : ℝ,
      partialDeriv2 (fun p => switchA (p 0) (p 1)) 1 ![x,y] =
        partialDeriv2 (fun p => switchF (p 0) (p 1)) 0 ![x,y] ∧
      partialDeriv2 (fun p => switchA (p 0) (p 1)) 0 ![x,y] =
        y^2 * partialDeriv2 (fun p => switchF (p 0) (p 1)) 1 ![x,y] + y * switchF x y) := by
  have hl : switchLe = family 1 0 := by
    funext p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [switchLe, family, af, aa, armL]
  have hr : switchLeRight = family (-1) 1 := by
    funext p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [switchLeRight, switchLe, family, af, aa, armL] <;> ring
  exact ⟨switching_center_sinjukov, hl ▸ arm_compat 1 0, hr ▸ arm_compat (-1) 1,
    fun x y => switching_block_pde (n := 0) ![x,y]⟩

end BurnsMatveev.Proofs
