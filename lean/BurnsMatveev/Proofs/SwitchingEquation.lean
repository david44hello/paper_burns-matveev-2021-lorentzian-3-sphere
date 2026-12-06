module

/-
Coordinate verification of the Sinjukov equation for the switching example.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.Prop13Noncompact
public import BurnsMatveev.Proofs.SwitchingProfile
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private theorem proj_fderiv {n : ℕ} (j : Fin n) (p : Fin n → ℝ) :
    fderiv ℝ (fun q : Fin n → ℝ => q j) p = ContinuousLinearMap.proj j :=
  (hasFDerivAt_apply j p).fderiv

@[local fun_prop] private theorem smooth_bump : ContDiff ℝ ∞ flatBump :=
  prop_1_3_flatBump_smooth

@[local fun_prop] private theorem diff_bump : Differentiable ℝ flatBump :=
  smooth_bump.differentiable (by decide)

@[local fun_prop] private theorem tau_diff : Differentiable ℝ switchingTau :=
  prop_1_3_tau_properties.1.differentiable (by decide)

private theorem fd_bump {n : ℕ} {u : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (h : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun q => flatBump (u q)) p =
      deriv flatBump (u p) • fderiv ℝ u p :=
  ((diff_bump _).hasDerivAt.comp_hasFDerivAt p h.hasFDerivAt).fderiv

private theorem fd_tau (p : V) : fderiv ℝ (fun q : V => switchingTau (q 1)) p =
    deriv switchingTau (p 1) • ContinuousLinearMap.proj 1 :=
  ((tau_diff _).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_apply 1 p)).fderiv

/-- The two scalar compatibility identities follow for every smooth bump. -/
theorem switching_block_pde {n : ℕ} (p : Fin (n+2) → ℝ) :
    fderiv ℝ (fun q : Fin (n+2) → ℝ => switchA (q 0) (q 1)) p (Pi.single 1 1) =
      fderiv ℝ (fun q : Fin (n+2) → ℝ => switchF (q 0) (q 1)) p (Pi.single 0 1) ∧
    fderiv ℝ (fun q : Fin (n+2) → ℝ => switchA (q 0) (q 1)) p (Pi.single 0 1) =
      p 1 ^ 2 * fderiv ℝ (fun q : Fin (n+2) → ℝ => switchF (q 0) (q 1)) p (Pi.single 1 1) +
      p 1 * switchF (p 0) (p 1) := by
  have h01 : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  constructor <;>
    simp (disch := fun_prop) [switchA, switchF, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
      fderiv_fun_neg, fderiv_exp, fd_bump, proj_fderiv, Pi.single_apply, h01, h01.symm,
      smul_eq_mul] <;> ring

private theorem center_inv (p : V) :
    (switchG0 p)⁻¹ = Matrix.diagonal ![(switchingTau (p 1))⁻¹,
      -(switchingTau (p 1) * (1 - switchingTau (p 1)))⁻¹, (1-switchingTau (p 1))⁻¹] := by
  obtain ⟨ht, hs⟩ := prop_1_3_tau_properties.2.2.1 (p 1)
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [switchG0, Matrix.mul_apply, Matrix.diagonal, ht.ne', (sub_pos.mpr hs).ne']
  field_simp [ht.ne', (sub_pos.mpr hs).ne']

set_option maxHeartbeats 1600000 in
theorem switching_center_sinjukov : SatisfiesSinjukovCoords switchG0 switchL0 Set.univ := by
  intro p _ k i j
  have hτ := prop_1_3_tau_properties.2.2.1 (p 1)
  have ht : switchingTau (p 1) ≠ 0 := hτ.1.ne'
  have hs : 1 - switchingTau (p 1) ≠ 0 := (sub_pos.mpr hτ.2).ne'
  simp only [covDerivEndo3, sinjukovEllSharp3, sinjukovEll3, christoffel3, center_inv, Matrix.trace_fin_three]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [partialDeriv3, switchL0, switchG0, Matrix.diagonal, fderiv_fun_neg, fderiv_fun_mul,
      fderiv_fun_sub, fd_tau, Pi.single_apply, smul_eq_mul] <;>
    field_simp [ht, hs] <;> ring

end BurnsMatveev.Proofs
