module

/-
Explicit switching construction for the noncompact example.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.NoncompactSwitching
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace BurnsMatveev.Proofs

open scoped ContDiff Topology
open Filter

/-- At the switching seam the one-sided Gaussian is locally a product of
two smooth flat functions. -/
theorem prop_1_3_flatBump_smooth : ContDiff ℝ ∞ flatBump := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : ContDiffAt ℝ ∞ (fun u : ℝ => Real.exp (-(1 / u ^ 2))) x := by
      fun_prop (disch := exact pow_ne_zero _ hx.ne)
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with u hu
    simp [flatBump, hu]
  · have hden : 1 + (0 : ℝ) ≠ 0 := by norm_num
    have harg : ContDiffAt ℝ ∞ (fun u : ℝ => u ^ 2 / (1 + u)) 0 := by
      fun_prop (disch := norm_num)
    have hprod : ContDiffAt ℝ ∞
        (fun u : ℝ => expNegInvGlue (-u) * expNegInvGlue (u ^ 2 / (1 + u))) 0 :=
      ((expNegInvGlue.contDiff.comp contDiff_id.neg).contDiffAt).mul
        (expNegInvGlue.contDiff.contDiffAt.comp 0 harg)
    apply hprod.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    by_cases hn : u < 0
    · have hd : 0 < 1 + u := by linarith
      have hp : 0 < u ^ 2 / (1 + u) := div_pos (sq_pos_of_ne_zero hn.ne) hd
      simp [flatBump, hn, expNegInvGlue, not_le.mpr (neg_pos.mpr hn),
        not_le.mpr hp, ← Real.exp_add]
      field_simp [hn.ne, hd.ne']
      ring
    · simp [flatBump, hn, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr (le_of_not_gt hn))]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with u hu
    simp [flatBump, hu.not_gt]

end BurnsMatveev.Proofs
