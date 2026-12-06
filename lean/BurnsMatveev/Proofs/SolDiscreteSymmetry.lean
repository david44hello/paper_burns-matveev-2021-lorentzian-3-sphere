module

/-
BurnsMatveev/Proofs/SolDiscreteSymmetry.lean — proof of `prop_1_4_sol_discrete_symmetry`
(every smooth `SolIndexTwoPi1`-invariant common Killing field of `(solG, solGbar)` vanishes).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.SolCounterexample
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff

private lemma solLambda_pos (t : ℝ) : 0 < solLambda t := by
  unfold solLambda
  linarith [Real.neg_one_le_cos (Real.pi * t)]

private lemma solAfn_pos (t : ℝ) : 0 < solAfn t := by
  unfold solAfn solLambda
  linarith [Real.neg_one_le_cos (Real.pi * t)]

private lemma solBfn_pos (t : ℝ) : 0 < solBfn t :=
  div_pos (solAfn_pos t) (solLambda_pos t)

private lemma hasDerivAt_solLambda (t : ℝ) :
    HasDerivAt solLambda (-Real.pi * Real.sin (Real.pi * t)) t := by
  unfold solLambda
  have h1 : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have h2 : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t := h1.cos
  have h3 : HasDerivAt (fun s : ℝ => 3 + Real.cos (Real.pi * s))
      (-Real.sin (Real.pi * t) * Real.pi) t := h2.const_add 3
  convert h3 using 1
  ring

private lemma hasDerivAt_solAfn (t : ℝ) :
    HasDerivAt solAfn (-Real.pi * Real.sin (Real.pi * t)) t := by
  unfold solAfn
  exact (hasDerivAt_solLambda t).sub_const 1

private lemma hasDerivAt_solBfn (t : ℝ) :
    HasDerivAt solBfn (-Real.pi * Real.sin (Real.pi * t) / solLambda t ^ 2) t := by
  unfold solBfn
  have h := (hasDerivAt_solAfn t).div (hasDerivAt_solLambda t) (solLambda_pos t).ne'
  convert h using 1
  unfold solAfn
  field_simp [(solLambda_pos t).ne']
  ring

private lemma partialDeriv3_diag_of_fn (c : ℝ → ℝ) (hc : Differentiable ℝ c)
    (x : Fin 3 → ℝ) (m i j : Fin 3) :
    partialDeriv3 (fun y : Fin 3 → ℝ =>
        Matrix.diagonal ![c (y 0) ^ 2, -(c (y 0)), 2 * c (y 0)] i j) m x =
      if m = 0 then
        Matrix.diagonal ![2 * c (x 0) * deriv c (x 0), -(deriv c (x 0)), 2 * deriv c (x 0)] i j
      else 0 := by
  have h0 : fderiv ℝ (fun y : Fin 3 → ℝ => c (y 0)) x =
      deriv c (x 0) • ContinuousLinearMap.proj 0 :=
    ((hc (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)).fderiv
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp (disch := fun_prop) [partialDeriv3, Matrix.diagonal, h0, fderiv_fun_pow,
      fderiv_fun_mul, fderiv_fun_neg, Pi.single_apply, smul_eq_mul]

private lemma hasDerivAt_line0 (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, u, v] : Fin 3 → ℝ)) (Pi.single 0 1) t := by
  have hfun : (fun s : ℝ => (![s, u, v] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (0 : Fin 3) (1 : ℝ) + ![0, u, v] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 3) (1 : ℝ))).add_const ![0, u, v]

private lemma hasDerivAt_line1 (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![t, s, v] : Fin 3 → ℝ)) (Pi.single 1 1) u := by
  have hfun : (fun s : ℝ => (![t, s, v] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (1 : Fin 3) (1 : ℝ) + ![t, 0, v] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id u).smul_const (Pi.single (1 : Fin 3) (1 : ℝ))).add_const ![t, 0, v]

private lemma hasDerivAt_line2 (t u v : ℝ) :
    HasDerivAt (fun s : ℝ => (![t, u, s] : Fin 3 → ℝ)) (Pi.single 2 1) v := by
  have hfun : (fun s : ℝ => (![t, u, s] : Fin 3 → ℝ)) =
      fun s => s • Pi.single (2 : Fin 3) (1 : ℝ) + ![t, u, 0] := by
    funext s; ext k; fin_cases k <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id v).smul_const (Pi.single (2 : Fin 3) (1 : ℝ))).add_const ![t, u, 0]

private lemma hasDerivAt_comp_line0 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![s, u, v]) (partialDeriv3 f 0 ![t, u, v]) t :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line0 t u v)

private lemma hasDerivAt_comp_line1 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![t, s, v]) (partialDeriv3 f 1 ![t, u, v]) u :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_line1 t u v)

private lemma hasDerivAt_comp_line2 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    HasDerivAt (fun s => f ![t, u, s]) (partialDeriv3 f 2 ![t, u, v]) v :=
  (hf ![t, u, v]).hasFDerivAt.comp_hasDerivAt v (hasDerivAt_line2 t u v)

private lemma partialDeriv3_eq_deriv_coord0 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    partialDeriv3 f 0 ![t, u, v] = deriv (fun s => f ![s, u, v]) t :=
  (hasDerivAt_comp_line0 f hf t u v).deriv.symm

private lemma partialDeriv3_eq_deriv_coord1 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    partialDeriv3 f 1 ![t, u, v] = deriv (fun s => f ![t, s, v]) u :=
  (hasDerivAt_comp_line1 f hf t u v).deriv.symm

private lemma partialDeriv3_eq_deriv_coord2 (f : (Fin 3 → ℝ) → ℝ)
    (hf : Differentiable ℝ f) (t u v : ℝ) :
    partialDeriv3 f 2 ![t, u, v] = deriv (fun s => f ![t, u, s]) v :=
  (hasDerivAt_comp_line2 f hf t u v).deriv.symm

private lemma killing_00_eq (c : ℝ → ℝ) (hc : Differentiable ℝ c) (hc_pos : ∀ t, 0 < c t)
    (X : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hK : IsKillingFieldCoords
      (fun x => Matrix.diagonal ![c (x 0) ^ 2, -(c (x 0)), 2 * c (x 0)]) X Set.univ)
    (x : Fin 3 → ℝ) :
    deriv c (x 0) * X x 0 + c (x 0) * partialDeriv3 (fun y => X y 0) 0 x = 0 := by
  have h := hK x (Set.mem_univ x) 0 0
  simp only [Fin.sum_univ_three] at h
  rw [partialDeriv3_diag_of_fn c hc x 0 0 0, partialDeriv3_diag_of_fn c hc x 1 0 0,
    partialDeriv3_diag_of_fn c hc x 2 0 0] at h
  simp [Matrix.diagonal] at h
  have hc_p : 0 < c (x 0) := hc_pos (x 0)
  nlinarith

theorem prop_1_4_sol_discrete_symmetry :
    ∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ X →
      IsKillingFieldCoords solG X Set.univ →
      IsKillingFieldCoords solGbar X Set.univ →
      (∀ (x : Fin 3 → ℝ) (m : Fin 2 → ℤ),
        X ![x 0, x 1 + (m 0 : ℝ), x 2 + (m 1 : ℝ)] = X x) →
      (∀ x : Fin 3 → ℝ,
        let JA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 17, 24; 0, 12, 17]
        X ![x 0 + 2, 17 * x 1 + 24 * x 2, 12 * x 1 + 17 * x 2] = JA.mulVec (X x)) →
      ∀ x : Fin 3 → ℝ, X x = 0 := by
  intro X hX hKg hKgb hPer hEquiv
  have hdiffX : Differentiable ℝ X := hX.differentiable (by decide)
  have hdiffXc : ∀ k : Fin 3, Differentiable ℝ (fun y : Fin 3 → ℝ => X y k) :=
    fun k y => (differentiableAt_pi.mp (hdiffX y)) k
  have hda : Differentiable ℝ solAfn := fun t => (hasDerivAt_solAfn t).differentiableAt
  have hdb : Differentiable ℝ solBfn := fun t => (hasDerivAt_solBfn t).differentiableAt
  -- Step 1: X^0(1/2, u, v) = 0 from the two (0,0) Killing equations
  have hX0_half : ∀ u v : ℝ, X ![1 / 2, u, v] 0 = 0 := by
    intro u v
    have h1 := killing_00_eq solAfn hda solAfn_pos X hKg ![1 / 2, u, v]
    have h2 := killing_00_eq solBfn hdb solBfn_pos X hKgb ![1 / 2, u, v]
    simp only [Matrix.cons_val_zero] at h1 h2
    have hda_val : deriv solAfn (1 / 2) = -Real.pi := by
      rw [(hasDerivAt_solAfn (1 / 2)).deriv]
      have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two, mul_one]
    have hlam_val : solLambda (1 / 2) = 3 := by
      unfold solLambda
      have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [this, Real.cos_pi_div_two, add_zero]
    have ha_val : solAfn (1 / 2) = 2 := by unfold solAfn; rw [hlam_val]; norm_num
    have hb_val : solBfn (1 / 2) = 2 / 3 := by unfold solBfn; rw [ha_val, hlam_val]
    have hdb_val : deriv solBfn (1 / 2) = -Real.pi / 9 := by
      rw [(hasDerivAt_solBfn (1 / 2)).deriv, hlam_val]
      have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two, mul_one]
      ring
    rw [hda_val, ha_val] at h1
    rw [hdb_val, hb_val] at h2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcomb : (Real.pi * (2 / 3) - (Real.pi / 9) * 2) * X ![1 / 2, u, v] 0 = 0 := by
      linarith
    have hcoef : Real.pi * (2 / 3) - (Real.pi / 9) * 2 ≠ 0 := by
      have : Real.pi * (2 / 3) - (Real.pi / 9) * 2 = (4 / 9) * Real.pi := by ring
      rw [this]
      exact mul_ne_zero (by norm_num) hpi
    exact (mul_eq_zero.mp hcomb).resolve_left hcoef
  -- Step 2: X^0 ≡ 0 everywhere since ∂_0 (solAfn(t) * X^0(t, u, v)) = 0
  have hX0_zero : ∀ x : Fin 3 → ℝ, X x 0 = 0 := by
    intro x
    let g : ℝ → ℝ := fun t => solAfn t * X ![t, x 1, x 2] 0
    have hX0_line_d : ∀ t : ℝ, HasDerivAt (fun s => X ![s, x 1, x 2] 0)
        (partialDeriv3 (fun y => X y 0) 0 ![t, x 1, x 2]) t := fun t =>
      hasDerivAt_comp_line0 (fun y => X y 0) (hdiffXc 0) t (x 1) (x 2)
    have hg_deriv : ∀ t : ℝ, deriv g t = 0 := by
      intro t
      have hprod : HasDerivAt g
          (deriv solAfn t * X ![t, x 1, x 2] 0 +
            solAfn t * partialDeriv3 (fun y => X y 0) 0 ![t, x 1, x 2]) t :=
        (hda t).hasDerivAt.fun_mul (hX0_line_d t)
      rw [hprod.deriv]
      simpa using killing_00_eq solAfn hda solAfn_pos X hKg ![t, x 1, x 2]
    have hg_const : g (x 0) = g (1 / 2) := is_const_of_deriv_eq_zero
      (fun t => (hda t).fun_mul (hX0_line_d t).differentiableAt)
      hg_deriv (x 0) (1 / 2)
    have hx_eq : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    simp only [g, hx_eq, hX0_half, mul_zero] at hg_const
    exact (mul_eq_zero.mp hg_const).resolve_left (solAfn_pos (x 0)).ne'
  -- Partial derivatives of X^0 all vanish
  have hX0_pderiv : ∀ (j : Fin 3) (x : Fin 3 → ℝ), partialDeriv3 (fun y => X y 0) j x = 0 := by
    intro j x
    have hfun : (fun y : Fin 3 → ℝ => X y 0) = fun _ => (0 : ℝ) := funext hX0_zero
    simp [partialDeriv3, hfun]
  -- Extract simplified Killing equations with X^0 = 0
  have hKill_red : ∀ (x : Fin 3 → ℝ) (i j : Fin 3),
      (solG x 1 j * partialDeriv3 (fun y => X y 1) i x +
       solG x 2 j * partialDeriv3 (fun y => X y 2) i x) +
      (solG x i 1 * partialDeriv3 (fun y => X y 1) j x +
       solG x i 2 * partialDeriv3 (fun y => X y 2) j x) = 0 := by
    intro x i j
    have h := hKg x (Set.mem_univ x) i j
    simp only [Fin.sum_univ_three] at h
    have hd1 : partialDeriv3 (fun y => solG y i j) 1 x = 0 := by
      simpa [solG] using partialDeriv3_diag_of_fn solAfn hda x 1 i j
    have hd2 : partialDeriv3 (fun y => solG y i j) 2 x = 0 := by
      simpa [solG] using partialDeriv3_diag_of_fn solAfn hda x 2 i j
    rw [hX0_zero x, hd1, hd2, hX0_pderiv i x, hX0_pderiv j x] at h
    linarith
  -- Step 3: ∂_0 X^1 = 0 and ∂_0 X^2 = 0 (from (0,1) and (0,2))
  have h_d0_X1 : ∀ x : Fin 3 → ℝ, partialDeriv3 (fun y => X y 1) 0 x = 0 := by
    intro x
    have h := hKill_red x 0 1
    simp [solG, Matrix.diagonal] at h
    exact h.resolve_left (solAfn_pos (x 0)).ne'
  have h_d0_X2 : ∀ x : Fin 3 → ℝ, partialDeriv3 (fun y => X y 2) 0 x = 0 := by
    intro x
    have h := hKill_red x 0 2
    simp [solG, Matrix.diagonal] at h
    exact h.resolve_left (solAfn_pos (x 0)).ne'
  -- Step 4: ∂_1 X^1 = 0, ∂_2 X^2 = 0, and ∂_2 X^1 = 2 * ∂_1 X^2
  have h_d1_X1 : ∀ x : Fin 3 → ℝ, partialDeriv3 (fun y => X y 1) 1 x = 0 := by
    intro x
    have h := hKill_red x 1 1
    simp [solG, Matrix.diagonal] at h
    exact h.resolve_left (solAfn_pos (x 0)).ne'
  have h_d2_X2 : ∀ x : Fin 3 → ℝ, partialDeriv3 (fun y => X y 2) 2 x = 0 := by
    intro x
    have h := hKill_red x 2 2
    simp [solG, Matrix.diagonal] at h
    exact h.resolve_left (solAfn_pos (x 0)).ne'
  have h_d2X1_d1X2 : ∀ x : Fin 3 → ℝ,
      partialDeriv3 (fun y => X y 1) 2 x = 2 * partialDeriv3 (fun y => X y 2) 1 x := by
    intro x
    have h := hKill_red x 1 2
    simp [solG, Matrix.diagonal] at h
    have ha : 0 < solAfn (x 0) := solAfn_pos (x 0)
    nlinarith
  -- Step 5: X^1 depends only on x_2 and X^2 depends only on x_1
  have hX1_indep_t : ∀ t u v : ℝ, X ![t, u, v] 1 = X ![0, u, v] 1 := by
    intro t u v
    exact is_const_of_deriv_eq_zero (f := fun s => X ![s, u, v] 1)
      (fun s => (hasDerivAt_comp_line0 (fun y => X y 1) (hdiffXc 1) s u v).differentiableAt)
      (fun s => by rw [← partialDeriv3_eq_deriv_coord0 _ (hdiffXc 1)]; exact h_d0_X1 ![s, u, v])
      t 0
  have hX1_indep_u : ∀ t u v : ℝ, X ![t, u, v] 1 = X ![t, 0, v] 1 := by
    intro t u v
    exact is_const_of_deriv_eq_zero (f := fun s => X ![t, s, v] 1)
      (fun s => (hasDerivAt_comp_line1 (fun y => X y 1) (hdiffXc 1) t s v).differentiableAt)
      (fun s => by rw [← partialDeriv3_eq_deriv_coord1 _ (hdiffXc 1)]; exact h_d1_X1 ![t, s, v])
      u 0
  have hX2_indep_t : ∀ t u v : ℝ, X ![t, u, v] 2 = X ![0, u, v] 2 := by
    intro t u v
    exact is_const_of_deriv_eq_zero (f := fun s => X ![s, u, v] 2)
      (fun s => (hasDerivAt_comp_line0 (fun y => X y 2) (hdiffXc 2) s u v).differentiableAt)
      (fun s => by rw [← partialDeriv3_eq_deriv_coord0 _ (hdiffXc 2)]; exact h_d0_X2 ![s, u, v])
      t 0
  have hX2_indep_v : ∀ t u v : ℝ, X ![t, u, v] 2 = X ![t, u, 0] 2 := by
    intro t u v
    exact is_const_of_deriv_eq_zero (f := fun s => X ![t, u, s] 2)
      (fun s => (hasDerivAt_comp_line2 (fun y => X y 2) (hdiffXc 2) t u s).differentiableAt)
      (fun s => by rw [← partialDeriv3_eq_deriv_coord2 _ (hdiffXc 2)]; exact h_d2_X2 ![t, u, s])
      v 0
  -- Step 6: ∂_2 X^1(0, 0, v) = 2 * ∂_1 X^2(0, 0, 0) is constant in v, and periodicity forces 0!
  let c0 : ℝ := 2 * partialDeriv3 (fun y => X y 2) 1 ![0, 0, 0]
  have h_deriv_X1_v : ∀ v : ℝ, deriv (fun s => X ![0, 0, s] 1) v = c0 := by
    intro v
    rw [← partialDeriv3_eq_deriv_coord2 _ (hdiffXc 1), h_d2X1_d1X2]
    dsimp only [c0]
    congr 1
    rw [partialDeriv3_eq_deriv_coord1 _ (hdiffXc 2), partialDeriv3_eq_deriv_coord1 _ (hdiffXc 2)]
    congr 1; funext s; exact hX2_indep_v 0 s v
  have hX1_linear : ∀ v : ℝ, X ![0, 0, v] 1 - c0 * v = X ![0, 0, 0] 1 := by
    intro v
    have hdiff_line : Differentiable ℝ (fun s : ℝ => X ![0, 0, s] 1) := fun s =>
      (hasDerivAt_comp_line2 (fun y => X y 1) (hdiffXc 1) 0 0 s).differentiableAt
    have hconst := is_const_of_deriv_eq_zero
      (f := fun s : ℝ => X ![0, 0, s] 1 - c0 * s)
      (fun s => (hdiff_line s).fun_sub ((differentiableAt_id).const_mul c0))
      (fun s => by
        have h1 : HasDerivAt (fun r => X ![0, 0, r] 1) c0 s := by
          rw [← h_deriv_X1_v s]; exact (hdiff_line s).hasDerivAt
        have h2 : HasDerivAt (fun r => c0 * r) c0 s := by
          simpa using (hasDerivAt_id s).const_mul c0
        simpa [sub_self] using (h1.fun_sub h2).deriv) v 0
    simpa using hconst
  have hc0_zero : c0 = 0 := by
    have h1 := hX1_linear 1
    have hp := congr_fun (hPer ![0, 0, 0] ![0, 1]) 1
    have hpt : ![![0, 0, 0] 0, ![0, 0, 0] 1 + ((![0, 1] : Fin 2 → ℤ) 0 : ℝ),
        ![0, 0, 0] 2 + ((![0, 1] : Fin 2 → ℤ) 1 : ℝ)] = ![0, 0, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [hpt] at hp
    linarith
  -- Hence X^1 and X^2 are globally constant!
  have hX1_const : ∀ x : Fin 3 → ℝ, X x 1 = X ![0, 0, 0] 1 := by
    intro x
    have hx_eq : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx_eq, hX1_indep_t, hX1_indep_u]
    have hlin := hX1_linear (x 2)
    rw [hc0_zero, zero_mul, sub_zero] at hlin
    exact hlin
  have hX2_const : ∀ x : Fin 3 → ℝ, X x 2 = X ![0, 0, 0] 2 := by
    intro x
    have hx_eq : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx_eq, hX2_indep_t, hX2_indep_v]
    exact is_const_of_deriv_eq_zero (f := fun s => X ![0, s, 0] 2)
      (fun s => (hasDerivAt_comp_line1 (fun y => X y 2) (hdiffXc 2) 0 s 0).differentiableAt)
      (fun s => by
        rw [← partialDeriv3_eq_deriv_coord1 _ (hdiffXc 2)]
        have h1 := h_d2X1_d1X2 ![0, s, 0]
        have h2 : partialDeriv3 (fun y => X y 1) 2 ![0, s, 0] = 0 := by
          rw [partialDeriv3_eq_deriv_coord2 _ (hdiffXc 1)]
          have hfn : (fun r => X ![0, s, r] 1) = fun _ => X ![0, 0, 0] 1 := by
            funext r; exact hX1_const ![0, s, r]
          rw [hfn, deriv_const]
        linarith)
      (x 1) 0
  -- Step 7: A-equivariance at (0,0,0) forces X^1 = X^2 = 0
  have heq0 := hEquiv ![(0 : ℝ), 0, 0]
  have hpt : ![![(0 : ℝ), 0, 0] 0 + 2, 17 * ![(0 : ℝ), 0, 0] 1 + 24 * ![(0 : ℝ), 0, 0] 2,
      12 * ![(0 : ℝ), 0, 0] 1 + 17 * ![(0 : ℝ), 0, 0] 2] = ![(2 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> norm_num
  have h1 := congr_fun heq0 1
  have h2 := congr_fun heq0 2
  rw [hpt, hX1_const ![(2 : ℝ), 0, 0]] at h1
  rw [hpt, hX2_const ![(2 : ℝ), 0, 0]] at h2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
  have h01 : X ![0, 0, 0] 1 = 0 := by linarith
  have h02 : X ![0, 0, 0] 2 = 0 := by linarith
  intro x
  ext i
  fin_cases i
  · exact hX0_zero x
  · change X x 1 = 0; rw [hX1_const x, h01]
  · change X x 2 = 0; rw [hX2_const x, h02]

end BurnsMatveev.Proofs
