module

/-
BurnsMatveev/Proofs/SolGeodesicComplete.lean — proof of `prop_1_4_sol_geodesic_complete`
(global geodesic completeness of `solG` and `solGbar` on `ℝ³`).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.SolCounterexample
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff NNReal Topology
open Set Metric

/-! ### Part 1: Global ODE existence for globally Lipschitz autonomous vector fields -/

section GlobalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private noncomputable def odeStep (K : ℝ≥0) : ℝ :=
  1 / (2 * ((K : ℝ) + 1))

private lemma odeStep_pos (K : ℝ≥0) : 0 < odeStep K := by
  unfold odeStep; positivity

private lemma global_ode_step {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G)
    (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + odeStep K), HasDerivWithinAt α (G (α t)) (Icc t₀ (t₀ + odeStep K)) t := by
  have hδ : 0 < odeStep K := odeStep_pos K
  let a : ℝ≥0 := ‖G x₀‖₊ + 1
  let L : ℝ≥0 := (K + 1) * a
  have hpl : IsPicardLindelof (fun _ => G)
      (tmin := t₀) (tmax := t₀ + odeStep K) ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ x₀ a 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      have hdist : ‖x - x₀‖ ≤ (a : ℝ) := by simpa [dist_eq_norm] using mem_closedBall.mp hx
      have hlip : ‖G x - G x₀‖ ≤ (K : ℝ) * ‖x - x₀‖ := by
        simpa [dist_eq_norm] using hG.dist_le_mul x x₀
      have htri : ‖G x‖ ≤ ‖G x - G x₀‖ + ‖G x₀‖ := by
        calc ‖G x‖ = ‖(G x - G x₀) + G x₀‖ := by simp
          _ ≤ ‖G x - G x₀‖ + ‖G x₀‖ := norm_add_le _ _
      have ha1 : ‖G x₀‖ ≤ (a : ℝ) := by
        change ‖G x₀‖ ≤ ‖G x₀‖ + 1
        linarith
      have hKa : (K : ℝ) * ‖x - x₀‖ ≤ (K : ℝ) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left hdist K.coe_nonneg
      push_cast [L]
      nlinarith
    · exact hG.lipschitzOnWith
    · simp only [add_sub_cancel_left, sub_self, max_eq_left hδ.le]
      push_cast [L]
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hcalc : ((K : ℝ) + 1) * (a : ℝ) * odeStep K = (a : ℝ) / 2 := by
        unfold odeStep; field_simp [hpos.ne']
      rw [hcalc]
      simp only [tsub_zero]
      linarith [a.coe_nonneg]
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma global_ode_forward {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      HasDerivWithinAt γ (G x₀) (Ici 0) 0 ∧
      ∀ t : ℝ, 0 < t → HasDerivAt γ (G (γ t)) t := by
  let δ : ℝ := odeStep K
  have hδ : 0 < δ := odeStep_pos K
  let S (n : ℕ) := { p : E × (ℝ → E) //
    p.2 ((n : ℝ) * δ) = p.1 ∧
    ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt p.2 (G (p.2 t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t }
  have hstep : ∀ (n : ℕ) (x : E),
      ∃ α : ℝ → E, α ((n : ℝ) * δ) = x ∧
        ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
          HasDerivWithinAt α (G (α t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n x
    have heq : (n : ℝ) * δ + δ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
    have h0 := global_ode_step hG ((n : ℝ) * δ) x
    dsimp only [δ]
    rwa [← heq]
  choose stepFn hstep0 hstepD using hstep
  let seq : ∀ n : ℕ, S n := Nat.rec
    ⟨(x₀, stepFn 0 x₀), hstep0 0 x₀, hstepD 0 x₀⟩
    (fun n prev =>
      let xnext := prev.1.2 (((n + 1 : ℕ) : ℝ) * δ)
      ⟨(xnext, stepFn (n + 1) xnext), hstep0 (n + 1) xnext, hstepD (n + 1) xnext⟩)
  let fwd (n : ℕ) : ℝ → E := (seq n).1.2
  have hfwd_join : ∀ n : ℕ, fwd (n + 1) (((n + 1 : ℕ) : ℝ) * δ) = fwd n (((n + 1 : ℕ) : ℝ) * δ) :=
    fun n => (seq (n + 1)).2.1
  have hfwd_zero : fwd 0 0 = x₀ := by
    simpa [fwd, seq] using (seq 0).2.1
  have hfwd_deriv : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt (fwd n) (G (fwd n t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t :=
    fun n => (seq n).2.2
  let γ : ℝ → E := fun t => fwd ⌊t / δ⌋₊ t
  have hγ_eqOn : ∀ n : ℕ, EqOn γ (fwd n) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) := by
    intro n t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have hfl : ⌊t / δ⌋₊ = n := by
        rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [ht.1]) hδ.le)]
        constructor
        · rw [le_div_iff₀ hδ]; exact ht.1
        · rw [div_lt_iff₀ hδ]; simpa [Nat.cast_add, Nat.cast_one] using hlt
      dsimp only [γ]
      rw [hfl]
    · have hfl : ⌊t / δ⌋₊ = n + 1 := by
        rw [heq, mul_div_cancel_right₀ _ hδ.ne']
        exact Nat.floor_natCast (n + 1)
      dsimp only [γ]
      rw [hfl, heq, hfwd_join n]
  have hγ_deriv_Icc : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt γ (G (γ t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t ht
    have heq := hγ_eqOn n ht
    rw [heq]
    exact (hfwd_deriv n t ht).congr (hγ_eqOn n) heq
  have h0_mem : (0 : ℝ) ∈ Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) := by
    simp [hδ.le]
  have hγ0 : γ 0 = x₀ := by
    have h0 := hγ_eqOn 0 h0_mem
    simpa [hfwd_zero] using h0
  refine ⟨γ, hγ0, ?_, ?_⟩
  · have hd0 := hγ_deriv_Icc 0 0 h0_mem
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, zero_add, one_mul, hγ0] at hd0
    exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hδ)
  · intro t ht
    let n := ⌊t / δ⌋₊
    have hn_le : (n : ℝ) * δ ≤ t := by
      have h1 : (n : ℝ) ≤ t / δ := Nat.floor_le (div_nonneg ht.le hδ.le)
      exact (le_div_iff₀ hδ).mp h1
    have hn_lt : t < ((n + 1 : ℕ) : ℝ) * δ := by
      have h1 : t / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / δ)
      have h2 := (div_lt_iff₀ hδ).mp h1
      simpa [Nat.cast_add, Nat.cast_one] using h2
    rcases lt_or_eq_of_le hn_le with hlt | heq
    · have hmem : t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := ⟨hlt.le, hn_lt.le⟩
      exact (hγ_deriv_Icc n t hmem).hasDerivAt (Icc_mem_nhds hlt hn_lt)
    · have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
        rw [hn0, Nat.cast_zero, zero_mul] at heq
        linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have heq' : ((m + 1 : ℕ) : ℝ) * δ = t := by simpa [hm] using heq
      have hright : HasDerivWithinAt γ (G (γ t)) (Ici t) t := by
        have hmem : t ∈ Icc (((m + 1 : ℕ) : ℝ) * δ) (((m + 2 : ℕ) : ℝ) * δ) :=
          ⟨heq'.le, by rw [← heq']; push_cast; linarith⟩
        have hnhds : Icc (((m + 1 : ℕ) : ℝ) * δ) (((m + 2 : ℕ) : ℝ) * δ) ∈ 𝓝[≥] t := by
          rw [← heq']
          exact Icc_mem_nhdsGE (by push_cast; linarith)
        exact (hγ_deriv_Icc (m + 1) t hmem).mono_of_mem_nhdsWithin hnhds
      have hleft : HasDerivWithinAt γ (G (γ t)) (Iic t) t := by
        have hmem : t ∈ Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) :=
          ⟨by rw [← heq']; push_cast; linarith, heq'.ge⟩
        have hnhds : Icc ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ) ∈ 𝓝[≤] t := by
          rw [← heq']
          exact Icc_mem_nhdsLE (by push_cast; linarith)
        exact (hγ_deriv_Icc m t hmem).mono_of_mem_nhdsWithin hnhds
      have hunion := hleft.union hright
      simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hunion

private lemma global_ode_exists {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (G (γ t)) t := by
  obtain ⟨gp, hgp0, hgp_ge, hgp_pos⟩ := global_ode_forward hG x₀
  have hGneg : LipschitzWith K (fun x => -(G x)) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa [dist_neg_neg] using hG.dist_le_mul x y
  obtain ⟨gn, hgn0, hgn_ge, hgn_pos⟩ := global_ode_forward hGneg x₀
  let γ : ℝ → E := fun t => if 0 ≤ t then gp t else gn (-t)
  have hγ_ge : EqOn γ gp (Ici 0) := fun t ht => by simp [γ, mem_Ici.mp ht]
  have hγ_le : EqOn γ (fun t => gn (-t)) (Iic 0) := by
    intro t ht
    rcases lt_or_eq_of_le (mem_Iic.mp ht) with hlt | rfl
    · simp [γ, not_le.mpr hlt]
    · simp [γ, hgp0, hgn0]
  refine ⟨γ, by simp [γ, hgp0], fun t => ?_⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hcomp : HasDerivAt (fun s => gn (-s)) (G (γ t)) t := by
      have h1 := (hgn_pos (-t) (by linarith)).scomp t (hasDerivAt_neg t)
      have heq_v : (-1 : ℝ) • (-G (gn (-t))) = G (γ t) := by
        simp [γ, not_le.mpr hlt]
      rwa [heq_v] at h1
    have hev : γ =ᶠ[𝓝 t] (fun s => gn (-s)) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) (fun s hs => by simp [γ, not_le.mpr hs])
    exact hcomp.congr_of_eventuallyEq hev
  · have h0 : γ 0 = x₀ := by simp [γ, hgp0]
    have hright : HasDerivWithinAt γ (G (γ 0)) (Ici 0) 0 := by
      rw [h0]
      exact hgp_ge.congr hγ_ge (by simp [γ])
    have hleft : HasDerivWithinAt γ (G (γ 0)) (Iic 0) 0 := by
      rw [h0]
      have hmaps : MapsTo (fun s : ℝ => -s) (Iic (0 : ℝ)) (Ici (0 : ℝ)) :=
        fun s hs => mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
      have hneg : HasDerivWithinAt (fun s : ℝ => -s) (-1 : ℝ) (Iic (0 : ℝ)) 0 :=
        (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      have hcomp := (show HasDerivWithinAt gn (-G x₀) (Ici 0) (-0) by simpa using hgn_ge).scomp
        (0 : ℝ) hneg hmaps
      have hcomp' : HasDerivWithinAt (fun s => gn (-s)) (G x₀) (Iic 0) 0 := by
        have hval : (-1 : ℝ) • (-G x₀) = G x₀ := by simp
        rwa [hval] at hcomp
      exact hcomp'.congr hγ_le (by simp [γ, hgp0, hgn0])
    have hunion := hleft.union hright
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hunion
  · have hpos : HasDerivAt gp (G (γ t)) t := by
      simpa [γ, hgt.le] using hgp_pos t hgt
    have hev : γ =ᶠ[𝓝 t] gp :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) (fun s hs => by simp [γ, hs.le])
    exact hpos.congr_of_eventuallyEq hev

end GlobalODE

/-! ### Part 2: Generic geodesic completeness for bounded smooth warped Lorentzian metrics -/

private lemma christoffel3_warped_sol (b : ℝ → ℝ) (hb : Differentiable ℝ b)
    (hb_pos : ∀ t, 0 < b t) (p : Fin 3 → ℝ) (k i j : Fin 3) :
    christoffel3 (fun x => Matrix.diagonal ![b (x 0) ^ 2, -(b (x 0)), 2 * b (x 0)]) p k i j =
      if i = 0 ∧ j = 0 then if k = 0 then deriv b (p 0) / b (p 0) else 0
      else if i = 0 then if k = j then deriv b (p 0) / (2 * b (p 0)) else 0
      else if j = 0 then if k = i then deriv b (p 0) / (2 * b (p 0)) else 0
      else if k = 0 then
        if i = 1 ∧ j = 1 then deriv b (p 0) / (2 * b (p 0) ^ 2)
        else if i = 2 ∧ j = 2 then -(deriv b (p 0) / b (p 0) ^ 2)
        else 0
      else 0 := by
  have hb0 : b (p 0) ≠ 0 := (hb_pos (p 0)).ne'
  have hinv : (Matrix.diagonal ![b (p 0) ^ 2, -(b (p 0)), 2 * b (p 0)])⁻¹ =
      Matrix.diagonal ![(b (p 0) ^ 2)⁻¹, (-(b (p 0)))⁻¹, (2 * b (p 0))⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.diagonal, Matrix.mul_apply] <;>
      field_simp [hb0]
  have h0 : fderiv ℝ (fun y : Fin 3 → ℝ => b (y 0)) p =
      deriv b (p 0) • ContinuousLinearMap.proj 0 :=
    ((hb (p 0)).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_apply 0 p)).fderiv
  have hpd : ∀ (m r s : Fin 3),
      partialDeriv3 (fun y : Fin 3 → ℝ =>
          Matrix.diagonal ![b (y 0) ^ 2, -(b (y 0)), 2 * b (y 0)] r s) m p =
        if m = 0 then
          Matrix.diagonal ![2 * b (p 0) * deriv b (p 0), -(deriv b (p 0)), 2 * deriv b (p 0)] r s
        else 0 := by
    intro m r s
    fin_cases r <;> fin_cases s <;> fin_cases m <;>
      simp (disch := fun_prop) [partialDeriv3, Matrix.diagonal, h0, fderiv_fun_pow,
        fderiv_fun_mul, fderiv_fun_neg, Pi.single_apply, smul_eq_mul]
  simp only [christoffel3, hinv, hpd, Fin.sum_univ_three]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal] <;> field_simp [hb0]

private lemma contDiff_two_of_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hd : ContDiff ℝ 1 (deriv f)) :
    ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨hf, by simp, hd⟩

private lemma warped_sol_geodesic_complete
    (b : ℝ → ℝ) (hb_smooth : ContDiff ℝ ∞ b)
    (m M1 M2 : ℝ) (hm : 0 < m)
    (hb_lo : ∀ t, m ≤ b t)
    (hb'_bd : ∀ t, |deriv b t| ≤ M1)
    (hb''_bd : ∀ t, |deriv (deriv b) t| ≤ M2) :
    IsGeodesicallyCompleteCoords
      (fun x => Matrix.diagonal ![b (x 0) ^ 2, -(b (x 0)), 2 * b (x 0)]) := by
  have hb_pos : ∀ t, 0 < b t := fun t => lt_of_lt_of_le hm (hb_lo t)
  have hb_ne : ∀ t, b t ≠ 0 := fun t => (hb_pos t).ne'
  have hb_diff : Differentiable ℝ b := hb_smooth.differentiable (by decide)
  have hb_cont : Continuous b := hb_smooth.continuous
  have hb'_diff : Differentiable ℝ (deriv b) := by
    have h2 : ContDiff ℝ 2 b := hb_smooth.of_le (by decide)
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv] at h2
    exact h2.2.2.differentiable (by decide)
  -- Step 1: Diffeomorphism B(t) = ∫₀ᵗ b(τ) dτ and its global C² inverse T : ℝ → ℝ
  let B : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, b τ
  have hB_deriv : ∀ t, HasDerivAt B (b t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hb_cont.intervalIntegrable 0 t)
      (hb_cont.stronglyMeasurableAtFilter _ _) hb_cont.continuousAt
  have hB_diff : Differentiable ℝ B := fun t => (hB_deriv t).differentiableAt
  have hB_strict : StrictMono B :=
    strictMono_of_deriv_pos fun t => by rw [(hB_deriv t).deriv]; exact hb_pos t
  have hB_surj : Function.Surjective B := by
    intro y
    have hB_cont : Continuous B := hB_diff.continuous
    have hB_ge : ∀ t : ℝ, 0 ≤ t → m * t ≤ B t := by
      intro t ht
      have h1 : ∫ τ in (0 : ℝ)..t, m ≤ ∫ τ in (0 : ℝ)..t, b τ :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (hb_cont.intervalIntegrable 0 t) (fun τ _ => hb_lo τ)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      linarith
    have hB_le : ∀ t : ℝ, t ≤ 0 → B t ≤ m * t := by
      intro t ht
      have h1 : ∫ τ in t..(0 : ℝ), m ≤ ∫ τ in t..(0 : ℝ), b τ :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (hb_cont.intervalIntegrable t 0) (fun τ _ => hb_lo τ)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hsym : B t = -(∫ τ in t..(0 : ℝ), b τ) := by
        simpa [B] using intervalIntegral.integral_symm t (0 : ℝ) (f := b)
      linarith
    let R : ℝ := (|y| + 1) / m
    have hR : 0 < R := by positivity
    have hlow : B (-R) ≤ y := by
      have h1 := hB_le (-R) (by linarith)
      have hcalc : m * (-R) = -(|y| + 1) := by dsimp [R]; field_simp [hm.ne']
      linarith [neg_abs_le y]
    have hhigh : y ≤ B R := by
      have h1 := hB_ge R hR.le
      have hcalc : m * R = |y| + 1 := by dsimp [R]; field_simp [hm.ne']
      linarith [le_abs_self y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hB_cont.continuousOn
      ⟨hlow, hhigh⟩
    exact ⟨t, ht⟩
  let eB := hB_strict.orderIsoOfSurjective B hB_surj
  let T : ℝ → ℝ := eB.symm
  have hBT : ∀ u, B (T u) = u := fun u => eB.apply_symm_apply u
  have hTB : ∀ t, T (B t) = t := fun t => eB.symm_apply_apply t
  have hT_cont : Continuous T := eB.symm.continuous
  have hT_deriv : ∀ u, HasDerivAt T (b (T u))⁻¹ u := by
    intro u
    exact HasDerivAt.of_local_left_inverse hT_cont.continuousAt (hB_deriv (T u)) (hb_ne (T u))
      (Filter.Eventually.of_forall hBT)
  have hT_diff : Differentiable ℝ T := fun u => (hT_deriv u).differentiableAt
  have hT_cd1 : ContDiff ℝ 1 T := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hT_diff, ?_⟩
    have : deriv T = fun u => (b (T u))⁻¹ := funext fun u => (hT_deriv u).deriv
    rw [this]
    exact (hb_cont.comp hT_cont).inv₀ fun u => hb_ne (T u)
  have hT_cd2 : ContDiff ℝ 2 T := by
    apply contDiff_two_of_deriv hT_diff
    have : deriv T = fun u => (b (T u))⁻¹ := funext fun u => (hT_deriv u).deriv
    rw [this]
    exact ((hb_smooth.of_le (by decide)).comp hT_cd1).inv fun u => hb_ne (T u)
  -- Step 2: Solve for arbitrary initial conditions (x₀, v₀)
  intro x₀ v₀
  let px : ℝ := b (x₀ 0) * v₀ 1
  let py : ℝ := b (x₀ 0) * v₀ 2
  let C : ℝ := 2 * py ^ 2 - px ^ 2
  let F : ℝ → ℝ := fun u => (C / 2) * deriv b (T u) / b (T u) ^ 3
  -- F is globally Lipschitz because F' is uniformly bounded
  have hF_deriv : ∀ u, HasDerivAt F
      ((C / 2) * (deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2) / b (T u) ^ 5) u := by
    intro u
    have h1 : HasDerivAt (fun s => deriv b (T s)) (deriv (deriv b) (T u) * (b (T u))⁻¹) u :=
      (hb'_diff (T u)).hasDerivAt.comp u (hT_deriv u)
    have h2 : HasDerivAt (fun s => b (T s) ^ 3)
        (3 * b (T u) ^ 2 * (deriv b (T u) * (b (T u))⁻¹)) u := by
      have hbT : HasDerivAt (fun s => b (T s)) (deriv b (T u) * (b (T u))⁻¹) u :=
        (hb_diff (T u)).hasDerivAt.comp u (hT_deriv u)
      simpa [mul_assoc] using hbT.fun_pow 3
    have h3 : HasDerivAt (fun s => (C / 2) * deriv b (T s))
        ((C / 2) * (deriv (deriv b) (T u) * (b (T u))⁻¹)) u := h1.const_mul (C / 2)
    have h4 := h3.fun_div h2 (pow_ne_zero 3 (hb_ne (T u)))
    convert h4 using 1
    field_simp [hb_ne (T u)]
  have hF'_bound : ∃ K : ℝ≥0, ∀ u, ‖deriv F u‖ ≤ (K : ℝ) := by
    let Kval : ℝ := (|C| / 2) * (M2 / m ^ 4 + 3 * M1 ^ 2 / m ^ 5)
    have hM1 : 0 ≤ M1 := le_trans (abs_nonneg _) (hb'_bd 0)
    have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) (hb''_bd 0)
    have hKnn : 0 ≤ Kval := by positivity
    refine ⟨⟨Kval, hKnn⟩, fun u => ?_⟩
    rw [(hF_deriv u).deriv, Real.norm_eq_abs]
    have hbt : m ≤ b (T u) := hb_lo (T u)
    have hbt_pos : 0 < b (T u) := hb_pos (T u)
    have h1 : |deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2| ≤
        M2 * b (T u) + 3 * M1 ^ 2 := by
      calc |deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2|
          ≤ |deriv (deriv b) (T u) * b (T u)| + |3 * deriv b (T u) ^ 2| := abs_sub _ _
        _ = |deriv (deriv b) (T u)| * b (T u) + 3 * |deriv b (T u)| ^ 2 := by
            rw [abs_mul, abs_of_pos hbt_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_pow]
        _ ≤ M2 * b (T u) + 3 * M1 ^ 2 := by
            gcongr
            · exact hb''_bd (T u)
            · exact hb'_bd (T u)
    have h2 : (M2 * b (T u) + 3 * M1 ^ 2) / b (T u) ^ 5 =
        M2 / b (T u) ^ 4 + 3 * M1 ^ 2 / b (T u) ^ 5 := by
      field_simp [hbt_pos.ne']
    have h3 : M2 / b (T u) ^ 4 ≤ M2 / m ^ 4 := by gcongr
    have h4 : 3 * M1 ^ 2 / b (T u) ^ 5 ≤ 3 * M1 ^ 2 / m ^ 5 := by gcongr
    have h5 : |(C / 2) * (deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2) / b (T u) ^ 5| =
        (|C| / 2) * (|deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2| / b (T u) ^ 5) := by
      rw [abs_div, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (pow_pos hbt_pos 5)]
      ring
    rw [h5]
    have h6 : |deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2| / b (T u) ^ 5 ≤
        M2 / m ^ 4 + 3 * M1 ^ 2 / m ^ 5 := by
      calc |deriv (deriv b) (T u) * b (T u) - 3 * deriv b (T u) ^ 2| / b (T u) ^ 5
          ≤ (M2 * b (T u) + 3 * M1 ^ 2) / b (T u) ^ 5 := by gcongr
        _ = M2 / b (T u) ^ 4 + 3 * M1 ^ 2 / b (T u) ^ 5 := h2
        _ ≤ M2 / m ^ 4 + 3 * M1 ^ 2 / m ^ 5 := add_le_add h3 h4
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  obtain ⟨KF, hKF⟩ := hF'_bound
  have hF_lip : LipschitzWith KF F :=
    lipschitzWith_of_nnnorm_deriv_le (fun u => (hF_deriv u).differentiableAt)
      (fun u => by simpa [← NNReal.coe_le_coe] using hKF u)
  -- Globally Lipschitz 2D system G(u, w) = (w, F u)
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.2, F z.1)
  have hG_lip : LipschitzWith (max 1 KF) G := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    dsimp only [G]
    refine max_le ?_ ?_
    · calc dist z₁.2 z₂.2
          ≤ 1 * max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := by
            rw [one_mul]; exact le_max_right _ _
        _ ≤ (max 1 KF : ℝ≥0) * max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := by
            gcongr; exact le_max_left _ _
    · calc dist (F z₁.1) (F z₂.1)
          ≤ (KF : ℝ) * dist z₁.1 z₂.1 := hF_lip.dist_le_mul z₁.1 z₂.1
        _ ≤ (KF : ℝ) * max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := by
            gcongr; exact le_max_left _ _
        _ ≤ (max 1 KF : ℝ≥0) * max (dist z₁.1 z₂.1) (dist z₁.2 z₂.2) := by
            gcongr; exact le_max_right _ _
  -- Obtain global solution (u, w)
  obtain ⟨uw, huw0, huw_deriv⟩ := global_ode_exists hG_lip (B (x₀ 0), b (x₀ 0) * v₀ 0)
  let u : ℝ → ℝ := fun s => (uw s).1
  let w : ℝ → ℝ := fun s => (uw s).2
  have hu_deriv : ∀ s, HasDerivAt u (w s) s := fun s =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (huw_deriv s)
  have hw_deriv : ∀ s, HasDerivAt w (F (u s)) s := fun s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (huw_deriv s)
  have hu_diff : Differentiable ℝ u := fun s => (hu_deriv s).differentiableAt
  have hw_diff : Differentiable ℝ w := fun s => (hw_deriv s).differentiableAt
  have hw_cd1 : ContDiff ℝ 1 w := by
    rw [contDiff_one_iff_deriv]
    refine ⟨hw_diff, ?_⟩
    have : deriv w = fun s => F (u s) := funext fun s => (hw_deriv s).deriv
    rw [this]
    exact hF_lip.continuous.comp hu_diff.continuous
  have hu_cd2 : ContDiff ℝ 2 u := by
    apply contDiff_two_of_deriv hu_diff
    have : deriv u = w := funext fun s => (hu_deriv s).deriv
    rw [this]
    exact hw_cd1
  -- Construct global geodesic γ(s) = (t(s), x(s), y(s))
  let t : ℝ → ℝ := fun s => T (u s)
  let invB : ℝ → ℝ := fun s => (b (t s))⁻¹
  let x : ℝ → ℝ := fun s => x₀ 1 + px * ∫ τ in (0 : ℝ)..s, invB τ
  let y : ℝ → ℝ := fun s => x₀ 2 + py * ∫ τ in (0 : ℝ)..s, invB τ
  let γ : ℝ → Fin 3 → ℝ := fun s => ![t s, x s, y s]
  have ht_cd2 : ContDiff ℝ 2 t := hT_cd2.comp hu_cd2
  have ht_deriv : ∀ s, HasDerivAt t (w s / b (t s)) s := by
    intro s
    have h1 : HasDerivAt t ((b (t s))⁻¹ * w s) s := (hT_deriv (u s)).comp s (hu_deriv s)
    have hval : (b (t s))⁻¹ * w s = w s / b (t s) := by ring
    rwa [hval] at h1
  have hinvB_cd1 : ContDiff ℝ 1 invB :=
    ((hb_smooth.of_le (by decide)).comp (ht_cd2.of_le (by decide))).inv (fun s => hb_ne (t s))
  have hinvB_cont : Continuous invB := hinvB_cd1.continuous
  have hInt_deriv : ∀ s, HasDerivAt (fun r => ∫ τ in (0 : ℝ)..r, invB τ) (invB s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hinvB_cont.intervalIntegrable 0 s)
      (hinvB_cont.stronglyMeasurableAtFilter _ _) hinvB_cont.continuousAt
  have hx_deriv : ∀ s, HasDerivAt x (px / b (t s)) s := by
    intro s
    have h1 := ((hInt_deriv s).const_mul px).const_add (x₀ 1)
    convert h1 using 1
    simp [invB, div_eq_mul_inv]
  have hy_deriv : ∀ s, HasDerivAt y (py / b (t s)) s := by
    intro s
    have h1 := ((hInt_deriv s).const_mul py).const_add (x₀ 2)
    convert h1 using 1
    simp [invB, div_eq_mul_inv]
  have hx_cd2 : ContDiff ℝ 2 x := by
    apply contDiff_two_of_deriv (fun s => (hx_deriv s).differentiableAt)
    have : deriv x = fun s => px * invB s := funext fun s => by
      rw [(hx_deriv s).deriv]; simp [invB, div_eq_mul_inv]
    rw [this]
    exact contDiff_const.mul hinvB_cd1
  have hy_cd2 : ContDiff ℝ 2 y := by
    apply contDiff_two_of_deriv (fun s => (hy_deriv s).differentiableAt)
    have : deriv y = fun s => py * invB s := funext fun s => by
      rw [(hy_deriv s).deriv]; simp [invB, div_eq_mul_inv]
    rw [this]
    exact contDiff_const.mul hinvB_cd1
  have hγ_cd2 : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]
    intro k
    fin_cases k
    · exact ht_cd2
    · exact hx_cd2
    · exact hy_cd2
  -- Second derivatives of t, x, y
  have ht_d2 : ∀ s, HasDerivAt (fun r => deriv t r)
      (F (u s) / b (t s) - deriv b (t s) * w s ^ 2 / b (t s) ^ 3) s := by
    intro s
    have hfun : (fun r => deriv t r) = fun r => w r / b (t r) := funext fun r => (ht_deriv r).deriv
    rw [hfun]
    have hbt_d : HasDerivAt (fun r => b (t r)) (deriv b (t s) * (w s / b (t s))) s :=
      (hb_diff (t s)).hasDerivAt.comp s (ht_deriv s)
    have hq := (hw_deriv s).fun_div hbt_d (hb_ne (t s))
    convert hq using 1
    field_simp [hb_ne (t s)]
  have hx_d2 : ∀ s, HasDerivAt (fun r => deriv x r)
      (-(px * deriv b (t s) * w s) / b (t s) ^ 3) s := by
    intro s
    have hfun : (fun r => deriv x r) = fun r => px / b (t r) := funext fun r => (hx_deriv r).deriv
    rw [hfun]
    have hbt_d : HasDerivAt (fun r => b (t r)) (deriv b (t s) * (w s / b (t s))) s :=
      (hb_diff (t s)).hasDerivAt.comp s (ht_deriv s)
    have hq := (hasDerivAt_const s px).fun_div hbt_d (hb_ne (t s))
    convert hq using 1
    field_simp [hb_ne (t s)]
    ring
  have hy_d2 : ∀ s, HasDerivAt (fun r => deriv y r)
      (-(py * deriv b (t s) * w s) / b (t s) ^ 3) s := by
    intro s
    have hfun : (fun r => deriv y r) = fun r => py / b (t r) := funext fun r => (hy_deriv r).deriv
    rw [hfun]
    have hbt_d : HasDerivAt (fun r => b (t r)) (deriv b (t s) * (w s / b (t s))) s :=
      (hb_diff (t s)).hasDerivAt.comp s (ht_deriv s)
    have hq := (hasDerivAt_const s py).fun_div hbt_d (hb_ne (t s))
    convert hq using 1
    field_simp [hb_ne (t s)]
    ring
  -- Assemble IsGeodesicCoords + initial conditions
  refine ⟨γ, ⟨hγ_cd2.contDiffOn, ?_⟩, ?_, ?_⟩
  · intro s _ k
    have hd0 : deriv (fun r => γ r 0) s = w s / b (t s) := (ht_deriv s).deriv
    have hd1 : deriv (fun r => γ r 1) s = px / b (t s) := (hx_deriv s).deriv
    have hd2 : deriv (fun r => γ r 2) s = py / b (t s) := (hy_deriv s).deriv
    have hdd0 : deriv (fun r => deriv (fun v => γ v 0) r) s =
        F (u s) / b (t s) - deriv b (t s) * w s ^ 2 / b (t s) ^ 3 := (ht_d2 s).deriv
    have hdd1 : deriv (fun r => deriv (fun v => γ v 1) r) s =
        -(px * deriv b (t s) * w s) / b (t s) ^ 3 := (hx_d2 s).deriv
    have hdd2 : deriv (fun r => deriv (fun v => γ v 2) r) s =
        -(py * deriv b (t s) * w s) / b (t s) ^ 3 := (hy_d2 s).deriv
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · change deriv (fun r => deriv (fun v => γ v 0) r) s + _ = 0
      simp only [Fin.sum_univ_three, christoffel3_warped_sol b hb_diff hb_pos]
      rw [hdd0, hd0, hd1, hd2]
      dsimp only [γ, Matrix.cons_val_zero, F, C, t]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and]
      field_simp [hb_ne (T (u s))]
      ring
    · change deriv (fun r => deriv (fun v => γ v 1) r) s + _ = 0
      simp only [Fin.sum_univ_three, christoffel3_warped_sol b hb_diff hb_pos]
      rw [hdd1, hd0, hd1, hd2]
      dsimp only [γ, Matrix.cons_val_zero]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and]
      field_simp [hb_ne (t s)]
      ring
    · change deriv (fun r => deriv (fun v => γ v 2) r) s + _ = 0
      simp only [Fin.sum_univ_three, christoffel3_warped_sol b hb_diff hb_pos]
      rw [hdd2, hd0, hd1, hd2]
      dsimp only [γ, Matrix.cons_val_zero]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and]
      field_simp [hb_ne (t s)]
      ring
  · ext k
    fin_cases k
    · change T (u 0) = x₀ 0
      simp [u, huw0, hTB]
    · simp [γ, x]
    · simp [γ, y]
  · intro k
    fin_cases k
    · change deriv t 0 = v₀ 0
      rw [(ht_deriv 0).deriv]
      have ht0 : t 0 = x₀ 0 := by simp [t, u, huw0, hTB]
      have hw0 : w 0 = b (x₀ 0) * v₀ 0 := by simp [w, huw0]
      rw [ht0, hw0, mul_div_cancel_left₀ _ (hb_ne (x₀ 0))]
    · change deriv x 0 = v₀ 1
      rw [(hx_deriv 0).deriv]
      have ht0 : t 0 = x₀ 0 := by simp [t, u, huw0, hTB]
      rw [ht0]
      dsimp only [px]
      exact mul_div_cancel_left₀ _ (hb_ne (x₀ 0))
    · change deriv y 0 = v₀ 2
      rw [(hy_deriv 0).deriv]
      have ht0 : t 0 = x₀ 0 := by simp [t, u, huw0, hTB]
      rw [ht0]
      dsimp only [py]
      exact mul_div_cancel_left₀ _ (hb_ne (x₀ 0))

/-! ### Part 3: Instantiate for `solG` and `solGbar` -/

theorem prop_1_4_sol_geodesic_complete :
    IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar := by
  have hlam_lo : ∀ t, 2 ≤ solLambda t := fun t => by
    unfold solLambda; linarith [Real.neg_one_le_cos (Real.pi * t)]
  have hlam_pos : ∀ t, 0 < solLambda t := fun t => by linarith [hlam_lo t]
  have hlam_smooth : ContDiff ℝ ∞ solLambda := by unfold solLambda; fun_prop
  have ha_smooth : ContDiff ℝ ∞ solAfn := hlam_smooth.sub contDiff_const
  have hb_smooth : ContDiff ℝ ∞ solBfn := ha_smooth.div hlam_smooth (fun t => (hlam_pos t).ne')
  have hda : ∀ t, deriv solAfn t = -Real.pi * Real.sin (Real.pi * t) := by
    intro t
    unfold solAfn solLambda
    have h1 : HasDerivAt (fun s => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 := ((h1.cos).const_add 3).sub_const 1
    rw [h2.deriv]; ring
  have hdda : ∀ t, deriv (deriv solAfn) t = -(Real.pi ^ 2) * Real.cos (Real.pi * t) := by
    intro t
    have hfun : deriv solAfn = fun s => -Real.pi * Real.sin (Real.pi * s) := funext hda
    rw [hfun]
    have h1 : HasDerivAt (fun s => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 := (h1.sin).const_mul (-Real.pi)
    rw [h2.deriv]; ring
  have hdb : ∀ t, deriv solBfn t = -Real.pi * Real.sin (Real.pi * t) / solLambda t ^ 2 := by
    intro t
    unfold solBfn
    have h1 : HasDerivAt solAfn (-Real.pi * Real.sin (Real.pi * t)) t := by
      rw [← hda t]; exact (ha_smooth.differentiable (by decide) t).hasDerivAt
    have h2 : HasDerivAt solLambda (-Real.pi * Real.sin (Real.pi * t)) t := by
      have hlam_eq : solLambda = fun s => solAfn s + 1 := by funext s; unfold solAfn; ring
      rw [hlam_eq]; exact h1.add_const 1
    have h3 := h1.fun_div h2 (hlam_pos t).ne'
    rw [h3.deriv]
    unfold solAfn
    field_simp [(hlam_pos t).ne']
    ring
  have hddb : ∀ t, deriv (deriv solBfn) t =
      (-(Real.pi ^ 2) * Real.cos (Real.pi * t) * solLambda t -
        2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2) / solLambda t ^ 3 := by
    intro t
    have hfun : deriv solBfn = fun s => -Real.pi * Real.sin (Real.pi * s) / solLambda s ^ 2 :=
      funext hdb
    rw [hfun]
    have h1 : HasDerivAt (fun s => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hnum : HasDerivAt (fun s => -Real.pi * Real.sin (Real.pi * s))
        (-(Real.pi ^ 2) * Real.cos (Real.pi * t)) t := by
      convert (h1.sin).const_mul (-Real.pi) using 1; ring
    have hlam_d : HasDerivAt solLambda (-Real.pi * Real.sin (Real.pi * t)) t := by
      unfold solLambda
      convert (h1.cos).const_add 3 using 1; ring
    have hden : HasDerivAt (fun s => solLambda s ^ 2)
        (2 * solLambda t * (-Real.pi * Real.sin (Real.pi * t))) t := by
      simpa [mul_assoc] using hlam_d.fun_pow 2
    have hq := hnum.fun_div hden (pow_ne_zero 2 (hlam_pos t).ne')
    rw [hq.deriv]
    field_simp [(hlam_pos t).ne']
  constructor
  · exact warped_sol_geodesic_complete solAfn ha_smooth 1 Real.pi (Real.pi ^ 2) zero_lt_one
      (fun t => by unfold solAfn; linarith [hlam_lo t])
      (fun t => by
        rw [hda t, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
        exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _))
      (fun t => by
        rw [hdda t, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos Real.pi_pos)]
        exact mul_le_of_le_one_right (sq_nonneg Real.pi) (Real.abs_cos_le_one _))
  · exact warped_sol_geodesic_complete solBfn hb_smooth (1 / 2) Real.pi (Real.pi ^ 2) (by norm_num)
      (fun t => by
        unfold solBfn solAfn
        rw [le_div_iff₀ (hlam_pos t)]
        linarith [hlam_lo t])
      (fun t => by
        rw [hdb t, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
          abs_of_pos (sq_pos_of_pos (hlam_pos t))]
        have hnum : Real.pi * |Real.sin (Real.pi * t)| ≤ Real.pi :=
          mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)
        have hden : (1 : ℝ) ≤ solLambda t ^ 2 := by nlinarith [hlam_lo t]
        exact (div_le_iff₀ (sq_pos_of_pos (hlam_pos t))).mpr (by nlinarith [Real.pi_pos]))
      (fun t => by
        rw [hddb t, abs_div, abs_of_pos (pow_pos (hlam_pos t) 3)]
        have hcos : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
        have hsin : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
        have hsin2 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := by
          have : |Real.sin (Real.pi * t)| ^ 2 ≤ 1 ^ 2 := by gcongr
          simpa [sq_abs] using this
        have hnum : |-(Real.pi ^ 2) * Real.cos (Real.pi * t) * solLambda t -
            2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2| ≤
            Real.pi ^ 2 * solLambda t + 2 * Real.pi ^ 2 := by
          calc |-(Real.pi ^ 2) * Real.cos (Real.pi * t) * solLambda t -
                2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2|
              ≤ |-(Real.pi ^ 2) * Real.cos (Real.pi * t) * solLambda t| +
                |2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2| := abs_sub _ _
            _ = Real.pi ^ 2 * |Real.cos (Real.pi * t)| * solLambda t +
                2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2 := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos Real.pi_pos),
                  abs_of_pos (hlam_pos t), abs_mul, abs_mul,
                  abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos Real.pi_pos),
                  abs_of_nonneg (sq_nonneg (Real.sin (Real.pi * t)))]
            _ ≤ Real.pi ^ 2 * 1 * solLambda t + 2 * Real.pi ^ 2 * 1 := by
                have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
                have hl0 : 0 ≤ solLambda t := (hlam_pos t).le
                have h1 : Real.pi ^ 2 * |Real.cos (Real.pi * t)| * solLambda t ≤
                    Real.pi ^ 2 * 1 * solLambda t := by gcongr
                have h2 : 2 * Real.pi ^ 2 * Real.sin (Real.pi * t) ^ 2 ≤
                    2 * Real.pi ^ 2 * 1 := by gcongr
                linarith
            _ = Real.pi ^ 2 * solLambda t + 2 * Real.pi ^ 2 := by ring
        rw [div_le_iff₀ (pow_pos (hlam_pos t) 3)]
        have hlam : 2 ≤ solLambda t := hlam_lo t
        have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
        have hsq : 4 ≤ solLambda t ^ 2 := by nlinarith
        have hcube : solLambda t + 2 ≤ solLambda t ^ 3 := by nlinarith
        nlinarith)

end BurnsMatveev.Proofs
