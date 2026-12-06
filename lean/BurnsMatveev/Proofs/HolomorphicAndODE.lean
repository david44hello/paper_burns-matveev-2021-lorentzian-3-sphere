module

/-
BurnsMatveev/Proofs/HolomorphicAndODE.lean — proofs of Lemma 3.4 (isothermal holomorphicity &
isolated zeros via Mathlib complex analysis), Theorem 4.1 (bounded indefinite 2-block ODE),
Lemma 5.1 (collar ODE), and Theorem 5.2 (quartic division).
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import BurnsMatveev.Defs.S3Rigidity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BurnsMatveev.Proofs

open scoped Matrix
open BurnsMatveev

/-! ### Lemma 3.4: Isolated scalar points in definite 2-blocks (Cauchy--Riemann + AnalyticOnNhd) -/

theorem lem_3_4_definite_isolated_proved
    (D₀ : Set ℂ) (D : IsothermalBlockData D₀)
    (hns : ∃ z ∈ D₀, D.Kxx z ≠ D.Kyy z ∨ D.Kxy z ≠ 0) :
    ∀ z₀ ∈ D₀, D.Kxx z₀ = D.Kyy z₀ → D.Kxy z₀ = 0 →
      ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ D₀ ∧
        ∀ z ∈ U, z ≠ z₀ → (D.Kxx z ≠ D.Kyy z ∨ D.Kxy z ≠ 0) := by
  let u : ℂ → ℝ := fun z => Real.exp (-4 * D.phi z) * (D.Kxx z - D.Kyy z)
  let v : ℂ → ℝ := fun z => Real.exp (-4 * D.phi z) * (2 * D.Kxy z)
  let f : ℂ → ℂ := fun z => (u z : ℂ) + (v z : ℂ) * Complex.I
  have hf_diff : DifferentiableOn ℂ f D₀ := by
    intro z hz
    have hphi : DifferentiableAt ℝ D.phi z := D.phi_diff z hz
    have hKxx : DifferentiableAt ℝ D.Kxx z := D.Kxx_diff z hz
    have hKxy : DifferentiableAt ℝ D.Kxy z := D.Kxy_diff z hz
    have hKyy : DifferentiableAt ℝ D.Kyy z := D.Kyy_diff z hz
    have hA : DifferentiableAt ℝ (fun w => D.Kxx w - D.Kyy w) z := hKxx.sub hKyy
    have hB : DifferentiableAt ℝ (fun w => 2 * D.Kxy w) z := hKxy.const_mul 2
    have hE' : HasFDerivAt (fun w => Real.exp (-4 * D.phi w))
        ((Real.exp (-4 * D.phi z) * (-4)) • fderiv ℝ D.phi z) z := by
      have h1 : HasFDerivAt (fun w => -4 * D.phi w) ((-4 : ℝ) • fderiv ℝ D.phi z) z :=
        hphi.hasFDerivAt.const_mul (-4)
      have h2 := (Real.hasDerivAt_exp (-4 * D.phi z)).comp_hasFDerivAt z h1
      rw [smul_smul] at h2
      exact h2
    set du : ℂ →L[ℝ] ℝ :=
      Real.exp (-4 * D.phi z) • fderiv ℝ (fun w => D.Kxx w - D.Kyy w) z +
      (D.Kxx z - D.Kyy z) • ((Real.exp (-4 * D.phi z) * (-4)) • fderiv ℝ D.phi z)
    set dv : ℂ →L[ℝ] ℝ :=
      Real.exp (-4 * D.phi z) • fderiv ℝ (fun w => 2 * D.Kxy w) z +
      (2 * D.Kxy z) • ((Real.exp (-4 * D.phi z) * (-4)) • fderiv ℝ D.phi z)
    have hu_fd : HasFDerivAt u du z := by
      have hmul := hE'.mul hA.hasFDerivAt
      change HasFDerivAt u _ z at hmul
      convert hmul using 1
    have hv_fd : HasFDerivAt v dv z := by
      have hmul := hE'.mul hB.hasFDerivAt
      change HasFDerivAt v _ z at hmul
      convert hmul using 1
    have hcr1 : du 1 = dv Complex.I := by
      have h := D.eq_cr1 z hz
      have hdiff : du 1 - dv Complex.I = Real.exp (-4 * D.phi z) *
          ((fderiv ℝ (fun w => D.Kxx w - D.Kyy w) z 1 - fderiv ℝ (fun w => 2 * D.Kxy w) z Complex.I) -
           (4 * fderiv ℝ D.phi z 1 * (D.Kxx z - D.Kyy z) -
            4 * fderiv ℝ D.phi z Complex.I * (2 * D.Kxy z))) := by
        simp only [du, dv, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h, sub_self, mul_zero] at hdiff
      linarith
    have hcr2 : du Complex.I = -dv 1 := by
      have h := D.eq_cr2 z hz
      have hsum : du Complex.I + dv 1 = Real.exp (-4 * D.phi z) *
          ((fderiv ℝ (fun w => D.Kxx w - D.Kyy w) z Complex.I + fderiv ℝ (fun w => 2 * D.Kxy w) z 1) -
           (4 * fderiv ℝ D.phi z Complex.I * (D.Kxx z - D.Kyy z) +
            4 * fderiv ℝ D.phi z 1 * (2 * D.Kxy z))) := by
        simp only [du, dv, FunLike.coe_add, FunLike.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [h, sub_self, mul_zero] at hsum
      linarith
    have hfd_f : HasFDerivAt f
        ((Complex.ofRealCLM.comp du) +
         (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp dv) Complex.I)) z := by
      have h1 : HasFDerivAt (fun w => (u w : ℂ)) (Complex.ofRealCLM.comp du) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z hu_fd
      have h2 : HasFDerivAt (fun w => (v w : ℂ) * Complex.I)
          (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp dv) Complex.I) z := by
        have hvC : HasFDerivAt (fun w => (v w : ℂ)) (Complex.ofRealCLM.comp dv) z :=
          Complex.ofRealCLM.hasFDerivAt.comp z hv_fd
        convert hvC.mul_const Complex.I using 1
        ext w; simp [mul_comm]
      exact h1.add h2
    -- Show the real Fréchet derivative agrees with multiplication by (du 1 + I * dv 1)
    set c : ℂ := (du 1 : ℂ) + (dv 1 : ℂ) * Complex.I
    have hderiv_f : HasDerivAt f c z := by
      rw [hasDerivAt_iff_isLittleO]
      have hlittle := hfd_f.isLittleO
      refine hlittle.congr' (Filter.Eventually.of_forall fun w => ?_) (Filter.Eventually.of_forall fun _ => rfl)
      set h := w - z
      have hh : h = (h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      have hdu : du h = h.re * du 1 + h.im * du Complex.I := by
        calc du h = du ((h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I) := by rw [← hh]
          _ = du ((h.re : ℝ) • (1 : ℂ)) + du ((h.im : ℝ) • Complex.I) := du.map_add _ _
          _ = h.re * du 1 + h.im * du Complex.I := by
                rw [du.map_smul, du.map_smul, smul_eq_mul, smul_eq_mul]
      have hdv : dv h = h.re * dv 1 + h.im * dv Complex.I := by
        calc dv h = dv ((h.re : ℝ) • (1 : ℂ) + (h.im : ℝ) • Complex.I) := by rw [← hh]
          _ = dv ((h.re : ℝ) • (1 : ℂ)) + dv ((h.im : ℝ) • Complex.I) := dv.map_add _ _
          _ = h.re * dv 1 + h.im * dv Complex.I := by
                rw [dv.map_smul, dv.map_smul, smul_eq_mul, smul_eq_mul]
      have hclm : ((Complex.ofRealCLM.comp du) +
          (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp dv) Complex.I)) h =
          (du h : ℂ) + (dv h : ℂ) * Complex.I := by
        simp [mul_comm]
      have heq_lin : ((Complex.ofRealCLM.comp du) +
          (ContinuousLinearMap.smulRight (Complex.ofRealCLM.comp dv) Complex.I)) h = h • c := by
        rw [hclm, hdu, hdv, hcr1, hcr2]
        apply Complex.ext
        · simp [c, smul_eq_mul, hcr1]; ring
        · simp [c, smul_eq_mul, hcr1]
      dsimp only
      rw [heq_lin]
    exact hderiv_f.differentiableAt.differentiableWithinAt
  have hf_an : AnalyticOnNhd ℂ f D₀ := hf_diff.analyticOnNhd D.D₀_open
  have hf_zero_iff : ∀ z : ℂ, f z = 0 ↔ D.Kxx z = D.Kyy z ∧ D.Kxy z = 0 := by
    intro z
    have hexp : Real.exp (-4 * D.phi z) ≠ 0 := Real.exp_ne_zero _
    simp only [f, u, v, Complex.ext_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.zero_re, Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : D.Kxx z - D.Kyy z = 0 := (mul_eq_zero.mp h1).resolve_left hexp
      have h2' : 2 * D.Kxy z = 0 := (mul_eq_zero.mp h2).resolve_left hexp
      exact ⟨sub_eq_zero.mp h1', (mul_eq_zero.mp h2').resolve_left two_ne_zero⟩
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  intro z₀ hz₀ _ _
  have hev0 : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z ≠ 0 := by
    by_contra hnot
    have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = 0 := by
      simpa [Filter.not_eventually] using hnot
    have hall : Set.EqOn f 0 D₀ :=
      hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero D.D₀_conn hz₀ hfreq
    rcases hns with ⟨z₁, hz₁, hne⟩
    have hf0 : f z₁ = 0 := hall hz₁
    have ⟨h1, h2⟩ := (hf_zero_iff z₁).mp hf0
    rcases hne with h | h
    · exact absurd h1 h
    · exact absurd h2 h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  rcases hev0 with ⟨ε, hε, hball⟩
  refine ⟨Metric.ball z₀ ε ∩ D₀, Metric.isOpen_ball.inter D.D₀_open,
    ⟨Metric.mem_ball_self hε, hz₀⟩, Set.inter_subset_right, ?_⟩
  intro z ⟨hz_ball, _⟩ hne
  have hfz : f z ≠ 0 := hball hz_ball hne
  by_contra hall
  push Not at hall
  exact hfz ((hf_zero_iff z).mpr hall)

/-! ### Theorem 4.1: Indefinite 2-block bounded ODE engine -/

theorem thm_4_1_indef_ode_proved
    (s : ℝ → ℝ) (k : ℝ)
    (hdiff : ∀ t : ℝ, HasDerivAt s (2 - 2 * k * s t) t)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |s t| ≤ M) :
    k ≠ 0 ∧ ∀ t : ℝ, s t = 1 / k := by
  rcases hbdd with ⟨M, hM⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hlin : ∀ t : ℝ, HasDerivAt (fun u => s u - 2 * u) 0 t := by
      intro t
      have h1 := hdiff t
      rw [hk0] at h1
      have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert h1.sub h2 using 1
      ring
    have hconst : ∀ t : ℝ, s t - 2 * t = s 0 - 2 * 0 := fun t =>
      is_const_of_deriv_eq_zero (fun u => (hlin u).differentiableAt)
        (fun u => (hlin u).deriv) t 0
    set t₁ := |M| + |s 0| + 1
    have ht1 : s t₁ = s 0 + 2 * t₁ := by linarith [hconst t₁]
    have habs : |s t₁| ≤ M := hM t₁
    have hge : s t₁ ≥ |M| + 2 := by
      have : -|s 0| ≤ s 0 := neg_abs_le (s 0)
      dsimp [t₁] at ht1 ⊢
      linarith [abs_nonneg (s 0), abs_nonneg M]
    have hMle : M ≤ |M| := le_abs_self M
    have hsle : s t₁ ≤ M := (abs_le.mp habs).2
    linarith
  refine ⟨hk_ne, ?_⟩
  let g : ℝ → ℝ := fun t => Real.exp (2 * k * t) * (s t - 1 / k)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun u => Real.exp (2 * k * u))
        (Real.exp (2 * k * t) * (2 * k)) t := by
      have ha : HasDerivAt (fun u => 2 * k * u) (2 * k) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * k)
      exact ha.exp
    have h2 : HasDerivAt (fun u => s u - 1 / k) (2 - 2 * k * s t) t :=
      (hdiff t).sub_const (1 / k)
    convert h1.mul h2 using 1
    field_simp [hk_ne]
    ring
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
      (fun u => (hg_deriv u).deriv) t 0
  have hg0 : g 0 = 0 := by
    by_contra hne
    set C := M + |1 / k| + 1
    have hCpos : 0 < C := by
      have hM0 : 0 ≤ M := le_trans (abs_nonneg (s 0)) (hM 0)
      linarith [abs_nonneg (1 / k)]
    have hg0pos : 0 < |g 0| := abs_pos.mpr hne
    set L := Real.log (C / |g 0|) + 1
    set t₁ := -L / (2 * k)
    have hexp_eq : -2 * k * t₁ = L := by
      dsimp [t₁]; field_simp [hk_ne]
    have hgt : g t₁ = g 0 := hg_const t₁
    have hst : s t₁ - 1 / k = g 0 * Real.exp (-2 * k * t₁) := by
      dsimp [g] at hgt
      have : Real.exp (2 * k * t₁) * Real.exp (-2 * k * t₁) = 1 := by
        rw [← Real.exp_add]; simp
      calc s t₁ - 1 / k = (Real.exp (2 * k * t₁) * (s t₁ - 1 / k)) * Real.exp (-2 * k * t₁) := by
            rw [mul_comm (Real.exp (2 * k * t₁)), mul_assoc, this, mul_one]
        _ = g 0 * Real.exp (-2 * k * t₁) := by rw [hgt]
    have hbig : C < |g 0| * Real.exp L := by
      have h1 : Real.log (C / |g 0|) < L := by dsimp [L]; linarith
      have h2 : C / |g 0| < Real.exp L := by
        rw [← Real.exp_log (div_pos hCpos hg0pos)]
        exact Real.exp_lt_exp.mpr h1
      calc C = |g 0| * (C / |g 0|) := by field_simp [hg0pos.ne']
        _ < |g 0| * Real.exp L := mul_lt_mul_of_pos_left h2 hg0pos
    have hsmall : |s t₁ - 1 / k| ≤ M + |1 / k| := by
      have h1 : |s t₁ - 1 / k| ≤ |s t₁| + |1 / k| := abs_sub _ _
      linarith [hM t₁]
    have habs_st : |s t₁ - 1 / k| = |g 0| * Real.exp L := by
      rw [hst, hexp_eq, abs_mul, abs_of_pos (Real.exp_pos L)]
    linarith
  intro t
  have hgt : g t = 0 := (hg_const t).trans hg0
  dsimp [g] at hgt
  have hsub0 : s t - 1 / k = 0 := (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)
  exact sub_eq_zero.mp hsub0

/-! ### Lemma 5.1: Collar ODE engine -/

theorem lem_5_1_collar_ode_proved
    (a G : ℝ → ℝ) (c r₁ r₂ : ℝ)
    (ha : ∀ r ∈ Set.Ioo r₁ r₂, DifferentiableAt ℝ a r)
    (hG : ∀ r ∈ Set.Ioo r₁ r₂, DifferentiableAt ℝ G r)
    (hne : ∀ r ∈ Set.Ioo r₁ r₂, a r ≠ c)
    (hode : ∀ r ∈ Set.Ioo r₁ r₂, (a r - c) * deriv G r = deriv a r * G r) :
    ∃ k : ℝ, ∀ r ∈ Set.Ioo r₁ r₂, G r = k * (a r - c) := by
  by_cases hne_int : (Set.Ioo r₁ r₂).Nonempty
  · rcases hne_int with ⟨r₀, hr₀⟩
    let q : ℝ → ℝ := fun r => G r / (a r - c)
    have hq_deriv : ∀ r ∈ Set.Ioo r₁ r₂, HasDerivAt q 0 r := by
      intro r hr
      have hsub : a r - c ≠ 0 := sub_ne_zero.mpr (hne r hr)
      have h1 : HasDerivAt G (deriv G r) r := (hG r hr).hasDerivAt
      have h2 : HasDerivAt (fun u => a u - c) (deriv a r) r := (ha r hr).hasDerivAt.sub_const c
      have hdiv := h1.div h2 hsub
      convert hdiv using 1
      have ho := hode r hr
      field_simp [hsub]
      linarith
    have hconst_lt : ∀ x y : ℝ, x ∈ Set.Ioo r₁ r₂ → y ∈ Set.Ioo r₁ r₂ → x < y → q y = q x := by
      intro x y hx hy hxy
      have hsub_Icc : Set.Icc x y ⊆ Set.Ioo r₁ r₂ := fun t ht =>
        ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      have hcont : ContinuousOn q (Set.Icc x y) := fun t ht =>
        (hq_deriv t (hsub_Icc ht)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ q (Set.Ioo x y) := fun t ht =>
        (hq_deriv t (hsub_Icc ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope q hxy hcont hdiff
      have hξ_mem : ξ ∈ Set.Ioo r₁ r₂ := hsub_Icc ⟨hξ.1.le, hξ.2.le⟩
      have hd0 : deriv q ξ = 0 := (hq_deriv ξ hξ_mem).deriv
      rw [hd0] at hslope
      have hsub0 : q y - q x = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hxy.ne')
      exact sub_eq_zero.mp hsub0
    have hconst : ∀ r ∈ Set.Ioo r₁ r₂, q r = q r₀ := by
      intro r hr
      rcases lt_trichotomy r r₀ with hlt | rfl | hgt
      · exact (hconst_lt r r₀ hr hr₀ hlt).symm
      · rfl
      · exact hconst_lt r₀ r hr₀ hr hgt
    refine ⟨q r₀, fun r hr => ?_⟩
    have hsub : a r - c ≠ 0 := sub_ne_zero.mpr (hne r hr)
    have hqr := hconst r hr
    dsimp [q] at hqr
    exact (div_eq_iff hsub).mp hqr
  · refine ⟨0, fun r hr => absurd ⟨r, hr⟩ hne_int⟩

/-! ### Theorem 5.2: Quartic division engine (2-active case) -/

private lemma symm_quad_expand (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm)
    (x y : Fin 3 → ℝ) (s : ℝ) :
    dotProduct (x + s • y) (M.mulVec (x + s • y)) =
      dotProduct x (M.mulVec x) + 2 * s * dotProduct x (M.mulVec y) +
        s ^ 2 * dotProduct y (M.mulVec y) := by
  have hsym : dotProduct y (M.mulVec x) = dotProduct x (M.mulVec y) := by
    have hM' : ∀ i j : Fin 3, M i j = M j i := fun i j => congr_fun (congr_fun hM.eq j) i
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hM' 0 1, hM' 0 2, hM' 1 2]
    ring
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
  ring

theorem thm_5_2_quartic_division_proved
    (β : Fin 3 → ℝ) (P Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hβ : β ≠ 0) (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hquart : ∀ v : Fin 3 → ℝ,
      ((dotProduct β v) ^ 2 + dotProduct v (P.mulVec v) - dotProduct v (Q.mulVec v)) ^ 2 =
        4 * (dotProduct β v) ^ 2 * dotProduct v (P.mulVec v)) :
    ∃ γ : Fin 3 → ℝ,
      (∀ v : Fin 3 → ℝ, dotProduct v (P.mulVec v) = (dotProduct γ v) ^ 2) ∧
      (∀ v : Fin 3 → ℝ, dotProduct v (Q.mulVec v) = (dotProduct (β - γ) v) ^ 2) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, β i₀ ≠ 0 := Function.ne_iff.mp hβ
  let u₀ : Fin 3 → ℝ := (β i₀)⁻¹ • Pi.single i₀ 1
  have hβu : dotProduct β u₀ = 1 := by
    simp [u₀, dotProduct_smul, smul_eq_mul, hi₀]
  let c₀ : ℝ := (1 / 2 : ℝ) * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀))
  let dvec : Fin 3 → ℝ := P.mulVec u₀ - Q.mulVec u₀
  let γ : Fin 3 → ℝ := (c₀ - dotProduct dvec u₀) • β + dvec
  have hγ_eval : ∀ v : Fin 3 → ℝ,
      let t := dotProduct β v
      let w := v - t • u₀
      2 * dotProduct γ v =
        t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
        2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀)) := by
    intro v
    dsimp only
    have h1 : dotProduct γ v =
        (c₀ - dotProduct dvec u₀) * dotProduct β v + dotProduct dvec v := by
      simp [γ, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct (v - dotProduct β v • u₀) (P.mulVec u₀) -
        dotProduct (v - dotProduct β v • u₀) (Q.mulVec u₀) =
        dotProduct dvec v - dotProduct β v * dotProduct dvec u₀ := by
      have hsub : dotProduct (v - dotProduct β v • u₀) (P.mulVec u₀) -
          dotProduct (v - dotProduct β v • u₀) (Q.mulVec u₀) =
          dotProduct (v - dotProduct β v • u₀) dvec := by
        dsimp [dvec]; rw [dotProduct_sub]
      rw [hsub, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm v dvec,
        dotProduct_comm u₀ dvec]
    rw [h1, h2]
    dsimp [c₀]
    ring
  have hker_PQ : ∀ w : Fin 3 → ℝ, dotProduct β w = 0 →
      dotProduct w (P.mulVec w) = dotProduct w (Q.mulVec w) := by
    intro w hw
    have h := hquart w
    rw [hw] at h
    have : (dotProduct w (P.mulVec w) - dotProduct w (Q.mulVec w)) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hker_poly : ∀ w : Fin 3 → ℝ, dotProduct β w = 0 → ∀ t : ℝ, t ≠ 0 →
      (t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
        2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀))) ^ 2 =
      4 * dotProduct (w + t • u₀) (P.mulVec (w + t • u₀)) := by
    intro w hw t ht
    have h := hquart (w + t • u₀)
    have hβwt : dotProduct β (w + t • u₀) = t := by
      rw [dotProduct_add, dotProduct_smul, hw, hβu, zero_add, smul_eq_mul, mul_one]
    have hPexp := symm_quad_expand P hP w u₀ t
    have hQexp := symm_quad_expand Q hQ w u₀ t
    have hnum : t ^ 2 + dotProduct (w + t • u₀) (P.mulVec (w + t • u₀)) -
        dotProduct (w + t • u₀) (Q.mulVec (w + t • u₀)) =
        t * (t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
          2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀))) := by
      rw [hPexp, hQexp, hker_PQ w hw]
      ring
    rw [hβwt, hnum] at h
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    have hmul : t ^ 2 *
        ((t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
          2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀))) ^ 2 -
         4 * dotProduct (w + t • u₀) (P.mulVec (w + t • u₀))) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left ht2
    linarith
  have hker_all : ∀ w : Fin 3 → ℝ, dotProduct β w = 0 → ∀ t : ℝ,
      (t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
        2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀))) ^ 2 =
      4 * dotProduct (w + t • u₀) (P.mulVec (w + t • u₀)) := by
    intro w hw t
    by_cases ht : t = 0
    · subst ht
      have h1 := hker_poly w hw 1 one_ne_zero
      have hm1 := hker_poly w hw (-1) (by norm_num)
      have h2 := hker_poly w hw 2 (by norm_num)
      rw [symm_quad_expand P hP w u₀ 1] at h1
      rw [symm_quad_expand P hP w u₀ (-1)] at hm1
      rw [symm_quad_expand P hP w u₀ 2] at h2
      rw [symm_quad_expand P hP w u₀ 0]
      linarith
    · exact hker_poly w hw t ht
  refine ⟨γ, ?_, ?_⟩
  · intro v
    set t := dotProduct β v
    set w := v - t • u₀
    have hw : dotProduct β w = 0 := by
      dsimp [w, t]; rw [dotProduct_sub, dotProduct_smul, hβu, smul_eq_mul, mul_one, sub_self]
    have hwt : w + t • u₀ = v := sub_add_cancel v (t • u₀)
    have h := hker_all w hw t
    rw [hwt] at h
    have hγ := hγ_eval v
    dsimp only at hγ
    rw [← hγ] at h
    linarith
  · intro v
    set t := dotProduct β v
    set w := v - t • u₀
    have hw : dotProduct β w = 0 := by
      dsimp [w, t]; rw [dotProduct_sub, dotProduct_smul, hβu, smul_eq_mul, mul_one, sub_self]
    have hwt : w + t • u₀ = v := sub_add_cancel v (t • u₀)
    have hPv : dotProduct v (P.mulVec v) = (dotProduct γ v) ^ 2 := by
      have h := hker_all w hw t
      rw [hwt] at h
      have hγ := hγ_eval v
      dsimp only at hγ
      rw [← hγ] at h
      linarith
    have hPexp : dotProduct v (P.mulVec v) =
        dotProduct w (P.mulVec w) + 2 * t * dotProduct w (P.mulVec u₀) +
          t ^ 2 * dotProduct u₀ (P.mulVec u₀) := by
      conv_lhs => rw [← hwt]
      exact symm_quad_expand P hP w u₀ t
    have hQexp : dotProduct v (Q.mulVec v) =
        dotProduct w (Q.mulVec w) + 2 * t * dotProduct w (Q.mulVec u₀) +
          t ^ 2 * dotProduct u₀ (Q.mulVec u₀) := by
      conv_lhs => rw [← hwt]
      exact symm_quad_expand Q hQ w u₀ t
    have hγ := hγ_eval v
    dsimp only at hγ
    have hdiff : t ^ 2 + dotProduct v (P.mulVec v) - dotProduct v (Q.mulVec v) =
        2 * t * dotProduct γ v := by
      rw [hPexp, hQexp, hker_PQ w hw]
      have : t * (2 * dotProduct γ v) =
          t * (t * (1 + dotProduct u₀ (P.mulVec u₀) - dotProduct u₀ (Q.mulVec u₀)) +
            2 * (dotProduct w (P.mulVec u₀) - dotProduct w (Q.mulVec u₀))) := by rw [hγ]
      linarith
    rw [sub_dotProduct]
    nlinarith

end BurnsMatveev.Proofs
