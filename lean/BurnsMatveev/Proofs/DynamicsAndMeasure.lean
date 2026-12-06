module

/-
BurnsMatveev/Proofs/DynamicsAndMeasure.lean — proofs of Theorem 6.1 (Step 1 Grönwall & Step 4
Poincaré recurrence via Mathlib Conservative), Lemma 6.2 (L¹ + Lipschitz decay & finite endpoint
attainment), Lemma 6.3 (clopenness), and the connected-to-measure-zero constancy theorem.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.S3Rigidity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BurnsMatveev.Proofs

open BurnsMatveev MeasureTheory Filter

/-! ### Connected space mapped continuously into a Lebesgue-null set is constant -/

theorem connected_const_of_measure_zero {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (hnull : volume (Set.range f) = 0) :
    ∀ x y : X, f x = f y := by
  intro x y
  by_contra hne
  have hpre : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hf.continuousOn
  have hlt : min (f x) (f y) < max (f x) (f y) := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  have hmem_min : min (f x) (f y) ∈ Set.range f := by
    rcases le_total (f x) (f y) with h | h
    · rw [min_eq_left h]; exact ⟨x, rfl⟩
    · rw [min_eq_right h]; exact ⟨y, rfl⟩
  have hmem_max : max (f x) (f y) ∈ Set.range f := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right h]; exact ⟨y, rfl⟩
    · rw [max_eq_left h]; exact ⟨x, rfl⟩
  have hsub : Set.Icc (min (f x) (f y)) (max (f x) (f y)) ⊆ Set.range f :=
    hpre.Icc_subset hmem_min hmem_max
  have hvol_le : volume (Set.Icc (min (f x) (f y)) (max (f x) (f y))) ≤ volume (Set.range f) :=
    measure_mono hsub
  rw [Real.volume_Icc, hnull, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hvol_le
  linarith

/-! ### Theorem 6.1 Step 1: Grönwall finite-time collision exclusion -/

theorem thm_6_1_gronwall_no_collision_proved
    (x : ℝ → ℝ) (x₀ C : ℝ) (_hC : 0 ≤ C)
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ x t)
    (hbound : ∀ t : ℝ, |deriv x t| ≤ C * |x t - x₀|)
    (hinit : x 0 ≠ x₀) :
    ∀ t : ℝ, x t ≠ x₀ := by
  intro t₁ ht₁
  let E : ℝ → ℝ := fun t => (x t - x₀) ^ 2
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (2 * (x t - x₀) * deriv x t) t := by
    intro t
    have h1 : HasDerivAt (fun u => x u - x₀) (deriv x t) t := (hdiff t).hasDerivAt.sub_const x₀
    have h2 : HasDerivAt (fun u => (x u - x₀) * (x u - x₀))
        (deriv x t * (x t - x₀) + (x t - x₀) * deriv x t) t := h1.mul h1
    have hE_eq : E = fun u => (x u - x₀) * (x u - x₀) := by funext u; simp [E, sq]
    rw [hE_eq]
    convert h2 using 1
    ring
  have hE_bound : ∀ t : ℝ, |2 * (x t - x₀) * deriv x t| ≤ 2 * C * E t := by
    intro t
    have h1 : |2 * (x t - x₀) * deriv x t| = 2 * |x t - x₀| * |deriv x t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1]
    have h2 : 2 * |x t - x₀| * |deriv x t| ≤ 2 * |x t - x₀| * (C * |x t - x₀|) :=
      mul_le_mul_of_nonneg_left (hbound t) (by positivity)
    have h3 : 2 * |x t - x₀| * (C * |x t - x₀|) = 2 * C * E t := by
      dsimp [E]
      calc 2 * |x t - x₀| * (C * |x t - x₀|) = 2 * C * (|x t - x₀| * |x t - x₀|) := by ring
        _ = 2 * C * (x t - x₀) ^ 2 := by rw [← sq, sq_abs]
    linarith
  have hE0 : 0 < E 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hinit)
  have hEt1 : E t₁ = 0 := by simp [E, ht₁]
  rcases le_total 0 t₁ with hpos | hneg
  · -- Case t₁ ≥ 0: g(t) = exp(2 C t) E(t) is monotone increasing
    let g : ℝ → ℝ := fun t => Real.exp (2 * C * t) * E t
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt g (Real.exp (2 * C * t) * (2 * C * E t + 2 * (x t - x₀) * deriv x t)) t := by
      intro t
      have ha : HasDerivAt (fun u => Real.exp (2 * C * u)) (Real.exp (2 * C * t) * (2 * C)) t := by
        have hlin : HasDerivAt (fun u => 2 * C * u) (2 * C) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * C)
        exact hlin.exp
      convert ha.mul (hE_deriv t) using 1
      ring
    have hle : g 0 ≤ g t₁ := by
      rcases eq_or_lt_of_le hpos with rfl | hlt
      · exact le_rfl
      · have hcont : ContinuousOn g (Set.Icc 0 t₁) := fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
        have hdiffg : DifferentiableOn ℝ g (Set.Ioo 0 t₁) := fun t _ =>
          (hg_deriv t).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiffg
        have hd_nonneg : 0 ≤ deriv g ξ := by
          rw [(hg_deriv ξ).deriv]
          have hge : -(2 * C * E ξ) ≤ 2 * (x ξ - x₀) * deriv x ξ := (abs_le.mp (hE_bound ξ)).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
        rw [hslope] at hd_nonneg
        have hsub : 0 ≤ g t₁ - g 0 := (div_nonneg_iff.mp hd_nonneg).resolve_right
          (by intro h; linarith) |>.1
        linarith
    simp [g, hEt1] at hle
    linarith
  · -- Case t₁ ≤ 0: h(t) = exp(-2 C t) E(t) is antitone
    let h : ℝ → ℝ := fun t => Real.exp (-2 * C * t) * E t
    have hh_deriv : ∀ t : ℝ,
        HasDerivAt h (Real.exp (-2 * C * t) * (-2 * C * E t + 2 * (x t - x₀) * deriv x t)) t := by
      intro t
      have ha : HasDerivAt (fun u => Real.exp (-2 * C * u))
          (Real.exp (-2 * C * t) * (-2 * C)) t := by
        have hlin : HasDerivAt (fun u => -2 * C * u) (-2 * C) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 * C)
        exact hlin.exp
      convert ha.mul (hE_deriv t) using 1
      ring
    have hle : h 0 ≤ h t₁ := by
      rcases eq_or_lt_of_le hneg with rfl | hlt
      · exact le_rfl
      · have hcont : ContinuousOn h (Set.Icc t₁ 0) := fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
        have hdiffh : DifferentiableOn ℝ h (Set.Ioo t₁ 0) := fun t _ =>
          (hh_deriv t).differentiableAt.differentiableWithinAt
        obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope h hlt hcont hdiffh
        have hd_nonpos : deriv h ξ ≤ 0 := by
          rw [(hh_deriv ξ).deriv]
          have hle' : 2 * (x ξ - x₀) * deriv x ξ ≤ 2 * C * E ξ := (abs_le.mp (hE_bound ξ)).2
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
        rw [hslope] at hd_nonpos
        have hsub : h 0 - h t₁ ≤ 0 := by
          by_contra hgt; push Not at hgt
          have : 0 < (h 0 - h t₁) / (0 - t₁) := div_pos hgt (by linarith)
          linarith
        linarith
    simp [h, hEt1] at hle
    linarith

/-! ### Theorem 6.1 Step 4: Poincaré recurrence via Mathlib `MeasurePreserving.conservative` -/

theorem thm_6_1_poincare_recurrence_proved
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {Φ : X → X} (hΦ : MeasurePreserving Φ μ μ)
    (U : Set X) (_hU_meas : MeasurableSet U) (hU_pos : μ U ≠ 0) :
    ∃ p ∈ U, ∀ V ∈ nhds p, ∀ N : ℕ, ∃ n ≥ N, Φ^[n] p ∈ V := by
  have hcons : Conservative Φ μ := hΦ.conservative
  have hae : ∀ᵐ x ∂μ, ∀ V ∈ nhds x, ∃ᶠ n in atTop, Φ^[n] x ∈ V :=
    hcons.ae_frequently_mem_of_mem_nhds
  have hfreq : ∃ᶠ x in ae μ, x ∈ U := frequently_ae_mem_iff.mpr hU_pos
  have hex : ∃ p, p ∈ U ∧ ∀ V ∈ nhds p, ∃ᶠ n in atTop, Φ^[n] p ∈ V :=
    (hfreq.and_eventually hae).exists
  rcases hex with ⟨p, hpU, hprec⟩
  refine ⟨p, hpU, fun V hV N => ?_⟩
  have h := Filter.frequently_atTop.mp (hprec V hV) N
  exact h

/-! ### Lemma 6.2: L¹(ℝ) + uniformly bounded derivative decay & finite endpoint attainment -/

private lemma tendsto_atTop_of_integrable_lipschitz
    (T : ℝ → ℝ) (d M : ℝ) (hM : 0 ≤ M)
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ T s)
    (hderiv : ∀ s : ℝ, |deriv T s| ≤ M)
    (hL1 : Integrable (fun s : ℝ => T s - d) volume) :
    Tendsto T atTop (nhds d) := by
  have hlip : ∀ s₁ s₂ : ℝ, |T s₁ - T s₂| ≤ M * |s₁ - s₂| := by
    intro s₁ s₂
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := T) (C := M)
      (fun u _ => hdiff u) (fun u _ => by simpa [Real.norm_eq_abs] using hderiv u)
      convex_univ (Set.mem_univ s₂) (Set.mem_univ s₁)
    simpa [Real.norm_eq_abs] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Build a separated sequence s_n with s_{n+1} ≥ s_n + 2δ + 1 and |T(s_n) - d| ≥ ε
  set δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hstep : ∀ R : ℝ, ∃ s : ℝ, R ≤ s ∧ ε ≤ |T s - d| := by
    intro R
    rcases hnot R with ⟨s, hsR, hdist⟩
    exact ⟨s, hsR, by simpa [Real.dist_eq] using hdist⟩
  choose next hnext_ge hnext_eps using hstep
  let seq : ℕ → ℝ := Nat.rec (next 0) (fun _ prev => next (prev + 2 * δ + 1))
  have hseq_eps : ∀ n : ℕ, ε ≤ |T (seq n) - d| := by
    intro n; cases n with
    | zero => exact hnext_eps 0
    | succ k => exact hnext_eps (seq k + 2 * δ + 1)
  have hseq_gap : ∀ n : ℕ, seq n + 2 * δ + 1 ≤ seq (n + 1) := by
    intro n; exact hnext_ge (seq n + 2 * δ + 1)
  have hseq_mono : StrictMono seq := by
    apply strictMono_nat_of_lt_succ
    intro n; linarith [hseq_gap n]
  have hseq_sep : ∀ m n : ℕ, m < n → seq m + 2 * δ < seq n := by
    intro m n hmn
    have h1 : seq (m + 1) ≤ seq n := hseq_mono.monotone (Nat.succ_le_of_lt hmn)
    linarith [hseq_gap m]
  -- On each interval I_n = Icc (seq n - δ) (seq n + δ), |T t - d| ≥ ε / 2
  let I : ℕ → Set ℝ := fun n => Set.Icc (seq n - δ) (seq n + δ)
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ => measurableSet_Icc
  have hI_disj : Pairwise (fun m n => Disjoint (I m) (I n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro t htm htn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hgap := hseq_sep m n hlt
      linarith [htm.2, htn.1]
    · have hgap := hseq_sep n m hgt
      linarith [htn.2, htm.1]
  have hI_lower : ∀ n : ℕ, ∀ t ∈ I n, ε / 2 ≤ |T t - d| := by
    intro n t ht
    have htd : |t - seq n| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff_t : |T t - T (seq n)| ≤ M * δ :=
      le_trans (hlip t (seq n)) (mul_le_mul_of_nonneg_left htd hM)
    have hMδ : M * δ ≤ ε / 2 := by
      dsimp [δ]
      have hpos : 0 < M + 1 := by linarith
      have h1 : M * (ε / (2 * (M + 1))) = (ε / 2) * (M / (M + 1)) := by
        field_simp [hpos.ne']
      rw [h1]
      have hle1 : M / (M + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      nlinarith
    have htri : |T (seq n) - d| ≤ |T t - d| + |T t - T (seq n)| := by
      have : T (seq n) - d = (T t - d) - (T t - T (seq n)) := by ring
      rw [this]; exact abs_sub _ _
    linarith [hseq_eps n]
  have hnorm_int : Integrable (fun s : ℝ => |T s - d|) volume := by
    simpa [Real.norm_eq_abs] using hL1.norm
  -- For every N, N * (ε * δ) ≤ ∫ |T - d|
  have hbound_N : ∀ N : ℕ, (N : ℝ) * (ε * δ) ≤ ∫ s : ℝ, |T s - d| ∂volume := by
    intro N
    have hpiece : ∀ n : ℕ, ε * δ ≤ ∫ s in I n, |T s - d| ∂volume := by
      intro n
      have hconst_int : IntegrableOn (fun _ : ℝ => ε / 2) (I n) volume :=
        integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hle := setIntegral_mono_on hconst_int hnorm_int.integrableOn (hI_meas n) (hI_lower n)
      have hval : ∫ _ in I n, (ε / 2 : ℝ) ∂volume = ε * δ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
        have hlen : seq n + δ - (seq n - δ) = 2 * δ := by ring
        rw [hlen, ENNReal.toReal_ofReal (by linarith)]
        ring
      linarith
    let UN : Set ℝ := ⋃ n ∈ Finset.range N, I n
    have hsum : ∑ n ∈ Finset.range N, ∫ s in I n, |T s - d| ∂volume =
        ∫ s in UN, |T s - d| ∂volume := by
      dsimp [UN]
      rw [integral_biUnion_finset (Finset.range N) (fun n _ => hI_meas n)
        (fun m _ n _ hne => hI_disj hne) (fun n _ => hnorm_int.integrableOn)]
    have htot : ∫ s in UN, |T s - d| ∂volume ≤
        ∫ s : ℝ, |T s - d| ∂volume :=
      setIntegral_le_integral hnorm_int (ae_of_all _ fun s => abs_nonneg _)
    have hsum_ge : (N : ℝ) * (ε * δ) ≤ ∑ n ∈ Finset.range N, ∫ s in I n, |T s - d| ∂volume := by
      calc (N : ℝ) * (ε * δ) = ∑ _ ∈ Finset.range N, (ε * δ) := by simp
        _ ≤ ∑ n ∈ Finset.range N, ∫ s in I n, |T s - d| ∂volume :=
            Finset.sum_le_sum (fun n _ => hpiece n)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ s : ℝ, |T s - d| ∂volume) / (ε * δ))
  have hεδ : 0 < ε * δ := mul_pos hε hδ
  have hlt : ∫ s : ℝ, |T s - d| ∂volume < (N : ℝ) * (ε * δ) := (div_lt_iff₀ hεδ).mp hN
  linarith [hbound_N N]

theorem lem_6_2_L1_decay_and_attainment_proved
    (T : ℝ → ℝ) (d l u M : ℝ) (hlu : l < u) (hM : 0 ≤ M)
    (hd : d = l ∨ d = u)
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ T s)
    (hderiv : ∀ s : ℝ, |deriv T s| ≤ M)
    (hL1 : Integrable (fun s : ℝ => T s - d) volume)
    (hrange : closure (Set.range T) = Set.Icc l u) :
    Tendsto T atTop (nhds d) ∧
    Tendsto T atBot (nhds d) ∧
    ∃ s_star : ℝ, T s_star = if d = l then u else l := by
  have htop : Tendsto T atTop (nhds d) :=
    tendsto_atTop_of_integrable_lipschitz T d M hM hdiff hderiv hL1
  have hbot : Tendsto T atBot (nhds d) := by
    let S : ℝ → ℝ := fun s => T (-s)
    have hS_diff : ∀ s : ℝ, DifferentiableAt ℝ S s := fun s =>
      (hdiff (-s)).comp s differentiableAt_id.neg
    have hS_deriv : ∀ s : ℝ, |deriv S s| ≤ M := by
      intro s
      have h1 : HasDerivAt S (deriv T (-s) * (-1)) s :=
        (hdiff (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
      rw [h1.deriv, mul_neg_one, abs_neg]
      exact hderiv (-s)
    have hS_L1 : Integrable (fun s : ℝ => S s - d) volume := by
      have h : MeasurePreserving (fun s : ℝ => -s) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      exact (h.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hL1
    have hS_top : Tendsto S atTop (nhds d) :=
      tendsto_atTop_of_integrable_lipschitz S d M hM hS_diff hS_deriv hS_L1
    have hcomp : Tendsto (fun s => S (-s)) atBot (nhds d) :=
      hS_top.comp tendsto_neg_atBot_atTop
    simpa [S] using hcomp
  refine ⟨htop, hbot, ?_⟩
  set e : ℝ := if d = l then u else l
  have he_mem : e ∈ closure (Set.range T) := by
    rw [hrange]
    rcases hd with rfl | rfl
    · simp [e, hlu.le]
    · simp [e, ne_of_gt hlu, hlu.le]
  have hed : e ≠ d := by
    rcases hd with rfl | rfl
    · simp [e, ne_of_gt hlu]
    · simp [e, ne_of_gt hlu, ne_of_lt hlu]
  set ε : ℝ := |e - d| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hed))
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htop) ε hε
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp hbot) ε hε)
  set R : ℝ := max (max R₁ (-R₂)) 1
  have hT_cont : Continuous T := continuous_iff_continuousAt.mpr (fun s => (hdiff s).continuousAt)
  -- Sequence in range T converging to e
  rw [mem_closure_iff_seq_limit] at he_mem
  rcases he_mem with ⟨y, hy_range, hy_lim⟩
  choose s hs using hy_range
  have hbound_ev : ∀ᶠ n in atTop, s n ∈ Set.Icc (-R) R := by
    have hev : ∀ᶠ n in atTop, dist (y n) e < ε := (Metric.tendsto_nhds.mp hy_lim) ε hε
    filter_upwards [hev] with n hn
    rw [← hs n, Real.dist_eq] at hn
    constructor
    · by_contra hlt
      push Not at hlt
      have hsle : s n ≤ R₂ := by
        have : -R₂ ≤ R := le_trans (le_max_right R₁ (-R₂)) (le_max_left _ 1)
        linarith
      have hd' : |T (s n) - d| < ε := by simpa [Real.dist_eq] using hR₂ (s n) hsle
      have htri : |e - d| ≤ |T (s n) - e| + |T (s n) - d| := by
        have : e - d = (T (s n) - d) - (T (s n) - e) := by ring
        rw [this]; linarith [abs_sub (T (s n) - d) (T (s n) - e)]
      dsimp [ε] at hn hd'
      linarith
    · by_contra hlt
      push Not at hlt
      have hsge : R₁ ≤ s n := by
        have : R₁ ≤ R := le_trans (le_max_left R₁ (-R₂)) (le_max_left _ 1)
        linarith
      have hd' : |T (s n) - d| < ε := by simpa [Real.dist_eq] using hR₁ (s n) hsge
      have htri : |e - d| ≤ |T (s n) - e| + |T (s n) - d| := by
        have : e - d = (T (s n) - d) - (T (s n) - e) := by ring
        rw [this]; linarith [abs_sub (T (s n) - d) (T (s n) - e)]
      dsimp [ε] at hn hd'
      linarith
  rw [eventually_atTop] at hbound_ev
  rcases hbound_ev with ⟨N₀, hN₀⟩
  let s' : ℕ → ℝ := fun n => s (n + N₀)
  have hs'_mem : ∀ n : ℕ, s' n ∈ Set.Icc (-R) R := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  obtain ⟨s_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs'_mem
  have hT_sub1 : Tendsto (fun n => T (s' (φ n))) atTop (nhds (T s_star)) :=
    (hT_cont.tendsto s_star).comp hφ_lim
  have hT_sub2 : Tendsto (fun n => T (s' (φ n))) atTop (nhds e) := by
    have heq : (fun n => T (s' (φ n))) = fun n => y (φ n + N₀) := by
      funext n; exact hs (φ n + N₀)
    rw [heq]
    exact hy_lim.comp (tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) N₀) hφ_mono.tendsto_atTop)
  exact ⟨s_star, tendsto_nhds_unique hT_sub1 hT_sub2⟩

/-! ### Lemma 6.3: Clopenness engine -/

theorem lem_6_3_Gic_clopen_proved
    {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    (G : Set W) (hopen : IsOpen G) (hclosed : IsClosed G) (hne : G.Nonempty) :
    G = Set.univ :=
  IsClopen.eq_univ ⟨hclosed, hopen⟩ hne

end BurnsMatveev.Proofs
