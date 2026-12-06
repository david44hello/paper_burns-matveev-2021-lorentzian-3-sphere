module

/-
BurnsMatveev/Proofs/S3GlobalRigidity.lean — proofs of all global rigidity theorems on S³ and
closed finite-π₁ 3-manifolds: Lemma 3.1, Lemma 3.3, Theorem 4.1, Corollary 4.2, Lemma 5.1,
Theorem 5.2, Theorem 5.3, Theorem 6.1, Theorem 6.4, Theorem 1.1, and Corollary 1.2.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.S3Rigidity
public import BurnsMatveev.Proofs.LorentzianCore
public import BurnsMatveev.Proofs.DynamicsAndMeasure
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BurnsMatveev.Proofs

open scoped Matrix
open BurnsMatveev MeasureTheory

private lemma s3_isConnected : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]
    norm_num
  exact isConnected_sphere hrank 0 zero_le_one

private instance : ConnectedSpace S3 := Subtype.connectedSpace s3_isConnected
private instance : Nonempty S3 := (inferInstance : ConnectedSpace S3).toNonempty

/-! ### Lemma 3.1 (No affine pairs on S³) -/

theorem lem_3_1_no_affine_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.IsAffine := by
  intro haff
  obtain ⟨x₀, hx₀_ns⟩ := hFnd.affine_nonscalar_point haff hns
  have hlin := lem_3_1_no_affine_linalg_proved (P.g x₀) (P.L x₀)
    (P.g_lorentz x₀) (hFnd.L_selfAdj x₀) (hPub.P1_real_spectrum x₀) hx₀_ns
  exact hFnd.parallel_nonnull_or_nilpotent_contradicts_H1 haff x₀ hlin

/-! ### Lemma 3.3 (No rank-≤ 1 shift and no open geometric multiplicity ≥ 2) -/

theorem lem_3_3_no_rank1_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    (∀ c : ℝ, ¬ ∀ x : S3, HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
    ¬ ∃ (U : Set S3) (c : S3 → ℝ), IsOpen U ∧ U.Nonempty ∧ ContinuousOn c U ∧
        ∀ x ∈ U, HasRankLeOne3 (P.L x - c x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hno_glob : ∀ c : ℝ, ¬ ∀ x : S3, HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro c hall
    obtain ⟨G, k, hG, hneg, hk_ne⟩ := hFnd.concircular_prolongation_rigidity hns c hall
    obtain ⟨⟨v_t, hv_t⟩, ⟨v_s, hv_s⟩⟩ := lorentz3_exists_timelike_spacelike hG
    have h1 := hneg v_t
    have h2 := hneg v_s
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have : 0 < k * dotProduct v_t (G.mulVec v_t) := mul_pos_of_neg_of_neg hk_neg hv_t
      linarith
    · have : 0 < k * dotProduct v_s (G.mulVec v_s) := mul_pos hk_pos hv_s
      linarith
  refine ⟨hno_glob, ?_⟩
  intro hopen
  obtain ⟨c₀, hc₀⟩ := hPub.P3_geom_mult_ge2 hopen
  exact hno_glob c₀ hc₀

/-! ### Theorem 4.1 (Compactness and Lebesgue measure zero of C_mult) -/

private lemma charPoly3_expanded (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    charPoly3 A t = -t ^ 3 + A.trace * t ^ 2 - sigma2_3 A * t + A.det := by
  simp [charPoly3, Matrix.det_fin_three, Matrix.trace, Matrix.diag, sigma2_3, Fin.sum_univ_three]
  ring

private lemma charPoly3_root_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (hc : charPoly3 A c = 0) :
    |c| ≤ 1 + |A.trace| + |sigma2_3 A| + |A.det| := by
  by_cases h1 : |c| ≤ 1
  · linarith [abs_nonneg A.trace, abs_nonneg (sigma2_3 A), abs_nonneg A.det]
  · push Not at h1
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, abs_zero] at h1; linarith
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hexp := charPoly3_expanded A c
    rw [hc] at hexp
    have hcube : c ^ 3 = A.trace * c ^ 2 - sigma2_3 A * c + A.det := by linarith
    have habs : |c| * c ^ 2 = |A.trace * c ^ 2 - sigma2_3 A * c + A.det| := by
      have : |c ^ 3| = |c| * c ^ 2 := by
        rw [pow_three, abs_mul, abs_mul, ← sq, sq_abs]
      rw [← this, hcube]
    have hle : |A.trace * c ^ 2 - sigma2_3 A * c + A.det| ≤
        (|A.trace| + |sigma2_3 A| + |A.det|) * c ^ 2 := by
      have h1' : |A.trace * c ^ 2 - sigma2_3 A * c + A.det| ≤
          |A.trace| * c ^ 2 + |sigma2_3 A| * |c| + |A.det| := by
        calc |A.trace * c ^ 2 - sigma2_3 A * c + A.det|
            ≤ |A.trace * c ^ 2 - sigma2_3 A * c| + |A.det| := abs_add_le _ _
          _ ≤ |A.trace * c ^ 2| + |sigma2_3 A * c| + |A.det| := by linarith [abs_sub (A.trace * c ^ 2) (sigma2_3 A * c)]
          _ = |A.trace| * c ^ 2 + |sigma2_3 A| * |c| + |A.det| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
      have hc_le_c2 : |c| ≤ c ^ 2 := by nlinarith [sq_abs c]
      have h1_le_c2 : 1 ≤ c ^ 2 := by nlinarith [sq_abs c]
      nlinarith [abs_nonneg (sigma2_3 A), abs_nonneg A.det]
    have hmul : |c| * c ^ 2 ≤ (|A.trace| + |sigma2_3 A| + |A.det|) * c ^ 2 := by linarith
    have : |c| ≤ |A.trace| + |sigma2_3 A| + |A.det| := le_of_mul_le_mul_right hmul hc2_pos
    linarith

private lemma isMultipleEig3_iff_eqs (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    IsMultipleEig3 A c ↔
      charPoly3 A c = 0 ∧ 3 * c ^ 2 - 2 * A.trace * c + sigma2_3 A = 0 := by
  constructor
  · rintro ⟨d, hd⟩
    have h0 : charPoly3 A c = 0 := by rw [hd c]; ring
    have h1 := (charPoly3_expanded A (c + 1)).symm.trans (hd (c + 1))
    have hm1 := (charPoly3_expanded A (c - 1)).symm.trans (hd (c - 1))
    have h2 := (charPoly3_expanded A (c + 2)).symm.trans (hd (c + 2))
    refine ⟨h0, ?_⟩
    have hc0 := charPoly3_expanded A c
    rw [h0] at hc0
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨A.trace - 2 * c, fun t => ?_⟩
    rw [charPoly3_expanded A t]
    have hc0 := charPoly3_expanded A c
    rw [h0] at hc0
    have hdet : A.det = c ^ 3 - A.trace * c ^ 2 + sigma2_3 A * c := by linarith
    have hsig : sigma2_3 A = 2 * A.trace * c - 3 * c ^ 2 := by linarith
    rw [hdet, hsig]
    ring

private lemma continuous_mat_trace (L : S3 → Matrix (Fin 3) (Fin 3) ℝ) (hL : Continuous L) :
    Continuous (fun x => (L x).trace) := by
  unfold Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hL)

private lemma continuous_mat_sigma2 (L : S3 → Matrix (Fin 3) (Fin 3) ℝ) (hL : Continuous L) :
    Continuous (fun x => sigma2_3 (L x)) := by
  have he : ∀ i j : Fin 3, Continuous (fun x => L x i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hL)
  unfold sigma2_3
  exact ((((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).add
    (((he 0 0).mul (he 2 2)).sub ((he 0 2).mul (he 2 0)))).add
    (((he 1 1).mul (he 2 2)).sub ((he 1 2).mul (he 2 1)))

private lemma continuous_mat_det (L : S3 → Matrix (Fin 3) (Fin 3) ℝ) (hL : Continuous L) :
    Continuous (fun x => (L x).det) := by
  have he : ∀ i j : Fin 3, Continuous (fun x => L x i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hL)
  have hdet_eq : (fun x => (L x).det) = fun x =>
      L x 0 0 * (L x 1 1 * L x 2 2 - L x 1 2 * L x 2 1) -
      L x 0 1 * (L x 1 0 * L x 2 2 - L x 1 2 * L x 2 0) +
      L x 0 2 * (L x 1 0 * L x 2 1 - L x 1 1 * L x 2 0) := by
    funext x; simp [Matrix.det_fin_three]; ring
  rw [hdet_eq]
  fun_prop

theorem thm_4_1_measure_zero_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    IsCompact P.C_mult ∧ volume P.C_mult = 0 := by
  constructor
  · -- Compactness of C_mult via closed subset of S³ × [-B, B]
    have htr_c := continuous_mat_trace P.L hFnd.L_cont
    have hsig_c := continuous_mat_sigma2 P.L hFnd.L_cont
    have hdet_c := continuous_mat_det P.L hFnd.L_cont
    let boundFn : S3 → ℝ := fun x => 1 + |(P.L x).trace| + |sigma2_3 (P.L x)| + |(P.L x).det|
    have hb_cont : Continuous boundFn := by
      dsimp [boundFn]; fun_prop
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hb_cont.continuousOn
    let B' : ℝ := max B 1
    let K : Set (S3 × ℝ) :=
      {p | p.2 ∈ Set.Icc (-B') B' ∧
        charPoly3 (P.L p.1) p.2 = 0 ∧
        3 * p.2 ^ 2 - 2 * (P.L p.1).trace * p.2 + sigma2_3 (P.L p.1) = 0}
    have hK_compact : IsCompact K := by
      have hbox : IsCompact ((Set.univ : Set S3) ×ˢ Set.Icc (-B') B') :=
        isCompact_univ.prod isCompact_Icc
      refine hbox.of_isClosed_subset ?_ (fun p hp => ⟨Set.mem_univ _, hp.1⟩)
      have h1 : IsClosed {p : S3 × ℝ | p.2 ∈ Set.Icc (-B') B'} :=
        isClosed_Icc.preimage continuous_snd
      have h2 : IsClosed {p : S3 × ℝ | charPoly3 (P.L p.1) p.2 = 0} := by
        have hchar_c : Continuous (fun p : S3 × ℝ => charPoly3 (P.L p.1) p.2) := by
          have heq : (fun p : S3 × ℝ => charPoly3 (P.L p.1) p.2) = fun p =>
              -(p.2) ^ 3 + (P.L p.1).trace * (p.2) ^ 2 - sigma2_3 (P.L p.1) * p.2 + (P.L p.1).det := by
            funext p; exact charPoly3_expanded (P.L p.1) p.2
          rw [heq]
          exact (((continuous_snd.pow 3).neg.add ((htr_c.comp continuous_fst).mul (continuous_snd.pow 2))).sub
            ((hsig_c.comp continuous_fst).mul continuous_snd)).add (hdet_c.comp continuous_fst)
        exact isClosed_eq hchar_c continuous_const
      have h3 : IsClosed {p : S3 × ℝ |
          3 * p.2 ^ 2 - 2 * (P.L p.1).trace * p.2 + sigma2_3 (P.L p.1) = 0} := by
        have hc : Continuous (fun p : S3 × ℝ =>
            3 * p.2 ^ 2 - 2 * (P.L p.1).trace * p.2 + sigma2_3 (P.L p.1)) :=
          (((continuous_const.mul (continuous_snd.pow 2)).sub
            ((continuous_const.mul (htr_c.comp continuous_fst)).mul continuous_snd)).add
            (hsig_c.comp continuous_fst))
        exact isClosed_eq hc continuous_const
      exact h1.inter (h2.inter h3)
    have hC_eq : P.C_mult = Prod.snd '' K := by
      ext c
      constructor
      · rintro ⟨x, hx⟩
        have ⟨h0, h1⟩ := (isMultipleEig3_iff_eqs (P.L x) c).mp hx
        have hrb : |c| ≤ boundFn x := charPoly3_root_bound (P.L x) c h0
        have hbB : boundFn x ≤ B' := by
          have hbx := hB x (Set.mem_univ x)
          rw [Real.norm_eq_abs] at hbx
          have hpos : 0 ≤ boundFn x := by
            dsimp [boundFn]
            linarith [abs_nonneg (P.L x).trace, abs_nonneg (sigma2_3 (P.L x)), abs_nonneg (P.L x).det]
          rw [abs_of_nonneg hpos] at hbx
          exact le_trans hbx (le_max_left B 1)
        have hmem : c ∈ Set.Icc (-B') B' := abs_le.mp (le_trans hrb hbB)
        exact ⟨(x, c), ⟨hmem, h0, h1⟩, rfl⟩
      · rintro ⟨⟨x, c'⟩, ⟨_, h0, h1⟩, rfl⟩
        exact ⟨x, (isMultipleEig3_iff_eqs (P.L x) c').mpr ⟨h0, h1⟩⟩
    rw [hC_eq]
    exact hK_compact.image continuous_snd
  · -- Measure zero from Sard null set ∪ countable regular values
    obtain ⟨S_sard, S_count, hS_null, hS_cnt, hsub⟩ :=
      hFnd.sard_and_regular_strata hns hPub.P1_real_spectrum
    have hunion : volume (S_sard ∪ S_count) = 0 :=
      measure_union_null hS_null (hS_cnt.measure_zero volume)
    exact measure_mono_null hsub hunion

/-! ### Corollary 4.2 (Simple spectrum occurs) -/

theorem cor_4_2_simple_nonempty_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    P.U_sim.Nonempty := by
  by_contra hempty
  have hnot_sim : ∀ x : S3, ¬ IsSimpleSpectrum3 (P.L x) := fun x hx => hempty ⟨x, hx⟩
  -- Every point has a unique repeated real eigenvalue lam(x)
  have hex_rep : ∀ x : S3, ∃ c : ℝ, IsMultipleEig3 (P.L x) c := by
    intro x
    rcases hPub.P1_real_spectrum x with ⟨l₁, l₂, l₃, h12, h23, hchar⟩
    by_cases h1 : l₁ = l₂
    · exact ⟨l₁, l₃, fun t => by rw [hchar t, ← h1]; ring⟩
    · by_cases h2 : l₂ = l₃
      · exact ⟨l₂, l₁, fun t => by rw [hchar t, ← h2]; ring⟩
      · exact absurd ⟨l₁, l₂, l₃, lt_of_le_of_ne h12 h1, lt_of_le_of_ne h23 h2, hchar⟩ (hnot_sim x)
  have huniq_rep : ∀ (x : S3) (c₁ c₂ : ℝ),
      IsMultipleEig3 (P.L x) c₁ → IsMultipleEig3 (P.L x) c₂ → c₁ = c₂ := by
    intro x c₁ c₂ ⟨d₁, h1⟩ ⟨d₂, h2⟩
    by_contra hne
    have hc1 := (h1 c₁).symm.trans (h2 c₁)
    have hmul1 : (c₂ - c₁) ^ 2 * (d₂ - c₁) = 0 := by linarith
    have hd2 : d₂ = c₁ := by
      have := (mul_eq_zero.mp hmul1).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hne)))
      linarith
    have hc2 := (h1 c₂).symm.trans (h2 c₂)
    have hmul2 : (c₁ - c₂) ^ 2 * (d₁ - c₂) = 0 := by linarith
    have hd1 : d₁ = c₂ := by
      have := (mul_eq_zero.mp hmul2).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hne))
      linarith
    -- Now (c₁ - t)^2 (c₂ - t) = (c₂ - t)^2 (c₁ - t) for all t, plug t = (c₁ + c₂)/2
    have hmid := (h1 ((c₁ + c₂) / 2)).symm.trans (h2 ((c₁ + c₂) / 2))
    rw [hd1, hd2] at hmid
    have : (c₁ - c₂) ^ 3 = 0 := by linarith
    have hsub : c₁ - c₂ = 0 := by by_contra h0; exact pow_ne_zero 3 h0 this
    exact hne (sub_eq_zero.mp hsub)
  choose lam hlam using hex_rep
  -- Prove lam is continuous via compact codomain C_mult and closed graph!
  have ⟨hC_comp, hC_null⟩ := thm_4_1_measure_zero_proved P Sym hPub hFnd hns
  have hlam_mem : ∀ x : S3, lam x ∈ P.C_mult := fun x => ⟨x, hlam x⟩
  have hlam_cont : Continuous lam := by
    -- Closed graph in compact C_mult implies continuous
    rw [continuous_iff_continuousAt]
    intro x₀
    by_contra hnc
    rw [ContinuousAt, Metric.tendsto_nhds] at hnc
    push Not at hnc
    rcases hnc with ⟨ε, hε, hfreq⟩
    -- Use sequential compactness of S3 (Wait: S3 is FirstCountableTopology!)
    have hseq : ∀ n : ℕ, ∃ x : S3, dist x x₀ < (1 : ℝ) / (n + 1) ∧ ε ≤ dist (lam x) (lam x₀) := by
      intro n
      have hball : Metric.ball x₀ ((1 : ℝ) / (n + 1)) ∈ nhds x₀ :=
        Metric.ball_mem_nhds x₀ (by positivity)
      have := Filter.Frequently.and_eventually hfreq hball
      rcases this.exists with ⟨x, hge, hlt⟩
      exact ⟨x, hlt, hge⟩
    choose xs hxs_dist hxs_far using hseq
    have hxs_lim : Filter.Tendsto xs Filter.atTop (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => lt_trans (hxs_dist n) (lt_of_le_of_lt ?_ hN)⟩
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    obtain ⟨c_lim, _, φ, hφ_mono, hφ_lim⟩ := hC_comp.tendsto_subseq (fun n => hlam_mem (xs n))
    have htr_c := continuous_mat_trace P.L hFnd.L_cont
    have hsig_c := continuous_mat_sigma2 P.L hFnd.L_cont
    have hdet_c := continuous_mat_det P.L hFnd.L_cont
    have hxsφ_lim : Filter.Tendsto (xs ∘ φ) Filter.atTop (nhds x₀) :=
      hxs_lim.comp hφ_mono.tendsto_atTop
    have h0_eq : charPoly3 (P.L x₀) c_lim = 0 := by
      have hfn : ∀ n, charPoly3 (P.L (xs (φ n))) (lam (xs (φ n))) = 0 := fun n =>
        ((isMultipleEig3_iff_eqs (P.L (xs (φ n))) (lam (xs (φ n)))).mp (hlam (xs (φ n)))).1
      have htend : Filter.Tendsto (fun n => charPoly3 (P.L (xs (φ n))) (lam (xs (φ n))))
          Filter.atTop (nhds (charPoly3 (P.L x₀) c_lim)) := by
        simp_rw [charPoly3_expanded]
        have h1 := (htr_c.tendsto x₀).comp hxsφ_lim
        have h2 := (hsig_c.tendsto x₀).comp hxsφ_lim
        have h3 := (hdet_c.tendsto x₀).comp hxsφ_lim
        have h4 : Filter.Tendsto (fun n => lam (xs (φ n))) Filter.atTop (nhds c_lim) := hφ_lim
        exact (((h4.pow 3).neg.add (h1.mul (h4.pow 2))).sub (h2.mul h4)).add h3
      have hzero : Filter.Tendsto (fun n => charPoly3 (P.L (xs (φ n))) (lam (xs (φ n))))
          Filter.atTop (nhds 0) := by
        simp_rw [hfn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend hzero
    have h1_eq : 3 * c_lim ^ 2 - 2 * (P.L x₀).trace * c_lim + sigma2_3 (P.L x₀) = 0 := by
      have hfn : ∀ n, 3 * (lam (xs (φ n))) ^ 2 - 2 * (P.L (xs (φ n))).trace * lam (xs (φ n)) +
          sigma2_3 (P.L (xs (φ n))) = 0 := fun n =>
        ((isMultipleEig3_iff_eqs (P.L (xs (φ n))) (lam (xs (φ n)))).mp (hlam (xs (φ n)))).2
      have htend : Filter.Tendsto (fun n =>
          3 * (lam (xs (φ n))) ^ 2 - 2 * (P.L (xs (φ n))).trace * lam (xs (φ n)) +
            sigma2_3 (P.L (xs (φ n))))
          Filter.atTop (nhds (3 * c_lim ^ 2 - 2 * (P.L x₀).trace * c_lim + sigma2_3 (P.L x₀))) := by
        have h1 := (htr_c.tendsto x₀).comp hxsφ_lim
        have h2 := (hsig_c.tendsto x₀).comp hxsφ_lim
        have h4 : Filter.Tendsto (fun n => lam (xs (φ n))) Filter.atTop (nhds c_lim) := hφ_lim
        exact (((h4.pow 2).const_mul 3).sub ((h1.const_mul 2).mul h4)).add h2
      have hzero : Filter.Tendsto (fun n =>
          3 * (lam (xs (φ n))) ^ 2 - 2 * (P.L (xs (φ n))).trace * lam (xs (φ n)) +
            sigma2_3 (P.L (xs (φ n)))) Filter.atTop (nhds 0) := by
        simp_rw [hfn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend hzero
    have hclim_rep : IsMultipleEig3 (P.L x₀) c_lim :=
      (isMultipleEig3_iff_eqs (P.L x₀) c_lim).mpr ⟨h0_eq, h1_eq⟩
    have hclim_eq : c_lim = lam x₀ := huniq_rep x₀ c_lim (lam x₀) hclim_rep (hlam x₀)
    rw [hclim_eq] at hφ_lim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) ε hε
    have hlt : dist (lam (xs (φ N))) (lam x₀) < ε := hN N le_rfl
    linarith [hxs_far (φ N)]
  have hrange_null : volume (Set.range lam) = 0 :=
    measure_mono_null (Set.range_subset_iff.mpr hlam_mem) hC_null
  have hconst := connected_const_of_measure_zero lam hlam_cont hrange_null
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S3)
  set c := lam x₀
  have hall_rep : ∀ x : S3, IsMultipleEig3 (P.L x) c := fun x => by
    have hx := hlam x
    rwa [hconst x x₀] at hx
  have hnot_r1 : ∃ x : S3, ¬ HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    by_contra hall_r1
    push Not at hall_r1
    exact (lem_3_3_no_rank1_proved P Sym hPub hFnd hns).1 c hall_r1
  have hnull_kill := hFnd.repeated_root_to_null_killing hns c hall_rep hnot_r1
  exact hPub.P5_no_nowhere_zero_null_killing hnull_kill

/-! ### Lemma 5.1 (No effective isometric T²-action) -/

theorem lem_5_1_no_T2_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.HasEffectiveT2Isom := by
  intro hT2
  have hna : ¬ Sym.IsAffine := lem_3_1_no_affine_proved P Sym hPub hFnd hns
  obtain ⟨D⟩ := hFnd.T2_collar_setup hns hPub.P1_real_spectrum hna hT2
  rcases D.axis1 with ⟨x₁, hx₁_a, hx₁_G2⟩
  rcases D.axis2 with ⟨x₂, hx₂_a, hx₂_G1⟩
  have hk2_pos : 0 < D.k₂ := by
    have h := D.G₂_law x₁
    rw [hx₁_a] at h
    have hlt : D.k₂ * (D.c₁ - D.c₂) < 0 := by linarith
    have hcneg : D.c₁ - D.c₂ < 0 := sub_neg.mpr D.hc
    nlinarith
  have hk1_neg : D.k₁ < 0 := by
    have h := D.G₁_law x₂
    rw [hx₂_a] at h
    have hlt : D.k₁ * (D.c₂ - D.c₁) < 0 := by linarith
    have hcpos : 0 < D.c₂ - D.c₁ := sub_pos.mpr D.hc
    nlinarith
  -- By IVT on connected S³, pick x_mid with a(x_mid) = (c₁ + c₂)/2 ∈ (c₁, c₂)
  have hpre : IsPreconnected (Set.range D.a) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image D.a D.a_cont.continuousOn
  have hmid_mem : (D.c₁ + D.c₂) / 2 ∈ Set.range D.a := by
    apply hpre.Icc_subset ⟨x₁, hx₁_a⟩ ⟨x₂, hx₂_a⟩
    constructor <;> linarith [D.hc]
  rcases hmid_mem with ⟨x_mid, hx_mid⟩
  have hG1_neg : dotProduct (D.K₁ x_mid) ((P.g x_mid).mulVec (D.K₁ x_mid)) < 0 := by
    rw [← D.G₁_eq x_mid, D.G₁_law x_mid, hx_mid]
    have hpos : 0 < (D.c₁ + D.c₂) / 2 - D.c₁ := by linarith [D.hc]
    exact mul_neg_of_neg_of_pos hk1_neg hpos
  have hG2_neg : dotProduct (D.K₂ x_mid) ((P.g x_mid).mulVec (D.K₂ x_mid)) < 0 := by
    rw [← D.G₂_eq x_mid, D.G₂_law x_mid, hx_mid]
    have hneg : (D.c₁ + D.c₂) / 2 - D.c₂ < 0 := by linarith [D.hc]
    exact mul_neg_of_pos_of_neg hk2_pos hneg
  exact lorentz3_no_two_orth_timelike (P.g_lorentz x_mid) (D.K₁ x_mid) (D.K₂ x_mid)
    hG1_neg hG2_neg (D.K_orth x_mid)

/-! ### 2D positive-definite adjugate sign lemmas for Theorem 5.2 Case 2 -/

private lemma posDef2_det_pos {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : IsPosDef2 H) :
    0 < H 0 0 ∧ 0 < H 1 1 ∧ 0 < H.det := by
  have h00 : 0 < H 0 0 := by
    have h := hH.2 ![1, 0] (by intro he; have := congr_fun he 0; simp at this)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h11 : 0 < H 1 1 := by
    have h := hH.2 ![0, 1] (by intro he; have := congr_fun he 1; simp at this)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hsym : H 1 0 = H 0 1 := congr_fun (congr_fun hH.1.eq 0) 1
  have hdet : 0 < H.det := by
    have hv := hH.2 ![-H 0 1, H 0 0] (by
      intro he; have := congr_fun he 1; simp at this; linarith)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsym] at hv
    have hdet_eq : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
      simp [Matrix.det_fin_two, hsym]
    have hquad : (-H 0 1) * (H 0 0 * -H 0 1 + H 0 1 * H 0 0) +
        H 0 0 * (H 0 1 * -H 0 1 + H 1 1 * H 0 0) = H 0 0 * (H 0 0 * H 1 1 - H 0 1 * H 0 1) := by
      ring
    rw [hdet_eq]
    nlinarith
  exact ⟨h00, h11, hdet⟩

private lemma posDef2_cholesky {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : IsPosDef2 H) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℝ, R.det ≠ 0 ∧ Rᵀ * R = H := by
  have ⟨h00, _, hdet⟩ := posDef2_det_pos hH
  have hsym : H 1 0 = H 0 1 := congr_fun (congr_fun hH.1.eq 0) 1
  set r00 : ℝ := Real.sqrt (H 0 0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr h00
  set r01 : ℝ := H 0 1 / r00
  set r11 : ℝ := Real.sqrt (H.det / H 0 0)
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr (div_pos hdet h00)
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![r00, r01; 0, r11]
  refine ⟨R, ?_, ?_⟩
  · have : R.det = r00 * r11 := by simp [R, Matrix.det_fin_two]
    rw [this]; exact mul_ne_zero hr00_pos.ne' hr11_pos.ne'
  · have hsq00 : r00 * r00 = H 0 0 := Real.mul_self_sqrt h00.le
    have hsq11 : r11 * r11 = H.det / H 0 0 := Real.mul_self_sqrt (div_pos hdet h00).le
    have hdet_eq : H.det = H 0 0 * H 1 1 - H 0 1 * H 0 1 := by simp [Matrix.det_fin_two, hsym]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hsym]
    · exact hsq00
    · dsimp [r01]; field_simp [hr00_pos.ne']
    · dsimp [r01]; field_simp [hr00_pos.ne']
    · rw [hsq11, hdet_eq]; dsimp [r01]; field_simp [hr00_pos.ne', h00.ne']; nlinarith [hsq00]

private lemma adjugate_2x2_pos_of_pos_eigs
    (H L : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (a₁ a₂ : ℝ)
    (hH : IsPosDef2 H) (hL : IsHSelfAdjoint H L) (hv : v ≠ 0)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hchar : ∀ t : ℝ, (L - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (a₁ - t) * (a₂ - t)) :
    0 < dotProduct v ((H * L.adjugate).mulVec v) := by
  obtain ⟨R, hR_det, hRtR⟩ := posDef2_cholesky hH
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR_det)
  have hRinv' : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det)
  set S : Matrix (Fin 2) (Fin 2) ℝ := R * L * R⁻¹
  have hS_symm : S.IsSymm := by
    have h1 : Rᵀ * S * R = H * L := by
      dsimp [S]; rw [← hRtR]
      calc Rᵀ * (R * L * R⁻¹) * R = (Rᵀ * R) * L * (R⁻¹ * R) := by simp [Matrix.mul_assoc]
        _ = Rᵀ * R * L := by rw [hRinv, Matrix.mul_one]
    have h2 : S = (Rᵀ)⁻¹ * (H * L) * R⁻¹ := by
      have hRt_det : Rᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hR_det
      have hRtinv : (Rᵀ)⁻¹ * Rᵀ = 1 := Matrix.nonsing_inv_mul Rᵀ (isUnit_iff_ne_zero.mpr hRt_det)
      calc S = 1 * S * 1 := by simp
        _ = ((Rᵀ)⁻¹ * Rᵀ) * S * (R * R⁻¹) := by rw [hRtinv, hRinv']
        _ = (Rᵀ)⁻¹ * (Rᵀ * S * R) * R⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (Rᵀ)⁻¹ * (H * L) * R⁻¹ := by rw [h1]
    rw [h2]
    change ((Rᵀ)⁻¹ * (H * L) * R⁻¹)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hL.eq, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      ← Matrix.mul_assoc (Rᵀ)⁻¹ (H * L) R⁻¹]
  -- Match trace and det of S with a₁ + a₂ and a₁ * a₂
  have hS_char : ∀ t : ℝ, (S - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (a₁ - t) * (a₂ - t) := by
    intro t
    have hsub : S - t • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        R * (L - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R⁻¹ := by
      dsimp [S]; simp [Matrix.mul_sub, Matrix.sub_mul, hRinv']
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hchar t]
    field_simp [hR_det]
  have hS_det : S 0 0 * S 1 1 - S 0 1 * S 1 0 = a₁ * a₂ := by
    have := hS_char 0; simpa [Matrix.det_fin_two] using this
  have hS_tr : S 0 0 + S 1 1 = a₁ + a₂ := by
    have h0 := hS_char 0
    have h1 := hS_char 1
    simp [Matrix.det_fin_two] at h0 h1
    linarith
  have hS_sym : S 1 0 = S 0 1 := congr_fun (congr_fun hS_symm.eq 0) 1
  -- Show H * L.adjugate = Rᵀ * S.adjugate * R
  have hquad : dotProduct v ((H * L.adjugate).mulVec v) =
      dotProduct (R.mulVec v) (S.adjugate.mulVec (R.mulVec v)) := by
    have hadj : H * L.adjugate = Rᵀ * S.adjugate * R := by
      have hSL : S.adjugate = R * L.adjugate * R⁻¹ := by
        have hadj_mul2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
            (A * B).adjugate = B.adjugate * A.adjugate := by
          intro A B
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        have h1 : S.adjugate = R⁻¹.adjugate * L.adjugate * R.adjugate := by
          dsimp [S]
          rw [hadj_mul2, hadj_mul2, ← Matrix.mul_assoc]
        have hadj_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 →
            M.adjugate = M.det • M⁻¹ := by
          intro M hM
          rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hM, one_smul]
        have hRinv_det : R⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hR_det
        rw [h1, hadj_inv R⁻¹ hRinv_det, hadj_inv R hR_det, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv', Matrix.nonsing_inv_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det)]
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hR_det, one_smul]
      rw [hSL, ← hRtR]
      calc Rᵀ * R * L.adjugate = Rᵀ * R * L.adjugate * (R⁻¹ * R) := by rw [hRinv, Matrix.mul_one]
        _ = Rᵀ * (R * L.adjugate * R⁻¹) * R := by simp [Matrix.mul_assoc]
    rw [hadj]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  rw [hquad]
  set u := R.mulVec v
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hv
    calc v = (R⁻¹ * R).mulVec v := by rw [hRinv, Matrix.one_mulVec]
      _ = R⁻¹.mulVec u := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hu0, Matrix.mulVec_zero]
  have hu_sq : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    apply hu_ne; funext i; fin_cases i <;> assumption
  have hexp : dotProduct u (S.adjugate.mulVec u) =
      S 1 1 * (u 0) ^ 2 - 2 * S 0 1 * u 0 * u 1 + S 0 0 * (u 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.adjugate_fin_two, Fin.sum_univ_two, hS_sym]
    ring
  rw [hexp]
  have hprod : 0 < S 0 0 * S 1 1 := by
    rw [hS_sym] at hS_det; nlinarith [mul_pos ha₁ ha₂, sq_nonneg (S 0 1)]
  have hS11_pos : 0 < S 1 1 := by nlinarith
  have hcomplete : S 1 1 * (S 1 1 * (u 0) ^ 2 - 2 * S 0 1 * u 0 * u 1 + S 0 0 * (u 1) ^ 2) =
      (S 1 1 * u 0 - S 0 1 * u 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 * S 0 1) * (u 1) ^ 2 := by ring
  have hdet_pos : 0 < S 0 0 * S 1 1 - S 0 1 * S 0 1 := by
    rw [hS_sym] at hS_det; linarith [mul_pos ha₁ ha₂]
  by_cases hu1 : u 1 = 0
  · rw [hu1] at hu_sq ⊢; nlinarith
  · have hpos : 0 < (S 1 1 * u 0 - S 0 1 * u 1) ^ 2 +
        (S 0 0 * S 1 1 - S 0 1 * S 0 1) * (u 1) ^ 2 := by
      nlinarith [sq_nonneg (S 1 1 * u 0 - S 0 1 * u 1), sq_pos_of_ne_zero hu1]
    nlinarith

private lemma adjugate_2x2_nonpos_of_zero_neg_eigs
    (H L : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (neg : ℝ)
    (hH : IsPosDef2 H) (hL : IsHSelfAdjoint H L) (hneg : neg < 0)
    (hchar : ∀ t : ℝ, (L - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (0 - t) * (neg - t)) :
    dotProduct v ((H * L.adjugate).mulVec v) ≤ 0 := by
  obtain ⟨R, hR_det, hRtR⟩ := posDef2_cholesky hH
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR_det)
  have hRinv' : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det)
  set S : Matrix (Fin 2) (Fin 2) ℝ := R * L * R⁻¹
  have hS_symm : S.IsSymm := by
    have h1 : Rᵀ * S * R = H * L := by
      dsimp [S]; rw [← hRtR]
      calc Rᵀ * (R * L * R⁻¹) * R = (Rᵀ * R) * L * (R⁻¹ * R) := by simp [Matrix.mul_assoc]
        _ = Rᵀ * R * L := by rw [hRinv, Matrix.mul_one]
    have h2 : S = (Rᵀ)⁻¹ * (H * L) * R⁻¹ := by
      have hRt_det : Rᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hR_det
      have hRtinv : (Rᵀ)⁻¹ * Rᵀ = 1 := Matrix.nonsing_inv_mul Rᵀ (isUnit_iff_ne_zero.mpr hRt_det)
      calc S = 1 * S * 1 := by simp
        _ = ((Rᵀ)⁻¹ * Rᵀ) * S * (R * R⁻¹) := by rw [hRtinv, hRinv']
        _ = (Rᵀ)⁻¹ * (Rᵀ * S * R) * R⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = (Rᵀ)⁻¹ * (H * L) * R⁻¹ := by rw [h1]
    rw [h2]
    change ((Rᵀ)⁻¹ * (H * L) * R⁻¹)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hL.eq, Matrix.transpose_nonsing_inv,
      Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      ← Matrix.mul_assoc (Rᵀ)⁻¹ (H * L) R⁻¹]
  have hS_char : ∀ t : ℝ, (S - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (0 - t) * (neg - t) := by
    intro t
    have hsub : S - t • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        R * (L - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * R⁻¹ := by
      dsimp [S]; simp [Matrix.mul_sub, Matrix.sub_mul, hRinv']
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hchar t]
    field_simp [hR_det]
  have hS_sym : S 1 0 = S 0 1 := congr_fun (congr_fun hS_symm.eq 0) 1
  have hS_det : S 0 0 * S 1 1 - S 0 1 * S 0 1 = 0 := by
    have := hS_char 0; simpa [Matrix.det_fin_two, hS_sym] using this
  have hS_tr : S 0 0 + S 1 1 = neg := by
    have h0 := hS_char 0
    have h1 := hS_char 1
    simp [Matrix.det_fin_two, hS_sym] at h0 h1
    linarith
  have hquad : dotProduct v ((H * L.adjugate).mulVec v) =
      dotProduct (R.mulVec v) (S.adjugate.mulVec (R.mulVec v)) := by
    have hadj : H * L.adjugate = Rᵀ * S.adjugate * R := by
      have hSL : S.adjugate = R * L.adjugate * R⁻¹ := by
        have hadj_mul2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
            (A * B).adjugate = B.adjugate * A.adjugate := by
          intro A B
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        have h1 : S.adjugate = R⁻¹.adjugate * L.adjugate * R.adjugate := by
          dsimp [S]
          rw [hadj_mul2, hadj_mul2, ← Matrix.mul_assoc]
        have hadj_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 →
            M.adjugate = M.det • M⁻¹ := by
          intro M hM
          rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hM, one_smul]
        have hRinv_det : R⁻¹.det ≠ 0 := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hR_det
        rw [h1, hadj_inv R⁻¹ hRinv_det, hadj_inv R hR_det, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv', Matrix.nonsing_inv_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det)]
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ hR_det, one_smul]
      rw [hSL, ← hRtR]
      calc Rᵀ * R * L.adjugate = Rᵀ * R * L.adjugate * (R⁻¹ * R) := by rw [hRinv, Matrix.mul_one]
        _ = Rᵀ * (R * L.adjugate * R⁻¹) * R := by simp [Matrix.mul_assoc]
    rw [hadj]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  rw [hquad]
  set u := R.mulVec v
  have hexp : dotProduct u (S.adjugate.mulVec u) =
      S 1 1 * (u 0) ^ 2 - 2 * S 0 1 * u 0 * u 1 + S 0 0 * (u 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Matrix.adjugate_fin_two, Fin.sum_univ_two, hS_sym]
    ring
  rw [hexp]
  have hcomplete : S 1 1 * (S 1 1 * (u 0) ^ 2 - 2 * S 0 1 * u 0 * u 1 + S 0 0 * (u 1) ^ 2) =
      (S 1 1 * u 0 - S 0 1 * u 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 * S 0 1) * (u 1) ^ 2 := by ring
  rw [hS_det, zero_mul, add_zero] at hcomplete
  by_cases h11 : S 1 1 = 0
  · have h01 : S 0 1 = 0 := by nlinarith [sq_nonneg (S 0 1)]
    have h00 : S 0 0 < 0 := by linarith
    rw [h11, h01]; nlinarith [sq_nonneg (u 1)]
  · have h11_neg : S 1 1 < 0 := by
      have hprod : 0 ≤ S 0 0 * S 1 1 := by nlinarith [sq_nonneg (S 0 1)]
      rcases lt_or_gt_of_ne h11 with hlt | hgt
      · exact hlt
      · have h00_nn : 0 ≤ S 0 0 := nonneg_of_mul_nonneg_left hprod hgt
        linarith
    nlinarith [sq_nonneg (S 1 1 * u 0 - S 0 1 * u 1)]

/-! ### Theorem 5.2 (No effective isometric S¹-action) -/

theorem thm_5_2_no_S1_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ Sym.HasEffectiveS1Isom := by
  intro hS1
  have hna : ¬ Sym.IsAffine := lem_3_1_no_affine_proved P Sym hPub hFnd hns
  have hsim : P.U_sim.Nonempty := cor_4_2_simple_nonempty_proved P Sym hPub hFnd hns
  have hbranch := hFnd.S1_raymond_dichotomy hns hPub.P1_real_spectrum hsim hna hS1
  cases hbranch with
  | zero_active h =>
    rcases h with ⟨Q, U, x₀, v₀, hU_open, hU_ne, hU_zero, hne⟩
    exact hne (lem_2_1_id_principle_proved Q U hU_open hU_ne hU_zero x₀ v₀)
  | three_active haff =>
    exact hna haff
  | two_active hT2 =>
    exact lem_5_1_no_T2_proved P Sym hPub hFnd hns hT2
  | one_active_locally_free h =>
    rcases h with ⟨chi, lam, eta0_K, eta1_K, d_eta0, d_eta1, dlam_wedge_diff,
      h0K, h1K, hd0, hd1, hdw, hH1⟩
    have hd_zero : chi lam * d_eta1 + (1 - chi lam) * d_eta0 +
        deriv chi lam * dlam_wedge_diff = 0 := by
      rw [hd0, hd1, hdw]; ring
    have heta_one : chi lam * eta1_K + (1 - chi lam) * eta0_K = 1 := by
      rw [h0K, h1K]; ring
    have h0 := hH1 hd_zero
    linarith
  | one_active_fixed_circle h =>
    rcases h with ⟨H₀, H₁, L₀, L₁, v₀, v₁, d, c, hH₀, hH₁, hL₀, hL₁, hv₀, hdc,
      ⟨a₁, a₂, ha₁, ha₂, hchar₀⟩, hchar₁, heq⟩
    have hpos := adjugate_2x2_pos_of_pos_eigs H₀ L₀ v₀ a₁ a₂ hH₀ hL₀ hv₀ ha₁ ha₂ hchar₀
    have hnonpos := adjugate_2x2_nonpos_of_zero_neg_eigs H₁ L₁ v₁ (d - c) hH₁ hL₁
      (sub_neg.mpr hdc) hchar₁
    linarith

/-! ### Theorem 5.3 (No globally constant eigenvalue) -/

theorem thm_5_3_no_global_const_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ¬ P.HasGlobalConstEig := by
  rintro ⟨c, hc⟩
  have hnot_r1 : ∃ x : S3, ¬ HasRankLeOne3 (P.L x - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    by_contra hall_r1
    push Not at hall_r1
    exact (lem_3_3_no_rank1_proved P Sym hPub hFnd hns).1 c hall_r1
  have hkill := hFnd.killing_prolongation_sqrt hns c hc hnot_r1
  have hS1 := hPub.P5_frances_killing_to_S1 hkill
  exact thm_5_2_no_S1_proved P Sym hPub hFnd hns hS1

/-! ### Theorem 6.1 (Every chamber has a constant eigenvalue) -/

theorem thm_6_1_chamber_const_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    ∀ C : Set S3, P.IsChamber C → (P.chamberConstSet C).Nonempty := by
  intro C hC
  obtain ⟨D⟩ := hFnd.chamber_flow_setup hns hPub.P1_real_spectrum C hC
  rcases D.profile_dichotomy with ⟨c, hc⟩ | ⟨l, u, hlu, _, hA_out, hB_out, hstep4, hord⟩
  · refine ⟨c, fun x hx => ?_⟩
    rw [D.eigs_spec x hx c, hc x hx]; ring
  · rcases hord with htop | hbot | ⟨hmid, hcomm⟩
    · -- Top ordering: spA < spB ≤ l < u ⟹ spB ≡ l
      refine ⟨l, fun x hx => ?_⟩
      have hB_eq : D.spB x = l := by
        have hBl := htop x hx
        have hAl : D.spA x < l := lt_of_lt_of_le (D.sp_lt x hx) hBl
        rcases hstep4 x hx with (hA | hA) | (hB | hB) <;> linarith
      rw [D.eigs_spec x hx l, hB_eq]; ring
    · -- Bottom ordering: l < u ≤ spA < spB ⟹ spA ≡ u
      refine ⟨u, fun x hx => ?_⟩
      have hA_eq : D.spA x = u := by
        have hAu := hbot x hx
        have hBu : u < D.spB x := lt_of_le_of_lt hAu (D.sp_lt x hx)
        rcases hstep4 x hx with (hA | hA) | (hB | hB) <;> linarith
      rw [D.eigs_spec x hx u, hA_eq]; ring
    · -- Middle ordering: spA ≤ l < u ≤ spB with commuting spatial flows
      by_cases hA_lt : ∃ x₁ ∈ C, D.spA x₁ < l
      · -- Then spB ≡ u everywhere on C (else commuting flows give spA < l ∧ u < spB!)
        refine ⟨u, fun x hx => ?_⟩
        have hB_eq : D.spB x = u := by
          by_contra hne
          have hB_gt : u < D.spB x := lt_of_le_of_ne (hmid x hx).2 (Ne.symm hne)
          obtain ⟨x₃, hx₃, hA3, hB3⟩ := hcomm hA_lt ⟨x, hx, hB_gt⟩
          rcases hstep4 x₃ hx₃ with (hA | hA) | (hB | hB) <;> linarith
        rw [D.eigs_spec x hx u, hB_eq]; ring
      · -- Otherwise spA ≡ l everywhere on C
        push Not at hA_lt
        refine ⟨l, fun x hx => ?_⟩
        have hA_eq : D.spA x = l := le_antisymm (hmid x hx).1 (hA_lt x hx)
        rw [D.eigs_spec x hx l, hA_eq]; ring

/-! ### Theorem 6.4 (Global constant eigenvalue) -/

theorem thm_6_4_global_const_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym)
    (hns : P.IsNonScalar) :
    P.HasGlobalConstEig := by
  have ⟨_, hC_null⟩ := thm_4_1_measure_zero_proved P Sym hPub hFnd hns
  have hch := thm_6_1_chamber_const_proved P Sym hPub hFnd hns
  rcases hFnd.global_propagation_setup hns hPub.P1_real_spectrum hC_null hch with
    ⟨F, hF_clopen, hF_ne, hF_const⟩ | ⟨E, S_ch, hE_cont, hS_cnt, hE_mem, hE_eig⟩
  · have hF_univ : F = Set.univ := hF_clopen.eq_univ hF_ne
    obtain ⟨x₀, hx₀⟩ := hF_ne
    obtain ⟨c, hc⟩ := hF_const x₀ hx₀
    exact ⟨c, fun y => hc y (by rw [hF_univ]; trivial)⟩
  · have hunion : volume (P.C_mult ∪ S_ch) = 0 :=
      measure_union_null hC_null (hS_cnt.measure_zero volume)
    have hrange_null : volume (Set.range E) = 0 :=
      measure_mono_null (Set.range_subset_iff.mpr hE_mem) hunion
    have hconst := connected_const_of_measure_zero E hE_cont hrange_null
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S3)
    refine ⟨E x₀, fun x => ?_⟩
    rw [← hconst x x₀]
    exact hE_eig x

/-! ### Theorem 1.1 (Negative answer to Burns--Matveev Question 12.0.5) -/

theorem thm_1_1_burns_matveev_negative_proved
    (P : S3LorentzianPair) (Sym : S3SymmetryContext P)
    (hPub : PublishedInputsS3 P Sym) (hFnd : S3SmoothLorentzianFoundation P Sym) :
    P.IsProportional := by
  by_cases hns : P.IsNonScalar
  · have hglob := thm_6_4_global_const_proved P Sym hPub hFnd hns
    have hnoglob := thm_5_3_no_global_const_proved P Sym hPub hFnd hns
    exact absurd hglob hnoglob
  · unfold S3LorentzianPair.IsNonScalar at hns
    push Not at hns
    exact hFnd.scalar_iff_prop hns

/-! ### Corollary 1.2 (Finite fundamental group) -/

theorem cor_1_2_finite_pi1_proved
    {M : Type*} [TopologicalSpace M]
    (data : FinitePi1PullbackData M)
    (Sym : S3SymmetryContext data.pullbackPair)
    (hPub : PublishedInputsS3 data.pullbackPair Sym)
    (hFnd : S3SmoothLorentzianFoundation data.pullbackPair Sym) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ m : M, data.gbarM m = c • data.gM m := by
  obtain ⟨c, hc_ne, hc_eq⟩ := thm_1_1_burns_matveev_negative_proved data.pullbackPair Sym hPub hFnd
  refine ⟨c, hc_ne, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := data.pi_surj m
  have h1 := hc_eq x
  rw [data.pull_g x, data.pull_gbar x] at h1
  have hdet : (data.dPi x).det ≠ 0 := data.dPi_inv x
  have hinvR : data.dPi x * (data.dPi x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (data.dPi x) (isUnit_iff_ne_zero.mpr hdet)
  have hdetT : (data.dPi x)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
  have hinvL : ((data.dPi x)ᵀ)⁻¹ * (data.dPi x)ᵀ = 1 :=
    Matrix.nonsing_inv_mul (data.dPi x)ᵀ (isUnit_iff_ne_zero.mpr hdetT)
  have hmul : ((data.dPi x)ᵀ)⁻¹ * ((data.dPi x)ᵀ * data.gbarM (data.pi x) * data.dPi x) *
      (data.dPi x)⁻¹ =
      ((data.dPi x)ᵀ)⁻¹ * (c • ((data.dPi x)ᵀ * data.gM (data.pi x) * data.dPi x)) *
      (data.dPi x)⁻¹ := by rw [h1]
  have hL : ((data.dPi x)ᵀ)⁻¹ * ((data.dPi x)ᵀ * data.gbarM (data.pi x) * data.dPi x) *
      (data.dPi x)⁻¹ = data.gbarM (data.pi x) := by
    calc _ = (((data.dPi x)ᵀ)⁻¹ * (data.dPi x)ᵀ) * data.gbarM (data.pi x) *
            (data.dPi x * (data.dPi x)⁻¹) := by simp [Matrix.mul_assoc]
      _ = data.gbarM (data.pi x) := by rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
  have hR : ((data.dPi x)ᵀ)⁻¹ * (c • ((data.dPi x)ᵀ * data.gM (data.pi x) * data.dPi x)) *
      (data.dPi x)⁻¹ = c • data.gM (data.pi x) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = (((data.dPi x)ᵀ)⁻¹ * (data.dPi x)ᵀ) * data.gM (data.pi x) *
            (data.dPi x * (data.dPi x)⁻¹) := by simp [Matrix.mul_assoc]
      _ = data.gM (data.pi x) := by rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
  rw [hL, hR] at hmul
  exact hmul

end BurnsMatveev.Proofs
