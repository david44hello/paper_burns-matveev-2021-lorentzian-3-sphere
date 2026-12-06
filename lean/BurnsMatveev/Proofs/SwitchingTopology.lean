module

/-
BurnsMatveev/Proofs/SwitchingTopology.lean — proof of `prop_1_3_manifold_topology`
(`SwitchingManifold` is Hausdorff, noncompact, and contractible / simply connected),
plus reusable chart-embedding and quotient lemmas for `SwitchingSharpness.lean`.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.NoncompactSwitching
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open Set Filter Topology
open scoped unitInterval

/-! ### Part 1: Collar ranges, inverses, and exact equivalence relation -/

lemma log_switchingDelta_lt : Real.log switchingDelta < -5 := by
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp5 : Real.exp 5 < 200 := by
    have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 := by gcongr
    have hnum : (2.72 : ℝ) ^ 5 < 200 := by norm_num
    linarith
  have hlog200 : 5 < Real.log 200 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp5
  unfold switchingDelta
  rw [one_div, Real.log_inv]
  linarith

lemma collarLeft_T_lt {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) (hy : 0 < p 1) :
    collarLeft p 1 < -2 := by
  have hx : p 0 < 1 := (abs_lt.mp hp.1).2
  have hy_lt : p 1 < switchingDelta := (abs_lt.mp hp.2.1).2
  have hlog : Real.log (p 1) < -5 :=
    lt_trans (Real.log_lt_log hy hy_lt) log_switchingDelta_lt
  simp [collarLeft]
  linarith

lemma collarRight_T_gt {p : Fin 3 → ℝ} (hp : p ∈ SwitchingBoxSet) (hy : 0 < p 1) :
    2 < collarRight p 1 := by
  have hx : p 0 < 1 := (abs_lt.mp hp.1).2
  have hy_lt : p 1 < switchingDelta := (abs_lt.mp hp.2.1).2
  have hlog : Real.log (p 1) < -5 :=
    lt_trans (Real.log_lt_log hy hy_lt) log_switchingDelta_lt
  simp [collarRight]
  linarith

lemma collarLeft_ne_collarRight {p q : Fin 3 → ℝ}
    (hp : p ∈ SwitchingBoxSet) (hpy : 0 < p 1)
    (hq : q ∈ SwitchingBoxSet) (hqy : 0 < q 1) :
    collarLeft p ≠ collarRight q := by
  intro heq
  have h1 := collarLeft_T_lt hp hpy
  have h2 := collarRight_T_gt hq hqy
  have h12 : collarLeft p 1 = collarRight q 1 := congr_fun heq 1
  linarith

lemma collarLeftInv_collarLeft {p : Fin 3 → ℝ} (hy : 0 < p 1) :
    collarLeftInv (collarLeft p) = p := by
  ext i
  fin_cases i
  · simp [collarLeftInv, collarLeft]; ring
  · simp [collarLeftInv, collarLeft]
    have hcalc : (p 0 + Real.log (p 1)) / 2 - (p 0 - Real.log (p 1)) / 2 = Real.log (p 1) := by ring
    rw [hcalc, Real.exp_log hy]
  · simp [collarLeftInv, collarLeft]

lemma collarLeft_collarLeftInv (q : Fin 3 → ℝ) :
    collarLeft (collarLeftInv q) = q := by
  ext i
  fin_cases i
  · simp [collarLeft, collarLeftInv, Real.log_exp]; ring
  · simp [collarLeft, collarLeftInv, Real.log_exp]; ring
  · simp [collarLeft, collarLeftInv]

lemma collarRightInv_collarRight {p : Fin 3 → ℝ} (hy : 0 < p 1) :
    collarRightInv (collarRight p) = p := by
  ext i
  fin_cases i
  · simp [collarRightInv, collarRight]; ring
  · simp [collarRightInv, collarRight]
    have hcalc : (p 0 + Real.log (p 1)) / 2 - (p 0 - Real.log (p 1)) / 2 = Real.log (p 1) := by
      ring
    rw [hcalc, Real.exp_log hy]
  · simp [collarRightInv, collarRight]

lemma collarRight_collarRightInv (q : Fin 3 → ℝ) :
    collarRight (collarRightInv q) = q := by
  ext i
  fin_cases i
  · simp [collarRight, collarRightInv]
  · simp [collarRight, collarRightInv, Real.log_exp]; ring
  · simp [collarRight, collarRightInv, Real.log_exp]; ring

lemma collarLeft_injOn {p₁ p₂ : Fin 3 → ℝ} (h₁ : 0 < p₁ 1) (h₂ : 0 < p₂ 1)
    (heq : collarLeft p₁ = collarLeft p₂) : p₁ = p₂ := by
  have := congr_arg collarLeftInv heq
  rwa [collarLeftInv_collarLeft h₁, collarLeftInv_collarLeft h₂] at this

lemma collarRight_injOn {p₁ p₂ : Fin 3 → ℝ} (h₁ : 0 < p₁ 1) (h₂ : 0 < p₂ 1)
    (heq : collarRight p₁ = collarRight p₂) : p₁ = p₂ := by
  have := congr_arg collarRightInv heq
  rwa [collarRightInv_collarRight h₁, collarRightInv_collarRight h₂] at this

lemma switchingRel_symm {a b : SwitchingPreSpace} (h : switchingRel a b) : switchingRel b a := by
  rcases h with rfl | ⟨p, hp, h1 | h2⟩ | ⟨p, hp, h1 | h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨p, hp, Or.inr h1⟩)
  · exact Or.inr (Or.inl ⟨p, hp, Or.inl h2⟩)
  · exact Or.inr (Or.inr ⟨p, hp, Or.inr h1⟩)
  · exact Or.inr (Or.inr ⟨p, hp, Or.inl h2⟩)

lemma switchingRel_trans {a b c : SwitchingPreSpace}
    (hab : switchingRel a b) (hbc : switchingRel b c) : switchingRel a c := by
  rcases hab with rfl | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hbc
  · rcases hbc with rfl | ⟨p', hp', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨p', hp', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩
    · exact Or.inr (Or.inl ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
    · cases h1
    · injection h2 with h2'
      injection h2' with hq
      have hp_eq : p = p' := Subtype.ext (collarLeft_injOn hp hp' hq)
      subst hp_eq
      exact Or.inl rfl
    · cases h1
    · injection h2 with h2'
      injection h2' with hq
      exact absurd hq (collarLeft_ne_collarRight p.2 hp p'.2 hp')
  · rcases hbc with rfl | ⟨p', hp', ⟨h1, rfl⟩ | ⟨_, h2⟩⟩ | ⟨p', hp', ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · exact Or.inr (Or.inl ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)
    · injection h1 with hp_eq
      subst hp_eq
      exact Or.inl rfl
    · cases h2
    · cases h1
    · cases h2
  · rcases hbc with rfl | ⟨p', hp', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩ | ⟨p', hp', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩
    · exact Or.inr (Or.inr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩)
    · cases h1
    · injection h2 with h2'
      injection h2' with hq
      exact absurd hq.symm (collarLeft_ne_collarRight p'.2 hp' p.2 hp)
    · cases h1
    · injection h2 with h2'
      injection h2' with hq
      have hp_eq : p = p' := Subtype.ext (collarRight_injOn hp hp' hq)
      subst hp_eq
      exact Or.inl rfl
  · rcases hbc with rfl | ⟨p', hp', ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨p', hp', ⟨h1, rfl⟩ | ⟨_, h2⟩⟩
    · exact Or.inr (Or.inr ⟨p, hp, Or.inr ⟨rfl, rfl⟩⟩)
    · cases h1
    · cases h2
    · injection h1 with h1'
      injection h1' with hp_eq
      subst hp_eq
      exact Or.inl rfl
    · cases h2

lemma switchingSetoid_iff_rel {a b : SwitchingPreSpace} :
    switchingSetoid.r a b ↔ switchingRel a b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact switchingRel_symm ih
    | trans x y z _ _ ih1 ih2 => exact switchingRel_trans ih1 ih2
  · intro h
    exact Relation.EqvGen.rel a b h

lemma inclLeft_injective : Function.Injective inclLeft := by
  intro p₁ p₂ h
  have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
  rcases hr with heq | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · exact Sum.inl.inj heq
  · cases h2
  · cases h2
  · cases h1
  · cases h2

lemma inclMid_injective : Function.Injective inclMid := by
  intro q₁ q₂ h
  have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
  rcases hr with heq | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · exact Sum.inl.inj (Sum.inr.inj heq)
  · cases h1
  · cases h1
  · cases h1
  · cases h1

lemma inclRight_injective : Function.Injective inclRight := by
  intro p₁ p₂ h
  have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
  rcases hr with heq | ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
  · exact Sum.inr.inj (Sum.inr.inj heq)
  · cases h1
  · cases h2
  · cases h2
  · cases h2

lemma inclLeft_ne_inclRight (p₁ p₂ : SwitchingBox) : inclLeft p₁ ≠ inclRight p₂ := by
  intro h
  have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
  rcases hr with heq | ⟨_, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
  · cases heq
  · cases h2
  · cases h1
  · cases h1
  · cases h2

lemma inclLeft_eq_inclMid_iff (p : SwitchingBox) (q : Fin 3 → ℝ) :
    inclLeft p = inclMid q ↔ 0 < p.1 1 ∧ q = collarLeft p.1 := by
  constructor
  · intro h
    have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
    rcases hr with heq | ⟨p', hp', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · cases heq
    · cases h1; cases h2; exact ⟨hp', rfl⟩
    · cases h1
    · cases h1
    · cases h1
  · rintro ⟨hy, rfl⟩
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨p, hy, Or.inl ⟨rfl, rfl⟩⟩)))

lemma inclRight_eq_inclMid_iff (p : SwitchingBox) (q : Fin 3 → ℝ) :
    inclRight p = inclMid q ↔ 0 < p.1 1 ∧ q = collarRight p.1 := by
  constructor
  · intro h
    have hr := switchingSetoid_iff_rel.mp (Quotient.exact h)
    rcases hr with heq | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨p', hp', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · cases heq
    · cases h1
    · cases h1
    · cases h1; cases h2; exact ⟨hp', rfl⟩
    · cases h1
  · rintro ⟨hy, rfl⟩
    exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨p, hy, Or.inl ⟨rfl, rfl⟩⟩)))

/-! ### Part 2: Open quotient map and chart open embeddings -/

private def collarLeftImgSet : Set (Fin 3 → ℝ) :=
  {q | collarLeftInv q ∈ SwitchingBoxSet}

private def collarRightImgSet : Set (Fin 3 → ℝ) :=
  {q | collarRightInv q ∈ SwitchingBoxSet}

private lemma continuous_collarLeftInv : Continuous collarLeftInv := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_apply 0).add (continuous_apply 1)
  · exact Real.continuous_exp.comp ((continuous_apply 1).sub (continuous_apply 0))
  · exact continuous_apply 2

private lemma continuous_collarRightInv : Continuous collarRightInv := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_apply 2).sub (continuous_apply 1)
  · exact Real.continuous_exp.comp ((continuous_apply 1).neg.sub (continuous_apply 2))
  · exact continuous_apply 0

private lemma continuousOn_collarLeft : ContinuousOn collarLeft {p : Fin 3 → ℝ | 0 < p 1} := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact (((continuous_apply 0).continuousOn).sub
      (Real.continuousOn_log.comp (continuous_apply 1).continuousOn
        (fun p hp => (mem_ofPred.mp hp).ne'))).div_const 2
  · exact (((continuous_apply 0).continuousOn).add
      (Real.continuousOn_log.comp (continuous_apply 1).continuousOn
        (fun p hp => (mem_ofPred.mp hp).ne'))).div_const 2
  · exact (continuous_apply 2).continuousOn

private lemma continuousOn_collarRight : ContinuousOn collarRight {p : Fin 3 → ℝ | 0 < p 1} := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact (continuous_apply 2).continuousOn
  · exact ((((continuous_apply 0).continuousOn).add
      (Real.continuousOn_log.comp (continuous_apply 1).continuousOn
        (fun p hp => (mem_ofPred.mp hp).ne'))).div_const 2).neg
  · exact (((continuous_apply 0).continuousOn).sub
      (Real.continuousOn_log.comp (continuous_apply 1).continuousOn
        (fun p hp => (mem_ofPred.mp hp).ne'))).div_const 2

private lemma isOpen_SwitchingBoxSet : IsOpen SwitchingBoxSet := by
  unfold SwitchingBoxSet
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  · exact isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const

lemma isOpenQuotientMap_switching :
    IsOpenQuotientMap (Quotient.mk switchingSetoid : SwitchingPreSpace → SwitchingManifold) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  rw [isOpen_coinduced, isOpen_sum_iff]
  have hUL : IsOpen (Sum.inl ⁻¹' U) := isOpen_sum_iff.mp hU |>.1
  have hUM : IsOpen (Sum.inl ⁻¹' (Sum.inr ⁻¹' U)) :=
    (isOpen_sum_iff.mp (isOpen_sum_iff.mp hU).2).1
  have hUR : IsOpen (Sum.inr ⁻¹' (Sum.inr ⁻¹' U)) :=
    (isOpen_sum_iff.mp (isOpen_sum_iff.mp hU).2).2
  let π : SwitchingPreSpace → SwitchingManifold := Quotient.mk switchingSetoid
  -- Characterize saturation in each of the 3 summands
  have hsatL : Sum.inl ⁻¹' (π ⁻¹' (π '' U)) =
      (Sum.inl ⁻¹' U) ∪ {p : SwitchingBox | 0 < p.1 1 ∧ collarLeft p.1 ∈ Sum.inl ⁻¹' (Sum.inr ⁻¹' U)} := by
    ext p
    simp only [mem_preimage, mem_image, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨a, haU, haeq⟩
      rcases a with p' | q | p'
      · have : p' = p := inclLeft_injective haeq
        subst this; exact Or.inl haU
      · obtain ⟨hy, hq⟩ := (inclLeft_eq_inclMid_iff p q).mp haeq.symm
        subst hq; exact Or.inr ⟨hy, haU⟩
      · exact absurd haeq.symm (inclLeft_ne_inclRight p p')
    · rintro (hpU | ⟨hy, hqU⟩)
      · exact ⟨Sum.inl p, hpU, rfl⟩
      · exact ⟨Sum.inr (Sum.inl (collarLeft p.1)), hqU,
          ((inclLeft_eq_inclMid_iff p (collarLeft p.1)).mpr ⟨hy, rfl⟩).symm⟩
  have hsatR : Sum.inr ⁻¹' (Sum.inr ⁻¹' (π ⁻¹' (π '' U))) =
      (Sum.inr ⁻¹' (Sum.inr ⁻¹' U)) ∪
        {p : SwitchingBox | 0 < p.1 1 ∧ collarRight p.1 ∈ Sum.inl ⁻¹' (Sum.inr ⁻¹' U)} := by
    ext p
    simp only [mem_preimage, mem_image, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨a, haU, haeq⟩
      rcases a with p' | q | p'
      · exact absurd haeq (inclLeft_ne_inclRight p' p)
      · obtain ⟨hy, hq⟩ := (inclRight_eq_inclMid_iff p q).mp haeq.symm
        subst hq; exact Or.inr ⟨hy, haU⟩
      · have : p' = p := inclRight_injective haeq
        subst this; exact Or.inl haU
    · rintro (hpU | ⟨hy, hqU⟩)
      · exact ⟨Sum.inr (Sum.inr p), hpU, rfl⟩
      · exact ⟨Sum.inr (Sum.inl (collarRight p.1)), hqU,
          ((inclRight_eq_inclMid_iff p (collarRight p.1)).mpr ⟨hy, rfl⟩).symm⟩
  have hsatM : Sum.inl ⁻¹' (Sum.inr ⁻¹' (π ⁻¹' (π '' U))) =
      (Sum.inl ⁻¹' (Sum.inr ⁻¹' U)) ∪
        {q : Fin 3 → ℝ | ∃ h : collarLeftInv q ∈ SwitchingBoxSet,
          ⟨collarLeftInv q, h⟩ ∈ Sum.inl ⁻¹' U} ∪
        {q : Fin 3 → ℝ | ∃ h : collarRightInv q ∈ SwitchingBoxSet,
          ⟨collarRightInv q, h⟩ ∈ Sum.inr ⁻¹' (Sum.inr ⁻¹' U)} := by
    ext q
    simp only [mem_preimage, mem_image, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨a, haU, haeq⟩
      rcases a with p | q' | p
      · obtain ⟨hy, rfl⟩ := (inclLeft_eq_inclMid_iff p q).mp haeq
        have hinv : collarLeftInv (collarLeft p.1) = p.1 := collarLeftInv_collarLeft hy
        refine Or.inl (Or.inr ⟨by rw [hinv]; exact p.2, ?_⟩)
        have hsub : (⟨collarLeftInv (collarLeft p.1), by rw [hinv]; exact p.2⟩ : SwitchingBox) = p :=
          Subtype.ext hinv
        rw [hsub]; exact haU
      · have : q' = q := inclMid_injective haeq
        subst this; exact Or.inl (Or.inl haU)
      · obtain ⟨hy, rfl⟩ := (inclRight_eq_inclMid_iff p q).mp haeq
        have hinv : collarRightInv (collarRight p.1) = p.1 := collarRightInv_collarRight hy
        refine Or.inr ⟨by rw [hinv]; exact p.2, ?_⟩
        have hsub : (⟨collarRightInv (collarRight p.1), by rw [hinv]; exact p.2⟩ : SwitchingBox) = p :=
          Subtype.ext hinv
        rw [hsub]; exact haU
    · rintro ((hqU | ⟨hmem, hpU⟩) | ⟨hmem, hpU⟩)
      · exact ⟨Sum.inr (Sum.inl q), hqU, rfl⟩
      · refine ⟨Sum.inl ⟨collarLeftInv q, hmem⟩, hpU, ?_⟩
        change inclLeft ⟨collarLeftInv q, hmem⟩ = inclMid q
        rw [inclLeft_eq_inclMid_iff]
        exact ⟨by simp [collarLeftInv, Real.exp_pos], (collarLeft_collarLeftInv q).symm⟩
      · refine ⟨Sum.inr (Sum.inr ⟨collarRightInv q, hmem⟩), hpU, ?_⟩
        change inclRight ⟨collarRightInv q, hmem⟩ = inclMid q
        rw [inclRight_eq_inclMid_iff]
        exact ⟨by simp [collarRightInv, Real.exp_pos], (collarRight_collarRightInv q).symm⟩
  -- Prove each of the 3 saturations is open
  refine ⟨?_, isOpen_sum_iff.mpr ⟨?_, ?_⟩⟩
  · change IsOpen (Sum.inl ⁻¹' (π ⁻¹' (π '' U)))
    rw [hsatL]
    refine hUL.union ?_
    have hopen_pos : IsOpen {p : SwitchingBox | 0 < p.1 1} :=
      isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)
    have hcont : ContinuousOn (fun p : SwitchingBox => collarLeft p.1) {p | 0 < p.1 1} :=
      continuousOn_collarLeft.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
    exact hcont.isOpen_inter_preimage hopen_pos hUM
  · change IsOpen (Sum.inl ⁻¹' (Sum.inr ⁻¹' (π ⁻¹' (π '' U))))
    rw [hsatM]
    refine (hUM.union ?_).union ?_
    · obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hUL
      have hset : {q : Fin 3 → ℝ | ∃ h : collarLeftInv q ∈ SwitchingBoxSet,
          ⟨collarLeftInv q, h⟩ ∈ Sum.inl ⁻¹' U} =
          collarLeftInv ⁻¹' (SwitchingBoxSet ∩ V) := by
        ext q
        simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
        constructor
        · rintro ⟨h, hp⟩
          refine ⟨h, ?_⟩
          have hp' : (⟨collarLeftInv q, h⟩ : SwitchingBox) ∈ Subtype.val ⁻¹' V := by
            rw [hV_eq]; exact hp
          exact hp'
        · rintro ⟨h, hV⟩
          refine ⟨h, ?_⟩
          have hp' : (⟨collarLeftInv q, h⟩ : SwitchingBox) ∈ Subtype.val ⁻¹' V := hV
          rw [hV_eq] at hp'; exact hp'
      rw [hset]
      exact (isOpen_SwitchingBoxSet.inter hV_open).preimage continuous_collarLeftInv
    · obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hUR
      have hset : {q : Fin 3 → ℝ | ∃ h : collarRightInv q ∈ SwitchingBoxSet,
          ⟨collarRightInv q, h⟩ ∈ Sum.inr ⁻¹' (Sum.inr ⁻¹' U)} =
          collarRightInv ⁻¹' (SwitchingBoxSet ∩ V) := by
        ext q
        simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]
        constructor
        · rintro ⟨h, hp⟩
          refine ⟨h, ?_⟩
          have hp' : (⟨collarRightInv q, h⟩ : SwitchingBox) ∈ Subtype.val ⁻¹' V := by
            rw [hV_eq]; exact hp
          exact hp'
        · rintro ⟨h, hV⟩
          refine ⟨h, ?_⟩
          have hp' : (⟨collarRightInv q, h⟩ : SwitchingBox) ∈ Subtype.val ⁻¹' V := hV
          rw [hV_eq] at hp'; exact hp'
      rw [hset]
      exact (isOpen_SwitchingBoxSet.inter hV_open).preimage continuous_collarRightInv
  · change IsOpen (Sum.inr ⁻¹' (Sum.inr ⁻¹' (π ⁻¹' (π '' U))))
    rw [hsatR]
    refine hUR.union ?_
    have hopen_pos : IsOpen {p : SwitchingBox | 0 < p.1 1} :=
      isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val)
    have hcont : ContinuousOn (fun p : SwitchingBox => collarRight p.1) {p | 0 < p.1 1} :=
      continuousOn_collarRight.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
    exact hcont.isOpen_inter_preimage hopen_pos hUM

lemma isOpenEmbedding_inclLeft : Topology.IsOpenEmbedding inclLeft := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ inclLeft_injective ?_
  · exact continuous_quotient_mk'.comp continuous_inl
  · intro U hU
    have h1 : IsOpen (Sum.inl '' U : Set SwitchingPreSpace) :=
      Topology.IsOpenEmbedding.inl.isOpenMap _ hU
    have h2 : IsOpen ((Quotient.mk switchingSetoid : SwitchingPreSpace → SwitchingManifold) ''
        (Sum.inl '' U)) := isOpenQuotientMap_switching.isOpenMap _ h1
    rw [Set.image_image] at h2
    exact h2

lemma isOpenEmbedding_inclMid : Topology.IsOpenEmbedding inclMid := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ inclMid_injective ?_
  · exact continuous_quotient_mk'.comp (continuous_inr.comp continuous_inl)
  · intro U hU
    have h1 : IsOpen (Sum.inr '' (Sum.inl '' U) : Set SwitchingPreSpace) :=
      Topology.IsOpenEmbedding.inr.isOpenMap _ (Topology.IsOpenEmbedding.inl.isOpenMap _ hU)
    have h2 : IsOpen ((Quotient.mk switchingSetoid : SwitchingPreSpace → SwitchingManifold) ''
        (Sum.inr '' (Sum.inl '' U))) := isOpenQuotientMap_switching.isOpenMap _ h1
    rw [Set.image_image, Set.image_image] at h2
    exact h2

lemma isOpenEmbedding_inclRight : Topology.IsOpenEmbedding inclRight := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ inclRight_injective ?_
  · exact continuous_quotient_mk'.comp (continuous_inr.comp continuous_inr)
  · intro U hU
    have h1 : IsOpen (Sum.inr '' (Sum.inr '' U) : Set SwitchingPreSpace) :=
      Topology.IsOpenEmbedding.inr.isOpenMap _ (Topology.IsOpenEmbedding.inr.isOpenMap _ hU)
    have h2 : IsOpen ((Quotient.mk switchingSetoid : SwitchingPreSpace → SwitchingManifold) ''
        (Sum.inr '' (Sum.inr '' U))) := isOpenQuotientMap_switching.isOpenMap _ h1
    rw [Set.image_image, Set.image_image] at h2
    exact h2

/-! ### Part 3: Hausdorffness (`T2Space SwitchingManifold`) -/

private lemma t2_sep_left_mid (p : SwitchingBox) (hp : p.1 1 ≤ 0) (q : Fin 3 → ℝ) :
    ∃ u v : Set SwitchingManifold, IsOpen u ∧ IsOpen v ∧
      inclLeft p ∈ u ∧ inclMid q ∈ v ∧ Disjoint u v := by
  let ε : ℝ := min (switchingDelta / 2) (Real.exp (2 * q 1 - 4))
  have hε_pos : 0 < ε := lt_min (by unfold switchingDelta; norm_num) (Real.exp_pos _)
  let U0 : Set SwitchingBox := {p' | p'.1 1 < ε}
  let V0 : Set (Fin 3 → ℝ) := {q' | q 1 - 1 < q' 1}
  have hU0 : IsOpen U0 := isOpen_lt ((continuous_apply 1).comp continuous_subtype_val) continuous_const
  have hV0 : IsOpen V0 := isOpen_lt continuous_const (continuous_apply 1)
  refine ⟨inclLeft '' U0, inclMid '' V0,
    isOpenEmbedding_inclLeft.isOpenMap _ hU0,
    isOpenEmbedding_inclMid.isOpenMap _ hV0,
    ⟨p, by show p.1 1 < ε; linarith, rfl⟩,
    ⟨q, by show q 1 - 1 < q 1; linarith, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨p', hp', rfl⟩ ⟨q', hq', heq⟩
  obtain ⟨hy, hq_eq⟩ := (inclLeft_eq_inclMid_iff p' q').mp heq.symm
  have hp'x : p'.1 0 < 1 := (abs_lt.mp p'.2.1).2
  have hlog : Real.log (p'.1 1) < Real.log ε := Real.log_lt_log hy hp'
  have hlog_le : Real.log ε ≤ 2 * q 1 - 4 := by
    have h1 : ε ≤ Real.exp (2 * q 1 - 4) := min_le_right _ _
    have h2 : Real.log ε ≤ Real.log (Real.exp (2 * q 1 - 4)) := Real.log_le_log hε_pos h1
    rwa [Real.log_exp] at h2
  have hT : q' 1 = (p'.1 0 + Real.log (p'.1 1)) / 2 := by
    rw [hq_eq]; simp [collarLeft]
  have hq'T : q 1 - 1 < q' 1 := hq'
  linarith

private lemma t2_sep_right_mid (p : SwitchingBox) (hp : p.1 1 ≤ 0) (q : Fin 3 → ℝ) :
    ∃ u v : Set SwitchingManifold, IsOpen u ∧ IsOpen v ∧
      inclRight p ∈ u ∧ inclMid q ∈ v ∧ Disjoint u v := by
  let ε : ℝ := min (switchingDelta / 2) (Real.exp (-2 * q 1 - 4))
  have hε_pos : 0 < ε := lt_min (by unfold switchingDelta; norm_num) (Real.exp_pos _)
  let U0 : Set SwitchingBox := {p' | p'.1 1 < ε}
  let V0 : Set (Fin 3 → ℝ) := {q' | q' 1 < q 1 + 1}
  have hU0 : IsOpen U0 := isOpen_lt ((continuous_apply 1).comp continuous_subtype_val) continuous_const
  have hV0 : IsOpen V0 := isOpen_lt (continuous_apply 1) continuous_const
  refine ⟨inclRight '' U0, inclMid '' V0,
    isOpenEmbedding_inclRight.isOpenMap _ hU0,
    isOpenEmbedding_inclMid.isOpenMap _ hV0,
    ⟨p, by show p.1 1 < ε; linarith, rfl⟩,
    ⟨q, by show q 1 < q 1 + 1; linarith, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨p', hp', rfl⟩ ⟨q', hq', heq⟩
  obtain ⟨hy, hq_eq⟩ := (inclRight_eq_inclMid_iff p' q').mp heq.symm
  have hp'x : p'.1 0 < 1 := (abs_lt.mp p'.2.1).2
  have hlog : Real.log (p'.1 1) < Real.log ε := Real.log_lt_log hy hp'
  have hlog_le : Real.log ε ≤ -2 * q 1 - 4 := by
    have h1 : ε ≤ Real.exp (-2 * q 1 - 4) := min_le_right _ _
    have h2 : Real.log ε ≤ Real.log (Real.exp (-2 * q 1 - 4)) := Real.log_le_log hε_pos h1
    rwa [Real.log_exp] at h2
  have hT : q' 1 = -((p'.1 0 + Real.log (p'.1 1)) / 2) := by
    rw [hq_eq]; simp [collarRight]
  have hq'T : q' 1 < q 1 + 1 := hq'
  linarith

lemma t2Space_switchingManifold : T2Space SwitchingManifold := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  rcases a with p₁ | q₁ | p₁ <;> rcases b with p₂ | q₂ | p₂
  · -- Left vs Left
    have hne : p₁ ≠ p₂ := fun h => hxy (congr_arg inclLeft h)
    obtain ⟨u, v, hu, hv, hp₁, hp₂, hdisj⟩ := t2_separation hne
    exact ⟨inclLeft '' u, inclLeft '' v,
      isOpenEmbedding_inclLeft.isOpenMap _ hu, isOpenEmbedding_inclLeft.isOpenMap _ hv,
      ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, Set.disjoint_image_of_injective inclLeft_injective hdisj⟩
  · -- Left vs Mid
    by_cases hy : 0 < p₁.1 1
    · have h1 : inclLeft p₁ = inclMid (collarLeft p₁.1) :=
        (inclLeft_eq_inclMid_iff p₁ (collarLeft p₁.1)).mpr ⟨hy, rfl⟩
      have hne : collarLeft p₁.1 ≠ q₂ := fun h => by
        apply hxy; change inclLeft p₁ = inclMid q₂; rw [h1, h]
      obtain ⟨u, v, hu, hv, hq₁, hq₂, hdisj⟩ := t2_separation hne
      exact ⟨inclMid '' u, inclMid '' v,
        isOpenEmbedding_inclMid.isOpenMap _ hu, isOpenEmbedding_inclMid.isOpenMap _ hv,
        ⟨collarLeft p₁.1, hq₁, h1.symm⟩, ⟨q₂, hq₂, rfl⟩,
        Set.disjoint_image_of_injective inclMid_injective hdisj⟩
    · exact t2_sep_left_mid p₁ (not_lt.mp hy) q₂
  · -- Left vs Right (entire charts are disjoint!)
    refine ⟨Set.range inclLeft, Set.range inclRight,
      isOpenEmbedding_inclLeft.isOpen_range, isOpenEmbedding_inclRight.isOpen_range,
      ⟨p₁, rfl⟩, ⟨p₂, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, heq⟩
    exact inclLeft_ne_inclRight a b heq.symm
  · -- Mid vs Left
    by_cases hy : 0 < p₂.1 1
    · have h2 : inclLeft p₂ = inclMid (collarLeft p₂.1) :=
        (inclLeft_eq_inclMid_iff p₂ (collarLeft p₂.1)).mpr ⟨hy, rfl⟩
      have hne : q₁ ≠ collarLeft p₂.1 := fun h => by
        apply hxy; change inclMid q₁ = inclLeft p₂; rw [h2, h]
      obtain ⟨u, v, hu, hv, hq₁, hq₂, hdisj⟩ := t2_separation hne
      exact ⟨inclMid '' u, inclMid '' v,
        isOpenEmbedding_inclMid.isOpenMap _ hu, isOpenEmbedding_inclMid.isOpenMap _ hv,
        ⟨q₁, hq₁, rfl⟩, ⟨collarLeft p₂.1, hq₂, h2.symm⟩,
        Set.disjoint_image_of_injective inclMid_injective hdisj⟩
    · obtain ⟨u, v, hu, hv, hp, hq, hdisj⟩ := t2_sep_left_mid p₂ (not_lt.mp hy) q₁
      exact ⟨v, u, hv, hu, hq, hp, hdisj.symm⟩
  · -- Mid vs Mid
    have hne : q₁ ≠ q₂ := fun h => hxy (congr_arg inclMid h)
    obtain ⟨u, v, hu, hv, hq₁, hq₂, hdisj⟩ := t2_separation hne
    exact ⟨inclMid '' u, inclMid '' v,
      isOpenEmbedding_inclMid.isOpenMap _ hu, isOpenEmbedding_inclMid.isOpenMap _ hv,
      ⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, rfl⟩, Set.disjoint_image_of_injective inclMid_injective hdisj⟩
  · -- Mid vs Right
    by_cases hy : 0 < p₂.1 1
    · have h2 : inclRight p₂ = inclMid (collarRight p₂.1) :=
        (inclRight_eq_inclMid_iff p₂ (collarRight p₂.1)).mpr ⟨hy, rfl⟩
      have hne : q₁ ≠ collarRight p₂.1 := fun h => by
        apply hxy; change inclMid q₁ = inclRight p₂; rw [h2, h]
      obtain ⟨u, v, hu, hv, hq₁, hq₂, hdisj⟩ := t2_separation hne
      exact ⟨inclMid '' u, inclMid '' v,
        isOpenEmbedding_inclMid.isOpenMap _ hu, isOpenEmbedding_inclMid.isOpenMap _ hv,
        ⟨q₁, hq₁, rfl⟩, ⟨collarRight p₂.1, hq₂, h2.symm⟩,
        Set.disjoint_image_of_injective inclMid_injective hdisj⟩
    · obtain ⟨u, v, hu, hv, hp, hq, hdisj⟩ := t2_sep_right_mid p₂ (not_lt.mp hy) q₁
      exact ⟨v, u, hv, hu, hq, hp, hdisj.symm⟩
  · -- Right vs Left
    refine ⟨Set.range inclRight, Set.range inclLeft,
      isOpenEmbedding_inclRight.isOpen_range, isOpenEmbedding_inclLeft.isOpen_range,
      ⟨p₁, rfl⟩, ⟨p₂, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, heq⟩
    exact inclLeft_ne_inclRight b a heq
  · -- Right vs Mid
    by_cases hy : 0 < p₁.1 1
    · have h1 : inclRight p₁ = inclMid (collarRight p₁.1) :=
        (inclRight_eq_inclMid_iff p₁ (collarRight p₁.1)).mpr ⟨hy, rfl⟩
      have hne : collarRight p₁.1 ≠ q₂ := fun h => by
        apply hxy; change inclRight p₁ = inclMid q₂; rw [h1, h]
      obtain ⟨u, v, hu, hv, hq₁, hq₂, hdisj⟩ := t2_separation hne
      exact ⟨inclMid '' u, inclMid '' v,
        isOpenEmbedding_inclMid.isOpenMap _ hu, isOpenEmbedding_inclMid.isOpenMap _ hv,
        ⟨collarRight p₁.1, hq₁, h1.symm⟩, ⟨q₂, hq₂, rfl⟩,
        Set.disjoint_image_of_injective inclMid_injective hdisj⟩
    · exact t2_sep_right_mid p₁ (not_lt.mp hy) q₂
  · -- Right vs Right
    have hne : p₁ ≠ p₂ := fun h => hxy (congr_arg inclRight h)
    obtain ⟨u, v, hu, hv, hp₁, hp₂, hdisj⟩ := t2_separation hne
    exact ⟨inclRight '' u, inclRight '' v,
      isOpenEmbedding_inclRight.isOpenMap _ hu, isOpenEmbedding_inclRight.isOpenMap _ hv,
      ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, rfl⟩, Set.disjoint_image_of_injective inclRight_injective hdisj⟩

/-! ### Part 4: Noncompactness (`¬ CompactSpace SwitchingManifold`) -/

lemma not_compactSpace_switchingManifold : ¬ CompactSpace SwitchingManifold := by
  intro hcomp
  let fPre : SwitchingPreSpace → ℝ := fun a =>
    match a with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl q) => max 0 (1 - |q 1|) * q 2
    | Sum.inr (Sum.inr _) => 0
  have hf_respect : ∀ a b, switchingSetoid.r a b → fPre a = fPre b := by
    intro a b h
    have hr := switchingSetoid_iff_rel.mp h
    have hzeroL : ∀ p : SwitchingBox, 0 < p.1 1 →
        max 0 (1 - |collarLeft p.1 1|) * collarLeft p.1 2 = 0 := by
      intro p hy
      have hT : collarLeft p.1 1 < -2 := collarLeft_T_lt p.2 hy
      have habs : 2 < |collarLeft p.1 1| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hmax : max 0 (1 - |collarLeft p.1 1|) = 0 := max_eq_left (by linarith)
      simp [hmax]
    have hzeroR : ∀ p : SwitchingBox, 0 < p.1 1 →
        max 0 (1 - |collarRight p.1 1|) * collarRight p.1 2 = 0 := by
      intro p hy
      have hT : 2 < collarRight p.1 1 := collarRight_T_gt p.2 hy
      have habs : 2 < |collarRight p.1 1| := by
        rw [abs_of_pos (by linarith)]; linarith
      have hmax : max 0 (1 - |collarRight p.1 1|) = 0 := max_eq_left (by linarith)
      simp [hmax]
    rcases hr with rfl | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact (hzeroL p hy).symm
    · exact hzeroL p hy
    · exact (hzeroR p hy).symm
    · exact hzeroR p hy
  let f : SwitchingManifold → ℝ := Quotient.lift fPre hf_respect
  have hf_cont : Continuous f := by
    refine isOpenQuotientMap_switching.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fPre
    rw [continuous_sum_dom]
    refine ⟨continuous_const, continuous_sum_dom.mpr ⟨?_, continuous_const⟩⟩
    exact (continuous_const.max (continuous_const.sub (continuous_abs.comp (continuous_apply 1)))).mul
      (continuous_apply 2)
  have himg_comp : IsCompact (Set.range f) := isCompact_range hf_cont
  obtain ⟨M, hM⟩ := himg_comp.isBounded.subset_closedBall (0 : ℝ)
  have hmem : M + 1 ∈ Set.range f := by
    refine ⟨inclMid ![0, 0, M + 1], ?_⟩
    show max 0 (1 - |(0 : ℝ)|) * (M + 1) = M + 1
    simp
  have hle : |M + 1| ≤ M := by
    have := hM hmem
    simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using this
  linarith [le_abs_self (M + 1)]

/-! ### Part 5: Contractibility & simple connectedness (`SimplyConnectedSpace SwitchingManifold`) -/

private noncomputable def pushFloor (x w : ℝ) : ℝ :=
  (switchingDelta / 2) * max 0 (1 - |x|) * max 0 (1 - |w|)

private lemma pushFloor_nonneg (x w : ℝ) : 0 ≤ pushFloor x w := by
  unfold pushFloor switchingDelta
  have h1 : (0 : ℝ) ≤ (1 / 200) / 2 := by norm_num
  have h2 : 0 ≤ max 0 (1 - |x|) := le_max_left _ _
  have h3 : 0 ≤ max 0 (1 - |w|) := le_max_left _ _
  positivity

private lemma pushFloor_le_half_delta (x w : ℝ) : pushFloor x w ≤ switchingDelta / 2 := by
  unfold pushFloor
  have h1 : max 0 (1 - |x|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg x])
  have h2 : max 0 (1 - |w|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg w])
  have h3 : 0 ≤ max 0 (1 - |x|) := le_max_left _ _
  have h4 : 0 ≤ max 0 (1 - |w|) := le_max_left _ _
  have hd : 0 ≤ switchingDelta / 2 := by unfold switchingDelta; norm_num
  have hprod : max 0 (1 - |x|) * max 0 (1 - |w|) ≤ 1 := by nlinarith
  nlinarith

private lemma pushFloor_pos_of_box {x w : ℝ} (hx : |x| < 1) (hw : |w| < 1) :
    0 < pushFloor x w := by
  unfold pushFloor switchingDelta
  have h1 : 0 < max 0 (1 - |x|) := lt_max_of_lt_right (by linarith)
  have h2 : 0 < max 0 (1 - |w|) := lt_max_of_lt_right (by linarith)
  positivity

private noncomputable def pushY (t : I) (x y w : ℝ) : ℝ :=
  (1 - (t : ℝ)) * y + (t : ℝ) * max y (pushFloor x w)

private lemma pushY_zero (x y w : ℝ) : pushY 0 x y w = y := by
  simp [pushY]

private lemma pushY_one (x y w : ℝ) : pushY 1 x y w = max y (pushFloor x w) := by
  simp [pushY]

private lemma pushY_ge (t : I) (x y w : ℝ) : y ≤ pushY t x y w := by
  unfold pushY
  have h1 : y ≤ max y (pushFloor x w) := le_max_left _ _
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  nlinarith

private lemma pushY_mem_box (t : I) (p : SwitchingBox) :
    ![p.1 0, pushY t (p.1 0) (p.1 1) (p.1 2), p.1 2] ∈ SwitchingBoxSet := by
  refine ⟨p.2.1, ?_, p.2.2.2⟩
  rw [abs_lt]
  have hy : -switchingDelta < p.1 1 ∧ p.1 1 < switchingDelta := abs_lt.mp p.2.2.1
  have hfl : pushFloor (p.1 0) (p.1 2) ≤ switchingDelta / 2 := pushFloor_le_half_delta _ _
  have hd : 0 < switchingDelta := by unfold switchingDelta; norm_num
  have hmax : max (p.1 1) (pushFloor (p.1 0) (p.1 2)) < switchingDelta :=
    max_lt hy.2 (by linarith)
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  constructor
  · have hge := pushY_ge t (p.1 0) (p.1 1) (p.1 2)
    change -switchingDelta < pushY t (p.1 0) (p.1 1) (p.1 2)
    linarith
  · change pushY t (p.1 0) (p.1 1) (p.1 2) < switchingDelta
    unfold pushY
    have h1 : (1 - (t : ℝ)) * p.1 1 ≤ (1 - (t : ℝ)) * max (p.1 1) (pushFloor (p.1 0) (p.1 2)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    nlinarith

private noncomputable def pushArm (t : I) (p : SwitchingBox) : SwitchingBox :=
  ⟨![p.1 0, pushY t (p.1 0) (p.1 1) (p.1 2), p.1 2], pushY_mem_box t p⟩

private noncomputable def deltaLeft (t : I) (q : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * Real.log (pushY t (q 0 + q 1) (Real.exp (q 1 - q 0)) (q 2) / Real.exp (q 1 - q 0))

private noncomputable def deltaRight (t : I) (q : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * Real.log (pushY t (q 2 - q 1) (Real.exp (-q 1 - q 2)) (q 0) / Real.exp (-q 1 - q 2))

private noncomputable def pushMid (t : I) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 - deltaLeft t q,
    q 1 + deltaLeft t q - deltaRight t q,
    q 2 - deltaRight t q]

private lemma deltaLeft_eq_zero_of_T_ge (t : I) {q : Fin 3 → ℝ} (hT : -2 ≤ q 1) :
    deltaLeft t q = 0 := by
  have hle : pushFloor (q 0 + q 1) (q 2) ≤ Real.exp (q 1 - q 0) := by
    by_cases hx : |q 0 + q 1| < 1
    · have h1 : q 0 + q 1 < 1 := (abs_lt.mp hx).2
      have h2 : -5 < q 1 - q 0 := by linarith
      have hexp : switchingDelta < Real.exp (q 1 - q 0) := by
        have hlt : Real.log switchingDelta < q 1 - q 0 := lt_trans log_switchingDelta_lt h2
        have hpos : 0 < switchingDelta := by unfold switchingDelta; norm_num
        have := Real.exp_lt_exp.mpr hlt
        rwa [Real.exp_log hpos] at this
      have hfl := pushFloor_le_half_delta (q 0 + q 1) (q 2)
      have hd : 0 < switchingDelta := by unfold switchingDelta; norm_num
      linarith
    · have hmax : max 0 (1 - |q 0 + q 1|) = 0 := max_eq_left (by linarith [not_lt.mp hx])
      have hfl0 : pushFloor (q 0 + q 1) (q 2) = 0 := by simp [pushFloor, hmax]
      rw [hfl0]
      exact (Real.exp_pos _).le
  have hpush : pushY t (q 0 + q 1) (Real.exp (q 1 - q 0)) (q 2) = Real.exp (q 1 - q 0) := by
    unfold pushY
    rw [max_eq_left hle]
    ring
  unfold deltaLeft
  rw [hpush, div_self (Real.exp_pos _).ne', Real.log_one, mul_zero]

private lemma deltaRight_eq_zero_of_T_le (t : I) {q : Fin 3 → ℝ} (hT : q 1 ≤ 2) :
    deltaRight t q = 0 := by
  have hle : pushFloor (q 2 - q 1) (q 0) ≤ Real.exp (-q 1 - q 2) := by
    by_cases hx : |q 2 - q 1| < 1
    · have h1 : q 2 - q 1 < 1 := (abs_lt.mp hx).2
      have h2 : -5 < -q 1 - q 2 := by linarith
      have hexp : switchingDelta < Real.exp (-q 1 - q 2) := by
        have hlt : Real.log switchingDelta < -q 1 - q 2 := lt_trans log_switchingDelta_lt h2
        have hpos : 0 < switchingDelta := by unfold switchingDelta; norm_num
        have := Real.exp_lt_exp.mpr hlt
        rwa [Real.exp_log hpos] at this
      have hfl := pushFloor_le_half_delta (q 2 - q 1) (q 0)
      have hd : 0 < switchingDelta := by unfold switchingDelta; norm_num
      linarith
    · have hmax : max 0 (1 - |q 2 - q 1|) = 0 := max_eq_left (by linarith [not_lt.mp hx])
      have hfl0 : pushFloor (q 2 - q 1) (q 0) = 0 := by simp [pushFloor, hmax]
      rw [hfl0]
      exact (Real.exp_pos _).le
  have hpush : pushY t (q 2 - q 1) (Real.exp (-q 1 - q 2)) (q 0) = Real.exp (-q 1 - q 2) := by
    unfold pushY
    rw [max_eq_left hle]
    ring
  unfold deltaRight
  rw [hpush, div_self (Real.exp_pos _).ne', Real.log_one, mul_zero]

private lemma pushMid_collarLeft (t : I) (p : SwitchingBox) (hy : 0 < p.1 1) :
    pushMid t (collarLeft p.1) = collarLeft (pushArm t p).1 := by
  have hT : collarLeft p.1 1 < -2 := collarLeft_T_lt p.2 hy
  have hdR : deltaRight t (collarLeft p.1) = 0 := deltaRight_eq_zero_of_T_le t (by linarith)
  have hsum : collarLeft p.1 0 + collarLeft p.1 1 = p.1 0 := by simp [collarLeft]; ring
  have hdiff : collarLeft p.1 1 - collarLeft p.1 0 = Real.log (p.1 1) := by simp [collarLeft]; ring
  have hexp : Real.exp (collarLeft p.1 1 - collarLeft p.1 0) = p.1 1 := by
    rw [hdiff, Real.exp_log hy]
  have hw : collarLeft p.1 2 = p.1 2 := by simp [collarLeft]
  have hy_push : 0 < pushY t (p.1 0) (p.1 1) (p.1 2) :=
    lt_of_lt_of_le hy (pushY_ge t _ _ _)
  have hdL : deltaLeft t (collarLeft p.1) =
      (1 / 2) * (Real.log (pushY t (p.1 0) (p.1 1) (p.1 2)) - Real.log (p.1 1)) := by
    unfold deltaLeft
    rw [hsum, hexp, hw, Real.log_div hy_push.ne' hy.ne']
  ext i
  fin_cases i
  · change collarLeft p.1 0 - deltaLeft t (collarLeft p.1) = collarLeft (pushArm t p).1 0
    rw [hdL]; simp [collarLeft, pushArm]; ring
  · change collarLeft p.1 1 + deltaLeft t (collarLeft p.1) - deltaRight t (collarLeft p.1) =
      collarLeft (pushArm t p).1 1
    rw [hdL, hdR]; simp [collarLeft, pushArm]; ring
  · change collarLeft p.1 2 - deltaRight t (collarLeft p.1) = collarLeft (pushArm t p).1 2
    rw [hdR]; simp [collarLeft, pushArm]

private lemma pushMid_collarRight (t : I) (p : SwitchingBox) (hy : 0 < p.1 1) :
    pushMid t (collarRight p.1) = collarRight (pushArm t p).1 := by
  have hT : 2 < collarRight p.1 1 := collarRight_T_gt p.2 hy
  have hdL : deltaLeft t (collarRight p.1) = 0 := deltaLeft_eq_zero_of_T_ge t (by linarith)
  have hsum : collarRight p.1 2 - collarRight p.1 1 = p.1 0 := by simp [collarRight]; ring
  have hdiff : -collarRight p.1 1 - collarRight p.1 2 = Real.log (p.1 1) := by
    simp [collarRight]; ring
  have hexp : Real.exp (-collarRight p.1 1 - collarRight p.1 2) = p.1 1 := by
    rw [hdiff, Real.exp_log hy]
  have hw : collarRight p.1 0 = p.1 2 := by simp [collarRight]
  have hy_push : 0 < pushY t (p.1 0) (p.1 1) (p.1 2) :=
    lt_of_lt_of_le hy (pushY_ge t _ _ _)
  have hdR : deltaRight t (collarRight p.1) =
      (1 / 2) * (Real.log (pushY t (p.1 0) (p.1 1) (p.1 2)) - Real.log (p.1 1)) := by
    unfold deltaRight
    rw [hsum, hexp, hw, Real.log_div hy_push.ne' hy.ne']
  ext i
  fin_cases i
  · change collarRight p.1 0 - deltaLeft t (collarRight p.1) = collarRight (pushArm t p).1 0
    rw [hdL]; simp [collarRight, pushArm]
  · change collarRight p.1 1 + deltaLeft t (collarRight p.1) - deltaRight t (collarRight p.1) =
      collarRight (pushArm t p).1 1
    rw [hdL, hdR]; simp [collarRight, pushArm]; ring
  · change collarRight p.1 2 - deltaRight t (collarRight p.1) = collarRight (pushArm t p).1 2
    rw [hdR]; simp [collarRight, pushArm]; ring

private lemma continuous_pushFloor : Continuous (fun p : ℝ × ℝ => pushFloor p.1 p.2) := by
  unfold pushFloor
  exact (continuous_const.mul
    (continuous_const.max (continuous_const.sub (continuous_abs.comp continuous_fst)))).mul
    (continuous_const.max (continuous_const.sub (continuous_abs.comp continuous_snd)))

private lemma continuous_pushY : Continuous (fun z : I × (ℝ × ℝ × ℝ) =>
    pushY z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold pushY
  have hfl : Continuous (fun z : I × (ℝ × ℝ × ℝ) => pushFloor z.2.1 z.2.2.2) :=
    continuous_pushFloor.comp (Continuous.prodMk (continuous_fst.comp continuous_snd)
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have ht : Continuous (fun z : I × (ℝ × ℝ × ℝ) => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun z : I × (ℝ × ℝ × ℝ) => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  exact ((continuous_const.sub ht).mul hy).add (ht.mul (hy.max hfl))

private lemma continuous_pushArm : Continuous (fun z : I × SwitchingBox => pushArm z.1 z.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous (fun z : I × SwitchingBox => z.2.1 0)
    exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  · change Continuous (fun z : I × SwitchingBox => pushY z.1 (z.2.1 0) (z.2.1 1) (z.2.1 2))
    exact continuous_pushY.comp (Continuous.prodMk continuous_fst
      (Continuous.prodMk ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
        (Continuous.prodMk ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
          ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)))))
  · change Continuous (fun z : I × SwitchingBox => z.2.1 2)
    exact (continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)

private lemma continuous_deltaLeft : Continuous (fun z : I × (Fin 3 → ℝ) => deltaLeft z.1 z.2) := by
  unfold deltaLeft
  have hexp : Continuous (fun z : I × (Fin 3 → ℝ) => Real.exp (z.2 1 - z.2 0)) :=
    Real.continuous_exp.comp (((continuous_apply 1).comp continuous_snd).sub
      ((continuous_apply 0).comp continuous_snd))
  have hnum : Continuous (fun z : I × (Fin 3 → ℝ) =>
      pushY z.1 (z.2 0 + z.2 1) (Real.exp (z.2 1 - z.2 0)) (z.2 2)) :=
    continuous_pushY.comp (Continuous.prodMk continuous_fst
      (Continuous.prodMk (((continuous_apply 0).comp continuous_snd).add
        ((continuous_apply 1).comp continuous_snd))
        (Continuous.prodMk hexp ((continuous_apply 2).comp continuous_snd))))
  have hdiv : Continuous (fun z : I × (Fin 3 → ℝ) =>
      pushY z.1 (z.2 0 + z.2 1) (Real.exp (z.2 1 - z.2 0)) (z.2 2) / Real.exp (z.2 1 - z.2 0)) :=
    hnum.div hexp (fun z => (Real.exp_pos _).ne')
  have hne : ∀ z : I × (Fin 3 → ℝ),
      pushY z.1 (z.2 0 + z.2 1) (Real.exp (z.2 1 - z.2 0)) (z.2 2) /
        Real.exp (z.2 1 - z.2 0) ≠ 0 := by
    intro z
    have hpos : 0 < pushY z.1 (z.2 0 + z.2 1) (Real.exp (z.2 1 - z.2 0)) (z.2 2) :=
      lt_of_lt_of_le (Real.exp_pos _) (pushY_ge _ _ _ _)
    exact div_ne_zero hpos.ne' (Real.exp_pos _).ne'
  exact continuous_const.mul (hdiv.log hne)

private lemma continuous_deltaRight : Continuous (fun z : I × (Fin 3 → ℝ) => deltaRight z.1 z.2) := by
  unfold deltaRight
  have hexp : Continuous (fun z : I × (Fin 3 → ℝ) => Real.exp (-z.2 1 - z.2 2)) :=
    Real.continuous_exp.comp ((((continuous_apply 1).comp continuous_snd).neg).sub
      ((continuous_apply 2).comp continuous_snd))
  have hnum : Continuous (fun z : I × (Fin 3 → ℝ) =>
      pushY z.1 (z.2 2 - z.2 1) (Real.exp (-z.2 1 - z.2 2)) (z.2 0)) :=
    continuous_pushY.comp (Continuous.prodMk continuous_fst
      (Continuous.prodMk (((continuous_apply 2).comp continuous_snd).sub
        ((continuous_apply 1).comp continuous_snd))
        (Continuous.prodMk hexp ((continuous_apply 0).comp continuous_snd))))
  have hdiv : Continuous (fun z : I × (Fin 3 → ℝ) =>
      pushY z.1 (z.2 2 - z.2 1) (Real.exp (-z.2 1 - z.2 2)) (z.2 0) / Real.exp (-z.2 1 - z.2 2)) :=
    hnum.div hexp (fun z => (Real.exp_pos _).ne')
  have hne : ∀ z : I × (Fin 3 → ℝ),
      pushY z.1 (z.2 2 - z.2 1) (Real.exp (-z.2 1 - z.2 2)) (z.2 0) /
        Real.exp (-z.2 1 - z.2 2) ≠ 0 := by
    intro z
    have hpos : 0 < pushY z.1 (z.2 2 - z.2 1) (Real.exp (-z.2 1 - z.2 2)) (z.2 0) :=
      lt_of_lt_of_le (Real.exp_pos _) (pushY_ge _ _ _ _)
    exact div_ne_zero hpos.ne' (Real.exp_pos _).ne'
  exact continuous_const.mul (hdiv.log hne)

private lemma continuous_pushMid : Continuous (fun z : I × (Fin 3 → ℝ) => pushMid z.1 z.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_snd).sub continuous_deltaLeft
  · exact (((continuous_apply 1).comp continuous_snd).add continuous_deltaLeft).sub
      continuous_deltaRight
  · exact ((continuous_apply 2).comp continuous_snd).sub continuous_deltaRight

lemma simplyConnectedSpace_switchingManifold : SimplyConnectedSpace SwitchingManifold := by
  -- Step 1: Retraction r : SwitchingManifold → ℝ³
  let rPre : SwitchingPreSpace → (Fin 3 → ℝ) := fun a =>
    match a with
    | Sum.inl p => collarLeft (pushArm 1 p).1
    | Sum.inr (Sum.inl q) => pushMid 1 q
    | Sum.inr (Sum.inr p) => collarRight (pushArm 1 p).1
  have hr_respect : ∀ a b, switchingSetoid.r a b → rPre a = rPre b := by
    intro a b h
    have hr := switchingSetoid_iff_rel.mp h
    rcases hr with rfl | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact (pushMid_collarLeft 1 p hy).symm
    · exact pushMid_collarLeft 1 p hy
    · exact (pushMid_collarRight 1 p hy).symm
    · exact pushMid_collarRight 1 p hy
  let rFun : SwitchingManifold → (Fin 3 → ℝ) := Quotient.lift rPre hr_respect
  have hr_cont : Continuous rFun := by
    refine isOpenQuotientMap_switching.isQuotientMap.continuous_iff.mpr ?_
    change Continuous rPre
    rw [continuous_sum_dom]
    refine ⟨?_, continuous_sum_dom.mpr ⟨?_, ?_⟩⟩
    · have harm : Continuous (fun p : SwitchingBox => (pushArm 1 p).1) :=
        continuous_subtype_val.comp (continuous_pushArm.comp (Continuous.prodMk continuous_const continuous_id))
      exact continuousOn_collarLeft.comp_continuous harm fun p => by
        show 0 < pushY 1 (p.1 0) (p.1 1) (p.1 2)
        rw [pushY_one]
        exact lt_max_of_lt_right (pushFloor_pos_of_box p.2.1 p.2.2.2)
    · exact continuous_pushMid.comp (Continuous.prodMk continuous_const continuous_id)
    · have harm : Continuous (fun p : SwitchingBox => (pushArm 1 p).1) :=
        continuous_subtype_val.comp (continuous_pushArm.comp (Continuous.prodMk continuous_const continuous_id))
      exact continuousOn_collarRight.comp_continuous harm fun p => by
        show 0 < pushY 1 (p.1 0) (p.1 1) (p.1 2)
        rw [pushY_one]
        exact lt_max_of_lt_right (pushFloor_pos_of_box p.2.1 p.2.2.2)
  let rCM : C(SwitchingManifold, Fin 3 → ℝ) := ⟨rFun, hr_cont⟩
  let inclMidCM : C(Fin 3 → ℝ, SwitchingManifold) := ⟨inclMid, isOpenEmbedding_inclMid.continuous⟩
  -- Step 2: Homotopy H1 from id to inclMid ∘ r
  let H1Pre (t : I) : SwitchingPreSpace → SwitchingManifold := fun a =>
    match a with
    | Sum.inl p => inclLeft (pushArm t p)
    | Sum.inr (Sum.inl q) => inclMid (pushMid t q)
    | Sum.inr (Sum.inr p) => inclRight (pushArm t p)
  have hH1_respect (t : I) : ∀ a b, switchingSetoid.r a b → H1Pre t a = H1Pre t b := by
    intro a b h
    have hr := switchingSetoid_iff_rel.mp h
    rcases hr with rfl | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨p, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · dsimp only [H1Pre]
      rw [pushMid_collarLeft t p hy, inclLeft_eq_inclMid_iff]
      exact ⟨lt_of_lt_of_le hy (pushY_ge t _ _ _), rfl⟩
    · dsimp only [H1Pre]
      rw [pushMid_collarLeft t p hy]
      exact ((inclLeft_eq_inclMid_iff (pushArm t p) _).mpr
        ⟨lt_of_lt_of_le hy (pushY_ge t _ _ _), rfl⟩).symm
    · dsimp only [H1Pre]
      rw [pushMid_collarRight t p hy, inclRight_eq_inclMid_iff]
      exact ⟨lt_of_lt_of_le hy (pushY_ge t _ _ _), rfl⟩
    · dsimp only [H1Pre]
      rw [pushMid_collarRight t p hy]
      exact ((inclRight_eq_inclMid_iff (pushArm t p) _).mpr
        ⟨lt_of_lt_of_le hy (pushY_ge t _ _ _), rfl⟩).symm
  let H1Fun : I × SwitchingManifold → SwitchingManifold :=
    fun z => Quotient.lift (H1Pre z.1) (hH1_respect z.1) z.2
  have hH1_cont : Continuous H1Fun := by
    have hprod := IsOpenQuotientMap.prodMap (f := (id : I → I))
      (g := (Quotient.mk switchingSetoid : SwitchingPreSpace → SwitchingManifold))
      IsOpenQuotientMap.id isOpenQuotientMap_switching
    refine hprod.isQuotientMap.continuous_iff.mpr ?_
    change Continuous (fun z : I × SwitchingPreSpace => H1Pre z.1 z.2)
    have hequiv : Continuous (fun z : (I × SwitchingBox) ⊕ (I × ((Fin 3 → ℝ) ⊕ SwitchingBox)) =>
        match z with
        | Sum.inl ⟨t, p⟩ => inclLeft (pushArm t p)
        | Sum.inr ⟨t, Sum.inl q⟩ => inclMid (pushMid t q)
        | Sum.inr ⟨t, Sum.inr p⟩ => inclRight (pushArm t p)) := by
      rw [continuous_sum_dom]
      refine ⟨isOpenEmbedding_inclLeft.continuous.comp continuous_pushArm, ?_⟩
      have he2 : Continuous (fun z : (I × (Fin 3 → ℝ)) ⊕ (I × SwitchingBox) =>
            match z with
            | Sum.inl ⟨t, q⟩ => inclMid (pushMid t q)
            | Sum.inr ⟨t, p⟩ => inclRight (pushArm t p)) :=
          continuous_sum_dom.mpr
            ⟨isOpenEmbedding_inclMid.continuous.comp continuous_pushMid,
             isOpenEmbedding_inclRight.continuous.comp continuous_pushArm⟩
      convert he2.comp (Homeomorph.prodSumDistrib :
        I × ((Fin 3 → ℝ) ⊕ SwitchingBox) ≃ₜ (I × (Fin 3 → ℝ)) ⊕ (I × SwitchingBox)).continuous using 1
      funext ⟨t, a⟩; rcases a with q | p <;> rfl
    convert hequiv.comp (Homeomorph.prodSumDistrib :
      I × SwitchingPreSpace ≃ₜ (I × SwitchingBox) ⊕ (I × ((Fin 3 → ℝ) ⊕ SwitchingBox))).continuous using 1
    funext ⟨t, a⟩; rcases a with p | q | p <;> rfl
  let H1 : ContinuousMap.Homotopy (ContinuousMap.id SwitchingManifold) (inclMidCM.comp rCM) :=
    { toFun := H1Fun
      continuous_toFun := hH1_cont
      map_zero_left := fun x => by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        rcases a with p | q | p
        · change inclLeft (pushArm 0 p) = inclLeft p
          congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [pushArm, pushY_zero]
        · change inclMid (pushMid 0 q) = inclMid q
          congr 1; ext i
          have hL : deltaLeft 0 q = 0 := by
            unfold deltaLeft; rw [pushY_zero, div_self (Real.exp_pos _).ne', Real.log_one, mul_zero]
          have hR : deltaRight 0 q = 0 := by
            unfold deltaRight; rw [pushY_zero, div_self (Real.exp_pos _).ne', Real.log_one, mul_zero]
          fin_cases i <;> simp [pushMid, hL, hR]
        · change inclRight (pushArm 0 p) = inclRight p
          congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [pushArm, pushY_zero]
      map_one_left := fun x => by
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        rcases a with p | q | p
        · change inclLeft (pushArm 1 p) = inclMid (collarLeft (pushArm 1 p).1)
          rw [inclLeft_eq_inclMid_iff]
          refine ⟨?_, rfl⟩
          show 0 < pushY 1 (p.1 0) (p.1 1) (p.1 2)
          rw [pushY_one]
          exact lt_max_of_lt_right (pushFloor_pos_of_box p.2.1 p.2.2.2)
        · rfl
        · change inclRight (pushArm 1 p) = inclMid (collarRight (pushArm 1 p).1)
          rw [inclRight_eq_inclMid_iff]
          refine ⟨?_, rfl⟩
          show 0 < pushY 1 (p.1 0) (p.1 1) (p.1 2)
          rw [pushY_one]
          exact lt_max_of_lt_right (pushFloor_pos_of_box p.2.1 p.2.2.2) }
  -- Step 3: Homotopy H2 from inclMid ∘ r to const (inclMid 0)
  let H2 : ContinuousMap.Homotopy (inclMidCM.comp rCM) (ContinuousMap.const _ (inclMid 0)) :=
    { toFun := fun z => inclMid ((1 - (z.1 : ℝ)) • rFun z.2)
      continuous_toFun :=
        isOpenEmbedding_inclMid.continuous.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (hr_cont.comp continuous_snd))
      map_zero_left := fun x => by simp [inclMidCM, rCM]
      map_one_left := fun x => by simp }
  have hnull : (ContinuousMap.id SwitchingManifold).Nullhomotopic :=
    ⟨inclMid 0, ContinuousMap.Homotopic.trans ⟨H1⟩ ⟨H2⟩⟩
  have : ContractibleSpace SwitchingManifold :=
    (contractible_iff_id_nullhomotopic SwitchingManifold).mpr hnull
  exact SimplyConnectedSpace.ofContractible SwitchingManifold

theorem prop_1_3_manifold_topology :
    T2Space SwitchingManifold ∧
    ¬ CompactSpace SwitchingManifold ∧
    SimplyConnectedSpace SwitchingManifold :=
  ⟨t2Space_switchingManifold, not_compactSpace_switchingManifold,
    simplyConnectedSpace_switchingManifold⟩

end BurnsMatveev.Proofs
