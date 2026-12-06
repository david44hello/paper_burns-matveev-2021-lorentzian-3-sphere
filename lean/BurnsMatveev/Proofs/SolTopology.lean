module

/-
Compact fundamental domains and properness of the explicit Sol deck actions.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.Prop14Sol
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

public section
namespace BurnsMatveev.Proofs

open Set
private abbrev U := ℝ × (Fin 2 → ℝ)
private abbrev Z2 := Fin 2 → ℤ
private abbrev P := Equiv.Perm U
private noncomputable def r : P := solS1Lift * solS0Lift

private theorem cont_deck {g : P} (hg : g ∈ SolPi1) : Continuous (g : U → U) ∧
    Continuous (g.symm : U → U) := by
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨continuous_id,continuous_id⟩
  | mul x y hx hy ix iy => exact ⟨ix.1.comp iy.1,iy.2.comp ix.2⟩
  | inv x hx ix => exact ⟨ix.2,ix.1⟩
  | mem g hg =>
    rcases hg with hg | ⟨m,rfl⟩
    · rcases hg with h | h
      · subst g; constructor <;> unfold solS0Lift <;> dsimp <;> fun_prop
      · have h' : g = solS1Lift := h
        subst g; constructor <;> unfold solS1Lift <;> dsimp <;> fun_prop
    · constructor <;> unfold solShift <;> dsimp <;> fun_prop

private theorem quotient_compact (G : Subgroup P) (hr : r ∈ G) (hs : ∀ m : Z2, solShift m ∈ G) :
    CompactSpace (Quotient (MulAction.orbitRel G U)) := by
  let K : Set U := Icc (0,0) (2,1)
  let π := Quotient.mk (MulAction.orbitRel G U)
  have hK : IsCompact K := isCompact_Icc
  have hπ : Continuous π := continuous_quotient_mk'
  have covers : π '' K = univ := by
    apply eq_univ_of_forall
    rintro ⟨p⟩
    let n : ℤ := -⌊p.1/2⌋
    let p' : U := (r^n) p
    let m : Z2 := fun i => -⌊p'.2 i⌋
    let q := solShift m p'
    refine ⟨q, ?_, ?_⟩
    · have ht : p'.1 = p.1+2*(n:ℝ) := sol_rot_time _ _
      have hleft := Int.floor_le (p.1/2)
      have hright := Int.lt_floor_add_one (p.1/2)
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · change 0 ≤ p'.1; rw [ht]; dsimp [n]; push_cast; linarith
      · intro i
        change 0 ≤ p'.2 i + (-(⌊p'.2 i⌋ : ℤ) : ℤ)
        push_cast; linarith [Int.floor_le (p'.2 i)]
      · change p'.1 ≤ 2; rw [ht]; dsimp [n]; push_cast; linarith
      · intro i
        change p'.2 i + (-(⌊p'.2 i⌋ : ℤ) : ℤ) ≤ 1
        push_cast; linarith [Int.lt_floor_add_one (p'.2 i)]
    · apply Quotient.sound
      exact ⟨⟨solShift m * r^n, G.mul_mem (hs _) (G.zpow_mem hr _)⟩,rfl⟩
  exact isCompact_univ_iff.mp (covers ▸ hK.image hπ)

private theorem r_mem_index : r ∈ SolIndexTwoPi1 :=
  Subgroup.subset_closure (Or.inl rfl)
private theorem shifts_index (m : Z2) : solShift m ∈ SolIndexTwoPi1 :=
  Subgroup.subset_closure (Or.inr ⟨m,rfl⟩)

theorem sol_compact : CompactSpace SolSemiBundle :=
  quotient_compact SolPi1 (sol_index_le r_mem_index) (fun m => sol_index_le (shifts_index m))

theorem sol_index_compact : CompactSpace SolIndexTwoBundle :=
  quotient_compact SolIndexTwoPi1 r_mem_index shifts_index

theorem sol_infinite : Infinite SolPi1 := by
  let f (k : ℤ) : SolPi1 := ⟨solShift ![k,0], sol_index_le (shifts_index _)⟩
  apply Infinite.of_injective f
  intro m n h
  have h' := congrArg (fun g : SolPi1 => ((g : P) (0,0)).2 0) h
  simpa [f,solShift] using h'

private theorem coord_bound {K : Set U} (hK : IsCompact K) (F : U → ℝ) (hF : Continuous F) :
    ∃ N : ℕ, ∀ p ∈ K, |F p| ≤ (N:ℝ) := by
  obtain ⟨B,hB⟩ := hK.bddAbove_image hF.abs.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_ge B
  exact ⟨N,fun p hp => (hB (mem_image_of_mem _ hp)).trans hN⟩

private theorem shifted_finite {K L : Set U} (hK : IsCompact K) (hL : IsCompact L)
    (h : P) (hc : Continuous (h : U → U)) :
    Set.Finite { g : P | ∃ m : Z2, g = solShift m * h ∧ ∃ p ∈ K, g p ∈ L } := by
  choose B hB using fun i : Fin 2 => coord_bound hL (fun p => p.2 i) (by fun_prop)
  choose A hA using fun i : Fin 2 => coord_bound hK (fun p => (h p).2 i) (by fun_prop)
  let N : Z2 := fun i => (B i : ℤ) + A i
  have fin := ((Set.finite_Icc (-(N 0)) (N 0)).prod (Set.finite_Icc (-(N 1)) (N 1))).image
    (fun m : ℤ × ℤ => solShift ![m.1,m.2] * h)
  apply fin.subset
  rintro g ⟨m,rfl,p,hp,hq⟩
  have bound (i : Fin 2) : m i ∈ Set.Icc (-(N i)) (N i) := by
    have hb := abs_le.mp (hB i _ hq)
    change -(B i : ℝ) ≤ (h p).2 i + (m i:ℝ) ∧ (h p).2 i + (m i:ℝ) ≤ (B i:ℝ) at hb
    have ha := abs_le.mp (hA i p hp)
    constructor
    · exact_mod_cast (show -((B i : ℝ)+A i) ≤ (m i:ℝ) by linarith [hb.1,ha.2])
    · exact_mod_cast (show (m i:ℝ) ≤ (B i : ℝ)+A i by linarith [hb.2,ha.1])
  refine ⟨(m 0,m 1),⟨bound 0,bound 1⟩,?_⟩
  have hm : ![m 0,m 1] = m := by ext i; fin_cases i <;> rfl
  simp only [hm]

private theorem properDeck (G : Subgroup P) (hle : G ≤ SolPi1) : ProperlyDiscontinuousSMul G U := by
  constructor
  intro K L hK hL
  obtain ⟨N,hN⟩ := coord_bound hK Prod.fst continuous_fst
  obtain ⟨M,hM⟩ := coord_bound hL Prod.fst continuous_fst
  let S : Set ℤ := Icc (-((N:ℤ)+M)) ((N:ℤ)+M)
  let A (h : P) : Set P := {g | ∃ m : Z2, g = solShift m*h ∧ ∃ p ∈ K, g p ∈ L}
  have hcR (n : ℤ) := (cont_deck (sol_index_le (SolIndexTwoPi1.zpow_mem r_mem_index n))).1
  have hc0 : Continuous (solS0Lift : U → U) := (cont_deck (Subgroup.subset_closure (by simp))).1
  have hf (n : ℤ) : (A (r^n) ∪ A (r^n*solS0Lift)).Finite :=
    (shifted_finite hK hL _ (hcR n)).union (shifted_finite hK hL _ ((hcR n).comp hc0))
  have hfU := (Set.finite_Icc _ _ : S.Finite).biUnion (fun n _ => hf n)
  apply (hfU.preimage (f := fun g : G => (g:P)) Subtype.val_injective.injOn).subset
  rintro g ⟨q,⟨p,hp,rfl⟩,hq⟩
  obtain ⟨n,m,hm|hm⟩ := sol_deck_normal_form _ (hle g.property)
  all_goals
    apply Set.mem_iUnion₂.mpr
    refine ⟨n,?_,?_⟩
  · have ht : (((g:P) p).1) = p.1 + 2*(n:ℝ) := by
      rw [hm]; exact sol_rot_time _ _
    have hn := abs_le.mp (hN _ hp)
    have hq' := abs_le.mp (hM _ hq)
    change -(M:ℝ) ≤ ((g:P) p).1 ∧ ((g:P) p).1 ≤ M at hq'
    rw [ht] at hq'
    constructor
    · exact_mod_cast (show -((N:ℝ)+M) ≤ (n:ℝ) by linarith [hn.2,hq'.1,N.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)])
    · exact_mod_cast (show (n:ℝ) ≤ (N:ℝ)+M by linarith [hn.1,hq'.2,N.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)])
  · exact Or.inl ⟨m,hm,p,hp,hq⟩
  · have ht : (((g:P) p).1) = -p.1 + 2*(n:ℝ) := by
      rw [hm]; exact sol_rot_time n (solS0Lift p)
    have hn := abs_le.mp (hN _ hp)
    have hq' := abs_le.mp (hM _ hq)
    change -(M:ℝ) ≤ ((g:P) p).1 ∧ ((g:P) p).1 ≤ M at hq'
    rw [ht] at hq'
    constructor
    · exact_mod_cast (show -((N:ℝ)+M) ≤ (n:ℝ) by linarith [hn.1,hq'.1,N.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)])
    · exact_mod_cast (show (n:ℝ) ≤ (N:ℝ)+M by linarith [hn.2,hq'.2,N.cast_nonneg (α := ℝ), M.cast_nonneg (α := ℝ)])
  · exact Or.inr ⟨m,hm,p,hp,hq⟩

private theorem quotient_geometry (G : Subgroup P) (hle : G ≤ SolPi1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G U)) G ∧
      T2Space (Quotient (MulAction.orbitRel G U)) := by
  let _ : ContinuousConstSMul G U := ⟨fun g => (cont_deck (hle g.property)).1⟩
  let _ := properDeck G hle
  have free := prop_1_4_sol_matrices.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let _ : IsCancelSMul G U := isCancelSMul_iff_eq_one_of_smul_eq.mpr (by
    intro g p hp
    by_contra hg
    exact free g (hle g.property) (fun h => hg (Subtype.ext h)) p hp)
  constructor
  · exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  · let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let _ : ProperSMul G U := properlyDiscontinuousSMul_iff_properSMul.mp inferInstance
    infer_instance

theorem sol_cover_and_hausdorff :
    IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧ T2Space SolSemiBundle :=
  quotient_geometry SolPi1 le_rfl

theorem sol_index_cover_and_hausdorff :
    IsQuotientCoveringMap (Quotient.mk solIndexTwoSetoid) SolIndexTwoPi1 ∧ T2Space SolIndexTwoBundle :=
  quotient_geometry SolIndexTwoPi1 sol_index_le

end BurnsMatveev.Proofs
