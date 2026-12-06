module

/-
Topology of the Sol semi-bundle and the complete flat pair on its torus double cover.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.SolCyclic
public import BurnsMatveev.Proofs.SolTopology
public import BurnsMatveev.Proofs.SolDescent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

public section
namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff
private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

theorem prop_1_4_sol_topology_and_cohomology :
    IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
    SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧ CompactSpace SolSemiBundle ∧ T2Space SolSemiBundle ∧
    Infinite SolPi1 ∧
    (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a*b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
    (¬ ∃ H : Subgroup SolIndexTwoPi1, H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) :=
  ⟨sol_cover_and_hausdorff.1,inferInstance,sol_compact,sol_cover_and_hausdorff.2,sol_infinite,
    sol_deck_hom_zero,sol_no_normal_cyclic⟩

private theorem flatLor (c : ℝ) (hc : 0 < c) :
    IsLorentzian3 (Matrix.diagonal ![c,-1,2]) := by
  let P : M := !![0,(Real.sqrt c)⁻¹,0;1,0,0;0,0,(Real.sqrt 2)⁻¹]
  refine ⟨Matrix.isSymm_diagonal _,P,?_,?_⟩
  · simp [P, Matrix.det_fin_three, (Real.sqrt_pos.mpr hc).ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal,lorentzDiag3] <;>
      field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'] <;>
      nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem constant_gamma (G : M) (p : V) (k i j : Fin 3) :
    christoffel3 (fun _ => G) p k i j = 0 := by
  simp [christoffel3,partialDeriv3]

private theorem flat_complete (G : M) : IsGeodesicallyCompleteCoords (fun _ => G) := by
  intro p v
  let γ (s : ℝ) : V := fun i => p i + v i*s
  have h (i : Fin 3) : deriv (fun s => γ s i) = fun _ => v i := by
    funext s
    simp [γ]
  refine ⟨γ,⟨?_,?_⟩,?_,?_⟩
  · apply ContDiff.contDiffOn
    dsimp [γ]
    fun_prop
  · intro s _ k
    simp only [h, constant_gamma,zero_mul,Finset.sum_const_zero,add_zero,deriv_const']
  · ext i; simp [γ]
  · intro i; rw [h]

theorem rem_7_1_flat_sol :
    IsQuotientCoveringMap (Quotient.mk solIndexTwoSetoid) SolIndexTwoPi1 ∧
    CompactSpace SolIndexTwoBundle ∧ T2Space SolIndexTwoBundle ∧
    (¬ ∃ H : Subgroup SolIndexTwoPi1, H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (flatSolG x) ∧ IsLorentzian3 (flatSolGbar x)) ∧
    (∀ γ ∈ SolIndexTwoPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧ Jᵀ * flatSolG (solDeckCoords γ x) * J = flatSolG x ∧
      Jᵀ * flatSolGbar (solDeckCoords γ x) * J = flatSolGbar x) ∧
    (¬ ∃ c : ℝ, ∀ x : Fin 3 → ℝ, flatSolGbar x = c • flatSolG x) ∧
    IsAffinelyEquivCoords flatSolG flatSolGbar Set.univ ∧
    IsGeodesicallyCompleteCoords flatSolG ∧ IsGeodesicallyCompleteCoords flatSolGbar := by
  refine ⟨sol_index_cover_and_hausdorff.1,sol_index_compact,sol_index_cover_and_hausdorff.2,
    sol_no_normal_cyclic,fun _ => ⟨flatLor 1 (by norm_num),flatLor 2 (by norm_num)⟩,?_,?_,?_,
    flat_complete _,flat_complete _⟩
  · intro g hg p
    obtain ⟨hd,_,_,h1,h2,_⟩ := sol_full_invariance g (sol_index_le hg) p
    exact ⟨hd,h1,h2⟩
  · rintro ⟨c,hc⟩
    have h0 := congrArg (fun A : M => A 0 0) (hc 0)
    have h1 := congrArg (fun A : M => A 1 1) (hc 0)
    simp [flatSolG,flatSolGbar] at h0 h1
    linarith
  · intro p _ k i j
    exact (constant_gamma _ p k i j).trans (constant_gamma _ p k i j).symm

end BurnsMatveev.Proofs
