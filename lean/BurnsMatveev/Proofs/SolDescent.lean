module

/-
Descent of the warped and flat Lorentzian pairs through the Sol deck action.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.Prop14Sol
public import BurnsMatveev.Proofs.WarpedMetrics
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

public section
namespace BurnsMatveev.Proofs

open scoped Matrix ContDiff
private abbrev U := ℝ × (Fin 2 → ℝ)
private abbrev P := Equiv.Perm U
private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private def future (v : V) := v 0 = 0 ∧ solFutureCone ![v 1,v 2]
private def preserves (g : P) (J : M) (G : V → M) :=
  ∀ p, Jᵀ * G (solDeckCoords g p) * J = G p
private def good (g : P) : Prop :=
  ∃ (J : M) (t : V), (∀ x, solDeckCoords g x = J.mulVec x + t) ∧
    J.det = 1 ∧ (∀ v, future v → future (J.mulVec v)) ∧
    preserves g J solG ∧ preserves g J solGbar ∧ preserves g J flatSolG ∧ preserves g J flatSolGbar

private theorem coords_mul (g h : P) (x : V) :
    solDeckCoords (g*h) x = solDeckCoords g (solDeckCoords h x) := by
  have inv (q : U) : solUncoord (solCoord q) = q := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  simp [solDeckCoords, Equiv.Perm.mul_apply,inv]

private theorem good_mul {g h : P} (hg : good g) (hh : good h) : good (g*h) := by
  obtain ⟨J,u,hJ,dJ,fJ,g1,g2,g3,g4⟩ := hg
  obtain ⟨K,v,hK,dK,fK,k1,k2,k3,k4⟩ := hh
  have prop (G : V → M) (hg : preserves g J G) (hh : preserves h K G) : preserves (g*h) (J*K) G := by
    intro x
    rw [coords_mul]
    calc
      _ = Kᵀ * (Jᵀ*G (solDeckCoords g (solDeckCoords h x))*J) * K := by
        simp [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hg,hh]
  refine ⟨J*K,J.mulVec v + u,?_, by rw [Matrix.det_mul,dJ,dK,mul_one], ?_,
    prop _ g1 k1,prop _ g2 k2,prop _ g3 k3,prop _ g4 k4⟩
  · intro x
    rw [coords_mul,hJ,hK,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]
  · intro x hx
    rw [← Matrix.mulVec_mulVec]
    exact fJ _ (fK _ hx)

private theorem shift_good (m : Fin 2 → ℤ) : good (solShift m) := by
  refine ⟨1,![0,m 0,m 1],?_,Matrix.det_one,?_,?_,?_,?_,?_⟩
  · intro x
    ext i; fin_cases i <;> simp [solDeckCoords,solCoord,solUncoord,solShift]
  · simp
  all_goals intro p; simp [solDeckCoords,solCoord,solUncoord,solShift,solG,solGbar,flatSolG,flatSolGbar]

private theorem lambda_refl (t : ℝ) : solLambda (-t) = solLambda t ∧ solLambda (2-t) = solLambda t := by
  simp only [solLambda,mul_neg,Real.cos_neg, mul_sub]
  rw [mul_comm Real.pi 2,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
  simp

private theorem reflection_good :
    good solS0Lift ∧ good solS1Lift := by
  let J0 : M := !![-1,0,0;0,1,0;0,0,-1]
  let J1 : M := !![-1,0,0;0,17,-24;0,12,-17]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hf0,hf1,_,_⟩ := prop_1_4_sol_matrices
  have coords0 (p : V) : solDeckCoords solS0Lift p = ![-p 0, p 1+1/2,-p 2] := by
    ext i; fin_cases i <;> simp [solDeckCoords,solCoord,solUncoord,solS0Lift,solB0,solV0,
      matIntToReal,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have coords1 (p : V) : solDeckCoords solS1Lift p =
      ![2-p 0,17*p 1-24*p 2+3/2,12*p 1-17*p 2+1] := by
    ext i; fin_cases i <;> simp [solDeckCoords,solCoord,solUncoord,solS1Lift,solB1,solV1,
      matIntToReal,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  constructor
  · refine ⟨J0,![0,1/2,0],?_,by norm_num [J0,Matrix.det_fin_three],?_,?_,?_,?_,?_⟩
    · intro p; rw [coords0]; ext i; fin_cases i <;> simp [J0,dotProduct,Fin.sum_univ_three]
    · rintro p ⟨hp,hc⟩
      obtain hc' := hf0 _ hc
      constructor
      · simp [J0,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hp]
      · convert hc' using 1
        ext i; fin_cases i <;> simp [J0,solB0,matIntToReal,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two]
    all_goals
      intro p; rw [coords0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [J0,solG,solGbar,flatSolG,flatSolGbar,solBfn,solAfn,(lambda_refl _).1,
          Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]
  · refine ⟨J1,![2,3/2,1],?_,by norm_num [J1,Matrix.det_fin_three],?_,?_,?_,?_,?_⟩
    · intro p; rw [coords1]; ext i; fin_cases i <;> simp [J1,dotProduct,Fin.sum_univ_three] <;> ring
    · rintro p ⟨hp,hc⟩
      obtain hc' := hf1 _ hc
      constructor
      · simp [J1,Matrix.mulVec,dotProduct,Fin.sum_univ_three,hp]
      · convert hc' using 1
        ext i; fin_cases i <;> simp [J1,solB1,matIntToReal,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two]
    all_goals
      intro p; rw [coords1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [J1,solG,solGbar,flatSolG,flatSolGbar,solBfn,solAfn,(lambda_refl _).2,
          Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal] <;> ring

private theorem good_all {g : P} (hg : g ∈ SolPi1) : good g := by
  have sq : solS0Lift*solS0Lift = solShift ![1,0] ∧ solS1Lift*solS1Lift = solShift ![3,2] := by
    constructor <;> apply Equiv.ext <;> intro p <;> apply Prod.ext
    all_goals first
      | solve | simp [Equiv.Perm.mul_apply, solS0Lift, solS1Lift, solShift]
      | (funext i; fin_cases i <;> simp [Equiv.Perm.mul_apply,solS0Lift,solS1Lift,solB0,solB1,
           solShift,solV0,solV1,matIntToReal,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring)
  have si (m : Fin 2 → ℤ) : (solShift m)⁻¹ = solShift (-m) := by
    ext p : 1
    apply Prod.ext; · rfl
    funext i; simp [solShift,sub_eq_add_neg]
  have gi (g : P) (m : Fin 2 → ℤ) (hs : g*g=solShift m) (hg : good g) : good g⁻¹ := by
    have hh : g⁻¹ = (solShift m)⁻¹ * g := by rw [← hs]; group
    rw [hh,si]; exact good_mul (shift_good _) hg
  have gen (x : P) (h : x ∈ ({solS0Lift,solS1Lift} ∪ Set.range solShift : Set P)) : good x ∧ good x⁻¹ := by
    rcases h with (h|h) | ⟨m,rfl⟩
    · subst x; exact ⟨reflection_good.1,gi _ _ sq.1 reflection_good.1⟩
    · have h' : x = solS1Lift := h; subst x; exact ⟨reflection_good.2,gi _ _ sq.2 reflection_good.2⟩
    · exact ⟨shift_good _,si m ▸ shift_good (-m)⟩
  induction hg using Subgroup.closure_induction_left with
  | one =>
    have hz : solShift 0 = 1 := by
      ext p : 1; apply Prod.ext; · rfl
      funext i; simp [solShift]
    exact hz ▸ shift_good 0
  | mul_left x hx y hy ih => exact good_mul (gen x hx).1 ih
  | inv_mul_cancel x hx y hy ih => exact good_mul (gen x hx).2 ih


private theorem affine_jac (g : P) (J : M) (t : V)
    (h : ∀ x, solDeckCoords g x = J.mulVec x + t) (p : V) : solDeckJac g p = J := by
  have fd (i : Fin 3) : fderiv ℝ (fun q : V => q i) p = ContinuousLinearMap.proj i :=
    (hasFDerivAt_apply i p).fderiv
  ext i j
  fin_cases j <;>
    simp (disch := fun_prop) [solDeckJac,partialDeriv3,h,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      fderiv_fun_add,fderiv_fun_mul,fd,Pi.single_apply]

theorem sol_full_invariance (γ : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (hγ : γ ∈ SolPi1) (p : Fin 3 → ℝ) :
    let J := solDeckJac γ p
    J.det = 1 ∧
    Jᵀ * solG (solDeckCoords γ p) * J = solG p ∧
    Jᵀ * solGbar (solDeckCoords γ p) * J = solGbar p ∧
    Jᵀ * flatSolG (solDeckCoords γ p) * J = flatSolG p ∧
    Jᵀ * flatSolGbar (solDeckCoords γ p) * J = flatSolGbar p ∧
    (∀ v : Fin 2 → ℝ, solFutureCone v →
      solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1,J 2 1 * v 0 + J 2 2 * v 1]) := by
  obtain ⟨J,t,h,hd,hf,hg,hb,hg',hb'⟩ := good_all hγ
  dsimp only
  rw [affine_jac γ J t h]
  refine ⟨hd,hg p,hb p,hg' p,hb' p,?_⟩
  intro v hv
  have hfv : future ![0,v 0,v 1] := ⟨rfl,by
    have he : ![v 0,v 1] = v := by ext i; fin_cases i <;> rfl
    simpa [he] using hv⟩
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three] using (hf _ hfv).2

theorem prop_1_4_sol_projective_nonaffine :
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solG x i j)) ∧
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solGbar x i j)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (solG x) ∧ IsLorentzian3 (solGbar x)) ∧
    (∀ x : Fin 3 → ℝ, benentiTensor (solG x) (solGbar x) = solL x) ∧
    IsProjectivelyEquivCoords solG solGbar Set.univ ∧ ¬ IsAffinelyEquivCoords solG solGbar Set.univ ∧
    (∀ γ ∈ SolPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧ Jᵀ * solG (solDeckCoords γ x) * J = solG x ∧
        Jᵀ * solGbar (solDeckCoords γ x) * J = solGbar x ∧
        (∀ v : Fin 2 → ℝ, solFutureCone v →
          solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1,J 2 1 * v 0 + J 2 2 * v 1])) := by
  refine ⟨sol_metric_smooth.1,sol_metric_smooth.2,sol_metrics_lorentz,sol_benenti,
    sol_projective_calculation.1,sol_projective_calculation.2,?_⟩
  intro g hg p
  obtain ⟨hd,h1,h2,_,_,hf⟩ := sol_full_invariance g hg p
  exact ⟨hd,h1,h2,hf⟩

end BurnsMatveev.Proofs
