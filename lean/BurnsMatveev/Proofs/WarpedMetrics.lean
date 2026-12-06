module

/-
Projective changes of a time-dependent multiple of a constant two-dimensional metric.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.SolCounterexample
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped ContDiff Matrix
private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private def wmetric (e u v w : ℝ) (b : ℝ → ℝ) (p : V) : M :=
  let t := b (p 0)
  !![e*t^2,0,0;0,t*u,t*v;0,t*v,t*w]

private noncomputable def wi (e u v w t : ℝ) : M :=
  !![1/(e*t^2),0,0; 0,w/(t*(u*w-v^2)),-v/(t*(u*w-v^2));
    0,-v/(t*(u*w-v^2)),u/(t*(u*w-v^2))]

private theorem winv (e u v w : ℝ) (b : ℝ → ℝ) (p : V) (he : e ≠ 0) (hd : u*w-v^2 ≠ 0)
    (hb : b (p 0) ≠ 0) : (wmetric e u v w b p)⁻¹ = wi e u v w (b (p 0)) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wmetric, wi, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [he,hd,hb] <;> ring

private def wh (u v w : ℝ) : M := !![0,0,0; 0,u,v; 0,v,w]
private def wd (e u v w t dt : ℝ) : M := !![2*e*t*dt,0,0; 0,dt*u,dt*v; 0,dt*v,dt*w]

private theorem wderiv (e u v w : ℝ) (b : ℝ → ℝ) (p : V) (hb : Differentiable ℝ b)
    (k i j : Fin 3) :
    partialDeriv3 (fun q => wmetric e u v w b q i j) k p =
      (if k = 0 then wd e u v w (b (p 0)) (deriv b (p 0)) i j else 0) := by
  have hcomp : fderiv ℝ (fun q : V => b (q 0)) p = deriv b (p 0) • ContinuousLinearMap.proj 0 :=
    ((hb _).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_apply 0 p)).fderiv
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := fun_prop) [wmetric, wd, partialDeriv3, hcomp, fderiv_fun_pow,
      fderiv_fun_mul, Pi.single_apply, smul_eq_mul] <;> ring

private noncomputable def wg (e u v w t dt : ℝ) (k i j : Fin 3) : ℝ :=
  if i=0 ∧ j=0 then if k=0 then dt/t else 0
  else if i=0 then if k=j then dt/(2*t) else 0
  else if j=0 then if k=i then dt/(2*t) else 0
  else if k=0 then -dt/(2*e*t^2)*wh u v w i j else 0

private theorem wgamma (e u v w : ℝ) (b : ℝ → ℝ) (p : V) (he : e ≠ 0)
    (hd : u*w-v^2 ≠ 0) (hb : Differentiable ℝ b) (hp : b (p 0) ≠ 0) (k i j : Fin 3) :
    christoffel3 (wmetric e u v w b) p k i j =
      wg e u v w (b (p 0)) (deriv b (p 0)) k i j := by
  have hd' : w*u-v^2 ≠ 0 := by simpa [mul_comm] using hd
  simp only [christoffel3, winv _ _ _ _ _ _ he hd hp, wderiv _ _ _ _ _ _ hb]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [wg, wh, wi, wd, Fin.sum_univ_three] <;> field_simp [he,hd,hp] <;>
    ring

private theorem wprojective (e u v w : ℝ) (f : ℝ → ℝ)
    (he : e ≠ 0) (hd : u*w-v^2 ≠ 0) (hf : Differentiable ℝ f)
    (hgt : ∀ t, 1 < f t) (hnc : ∃ t, deriv f t ≠ 0) :
    let a := fun t => f t - 1
    let b := fun t => (f t-1)/f t
    IsProjectivelyEquivCoords (wmetric e u v w a) (wmetric e u v w b) Set.univ ∧
    ¬ IsAffinelyEquivCoords (wmetric e u v w a) (wmetric e u v w b) Set.univ := by
  let a := fun t => f t-1
  let b := fun t => (f t-1)/f t
  have hf0 (t) : f t ≠ 0 := (lt_trans zero_lt_one (hgt t)).ne'
  have ha (t) : a t ≠ 0 := (sub_pos.mpr (hgt t)).ne'
  have hb (t) : b t ≠ 0 := div_ne_zero (ha t) (hf0 t)
  have da : Differentiable ℝ a := hf.sub_const 1
  have db : Differentiable ℝ b := da.div hf hf0
  have dA (t) : deriv a t = deriv f t := by simp [a]
  have dB (t) : deriv b t = deriv f t / f t ^ 2 := by
    change deriv (fun x => a x / f x) t = _
    rw [deriv_fun_div (da t) (hf t) (hf0 t), dA]
    unfold a
    ring
  let ψ (p : V) : Fin 3 → ℝ := ![-deriv f (p 0)/(2*f (p 0)),0,0]
  have weyl (p : V) (k i j : Fin 3) :
      christoffel3 (wmetric e u v w b) p k i j - christoffel3 (wmetric e u v w a) p k i j =
        (if k=i then ψ p j else 0) + (if k=j then ψ p i else 0) := by
    rw [wgamma _ _ _ _ _ _ he hd db (hb _) , wgamma _ _ _ _ _ _ he hd da (ha _), dB, dA]
    have hn : f (p 0)-1 ≠ 0 := ha _
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [wg,wh,ψ,a,b] <;> field_simp [hf0 _, hn, he] <;> ring
  refine ⟨⟨ψ,fun p _ k i j => weyl p k i j⟩, ?_⟩
  intro aff
  obtain ⟨t,ht⟩ := hnc
  have h := weyl ![t,0,0] 0 0 0
  rw [aff _ (Set.mem_univ _) 0 0 0,sub_self] at h
  simp [ψ] at h
  field_simp [hf0 t] at h
  exact ht (by linarith)


/-- A diagonal frame with one negative and two positive entries can be normalized
by the positive square roots of their absolute values. -/
private theorem lorentz_frame (G P : M) (hG : G.IsSymm) (hP : P.det ≠ 0)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Pᵀ * G * P = Matrix.diagonal ![-a,b,c]) : IsLorentzian3 G := by
  let R : M := Matrix.diagonal ![(Real.sqrt a)⁻¹,(Real.sqrt b)⁻¹,(Real.sqrt c)⁻¹]
  have hR : R.det ≠ 0 := by
    simp [R, Matrix.det_diagonal, Fin.prod_univ_three, (Real.sqrt_pos.mpr ha).ne',
      (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hc).ne']
  refine ⟨hG,P*R, by rw [Matrix.det_mul]; exact mul_ne_zero hP hR, ?_⟩
  rw [show (P*R)ᵀ*G*(P*R) = Rᵀ*(Pᵀ*G*P)*R by simp [Matrix.transpose_mul, Matrix.mul_assoc], h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R,lorentzDiag3, Matrix.mul_apply, Matrix.diagonal] <;>
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hc).ne'] <;>
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]

private theorem wlorentz (u v w : ℝ) (b : ℝ → ℝ) (p : V) (hu : 0 < u)
    (hd : 0 < u*w-v^2) (hb : 0 < b (p 0)) : IsLorentzian3 (wmetric (-1) u v w b p) := by
  let P : M := !![1,0,0;0,1,-v;0,0,u]
  refine lorentz_frame _ P ?_ ?_ ((b (p 0))^2) (b (p 0)*u) (b (p 0)*u*(u*w-v^2)) (by positivity)
    (by positivity) (by positivity) ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simpa [P,Matrix.det_fin_three] using hu.ne'
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,wmetric, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_three] <;> ring

private theorem pos2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hh : IsPosDef2 H) :
    0 < H 0 0 ∧ H 1 0 = H 0 1 ∧ 0 < H 0 0*H 1 1 - (H 0 1)^2 := by
  have hs : H 1 0 = H 0 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hh.1
  have h0 := hh.2 ![1,0] (by intro h; simpa using congrFun h 0)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have h1 := hh.2 ![-H 0 1,H 0 0] (by intro h; have h' := congrFun h 1; simp at h'; linarith)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hs] at h1
  refine ⟨h0,hs,?_⟩
  by_contra! hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h0.le hn]

theorem rem_7_2_warped_product (f : ℝ → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : ContDiff ℝ ∞ f) (hgt : ∀ t, 1 < f t)
    (hnc : ∃ t, deriv f t ≠ 0) (hH : IsPosDef2 H) :
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (warpedProdG f (fun _ => H) x) ∧
      IsLorentzian3 (warpedProdGbar f (fun _ => H) x)) ∧
    IsProjectivelyEquivCoords (warpedProdG f (fun _ => H)) (warpedProdGbar f (fun _ => H)) Set.univ ∧
    ¬ IsAffinelyEquivCoords (warpedProdG f (fun _ => H)) (warpedProdGbar f (fun _ => H)) Set.univ := by
  obtain ⟨hu,hs,hd⟩ := pos2 H hH
  have g : warpedProdG f (fun _ => H) = wmetric (-1) (H 0 0) (H 0 1) (H 1 1) (fun t => f t-1) := by
    funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [warpedProdG,wmetric,hs]
  have gbar : warpedProdGbar f (fun _ => H) =
      wmetric (-1) (H 0 0) (H 0 1) (H 1 1) (fun t => (f t-1)/f t) := by
    funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [warpedProdGbar,wmetric,hs]
  rw [g,gbar]
  refine ⟨fun p => ⟨wlorentz _ _ _ _ _ hu hd (sub_pos.mpr (hgt _)),
    wlorentz _ _ _ _ _ hu hd (div_pos (sub_pos.mpr (hgt _)) (lt_trans zero_lt_one (hgt _)))⟩,
    wprojective _ _ _ _ _ (by norm_num) hd.ne' (hf.differentiable (by decide)) hgt hnc⟩


theorem sol_lambda_bounds (t : ℝ) : 2 ≤ solLambda t ∧ solLambda t ≤ 4 := by
  unfold solLambda
  constructor <;> linarith [Real.neg_one_le_cos (Real.pi*t),Real.cos_le_one (Real.pi*t)]

@[local fun_prop] private theorem sLambda_smooth : ContDiff ℝ ∞ solLambda := by unfold solLambda; fun_prop
@[local fun_prop] private theorem sA_smooth : ContDiff ℝ ∞ solAfn := sLambda_smooth.sub contDiff_const
private theorem lambda_pos (t : ℝ) : 0 < solLambda t := by linarith [(sol_lambda_bounds t).1]
private theorem a_pos (t : ℝ) : 0 < solAfn t := by unfold solAfn; linarith [(sol_lambda_bounds t).1]
@[local fun_prop] private theorem sB_smooth : ContDiff ℝ ∞ solBfn :=
  sA_smooth.div sLambda_smooth (fun t => (lambda_pos t).ne')

private theorem sol_g_warp : solG = wmetric 1 (-1) 0 2 solAfn := by
  funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [solG,wmetric,Matrix.diagonal]
  ring
private theorem sol_gbar_warp : solGbar = wmetric 1 (-1) 0 2 solBfn := by
  funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [solGbar,wmetric,Matrix.diagonal]
  ring

theorem sol_projective_calculation :
    IsProjectivelyEquivCoords solG solGbar Set.univ ∧ ¬ IsAffinelyEquivCoords solG solGbar Set.univ := by
  rw [sol_g_warp,sol_gbar_warp]
  apply wprojective 1 (-1) 0 2 solLambda (by norm_num) (by norm_num)
    (sLambda_smooth.differentiable (by decide)) (fun t => by linarith [(sol_lambda_bounds t).1])
  refine ⟨1/2,?_⟩
  have h := (((hasDerivAt_id (1/2:ℝ)).const_mul Real.pi).cos).const_add 3
  change deriv (fun t => 3+Real.cos (Real.pi*t)) (1/2) ≠ 0
  simp only [id_eq] at h
  rw [h.deriv]
  simp [← div_eq_mul_inv, Real.sin_pi_div_two, Real.pi_ne_zero]

theorem sol_metric_smooth :
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun p => solG p i j)) ∧
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun p => solGbar p i j)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [solG,solGbar,Matrix.diagonal] <;> fun_prop

private theorem lorSol (b : ℝ → ℝ) (p : V) (hb : 0 < b (p 0)) :
    IsLorentzian3 (wmetric 1 (-1) 0 2 b p) := by
  let P : M := !![0,1,0; 1,0,0; 0,0,1]
  refine lorentz_frame _ P ?_ ?_ (b (p 0)) (b (p 0)^2) (2*b (p 0)) hb (by positivity) (by positivity) ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [P,Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [wmetric,P,Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal]
    ring

theorem sol_metrics_lorentz (p : Fin 3 → ℝ) : IsLorentzian3 (solG p) ∧ IsLorentzian3 (solGbar p) := by
  rw [sol_g_warp,sol_gbar_warp]
  exact ⟨lorSol _ _ (a_pos _),lorSol _ _ (div_pos (a_pos _) (lambda_pos _))⟩

theorem sol_benenti (p : Fin 3 → ℝ) : benentiTensor (solG p) (solGbar p) = solL p := by
  let a := solAfn (p 0)
  let l := solLambda (p 0)
  have ha : 0 < a := a_pos _
  have hl : 0 < l := lambda_pos _
  have det_ratio : (solGbar p).det / (solG p).det = (l⁻¹)^4 := by
    simp [solGbar,solG,solBfn, Matrix.det_diagonal, Fin.prod_univ_three]
    dsimp [l]
    field_simp [(a_pos _).ne',(lambda_pos _).ne']
  have root : |(solGbar p).det / (solG p).det| ^ ((1:ℝ)/4) = l⁻¹ := by
    rw [det_ratio,abs_of_nonneg (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hl).le]
    norm_num
  unfold benentiTensor
  rw [root]
  have hi : (solGbar p)⁻¹ = Matrix.diagonal ![(a/l)^(-2:ℤ),-(a/l)⁻¹,(2*(a/l))⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [solGbar,solBfn,Matrix.diagonal, Matrix.mul_apply,a,l] <;>
      field_simp [(a_pos _).ne',(lambda_pos _).ne']
  rw [hi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [solG, solL,Matrix.diagonal,Matrix.mul_apply,a,l] <;>
    field_simp [(a_pos _).ne',(lambda_pos _).ne']


/-- Warped coordinate metric on the universal cover of the Sol semi-bundle. -/
def solWarpMetric (b : ℝ → ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(b (p 0))^2,-b (p 0),2*b (p 0)]

private theorem solWarp_as_wmetric (b : ℝ → ℝ) : solWarpMetric b = wmetric 1 (-1) 0 2 b := by
  funext p; ext i j; fin_cases i <;> fin_cases j <;> simp [solWarpMetric,wmetric,Matrix.diagonal]
  ring

theorem solWarp_partial (b : ℝ → ℝ) (hb : Differentiable ℝ b) (p : Fin 3 → ℝ) (k i j : Fin 3) :
    partialDeriv3 (fun q => solWarpMetric b q i j) k p =
      if k=0 then Matrix.diagonal ![2*b (p 0)*deriv b (p 0),-deriv b (p 0),2*deriv b (p 0)] i j else 0 := by
  rw [solWarp_as_wmetric, wderiv _ _ _ _ b p hb]
  fin_cases i <;> fin_cases j <;> simp [wd, Matrix.diagonal]
  ring_nf

theorem solWarp_christoffel (b : ℝ → ℝ) (hb : Differentiable ℝ b) (p : Fin 3 → ℝ)
    (hp : b (p 0) ≠ 0) (k i j : Fin 3) :
    christoffel3 (solWarpMetric b) p k i j =
      let t := b (p 0)
      let d := deriv b (p 0)
      if i=0 ∧ j=0 then if k=0 then d/t else 0
      else if i=0 then if k=j then d/(2*t) else 0
      else if j=0 then if k=i then d/(2*t) else 0
      else if k=0 then -d/(2*t^2) * Matrix.diagonal ![0,-1,2] i j else 0 := by
  rw [solWarp_as_wmetric, wgamma _ _ _ _ b p (by norm_num) (by norm_num) hb hp]
  have hw : wh (-1) 0 2 = Matrix.diagonal ![0,-1,2] := by
    ext u v; fin_cases u <;> fin_cases v <;> rfl
  simp [wg,hw]

end BurnsMatveev.Proofs
