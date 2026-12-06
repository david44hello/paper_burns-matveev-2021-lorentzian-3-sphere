module

/-
The hyperbolic Sol mapping torus has no normal infinite cyclic subgroup.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.Prop14Sol
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic

public section
namespace BurnsMatveev.Proofs

private abbrev U := ℝ × (Fin 2 → ℝ)
private abbrev P := Equiv.Perm U
private noncomputable def R : P := solS1Lift * solS0Lift

private theorem int_invol (e : ℤ ≃+ ℤ) : Function.Involutive e := by
  have lin (e : ℤ ≃+ ℤ) (n : ℤ) : e n = n * e 1 := by
    simpa [zsmul_eq_mul] using map_zsmul e n (1 : ℤ)
  have hh := lin e (e.symm 1)
  rw [e.apply_symm_apply] at hh
  have hu := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm (e 1) (e.symm 1) ▸ hh.symm)
  intro n
  rw [lin e (e n), lin e n]
  rcases hu with h|h <;> simp [h]

private theorem square_centralizes {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (f : H ≃* Multiplicative ℤ) (b : H) (g : G) :
    (g*g) * (b : G) = (b : G) * (g*g) := by
  let a : H ≃* H := MulAut.conjNormal g
  let e := (f.symm.trans a).trans f
  have h := int_invol (show ℤ ≃+ ℤ from e.toAdditive) ((f b).toAdd)
  change e (e (f b)) = f b at h
  simp only [e,MulEquiv.trans_apply,MulEquiv.symm_apply_apply] at h
  have h' := congrArg Subtype.val (f.injective h)
  change g*(g*(b:G)*g⁻¹)*g⁻¹ = b at h'
  calc
    _ = (g*(g*(b:G)*g⁻¹)*g⁻¹) * (g*g) := by group
    _ = _ := by rw [h']

private noncomputable def ev (p : U) : ℝ := p.2 0 + Real.sqrt 2 * p.2 1
private noncomputable def lam : ℝ := 17 + 12*Real.sqrt 2

private theorem rot_apply (p : U) :
    R p = (p.1+2, ![17*p.2 0+24*p.2 1+10,12*p.2 0+17*p.2 1+7]) := by
  apply Prod.ext
  · change 2 - -p.1 = p.1 + 2; ring
  · funext i; fin_cases i <;>
      simp [R,Equiv.Perm.mul_apply,solS0Lift,solS1Lift,solB0,solB1,solV0,solV1,matIntToReal,
        Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

private theorem ev_rot (p q : U) : ev (R p) - ev (R q) = lam*(ev p-ev q) := by
  simp [ev,lam,rot_apply]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination (12*(q.2 1 - p.2 1)) * h

private theorem ev_pow (n : ℤ) (p q : U) :
    ev ((R^n) p) - ev ((R^n) q) = lam^n * (ev p - ev q) := by
  have hpos : 0 < lam := by unfold lam; positivity
  induction n using Int.induction_on generalizing p q with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one,zpow_add_one₀ hpos.ne']
    change ev ((R^(n:ℤ)) (R p)) - ev ((R^(n:ℤ)) (R q)) = _
    rw [ih, ev_rot]; ring
  | pred n ih =>
    rw [zpow_sub_one,zpow_sub_one₀ hpos.ne']
    change ev ((R^(-(n:ℤ))) (R.symm p)) - ev ((R^(-(n:ℤ))) (R.symm q)) = _
    rw [ih]
    have h := ev_rot (R.symm p) (R.symm q)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    field_simp [hpos.ne']

private theorem ev_shift (m : Fin 2 → ℤ) (p : U) :
    ev (solShift m p) = ev p + ((m 0:ℝ)+Real.sqrt 2*(m 1:ℝ)) := by simp [ev,solShift]; ring

theorem sol_no_normal_cyclic :
    ¬ ∃ H : Subgroup SolIndexTwoPi1, H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ) := by
  rintro ⟨H,hN,⟨f⟩⟩
  let _ := hN
  let b : H := f.symm (Multiplicative.ofAdd (1:ℤ))
  let g : P := (b.val : SolIndexTwoPi1).val
  have gne : g ≠ 1 := by
    intro h
    have h1 : b = 1 := Subtype.ext (Subtype.ext h)
    have hh := congrArg f h1
    simp [b] at hh
  obtain ⟨n,m,hm⟩ := sol_index_normal_form g b.val.property
  let t : SolIndexTwoPi1 := ⟨solShift ![1,0],Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)⟩
  let r : SolIndexTwoPi1 := ⟨R,Subgroup.subset_closure (Or.inl rfl)⟩
  have ct := congrArg Subtype.val (square_centralizes H f b t)
  have cr := congrArg Subtype.val (square_centralizes H f b r)
  change (solShift ![1,0]*solShift ![1,0])*g = g*(solShift ![1,0]*solShift ![1,0]) at ct
  change (R*R)*g = g*(R*R) at cr
  change g = solShift m * R^n at hm
  let p : U := (0,0)
  let p' := solShift ![1,0] (solShift ![1,0] p)
  have h2 (x : U) : ev (solShift ![1,0] (solShift ![1,0] x)) = ev x + 2 := by
    rw [ev_shift,ev_shift]; simp; ring
  have ht := congrArg (fun k : P => ev (k p)) ct
  change ev (solShift ![1,0] (solShift ![1,0] (g p))) = ev (g p') at ht
  rw [h2,hm] at ht
  simp only [Equiv.Perm.mul_apply, ev_shift] at ht
  have hpow := ev_pow n p' p
  change ev ((R^n) p') - ev ((R^n) p) = lam^n * (ev (solShift ![1,0] (solShift ![1,0] p)) - ev p) at hpow
  rw [h2] at hpow
  have hl : 1 < lam := by unfold lam; linarith [Real.sqrt_nonneg 2]
  have hn : n=0 := (zpow_eq_one_iff_right₀ (zero_lt_one.trans hl).le hl.ne').mp (by nlinarith)
  subst n
  simp only [zpow_zero,mul_one] at hm
  rw [hm] at cr
  have ha := congrArg (fun k : P => (k p).2 0) cr
  have hb := congrArg (fun k : P => (k p).2 1) cr
  simp [Equiv.Perm.mul_apply,rot_apply,solShift,p] at ha hb
  have mz (i : Fin 2) : m i = 0 := by
    fin_cases i
    · exact_mod_cast (show (m 0 : ℝ) = 0 by linarith)
    · exact_mod_cast (show (m 1 : ℝ) = 0 by linarith)
  apply gne
  rw [hm]
  ext q : 1
  apply Prod.ext
  · rfl
  · funext i; simp [solShift,mz]

end BurnsMatveev.Proofs
