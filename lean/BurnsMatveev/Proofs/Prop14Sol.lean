module

/-
Algebra of the explicit deck group of the Sol example.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.SolCounterexample
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic

public section

namespace BurnsMatveev.Proofs

open scoped Matrix

private abbrev U := ℝ × (Fin 2 → ℝ)
private abbrev Z2 := Fin 2 → ℤ

private theorem s0_mem : solS0Lift ∈ SolPi1 :=
  Subgroup.subset_closure (by simp)
private theorem s1_mem : solS1Lift ∈ SolPi1 :=
  Subgroup.subset_closure (by simp)
private theorem shift_mem (m : Z2) : solShift m ∈ SolPi1 :=
  Subgroup.subset_closure (Or.inr ⟨m, rfl⟩)

private noncomputable def s0 : SolPi1 := ⟨solS0Lift, s0_mem⟩
private noncomputable def s1 : SolPi1 := ⟨solS1Lift, s1_mem⟩
private def sh (m : Z2) : SolPi1 := ⟨solShift m, shift_mem m⟩

private theorem sh_add (m n : Z2) : sh (m+n) = sh m * sh n := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  funext i
  simp [sh, Equiv.Perm.mul_apply, solShift, add_comm, add_assoc]

private theorem sh_zero : sh 0 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  apply Prod.ext
  · rfl
  funext i
  simp [sh, solShift]

private theorem deck_relations :
    s0*s0 = sh ![1,0] ∧ s1*s1 = sh ![3,2] ∧
    s0 * sh ![0,1] = sh ![0,-1] * s0 ∧
    s1 * sh ![4,3] = sh ![-4,-3] * s1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;> apply Equiv.ext <;> intro p <;>
    apply Prod.ext
  all_goals first
    | solve | simp [s0, s1, sh, Equiv.Perm.mul_apply, solS0Lift, solS1Lift, solShift]
    | (funext i; fin_cases i <;>
       simp [s0, s1, sh, Equiv.Perm.mul_apply, solS0Lift, solS1Lift, solShift, solB0, solB1,
         solV0, solV1, matIntToReal, Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)

theorem sol_deck_hom_zero (φ : SolPi1 → ℝ) (hφ : ∀ a b, φ (a*b) = φ a + φ b) :
    ∀ g, φ g = 0 := by
  have h1 : φ 1 = 0 := by have h := hφ 1 1; simpa using h
  let f : Z2 →+ ℝ := {
    toFun := fun m => φ (sh m)
    map_zero' := by simp only [sh_zero, h1]
    map_add' := fun m n => by simp only [sh_add, hφ] }
  have lin (m : Z2) : f m = (m 0 : ℝ)*f ![1,0] + (m 1 : ℝ)*f ![0,1] := by
    have hm : m = m 0 • (![1,0] : Z2) + m 1 • (![0,1] : Z2) := by
      ext i
      fin_cases i <;> simp
    calc
      f m = f (m 0 • (![1,0] : Z2) + m 1 • (![0,1] : Z2)) := congrArg f hm
      _ = _ := by rw [map_add, map_zsmul, map_zsmul]; simp only [zsmul_eq_mul]
  obtain ⟨hs0, hs1, he2, he43⟩ := deck_relations
  have R2 := congrArg φ he2
  have R43 := congrArg φ he43
  simp only [hφ] at R2 R43
  change φ s0 + f ![0,1] = f ![0,-1] + φ s0 at R2
  change φ s1 + f ![4,3] = f ![-4,-3] + φ s1 at R43
  have ha := lin ![0,-1]
  have hb := lin ![-4,-3]
  have hc := lin ![4,3]
  norm_num at ha hb hc
  have e2 : f ![0,1] = 0 := by linarith
  have e1 : f ![1,0] = 0 := by linarith
  have shifts (m : Z2) : φ (sh m) = 0 := by
    change f m = 0
    simpa only [e1,e2,mul_zero,add_zero] using lin m
  have v0 : φ s0 = 0 := by
    have h := congrArg φ hs0
    rw [hφ, shifts] at h
    linarith
  have v1 : φ s1 = 0 := by
    have h := congrArg φ hs1
    rw [hφ, shifts] at h
    linarith
  intro ⟨g,hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m,rfl⟩
    · rcases hx with h | h
      · subst x; exact v0
      · have h' : x = solS1Lift := h
        subst x; exact v1
    · exact shifts m
  | one => exact h1
  | mul x y hx hy ix iy =>
    exact (hφ ⟨x,hx⟩ ⟨y,hy⟩).trans (by rw [ix,iy,add_zero])
  | inv x hx ix =>
    have h := hφ (⟨x,hx⟩ : SolPi1) (⟨x,hx⟩ : SolPi1)⁻¹
    rw [mul_inv_cancel, h1, ix, zero_add] at h
    exact h.symm


private def lattice : Subgroup SolPi1 where
  carrier := Set.range sh
  one_mem' := ⟨0, sh_zero⟩
  mul_mem' := by rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩; exact ⟨m+n,sh_add m n⟩
  inv_mem' := by
    rintro _ ⟨m,rfl⟩
    refine ⟨-m, ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← sh_add, neg_add_cancel, sh_zero]

private def refl0 (m : Z2) : Z2 := ![m 0, -m 1]
private def refl1 (m : Z2) : Z2 := ![17*m 0-24*m 1, 12*m 0-17*m 1]

private theorem reflect_shift (m : Z2) :
    s0 * sh m = sh (refl0 m) * s0 ∧ s1 * sh m = sh (refl1 m) * s1 := by
  constructor <;> apply Subtype.ext <;> apply Equiv.ext <;> intro p <;> apply Prod.ext
  all_goals first
    | rfl
    | (funext i; fin_cases i <;>
       simp [s0, s1, sh, Equiv.Perm.mul_apply, solS0Lift, solS1Lift, solShift, solB0,
         solB1, solV0, solV1, refl0, refl1, matIntToReal, Matrix.vecHead, Matrix.vecTail,
         Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)

private theorem normalize_of_reflection (g : SolPi1) (r : Z2 → Z2) (hr : Function.Involutive r)
    (h : ∀ m, g * sh m = sh (r m) * g) : g ∈ Subgroup.normalizer lattice := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨r m, by rw [h, mul_inv_cancel_right]⟩
  · rintro ⟨m,hm⟩
    refine ⟨r m, ?_⟩
    apply mul_left_cancel (a := g)
    rw [h, hr, hm]
    group

private instance lattice_normal : lattice.Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rintro ⟨g,hg⟩ htop
  clear htop
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨m,rfl⟩
    · rcases hx with h | h
      · subst x
        exact normalize_of_reflection s0 refl0
          (fun m => by ext i; fin_cases i <;> simp [refl0]) (fun m => (reflect_shift m).1)
      · have h' : x = solS1Lift := h
        subst x
        exact normalize_of_reflection s1 refl1
          (fun m => by ext i; fin_cases i <;> simp [refl1] <;> ring) (fun m => (reflect_shift m).2)
    · exact lattice.le_normalizer (show sh m ∈ lattice from ⟨m,rfl⟩)
  | one => exact (Subgroup.normalizer (lattice : Set SolPi1)).one_mem
  | mul x y hx hy ix iy => exact (Subgroup.normalizer (lattice : Set SolPi1)).mul_mem ix iy
  | inv x hx ix => exact (Subgroup.normalizer (lattice : Set SolPi1)).inv_mem ix

private abbrev Q := SolPi1 ⧸ lattice
private noncomputable def rot : SolPi1 := s1*s0
private noncomputable def qrot : Q := (rot : Q)
private noncomputable def qr0 : Q := (s0 : Q)
private noncomputable def qr1 : Q := (s1 : Q)

private theorem q_invol : qr0*qr0=1 ∧ qr1*qr1=1 := by
  have h (m : Z2) : ((sh m : SolPi1) : Q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨m,rfl⟩
  exact ⟨by change ((s0*s0 : SolPi1) : Q) = 1; rw [deck_relations.1, h],
         by change ((s1*s1 : SolPi1) : Q) = 1; rw [deck_relations.2.1, h]⟩

private theorem q_comm (n : ℤ) : qr0 * qrot^n = qrot^(-n) * qr0 := by
  have hh : qr0⁻¹ = qr0 := (inv_eq_of_mul_eq_one_left q_invol.1)
  have hh' : qr1⁻¹ = qr1 := (inv_eq_of_mul_eq_one_left q_invol.2)
  have hc : MulAut.conj qr0 qrot = qrot⁻¹ := by
    change qr0 * (qr1*qr0) * qr0⁻¹ = (qr1*qr0)⁻¹
    rw [mul_inv_rev, hh, hh']
    simp only [mul_assoc, q_invol.1, mul_one]
  have hc' := congrArg (fun x : Q => x^n) hc
  rw [← map_zpow, inv_zpow, ← zpow_neg] at hc'
  change qr0 * qrot^n * qr0⁻¹ = _ at hc'
  exact (mul_inv_eq_iff_eq_mul.mp hc')



private theorem qr0_inv : qr0⁻¹ = qr0 := inv_eq_of_mul_eq_one_left q_invol.1

private def forms : Subgroup Q where
  carrier := { g | ∃ n : ℤ, g = qrot^n ∨ g = qrot^n*qr0 }
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨n,rfl|rfl⟩ ⟨m,rfl|rfl⟩
    · exact ⟨n+m, Or.inl (by rw [zpow_add])⟩
    · exact ⟨n+m, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨n-m, Or.inr (by rw [mul_assoc, q_comm, sub_eq_add_neg, zpow_add, mul_assoc])⟩
    · refine ⟨n-m, Or.inl ?_⟩
      rw [← mul_assoc, mul_assoc (qrot^n), q_comm, ← mul_assoc (qrot^n), mul_assoc _ qr0,
        q_invol.1, mul_one, sub_eq_add_neg, zpow_add]
  inv_mem' := by
    rintro _ ⟨n,rfl|rfl⟩
    · exact ⟨-n, Or.inl (by rw [zpow_neg])⟩
    · exact ⟨n, Or.inr (by rw [mul_inv_rev, qr0_inv, ← zpow_neg, q_comm, neg_neg])⟩

private theorem quotient_forms (g : SolPi1) : (g : Q) ∈ forms := by
  obtain ⟨g,hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | one => exact forms.one_mem
  | mul x y hx hy ix iy => exact forms.mul_mem ix iy
  | inv x hx ix => exact forms.inv_mem ix
  | mem x hx =>
    rcases hx with hx | ⟨m,rfl⟩
    · rcases hx with h | h
      · subst x
        exact ⟨0,Or.inr (by simp [qr0,s0])⟩
      · have h' : x = solS1Lift := h
        subst x
        refine ⟨1,Or.inr ?_⟩
        change qr1 = qrot^1 * qr0
        rw [zpow_one]
        change qr1 = qr1*qr0*qr0
        rw [mul_assoc, q_invol.1, mul_one]
    · have hh : ((sh m : SolPi1) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨m,rfl⟩
      change ((sh m : SolPi1) : Q) ∈ forms
      rw [hh]
      exact forms.one_mem

private theorem lift_eq (g h : SolPi1) (hg : (g : Q) = (h : Q)) :
    ∃ m : Z2, g = sh m * h := by
  obtain ⟨m,hm⟩ := QuotientGroup.eq_iff_div_mem.mp hg
  exact ⟨m, by rw [hm, div_mul_cancel]⟩

private theorem rot_time (n : ℤ) (p : U) : (((rot^n : SolPi1) : Equiv.Perm U) p).1 =
    p.1 + 2*(n:ℝ) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ihn =>
    rw [zpow_add_one]
    change (((rot^(n:ℤ) : SolPi1) : Equiv.Perm U) ((rot : Equiv.Perm U) p)).1 = _
    rw [ihn]
    change 2 - -p.1 + 2*(n:ℝ) = _
    push_cast
    ring
  | pred n ihn =>
    rw [zpow_sub_one]
    change (((rot^(-(n:ℤ)) : SolPi1) : Equiv.Perm U) (((rot⁻¹ : SolPi1) : Equiv.Perm U) p)).1 = _
    rw [ihn]
    change -(2-p.1) + 2*((-(n:ℤ):ℤ):ℝ) = _
    push_cast
    ring

private theorem half_no_integer (m : ℤ) : (m:ℝ) + 1/2 ≠ 0 := by
  intro h
  have h' : ((2*m+1 : ℤ):ℝ) = 0 := by push_cast; linarith
  have hz : 2*m+1 = 0 := by exact_mod_cast h'
  omega

private theorem reflection_free (m : Z2) (p : U) :
    ((sh m * s0 : SolPi1) : Equiv.Perm U) p ≠ p ∧
    ((sh m * s1 : SolPi1) : Equiv.Perm U) p ≠ p := by
  constructor
  · intro h
    have hx := congrArg (fun q : U => q.2 0) h
    simp [sh, s0, Equiv.Perm.mul_apply, solShift, solS0Lift, solB0, solV0, matIntToReal,
      Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx
    exact half_no_integer (m 0) (by linarith)
  · intro h
    have hx := congrArg (fun q : U => 3 * q.2 0 - 4 * q.2 1) h
    simp [sh, s1, Equiv.Perm.mul_apply, solShift, solS1Lift, solB1, solV1, matIntToReal,
      Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx
    apply half_no_integer (3*m 0 - 4*m 1)
    push_cast
    linarith

private theorem deck_free (g : SolPi1) (p : U) (hp : (g : Equiv.Perm U) p = p) : g = 1 := by
  obtain ⟨n,hn|hn⟩ := quotient_forms g
  · obtain ⟨m,hm⟩ := lift_eq g (rot^n) (by simpa [qrot] using hn)
    rw [hm] at hp
    have ht := congrArg Prod.fst hp
    change (((rot^n : SolPi1) : Equiv.Perm U) p).1 = p.1 at ht
    rw [rot_time] at ht
    have hc : (n:ℝ) = 0 := by linarith
    have hz : n = 0 := by exact_mod_cast hc
    subst n
    simp only [zpow_zero, mul_one] at hp hm
    have hm0 : m = 0 := by
      ext i
      have h := congrArg (fun q : U => q.2 i) hp
      change p.2 i + (m i : ℝ) = p.2 i at h
      have hz : (m i : ℝ) = 0 := by linarith
      exact_mod_cast hz
    rw [hm,hm0,sh_zero]
  · let k := n/2
    let h := (rot^(-k)) * g * rot^k
    let q : U := ((rot^(-k) : SolPi1) : Equiv.Perm U) p
    have hfix : (h : Equiv.Perm U) q = q := by
      change ((rot^(-k) : SolPi1) : Equiv.Perm U)
        ((g : Equiv.Perm U) ((((rot^k : SolPi1) : Equiv.Perm U) (((rot^(-k) : SolPi1) : Equiv.Perm U) p)))) = _
      have hh : ((rot^k : SolPi1) : Equiv.Perm U) (((rot^(-k) : SolPi1) : Equiv.Perm U) p) = p := by
        rw [zpow_neg]; exact Equiv.apply_symm_apply _ _
      rw [hh,hp]
    have hq : (h : Q) = qrot^(n-2*k) * qr0 := by
      change qrot^(-k) * (g:Q) * qrot^k = _
      rw [hn, ← mul_assoc (qrot^(-k)) (qrot^n) qr0, mul_assoc _ qr0, q_comm]
      simp only [← mul_assoc, ← zpow_add]
      congr 2
      omega
    have he : n-2*k=0 ∨ n-2*k=1 := by dsimp [k]; omega
    rcases he with he | he
    · rw [he,zpow_zero,one_mul] at hq
      obtain ⟨m,hm⟩ := lift_eq h s0 hq
      rw [hm] at hfix
      exact False.elim ((reflection_free m q).1 hfix)
    · rw [he,zpow_one] at hq
      have h1 : qrot*qr0 = qr1 := by change qr1*qr0*qr0=qr1; rw [mul_assoc,q_invol.1,mul_one]
      obtain ⟨m,hm⟩ := lift_eq h s1 (hq.trans h1)
      rw [hm] at hfix
      exact False.elim ((reflection_free m q).2 hfix)


theorem prop_1_4_sol_matrices :
    solP.det = 1 ∧ solP * solPInv = 1 ∧
    solB0.det = -1 ∧ solB1.det = -1 ∧ solB1 = solP * solB0 * solPInv ∧
    solA = solB1 * solB0 ∧ solA = solP * solP ∧
    (matIntToReal solP)ᵀ * solH * matIntToReal solP = solH ∧
    (matIntToReal solB0)ᵀ * solH * matIntToReal solB0 = solH ∧
    (matIntToReal solB1)ᵀ * solH * matIntToReal solB1 = solH ∧
    solFutureCone ((matIntToReal solP).mulVec ![1,0]) ∧
    (∀ v, solFutureCone v → solFutureCone ((matIntToReal solB0).mulVec v)) ∧
    (∀ v, solFutureCone v → solFutureCone ((matIntToReal solB1).mulVec v)) ∧
    ((matIntToReal solB1).mulVec solV0 + solV1 = ![10,7]) ∧
    (∀ γ ∈ SolPi1, γ ≠ 1 → ∀ p : ℝ × (Fin 2 → ℝ), γ p ≠ p) := by
  have h0 (v : Fin 2 → ℝ) : solFutureCone v ↔ 0 < v 0 ∧ -(v 0)^2+2*(v 1)^2 < 0 := by
    simp [solFutureCone, solH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
    intro _
    constructor <;> intro h <;> nlinarith
  have hB0 (v : Fin 2 → ℝ) (h : solFutureCone v) : solFutureCone ((matIntToReal solB0).mulVec v) := by
    obtain ⟨hx,hy⟩ := (h0 v).mp h
    apply (h0 _).mpr
    simpa [matIntToReal, solB0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using And.intro hx hy
  have hB1 (v : Fin 2 → ℝ) (h : solFutureCone v) : solFutureCone ((matIntToReal solB1).mulVec v) := by
    obtain ⟨hx,hy⟩ := (h0 v).mp h
    apply (h0 _).mpr
    simp [matIntToReal, solB1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · by_contra! hbad
      have hpos : 0 < 24 * v 1 := by linarith
      nlinarith [mul_nonneg (show 0 ≤ 24*v 1 - 17*v 0 by linarith)
        (show 0 ≤ 24*v 1 + 17*v 0 by linarith), sq_nonneg (v 0)]
    · nlinarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hB0,hB1,?_,?_⟩
  all_goals first
    | (intro γ hγ hn p hfix; exact hn (congrArg Subtype.val (deck_free ⟨γ,hγ⟩ p hfix)))
    | (apply (h0 _).mpr; norm_num [matIntToReal,solP,Matrix.mulVec,dotProduct,Fin.sum_univ_two])
    | (ext i j; fin_cases i <;> fin_cases j <;> norm_num [solA,solP,solB0,solB1,solPInv,solH,
        matIntToReal, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, Matrix.one_apply])
    | (ext i; fin_cases i <;> norm_num [solV0,solV1,solB1,matIntToReal,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail])
    | norm_num [solP,solB0,solB1,Matrix.det_fin_two]


/-- Every deck transformation is a lattice translation followed by a power of the
mapping-torus generator and possibly the first reflection. -/
theorem sol_deck_normal_form (g : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (hg : g ∈ SolPi1) :
    ∃ (n : ℤ) (m : Fin 2 → ℤ),
      g = solShift m * (solS1Lift*solS0Lift)^n ∨
      g = solShift m * ((solS1Lift*solS0Lift)^n * solS0Lift) := by
  obtain ⟨n, h | h⟩ := quotient_forms (⟨g,hg⟩ : SolPi1)
  · obtain ⟨m,hm⟩ := lift_eq ⟨g,hg⟩ (rot^n) (by simpa [qrot] using h)
    exact ⟨n,m,Or.inl (by simpa [sh, rot, s0, s1] using congrArg Subtype.val hm)⟩
  · obtain ⟨m,hm⟩ := lift_eq ⟨g,hg⟩ (rot^n*s0) (by simpa [qrot,qr0] using h)
    exact ⟨n,m,Or.inr (by simpa [sh, rot, s0, s1] using congrArg Subtype.val hm)⟩

theorem sol_rot_time (n : ℤ) (p : ℝ × (Fin 2 → ℝ)) :
    (((solS1Lift*solS0Lift)^n) p).1 = p.1 + 2*(n:ℝ) := by
  simpa [rot, s0, s1] using rot_time n p

theorem sol_index_le : SolIndexTwoPi1 ≤ SolPi1 := by
  apply (Subgroup.closure_le SolPi1).mpr
  rintro _ (h | ⟨m,rfl⟩)
  · have h' := Set.mem_singleton_iff.mp h
    subst_vars
    exact SolPi1.mul_mem s1_mem s0_mem
  · exact shift_mem m

theorem sol_index_normal_form (g : Equiv.Perm (ℝ × (Fin 2 → ℝ))) (hg : g ∈ SolIndexTwoPi1) :
    ∃ (n : ℤ) (m : Fin 2 → ℤ), g = solShift m * (solS1Lift*solS0Lift)^n := by
  have hq : ((⟨g,sol_index_le hg⟩ : SolPi1) : Q) ∈ Subgroup.zpowers qrot := by
    induction hg using Subgroup.closure_induction with
    | one => exact (Subgroup.zpowers qrot).one_mem
    | mul x y hx hy ix iy => exact (Subgroup.zpowers qrot).mul_mem ix iy
    | inv x hx ix => exact (Subgroup.zpowers qrot).inv_mem ix
    | mem x hx =>
      rcases hx with hx | ⟨m,rfl⟩
      · have h' := Set.mem_singleton_iff.mp hx
        subst x; exact Subgroup.mem_zpowers _
      · have hh : ((sh m : SolPi1) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨m,rfl⟩
        change ((sh m : SolPi1) : Q) ∈ _
        rw [hh]; exact (Subgroup.zpowers qrot).one_mem
  obtain ⟨n,hn⟩ := hq
  obtain ⟨m,hm⟩ := lift_eq ⟨g,sol_index_le hg⟩ (rot^n) (by simpa [qrot] using hn.symm)
  exact ⟨n,m,by simpa [sh,rot,s0,s1] using congrArg Subtype.val hm⟩

end BurnsMatveev.Proofs
