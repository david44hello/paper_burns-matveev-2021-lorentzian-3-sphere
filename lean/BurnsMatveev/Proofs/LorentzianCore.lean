module

/-
BurnsMatveev/Proofs/LorentzianCore.lean — proofs of non-vacuity, Lemma 2.1, Lemma 3.1 (linear
algebra), Lemma 3.2, Lemma 3.5, Theorem 4.1 (Cayley--Hamilton & triple bound), Theorem 5.2 (axis
nonreal), Theorem 5.3 (Killing prolongation algebra), and Lorentzian signature helpers.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Defs.LorentzianAlgebra
public import BurnsMatveev.Defs.S3Rigidity
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BurnsMatveev.Proofs

open scoped Matrix
open BurnsMatveev

/-! ### Core 3D Lorentzian linear algebra helpers -/

lemma dotProduct_mulVec_left (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (M.mulVec u) v = dotProduct u (Mᵀ.mulVec v) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

lemma dotProduct_mulVec_conj (P G : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    dotProduct (P.mulVec x) (G.mulVec (P.mulVec y)) =
      dotProduct x ((Pᵀ * G * P).mulVec y) := by
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma symm_dotProduct_comm {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm) (u v : Fin 3 → ℝ) :
    dotProduct u (G.mulVec v) = dotProduct v (G.mulVec u) := by
  rw [dotProduct_comm, dotProduct_mulVec_left, hG.eq]

lemma lorentzDiag3_symm : lorentzDiag3.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentzDiag3]

lemma lorentzDiag3_det : lorentzDiag3.det = -1 := by
  simp [lorentzDiag3, Matrix.det_diagonal, Fin.prod_univ_three]

lemma lorentzDiag3_mul_self : lorentzDiag3 * lorentzDiag3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzDiag3, Matrix.mul_apply, Fin.sum_univ_three]

lemma lorentz3_det_ne_zero {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsLorentzian3 G) :
    G.det ≠ 0 := by
  rcases hG with ⟨_, P, _, hPG⟩
  have hdet : (Pᵀ * G * P).det = -1 := by rw [hPG, lorentzDiag3_det]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  intro hG0
  rw [hG0] at hdet
  norm_num at hdet

lemma lorentz3_exists_timelike_spacelike {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsLorentzian3 G) :
    (∃ v : Fin 3 → ℝ, dotProduct v (G.mulVec v) < 0) ∧
    (∃ v : Fin 3 → ℝ, 0 < dotProduct v (G.mulVec v)) := by
  rcases hG with ⟨_, P, _, hPG⟩
  have hquad : ∀ u : Fin 3 → ℝ,
      dotProduct (P.mulVec u) (G.mulVec (P.mulVec u)) =
        dotProduct u (lorentzDiag3.mulVec u) := by
    intro u
    rw [dotProduct_mulVec_conj, hPG]
  refine ⟨⟨P.mulVec ![1, 0, 0], ?_⟩, ⟨P.mulVec ![0, 1, 0], ?_⟩⟩
  · rw [hquad]
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hquad]
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma lorentz3_no_two_orth_timelike {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : IsLorentzian3 G)
    (v₁ v₂ : Fin 3 → ℝ)
    (h1 : dotProduct v₁ (G.mulVec v₁) < 0)
    (h2 : dotProduct v₂ (G.mulVec v₂) < 0)
    (horth : dotProduct v₁ (G.mulVec v₂) = 0) : False := by
  rcases hG with ⟨_, P, hP, hPG⟩
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)
  set u₁ := P⁻¹.mulVec v₁
  set u₂ := P⁻¹.mulVec v₂
  have hv₁ : P.mulVec u₁ = v₁ := by rw [Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
  have hv₂ : P.mulVec u₂ = v₂ := by rw [Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
  have hbil : ∀ x y : Fin 3 → ℝ,
      dotProduct (P.mulVec x) (G.mulVec (P.mulVec y)) =
        dotProduct x (lorentzDiag3.mulVec y) := by
    intro x y
    rw [dotProduct_mulVec_conj, hPG]
  have hu1 : -(u₁ 0) ^ 2 + (u₁ 1) ^ 2 + (u₁ 2) ^ 2 < 0 := by
    have := h1; rw [← hv₁, hbil] at this
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    linarith
  have hu2 : -(u₂ 0) ^ 2 + (u₂ 1) ^ 2 + (u₂ 2) ^ 2 < 0 := by
    have := h2; rw [← hv₂, hbil] at this
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    linarith
  have hu12 : -(u₁ 0 * u₂ 0) + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2 = 0 := by
    have := horth; rw [← hv₁, ← hv₂, hbil] at this
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
    linarith
  have hcs : (u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2) ^ 2 ≤
      ((u₁ 1) ^ 2 + (u₁ 2) ^ 2) * ((u₂ 1) ^ 2 + (u₂ 2) ^ 2) := by
    nlinarith [sq_nonneg (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1)]
  have hprod : ((u₁ 1) ^ 2 + (u₁ 2) ^ 2) * ((u₂ 1) ^ 2 + (u₂ 2) ^ 2) <
      (u₁ 0) ^ 2 * (u₂ 0) ^ 2 := by
    have h0a : 0 ≤ (u₁ 1) ^ 2 + (u₁ 2) ^ 2 := by positivity
    have h0b : 0 ≤ (u₂ 1) ^ 2 + (u₂ 2) ^ 2 := by positivity
    nlinarith
  have heq : (u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2) ^ 2 = (u₁ 0) ^ 2 * (u₂ 0) ^ 2 := by
    have : u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2 = u₁ 0 * u₂ 0 := by linarith
    rw [this]; ring
  linarith

lemma lorentz3_null_zero_of_head_zero (w : Fin 3 → ℝ)
    (hw_null : dotProduct w (lorentzDiag3.mulVec w) = 0) (hw0 : w 0 = 0) : w = 0 := by
  simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0] at hw_null
  have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
  funext i
  fin_cases i
  · exact hw0
  · exact hw1
  · exact hw2

lemma lorentz3_null_orth_collinear (w z : Fin 3 → ℝ)
    (hw_ne : w ≠ 0)
    (hw_null : dotProduct w (lorentzDiag3.mulVec w) = 0)
    (hz_null : dotProduct z (lorentzDiag3.mulVec z) = 0)
    (horth : dotProduct z (lorentzDiag3.mulVec w) = 0) :
    z = (z 0 / w 0) • w := by
  simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hw_null hz_null horth
  have hwsq : (w 1) ^ 2 + (w 2) ^ 2 = (w 0) ^ 2 := by nlinarith
  have hzsq : (z 1) ^ 2 + (z 2) ^ 2 = (z 0) ^ 2 := by nlinarith
  have hzw : z 1 * w 1 + z 2 * w 2 = z 0 * w 0 := by linarith
  have hw0 : w 0 ≠ 0 := by
    intro h0
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    apply hw_ne; funext i; fin_cases i <;> assumption
  have hlag : (z 1 * w 2 - z 2 * w 1) ^ 2 = 0 := by
    have h1 : (z 1 * w 1 + z 2 * w 2) ^ 2 = (z 0 * w 0) ^ 2 := by rw [hzw]
    nlinarith
  have hcross : z 1 * w 2 = z 2 * w 1 := by
    have := sq_eq_zero_iff.mp hlag; linarith
  have h1 : z 1 * w 0 = z 0 * w 1 := by
    have hid : (z 1 * w 0 - z 0 * w 1) * w 0 =
        z 1 * ((w 0) ^ 2 - (w 1) ^ 2 - (w 2) ^ 2) +
        w 1 * (z 1 * w 1 + z 2 * w 2 - z 0 * w 0) +
        w 2 * (z 1 * w 2 - z 2 * w 1) := by ring
    have hmul0 : (z 1 * w 0 - z 0 * w 1) * w 0 = 0 := by
      rw [hid, show (w 0) ^ 2 - (w 1) ^ 2 - (w 2) ^ 2 = 0 by linarith,
        show z 1 * w 1 + z 2 * w 2 - z 0 * w 0 = 0 by linarith,
        show z 1 * w 2 - z 2 * w 1 = 0 by linarith]
      ring
    have := (mul_eq_zero.mp hmul0).resolve_right hw0
    linarith
  have h2 : z 2 * w 0 = z 0 * w 2 := by
    have hid : (z 2 * w 0 - z 0 * w 2) * w 0 =
        z 2 * ((w 0) ^ 2 - (w 1) ^ 2 - (w 2) ^ 2) +
        w 2 * (z 1 * w 1 + z 2 * w 2 - z 0 * w 0) -
        w 1 * (z 1 * w 2 - z 2 * w 1) := by ring
    have hmul0 : (z 2 * w 0 - z 0 * w 2) * w 0 = 0 := by
      rw [hid, show (w 0) ^ 2 - (w 1) ^ 2 - (w 2) ^ 2 = 0 by linarith,
        show z 1 * w 1 + z 2 * w 2 - z 0 * w 0 = 0 by linarith,
        show z 1 * w 2 - z 2 * w 1 = 0 by linarith]
      ring
    have := (mul_eq_zero.mp hmul0).resolve_right hw0
    linarith
  funext i
  fin_cases i
  · simp [Pi.smul_apply, smul_eq_mul]; field_simp
  · simp [Pi.smul_apply, smul_eq_mul]; field_simp; linarith
  · simp [Pi.smul_apply, smul_eq_mul]; field_simp; linarith

lemma isGSelfAdjoint_dotProduct {G L : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsSymm) (hL : IsGSelfAdjoint G L) (u v : Fin 3 → ℝ) :
    dotProduct (L.mulVec u) (G.mulVec v) = dotProduct u (G.mulVec (L.mulVec v)) := by
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
  have hGL : (G * L)ᵀ = G * L := hL
  rw [Matrix.transpose_mul, hG.eq] at hGL
  rw [hGL, Matrix.mulVec_mulVec]

lemma charPoly3_conj (L P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.det ≠ 0) (t : ℝ) :
    charPoly3 (P⁻¹ * L * P) t = charPoly3 L t := by
  unfold charPoly3
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)
  have hsub : P⁻¹ * L * P - t • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      P⁻¹ * (L - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * P := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hPinv]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

lemma charPoly3_one (t : ℝ) :
    charPoly3 (1 : Matrix (Fin 3) (Fin 3) ℝ) t = (1 - t) * (1 - t) * (1 - t) := by
  unfold charPoly3
  have hdiag : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - t • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Matrix.diagonal ![1 - t, 1 - t, 1 - t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

lemma benentiTensor_self_lorentzDiag3 :
    benentiTensor lorentzDiag3 lorentzDiag3 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  unfold benentiTensor
  have hdet : lorentzDiag3.det = -1 := lorentzDiag3_det
  have hinv : lorentzDiag3⁻¹ * lorentzDiag3 = 1 :=
    Matrix.nonsing_inv_mul lorentzDiag3 (isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num))
  rw [hdet, div_self (by norm_num : (-1 : ℝ) ≠ 0), abs_one, Real.one_rpow, one_smul, hinv]

/-! ### Non-vacuity witness for the S³ rigidity interface -/

theorem nonvacuity_s3_stdConstant_proved :
    ∃ (Sym : S3SymmetryContext S3LorentzianPair.stdConstant),
      PublishedInputsS3 S3LorentzianPair.stdConstant Sym ∧
      S3SmoothLorentzianFoundation S3LorentzianPair.stdConstant Sym := by
  let Sym : S3SymmetryContext S3LorentzianPair.stdConstant :=
    { IsAffine := True
      HasNontrivialKilling := False
      HasNowhereZeroNullKilling := False
      HasEffectiveS1Isom := False
      HasEffectiveT2Isom := False }
  have hL : ∀ x : S3, S3LorentzianPair.stdConstant.L x = 1 := fun _ =>
    benentiTensor_self_lorentzDiag3
  have hnotns : ¬ S3LorentzianPair.stdConstant.IsNonScalar := by
    intro hns
    exact hns ⟨1, fun x => by rw [hL x, one_smul]⟩
  refine ⟨Sym, ?_, ?_⟩
  · refine ⟨?_, ?_, fun h => h, fun h => h⟩
    · intro x
      refine ⟨1, 1, 1, le_rfl, le_rfl, fun t => ?_⟩
      rw [hL x, charPoly3_one]
    · intro _
      refine ⟨1, fun x => ?_⟩
      rw [hL x, one_smul, sub_self]
      exact ⟨0, 0, by ext i j; simp⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      unfold IsGSelfAdjoint
      rw [hL x, Matrix.mul_one]
      exact lorentzDiag3_symm
    · have : S3LorentzianPair.stdConstant.L = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
        funext hL
      rw [this]; exact continuous_const
    · intro _; exact ⟨1, one_ne_zero, fun _ => by simp [S3LorentzianPair.stdConstant]⟩
    · intro _ hns; exact absurd hns hnotns
    · intro _ x₀ hdisj
      rw [hL x₀] at hdisj
      rcases hdisj with ⟨lam, v, hv, hv_nn, hnsimp⟩ | ⟨c, σ, K, β, _, _, hKne, _, hKeq, _, hcube, _⟩
      · have hlam : lam = 1 := by
          have hv1 : v = lam • v := by simpa using hv
          by_cases hv0 : v = 0
          · rw [hv0] at hv_nn; simp at hv_nn
          · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
            have hvi : v i = lam * v i := by simpa using congr_fun hv1 i
            have hmul : (1 - lam) * v i = 0 := by linarith
            have h1 : 1 - lam = 0 := (mul_eq_zero.mp hmul).resolve_right hi
            linarith
        apply hnsimp
        refine ⟨1, fun t => ?_⟩
        rw [hlam, charPoly3_one]; ring
      · have hsub_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) - c • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
            (1 - c) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hsub_eq] at hcube hKeq
        have hpow : ((1 - c) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 =
            ((1 - c) ^ 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [pow_three, Matrix.mul_apply, Fin.sum_univ_three]
        rw [hpow] at hcube
        have h00 : (1 - c) ^ 3 = 0 := by
          have := congr_fun (congr_fun hcube 0) 0
          simpa using this
        have hc : 1 - c = 0 := by
          by_contra hne
          exact pow_ne_zero 3 hne h00
        rw [hc, zero_smul] at hKeq
        rcases hKeq with rfl | rfl
        · exact hKne rfl
        · exact hKne (by simp)
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns
    · intro hns; exact absurd hns hnotns

/-! ### Lemma 2.1: Identity principle for polynomial geodesic integrals -/

theorem lem_2_1_id_principle_proved {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (P : PolyGeodesicIntegral M)
    (U : Set M) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_zero : ∀ x ∈ U, ∀ v : Fin 3 → ℝ, P.eval x v = 0) :
    ∀ x : M, ∀ v : Fin 3 → ℝ, P.eval x v = 0 := by
  let Z : Set M := {x | ∀ v : Fin 3 → ℝ, P.eval x v = 0}
  let W : Set M := interior Z
  have hW_open : IsOpen W := isOpen_interior
  have hUW : U ⊆ W := interior_maximal hU_zero hU_open
  have hW_ne : W.Nonempty := hU_ne.mono hUW
  have hW_zero : ∀ x ∈ W, ∀ v : Fin 3 → ℝ, P.eval x v = 0 := fun x hx => interior_subset hx
  have hW_closed : IsClosed W := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    obtain ⟨B, hB_open, hpB, hB_prop⟩ := P.normal_ball_conservation W hW_open hW_zero p hp
    have hBZ : B ⊆ Z := by
      intro r hr
      obtain ⟨O, hO_open, hO_ne, hO_zero⟩ := hB_prop r hr
      exact P.poly_zero_of_open r O hO_open hO_ne hO_zero
    exact interior_maximal hBZ hB_open hpB
  have hW_univ : W = Set.univ := IsClopen.eq_univ ⟨hW_closed, hW_open⟩ hW_ne
  intro x v
  have hx : x ∈ W := by rw [hW_univ]; trivial
  exact hW_zero x hx v

/-! ### Lemma 3.2: Simple real eigenvalue is non-null + pointwise derivatives -/

theorem lem_3_2_canonical_form_nonnull_proved
    (G L : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) (v : Fin 3 → ℝ)
    (hG : IsLorentzian3 G) (hL : IsGSelfAdjoint G L)
    (hv_ne : v ≠ 0) (hv_eig : L.mulVec v = lam • v)
    (hsimple : ¬ IsMultipleEig3 L lam) :
    dotProduct v (G.mulVec v) ≠ 0 := by
  intro hv_null
  rcases hG with ⟨hG_symm, P, hP_det, hPG⟩
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
  set A : Matrix (Fin 3) (Fin 3) ℝ := P⁻¹ * (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * P
  set w : Fin 3 → ℝ := P⁻¹.mulVec v
  have hPw : P.mulVec w = v := by rw [Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    rw [← hPw, hw0, Matrix.mulVec_zero]
  have hAw : A.mulVec w = 0 := by
    dsimp [A]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw]
    have : (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, sub_self]
    rw [this, Matrix.mulVec_zero]
  have hw_null : dotProduct w (lorentzDiag3.mulVec w) = 0 := by
    rw [← hPG, ← dotProduct_mulVec_conj, hPw, hv_null]
  have hJA_symm : (lorentzDiag3 * A).IsSymm := by
    have hLsub : IsGSelfAdjoint G (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      unfold IsGSelfAdjoint
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      exact Matrix.IsSymm.sub hL (Matrix.IsSymm.smul hG_symm lam)
    have hJA : lorentzDiag3 * A = Pᵀ * (G * (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))) * P := by
      rw [← hPG]
      dsimp [A]
      calc Pᵀ * G * P * (P⁻¹ * (L - lam • 1) * P)
          = Pᵀ * G * (P * P⁻¹) * (L - lam • 1) * P := by simp only [Matrix.mul_assoc]
        _ = Pᵀ * G * 1 * (L - lam • 1) * P := by rw [hPinv]
        _ = Pᵀ * G * (L - lam • 1) * P := by rw [Matrix.mul_one]
        _ = Pᵀ * (G * (L - lam • 1)) * P := by rw [Matrix.mul_assoc Pᵀ G]
    rw [hJA]
    change (Pᵀ * (G * (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ))) * P)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hLsub.eq,
      ← Matrix.mul_assoc Pᵀ (G * (L - lam • 1)) P]
  have hw_null_eq : -(w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 0 := by
    simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hw_null
    linarith
  have hw0 : w 0 ≠ 0 := by
    intro h0
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    apply hw_ne; funext i; fin_cases i <;> assumption
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    !![w 0, 0, -w 0;
       w 1, -w 2, w 1;
       w 2, w 1, w 2]
  have hQ_det : Q.det ≠ 0 := by
    have hd : Q.det = -(2 * w 0 * ((w 1) ^ 2 + (w 2) ^ 2)) := by
      simp [Q, Matrix.det_fin_three]; ring
    rw [hd]
    have hsq : (w 1) ^ 2 + (w 2) ^ 2 = (w 0) ^ 2 := by linarith
    rw [hsq]
    have h3 : -(2 * w 0 * (w 0) ^ 2) = -(2 * (w 0) ^ 3) := by ring
    rw [h3]
    exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 3 hw0))
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det)
  set M : Matrix (Fin 3) (Fin 3) ℝ := Q⁻¹ * A * Q
  have hAQ0 : ∀ i : Fin 3, (A * Q) i 0 = 0 := by
    intro i
    change ∑ k : Fin 3, A i k * Q k 0 = 0
    have hsum : ∑ k : Fin 3, A i k * Q k 0 = ∑ k : Fin 3, A i k * w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      fin_cases k <;> simp [Q]
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hAw i
  have hM_col0 : ∀ i : Fin 3, M i 0 = 0 := by
    intro i
    have hMeq : M = Q⁻¹ * (A * Q) := Matrix.mul_assoc Q⁻¹ A Q
    rw [hMeq, Matrix.mul_apply]
    simp [hAQ0]
  have hJw_AQ : ∀ j : Fin 3, dotProduct (lorentzDiag3.mulVec w) (fun i => (A * Q) i j) = 0 := by
    intro j
    have hcol : (fun i => (A * Q) i j) = A.mulVec (fun k => Q k j) := rfl
    rw [hcol, dotProduct_mulVec_left, lorentzDiag3_symm.eq, Matrix.mulVec_mulVec,
      symm_dotProduct_comm hJA_symm, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_zero, dotProduct_zero]
  have hM_row2 : ∀ j : Fin 3, M 2 j = 0 := by
    intro j
    have hQM : Q * M = A * Q := by
      dsimp [M]
      calc Q * (Q⁻¹ * A * Q) = (Q * Q⁻¹) * A * Q := by simp [Matrix.mul_assoc]
        _ = A * Q := by rw [hQinv, Matrix.one_mul]
    have h0 := hJw_AQ j
    rw [← hQM] at h0
    have hcomp : dotProduct (lorentzDiag3.mulVec w) (fun i => (Q * M) i j) =
        2 * (w 0) ^ 2 * M 2 j := by
      have hexp : dotProduct (lorentzDiag3.mulVec w) (fun i => (Q * M) i j) =
          (-(w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) * M 0 j +
          ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) * M 2 j := by
        simp [lorentzDiag3, Q, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]
        ring
      rw [hexp, hw_null_eq, zero_mul, zero_add]
      have hsq : (w 1) ^ 2 + (w 2) ^ 2 = (w 0) ^ 2 := by linarith
      rw [show (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 2 * (w 0) ^ 2 by linarith]
    rw [hcomp] at h0
    have h2w : 2 * (w 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hw0)
    exact (mul_eq_zero.mp h0).resolve_left h2w
  apply hsimple
  refine ⟨lam + M 1 1, fun t => ?_⟩
  have hchar : charPoly3 L t = charPoly3 M (t - lam) := by
    have h1 : charPoly3 L t = charPoly3 (L - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (t - lam) := by
      unfold charPoly3
      congr 1
      ext i j; simp [sub_smul]
    rw [h1]
    have h2 := charPoly3_conj (L - lam • 1) P hP_det (t - lam)
    have h3 := charPoly3_conj A Q hQ_det (t - lam)
    rw [h3, h2]
  rw [hchar]
  unfold charPoly3
  simp [Matrix.det_fin_three, hM_col0 0, hM_col0 1, hM_col0 2, hM_row2 1, hM_row2 2]
  ring

theorem lem_3_2_canonical_form_derivs_proved (D : SimpleEigPointwiseData) :
    D.X_lam = 0 ∧
    (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabXV =
      dotProduct D.ellSharp (D.G.mulVec D.V) • D.X ∧
    D.V_lam = 2 * dotProduct D.ellSharp (D.G.mulVec D.V) ∧
    (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabVV =
      D.eps • D.ellSharp - dotProduct D.ellSharp (D.G.mulVec D.V) • D.V := by
  have hB_orth : ∀ u : Fin 3 → ℝ,
      dotProduct ((D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec u) (D.G.mulVec D.V) = 0 := by
    intro u
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct, smul_dotProduct,
      isGSelfAdjoint_dotProduct D.G_symm D.L_selfAdj, D.LV, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, sub_self]
  have heps_ne : D.eps ≠ 0 := by
    intro h0
    have he := D.eps_sq
    rw [h0] at he
    norm_num at he
  have hX_lam : D.X_lam = 0 := by
    have h := congr_arg (fun u => dotProduct u (D.G.mulVec D.V)) D.sinjukov_X
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hB_orth, add_zero, D.g_VV, D.g_XV,
      mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right heps_ne
  have hnabX : (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabXV =
      dotProduct D.ellSharp (D.G.mulVec D.V) • D.X := by
    have h := D.sinjukov_X
    rw [hX_lam, zero_smul, zero_add, D.g_XV, zero_smul, add_zero] at h
    exact h
  have hV_lam : D.V_lam = 2 * dotProduct D.ellSharp (D.G.mulVec D.V) := by
    have h := congr_arg (fun u => dotProduct u (D.G.mulVec D.V)) D.sinjukov_V
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hB_orth, add_zero, D.g_VV] at h
    have : D.V_lam * D.eps = (2 * dotProduct D.ellSharp (D.G.mulVec D.V)) * D.eps := by linarith
    exact mul_right_cancel₀ heps_ne this
  have hnabV : (D.lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - D.L).mulVec D.nabVV =
      D.eps • D.ellSharp - dotProduct D.ellSharp (D.G.mulVec D.V) • D.V := by
    have h := D.sinjukov_V
    rw [hV_lam, D.g_VV] at h
    funext i
    have hi := congr_fun h i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  exact ⟨hX_lam, hnabX, hV_lam, hnabV⟩

/-! ### Theorem 4.1: 3D Cayley--Hamilton adjugate identity & triple-point bound -/

theorem thm_4_1_cayley_hamilton_adj_proved (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.adjugate =
      A * A - A.trace • A + sigma2_3 A • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
      Matrix.mul_apply, Matrix.trace, Matrix.diag, sigma2_3, Fin.sum_univ_three] <;> ring

theorem thm_4_1_triple_bound_proved
    (N : Matrix (Fin 3) (Fin 3) ℝ)
    (htr : N.trace = 0) (hreal : HasRealSpectrum3 N) :
    N.det ^ 2 ≤ (1 / 54 : ℝ) * (N * N).trace ^ 3 := by
  rcases hreal with ⟨l₁, l₂, l₃, _, _, hchar⟩
  have h0 : N.det = l₁ * l₂ * l₃ := by
    have := hchar 0
    simpa [charPoly3] using this
  have hpoly : ∀ t : ℝ, charPoly3 N t = -t ^ 3 + N.trace * t ^ 2 - sigma2_3 N * t + N.det := by
    intro t
    simp [charPoly3, Matrix.det_fin_three, Matrix.trace, Matrix.diag, sigma2_3, Fin.sum_univ_three]
    ring
  have hsum : l₁ + l₂ + l₃ = 0 := by
    have h1 := hchar 1
    have hm1 := hchar (-1)
    rw [hpoly 1, htr] at h1
    rw [hpoly (-1), htr] at hm1
    linarith
  have hsig : sigma2_3 N = l₁ * l₂ + l₁ * l₃ + l₂ * l₃ := by
    have h1 := hchar 1
    rw [hpoly 1, htr, h0] at h1
    linarith
  have htrN2 : (N * N).trace = l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2 := by
    have halg : (N * N).trace = N.trace ^ 2 - 2 * sigma2_3 N := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sigma2_3, Fin.sum_univ_three]
      ring
    rw [halg, htr, hsig]
    nlinarith
  rw [h0, htrN2]
  have hl3 : l₃ = -(l₁ + l₂) := by linarith
  rw [hl3]
  have hid : (l₁ ^ 2 + l₂ ^ 2 + (-(l₁ + l₂)) ^ 2) ^ 3 - 54 * (l₁ * l₂ * -(l₁ + l₂)) ^ 2 =
      2 * ((l₁ - l₂) * (2 * l₁ + l₂) * (l₁ + 2 * l₂)) ^ 2 := by ring
  nlinarith [sq_nonneg ((l₁ - l₂) * (2 * l₁ + l₂) * (l₁ + 2 * l₂))]

/-! ### Lemma 3.1: Linear-algebra core -/

theorem lem_3_1_no_affine_linalg_proved
    (G L : Matrix (Fin 3) (Fin 3) ℝ)
    (hG : IsLorentzian3 G) (hL : IsGSelfAdjoint G L)
    (hreal : HasRealSpectrum3 L) (hns : ¬ IsScalar3 L) :
    (∃ (lam : ℝ) (v : Fin 3 → ℝ),
      L.mulVec v = lam • v ∧ dotProduct v (G.mulVec v) ≠ 0 ∧
      ¬ IsMultipleEig3 L lam) ∨
    (∃ (c σ : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ),
      (σ = 1 ∨ σ = -1) ∧ β ≠ 0 ∧ K ≠ 0 ∧ K * K = 0 ∧
      (K = L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨
       K = (L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) ∧
      IsGSelfAdjoint G K ∧
      (L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 3 = 0 ∧
      G * K = σ • Matrix.of (fun i j => β i * β j)) := by
  rcases hreal with ⟨l₁, l₂, l₃, h12, h23, hchar⟩
  by_cases hlt12 : l₁ < l₂
  · left
    have hnsimp : ¬ IsMultipleEig3 L l₁ := by
      rintro ⟨d, hd⟩
      have hsub : ∀ t : ℝ, (l₁ - t) * ((l₂ - t) * (l₃ - t) - (l₁ - t) * (d - t)) = 0 := by
        intro t; have := (hchar t).symm.trans (hd t); linarith
      have hq : ∀ t : ℝ, t ≠ l₁ → (l₂ - t) * (l₃ - t) = (l₁ - t) * (d - t) := by
        intro t ht
        have := (mul_eq_zero.mp (hsub t)).resolve_left (sub_ne_zero.mpr ht.symm)
        linarith
      have h1 := hq (l₁ + 1) (by linarith)
      have h2 := hq (l₁ + 2) (by linarith)
      have h3 := hq (l₁ + 3) (by linarith)
      have hprod : (l₂ - l₁) * (l₃ - l₁) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with h | h <;> linarith
    have hdet0 : (L - l₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
      have := hchar l₁; simpa [charPoly3] using this
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_eig : L.mulVec v = l₁ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
      exact hv_ker
    exact ⟨l₁, v, hv_eig, lem_3_2_canonical_form_nonnull_proved G L l₁ v hG hL hv_ne hv_eig hnsimp,
      hnsimp⟩
  · by_cases hlt23 : l₂ < l₃
    · left
      have hnsimp : ¬ IsMultipleEig3 L l₃ := by
        rintro ⟨d, hd⟩
        have hsub : ∀ t : ℝ, (l₃ - t) * ((l₁ - t) * (l₂ - t) - (l₃ - t) * (d - t)) = 0 := by
          intro t; have := (hchar t).symm.trans (hd t); linarith
        have hq : ∀ t : ℝ, t ≠ l₃ → (l₁ - t) * (l₂ - t) = (l₃ - t) * (d - t) := by
          intro t ht
          have := (mul_eq_zero.mp (hsub t)).resolve_left (sub_ne_zero.mpr ht.symm)
          linarith
        have h1 := hq (l₃ + 1) (by linarith)
        have h2 := hq (l₃ + 2) (by linarith)
        have h3 := hq (l₃ + 3) (by linarith)
        have hprod : (l₁ - l₃) * (l₂ - l₃) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h | h <;> linarith
      have hdet0 : (L - l₃ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
        have := hchar l₃; simpa [charPoly3] using this
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hv_eig : L.mulVec v = l₃ • v := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
        exact hv_ker
      exact ⟨l₃, v, hv_eig, lem_3_2_canonical_form_nonnull_proved G L l₃ v hG hL hv_ne hv_eig hnsimp,
        hnsimp⟩
    · right
      have heq12 : l₁ = l₂ := le_antisymm h12 (not_lt.mp hlt12)
      have heq23 : l₂ = l₃ := le_antisymm h23 (not_lt.mp hlt23)
      set c := l₁
      set N : Matrix (Fin 3) (Fin 3) ℝ := L - c • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      have hN_ne : N ≠ 0 := by
        intro h0; exact hns ⟨c, sub_eq_zero.mp h0⟩
      have hN_char : ∀ t : ℝ, charPoly3 N t = (-t) ^ 3 := by
        intro t
        have h1 : charPoly3 N t = charPoly3 L (c + t) := by
          unfold charPoly3
          congr 1; ext i j; simp [N, add_smul]; ring
        rw [h1, hchar (c + t), ← heq23, ← heq12]; ring
      have hN_poly : ∀ t : ℝ, charPoly3 N t = -t ^ 3 + N.trace * t ^ 2 - sigma2_3 N * t + N.det := by
        intro t
        simp [charPoly3, Matrix.det_fin_three, Matrix.trace, Matrix.diag, sigma2_3, Fin.sum_univ_three]
        ring
      have hN_det : N.det = 0 := by
        have := hN_char 0; rw [hN_poly 0] at this; linarith
      have hN_tr : N.trace = 0 := by
        have h1 := hN_char 1; rw [hN_poly 1, hN_det] at h1
        have hm1 := hN_char (-1); rw [hN_poly (-1), hN_det] at hm1
        linarith
      have hN_sig : sigma2_3 N = 0 := by
        have h1 := hN_char 1; rw [hN_poly 1, hN_det, hN_tr] at h1; linarith
      have hN_cube : N ^ 3 = 0 := by
        have hadj := thm_4_1_cayley_hamilton_adj_proved N
        rw [hN_tr, hN_sig, zero_smul, zero_smul, sub_zero, add_zero] at hadj
        have hmul := Matrix.mul_adjugate N
        rw [hN_det, zero_smul, hadj] at hmul
        simpa [pow_three, Matrix.mul_assoc] using hmul
      have hN_selfAdj : IsGSelfAdjoint G N := by
        unfold IsGSelfAdjoint
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        exact Matrix.IsSymm.sub hL (Matrix.IsSymm.smul hG.1 c)
      set K : Matrix (Fin 3) (Fin 3) ℝ := if N * N = 0 then N else N * N
      have hK_eq : K = N ∨ K = N ^ 2 := by
        by_cases hNN : N * N = 0
        · left; simp [K, hNN]
        · right; simp [K, hNN, sq]
      have hK_ne : K ≠ 0 := by
        by_cases hNN : N * N = 0
        · simp [K, hNN, hN_ne]
        · simp [K, hNN]
      have hK_sq : K * K = 0 := by
        by_cases hNN : N * N = 0
        · simp [K, hNN]
        · simp only [K, hNN, ↓reduceIte]
          calc (N * N) * (N * N) = (N ^ 3) * N := by simp [pow_three, Matrix.mul_assoc]
            _ = 0 := by rw [hN_cube, Matrix.zero_mul]
      have hK_selfAdj : IsGSelfAdjoint G K := by
        by_cases hNN : N * N = 0
        · simpa [K, hNN] using hN_selfAdj
        · simp only [K, hNN, ↓reduceIte]
          unfold IsGSelfAdjoint
          change (G * (N * N))ᵀ = G * (N * N)
          have hGN : (G * N)ᵀ = G * N := hN_selfAdj
          have hNG : Nᵀ * G = G * N := by
            rw [Matrix.transpose_mul, hG.1.eq] at hGN; exact hGN
          rw [Matrix.transpose_mul, Matrix.transpose_mul, hG.1.eq]
          calc (Nᵀ * Nᵀ) * G = Nᵀ * (Nᵀ * G) := Matrix.mul_assoc _ _ _
            _ = Nᵀ * (G * N) := by rw [hNG]
            _ = (Nᵀ * G) * N := (Matrix.mul_assoc _ _ _).symm
            _ = (G * N) * N := by rw [hNG]
            _ = G * (N * N) := Matrix.mul_assoc _ _ _
      rcases hG with ⟨hG_symm, P, hP_det, hPG⟩
      have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det)
      have hPinv' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)
      set B : Matrix (Fin 3) (Fin 3) ℝ := P⁻¹ * K * P
      have hB_ne : B ≠ 0 := by
        intro hB0
        apply hK_ne
        calc K = (P * P⁻¹) * K * (P * P⁻¹) := by rw [hPinv, Matrix.one_mul, Matrix.mul_one]
          _ = P * B * P⁻¹ := by dsimp [B]; simp [Matrix.mul_assoc]
          _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
      have hB_sq : B * B = 0 := by
        dsimp [B]
        calc P⁻¹ * K * P * (P⁻¹ * K * P) = P⁻¹ * (K * (P * P⁻¹) * K) * P := by
              simp [Matrix.mul_assoc]
          _ = P⁻¹ * (K * K) * P := by rw [hPinv, Matrix.mul_one]
          _ = 0 := by rw [hK_sq, Matrix.mul_zero, Matrix.zero_mul]
      have hJB_eq : lorentzDiag3 * B = Pᵀ * (G * K) * P := by
        rw [← hPG]; dsimp [B]
        calc Pᵀ * G * P * (P⁻¹ * K * P) = Pᵀ * G * (P * P⁻¹) * K * P := by simp only [Matrix.mul_assoc]
          _ = Pᵀ * G * 1 * K * P := by rw [hPinv]
          _ = Pᵀ * G * K * P := by rw [Matrix.mul_one]
          _ = Pᵀ * (G * K) * P := by rw [Matrix.mul_assoc Pᵀ G]
      have hJB_symm : (lorentzDiag3 * B).IsSymm := by
        rw [hJB_eq]
        change (Pᵀ * (G * K) * P)ᵀ = _
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hK_selfAdj.eq,
          ← Matrix.mul_assoc Pᵀ (G * K) P]
      have hBtJ : Bᵀ * lorentzDiag3 = lorentzDiag3 * B := by
        have h := hJB_symm.eq
        rw [Matrix.transpose_mul, lorentzDiag3_symm.eq] at h; exact h
      have hB_bil0 : ∀ u v : Fin 3 → ℝ,
          dotProduct (B.mulVec u) (lorentzDiag3.mulVec (B.mulVec v)) = 0 := by
        intro u v
        have hstep : Bᵀ * lorentzDiag3 * B = 0 := by
          rw [hBtJ, Matrix.mul_assoc, hB_sq, Matrix.mul_zero]
        rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hstep,
          Matrix.zero_mulVec, dotProduct_zero]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, B.mulVec (Pi.single j₀ 1) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hB_ne
        ext i j
        have := congr_fun (hall j) i
        simpa [Matrix.mulVec_single] using this
      let w : Fin 3 → ℝ := B.mulVec (Pi.single j₀ 1)
      have hw_null : dotProduct w (lorentzDiag3.mulVec w) = 0 := hB_bil0 _ _
      have hB_col : ∀ j : Fin 3, B.mulVec (Pi.single j 1) =
          ((B.mulVec (Pi.single j 1)) 0 / w 0) • w := fun j =>
        lorentz3_null_orth_collinear w (B.mulVec (Pi.single j 1)) hj₀ hw_null
          (hB_bil0 _ _) (hB_bil0 _ _)
      let q : Fin 3 → ℝ := lorentzDiag3.mulVec w
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hj₀
        change w = 0
        calc w = (lorentzDiag3 * lorentzDiag3).mulVec w := by
              rw [lorentzDiag3_mul_self, Matrix.one_mulVec]
          _ = lorentzDiag3.mulVec q := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hq0, Matrix.mulVec_zero]
      let S : Matrix (Fin 3) (Fin 3) ℝ := lorentzDiag3 * B
      have hS_col : ∀ i j : Fin 3, S i j = q i * (B 0 j / w 0) := by
        intro i j
        have h1 : (S.mulVec (Pi.single j 1)) i = S i j := by simp [Matrix.mulVec_single]
        rw [← h1]
        have h2 : S.mulVec (Pi.single j 1) = lorentzDiag3.mulVec (B.mulVec (Pi.single j 1)) :=
          (Matrix.mulVec_mulVec (Pi.single j 1) lorentzDiag3 B).symm
        rw [h2, hB_col j, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hB0j : (B.mulVec (Pi.single j 1)) 0 = B 0 j := by simp [Matrix.mulVec_single]
        rw [hB0j, mul_comm]
      have hq0_ne : q 0 ≠ 0 := by
        have hw0 : w 0 ≠ 0 := fun h0 => hj₀ (lorentz3_null_zero_of_head_zero w hw_null h0)
        have hq0 : q 0 = -w 0 := by
          change (lorentzDiag3.mulVec w) 0 = -w 0
          simp [lorentzDiag3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hq0]; exact neg_ne_zero.mpr hw0
      let r : ℝ := (B 0 0 / w 0) / q 0
      have hS_outer : S = r • Matrix.of (fun i j => q i * q j) := by
        ext i j
        rw [hS_col i j]
        have hsym0 : S 0 j = S j 0 := congr_fun (congr_fun hJB_symm.eq j) 0
        rw [hS_col 0 j, hS_col j 0] at hsym0
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hBj : B 0 j / w 0 = r * q j := by
          have hmul : q 0 * (B 0 j / w 0) = q 0 * (r * q j) := by
            have h1 : q 0 * (r * q j) = q j * (B 0 0 / w 0) := by
              change q 0 * (((B 0 0 / w 0) / q 0) * q j) = q j * (B 0 0 / w 0)
              rw [← mul_assoc, mul_div_cancel₀ _ hq0_ne, mul_comm]
            rw [hsym0, h1]
          exact mul_left_cancel₀ hq0_ne hmul
        rw [hBj]; ring
      have hr_ne : r ≠ 0 := by
        intro hr0
        rw [hr0, zero_smul] at hS_outer
        apply hB_ne
        calc B = lorentzDiag3 * S := by
              dsimp [S]; rw [← Matrix.mul_assoc, lorentzDiag3_mul_self, Matrix.one_mul]
          _ = 0 := by rw [hS_outer, Matrix.mul_zero]
      set σ : ℝ := if 0 < r then 1 else -1
      set s : ℝ := Real.sqrt |r|
      have hs_sq : σ * (s * s) = r := by
        have hsq : s * s = |r| := Real.mul_self_sqrt (abs_nonneg r)
        rw [hsq]
        by_cases hpos : 0 < r
        · simp [σ, hpos, abs_of_pos hpos]
        · have hneg : r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr_ne
          simp [σ, hpos, abs_of_neg hneg]
      have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hr_ne)
      set β : Fin 3 → ℝ := s • ((P⁻¹)ᵀ.mulVec q)
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        have hPq0 : (P⁻¹)ᵀ.mulVec q = 0 := (smul_eq_zero.mp hβ0).resolve_left hs_ne
        apply hq_ne
        calc q = (Pᵀ * (P⁻¹)ᵀ).mulVec q := by
              rw [← Matrix.transpose_mul, hPinv', Matrix.transpose_one, Matrix.one_mulVec]
          _ = Pᵀ.mulVec ((P⁻¹)ᵀ.mulVec q) := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hPq0, Matrix.mulVec_zero]
      have hGK : G * K = σ • Matrix.of (fun i j => β i * β j) := by
        have hGK_eq : G * K = (P⁻¹)ᵀ * S * P⁻¹ := by
          have hPt : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPinv, Matrix.transpose_one]
          calc G * K = 1 * (G * K) * 1 := by simp
            _ = ((P⁻¹)ᵀ * Pᵀ) * (G * K) * (P * P⁻¹) := by rw [hPt, hPinv]
            _ = (P⁻¹)ᵀ * (Pᵀ * (G * K) * P) * P⁻¹ := by simp [Matrix.mul_assoc]
            _ = (P⁻¹)ᵀ * S * P⁻¹ := by rw [← hJB_eq]
        rw [hGK_eq, hS_outer]
        ext i j
        have h1 : ((P⁻¹)ᵀ * (r • Matrix.of (fun a b => q a * q b)) * P⁻¹) i j =
            r * (((P⁻¹)ᵀ.mulVec q) i * ((P⁻¹)ᵀ.mulVec q) j) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
            Matrix.mulVec, dotProduct, smul_eq_mul, Fin.sum_univ_three]
          ring
        rw [h1]
        simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, β, Pi.smul_apply]
        rw [← hs_sq]; ring
      refine ⟨c, σ, K, β, ?_, hβ_ne, hK_ne, hK_sq, hK_eq, hK_selfAdj, hN_cube, hGK⟩
      by_cases hpos : 0 < r <;> simp [σ, hpos]

/-! ### Lemma 3.5: Pointwise derivative identity at a regular J₃ point -/

theorem lem_3_5_j3_identity_proved (D : J3PointwiseData) :
    D.b = D.k ^ 2 ∧ D.Eb = 4 * D.k ∧ D.Eb ≠ 0 := by
  have hG_comm : ∀ u v : Fin 3 → ℝ, dotProduct u (D.G.mulVec v) = dotProduct v (D.G.mulVec u) :=
    symm_dotProduct_comm D.G_symm
  have hbasis_zero : ∀ w : Fin 3 → ℝ,
      dotProduct w (D.G.mulVec D.U₀) = 0 →
      dotProduct w (D.G.mulVec D.E) = 0 →
      dotProduct w (D.G.mulVec D.Z) = 0 → w = 0 := by
    intro w hU hE hZ
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j =>
      match j with
      | 0 => D.U₀ i
      | 1 => D.E i
      | 2 => D.Z i)
    have hB_col0 : (fun i => B i 0) = D.U₀ := rfl
    have hB_col1 : (fun i => B i 1) = D.E := rfl
    have hB_col2 : (fun i => B i 2) = D.Z := rfl
    have hBGB : Bᵀ * D.G * B = !![0, 0, 1; 0, 1, 0; 1, 0, 0] := by
      ext a b
      have hentry : (Bᵀ * D.G * B) a b =
          dotProduct (fun i => B i a) (D.G.mulVec (fun i => B i b)) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hentry]
      fin_cases a <;> fin_cases b <;>
        simp [hB_col0, hB_col1, hB_col2, D.g_U₀U₀, D.g_EE, D.g_EU₀, D.g_U₀Z, D.g_EZ, D.g_ZZ,
          hG_comm D.Z D.U₀, hG_comm D.Z D.E, hG_comm D.U₀ D.E]
    have hdet_ne : (Bᵀ * D.G).det ≠ 0 := by
      have hd : (Bᵀ * D.G * B).det = -1 := by
        rw [hBGB]; simp [Matrix.det_fin_three]
      rw [Matrix.det_mul] at hd
      intro h0; rw [h0, zero_mul] at hd; norm_num at hd
    have hmul0 : (Bᵀ * D.G).mulVec w = 0 := by
      funext a
      have : ((Bᵀ * D.G).mulVec w) a = dotProduct (fun i => B i a) (D.G.mulVec w) := by
        rw [← Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [this, hG_comm]
      fin_cases a
      · simpa [hB_col0] using hU
      · simpa [hB_col1] using hE
      · simpa [hB_col2] using hZ
    have hinv := Matrix.nonsing_inv_mul (Bᵀ * D.G) (isUnit_iff_ne_zero.mpr hdet_ne)
    calc w = ((Bᵀ * D.G)⁻¹ * (Bᵀ * D.G)).mulVec w := by rw [hinv, Matrix.one_mulVec]
      _ = (Bᵀ * D.G)⁻¹.mulVec ((Bᵀ * D.G).mulVec w) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  have hexpand : ∀ w : Fin 3 → ℝ,
      w = dotProduct w (D.G.mulVec D.Z) • D.U₀ +
          dotProduct w (D.G.mulVec D.E) • D.E +
          dotProduct w (D.G.mulVec D.U₀) • D.Z := by
    intro w
    apply sub_eq_zero.mp
    apply hbasis_zero
    · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        D.g_U₀U₀, D.g_EU₀, hG_comm D.Z D.U₀, D.g_U₀Z]
      ring
    · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        hG_comm D.U₀ D.E, D.g_EU₀, D.g_EE, hG_comm D.Z D.E, D.g_EZ]
      ring
    · simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        D.g_U₀Z, D.g_EZ, D.g_ZZ]
      ring
  have hNZ_U₀ : dotProduct (D.N.mulVec D.Z) (D.G.mulVec D.U₀) = 0 := by
    rw [isGSelfAdjoint_dotProduct D.G_symm D.N_selfAdj, D.N_U₀, Matrix.mulVec_zero, dotProduct_zero]
  have hNZ_E : dotProduct (D.N.mulVec D.Z) (D.G.mulVec D.E) = D.k := by
    rw [isGSelfAdjoint_dotProduct D.G_symm D.N_selfAdj, D.N_E, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, hG_comm D.Z D.U₀, D.g_U₀Z, mul_one]
  have hNZ : D.N.mulVec D.Z = dotProduct (D.N.mulVec D.Z) (D.G.mulVec D.Z) • D.U₀ + D.k • D.E := by
    have h := hexpand (D.N.mulVec D.Z)
    rw [hNZ_U₀, hNZ_E, zero_smul, add_zero] at h
    exact h
  have hN2Z : (D.N * D.N).mulVec D.Z = (D.k ^ 2) • D.U₀ := by
    rw [← Matrix.mulVec_mulVec, hNZ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      D.N_U₀, D.N_E, smul_zero, zero_add, smul_smul, sq]
  have hb : D.b = D.k ^ 2 := by
    have h := D.N2_Z.symm.trans hN2Z
    have hdot := congr_arg (fun u => dotProduct u (D.G.mulVec D.Z)) h
    simp only [smul_dotProduct, smul_eq_mul, D.g_U₀Z, mul_one] at hdot
    exact hdot
  have hnabZ_exp : D.nabZU₀ =
      dotProduct D.nabZU₀ (D.G.mulVec D.Z) • D.U₀ +
      dotProduct D.nabZU₀ (D.G.mulVec D.E) • D.E := by
    have h := hexpand D.nabZU₀
    rw [D.nabZ_norm, zero_smul, add_zero] at h
    exact h
  have hnabZ_E : dotProduct D.nabZU₀ (D.G.mulVec D.E) = -(1 / (2 * D.k)) := by
    have h1 : D.N.mulVec D.nabZU₀ = (dotProduct D.nabZU₀ (D.G.mulVec D.E) * D.k) • D.U₀ := by
      conv_lhs => rw [hnabZ_exp]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        D.N_U₀, D.N_E, smul_zero, zero_add, smul_smul]
    have h2 := h1.symm.trans D.nabZ_NU₀
    have hdot := congr_arg (fun u => dotProduct u (D.G.mulVec D.Z)) h2
    simp only [smul_dotProduct, smul_eq_mul, D.g_U₀Z, mul_one] at hdot
    field_simp [D.k_ne]
    linarith
  have hnabE_exp : D.nabEU₀ =
      dotProduct D.nabEU₀ (D.G.mulVec D.Z) • D.U₀ +
      dotProduct D.nabEU₀ (D.G.mulVec D.E) • D.E := by
    have h := hexpand D.nabEU₀
    rw [D.nabE_norm, zero_smul, add_zero] at h
    exact h
  have hnabE_E : dotProduct D.nabEU₀ (D.G.mulVec D.E) = 0 := by
    have h1 : D.N.mulVec D.nabEU₀ = (dotProduct D.nabEU₀ (D.G.mulVec D.E) * D.k) • D.U₀ := by
      conv_lhs => rw [hnabE_exp]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        D.N_U₀, D.N_E, smul_zero, zero_add, smul_smul]
    have h2 := h1.symm.trans D.nabE_NU₀
    have hdot := congr_arg (fun u => dotProduct u (D.G.mulVec D.Z)) h2
    simp only [smul_dotProduct, smul_eq_mul, D.g_U₀Z, mul_one, zero_dotProduct] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right D.k_ne
  have hnabE_Z : dotProduct D.nabEU₀ (D.G.mulVec D.Z) = -(1 / (2 * D.k)) := by
    rw [D.hess_symm, hnabZ_E]
  have hnabE : D.nabEU₀ = (-(1 / (2 * D.k))) • D.U₀ := by
    rw [hnabE_exp, hnabE_E, zero_smul, add_zero, hnabE_Z]
  have hEb : D.Eb = 4 * D.k := by
    have h := D.prod_rule
    rw [D.sinjukov_ENZ, D.sinjukov_EZ, Matrix.mulVec_smul, D.N_E, smul_smul, hnabE_Z, hnabE,
      hb] at h
    have hdot := congr_arg (fun u => dotProduct u (D.G.mulVec D.Z)) h
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, D.g_U₀Z, mul_one] at hdot
    have hbk : D.k ^ 2 * -(1 / (2 * D.k)) = -(D.k / 2) := by
      field_simp [D.k_ne]
    rw [hbk] at hdot
    linarith
  exact ⟨hb, hEb, by rw [hEb]; exact mul_ne_zero (by norm_num) D.k_ne⟩

/-! ### Theorem 5.2 (Case 2 axis nonreal) & Theorem 5.3 (Killing prolongation algebra) -/

theorem thm_5_2_axis_nonreal_proved (lam₀ : ℝ) (hlam : lam₀ ≠ 0) :
    ∀ μ : ℝ, (!![0, lam₀; -lam₀, 0] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  intro μ
  have hdet : (!![0, lam₀; -lam₀, 0] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      μ ^ 2 + lam₀ ^ 2 := by
    simp [Matrix.det_fin_two]; ring
  rw [hdet]
  have hpos : 0 < μ ^ 2 + lam₀ ^ 2 := by nlinarith [sq_nonneg μ, sq_pos_of_ne_zero hlam]
  exact ne_of_gt hpos

theorem thm_5_3_prolongation_algebra_proved (D : KillingProlongationPointData) :
    (∀ a b c : Fin 3,
      (1 / 3 : ℝ) *
        (D.eps * (D.J b c * D.alpha a + D.alpha c * D.J b a) -
         D.eps * (D.J c b * D.alpha a + D.alpha b * D.J c a)) =
      D.eps * D.alpha a * D.J b c) ∧
    (∀ d a b c : Fin 3,
      (D.eps * (D.J d a * D.J b c + D.alpha a * ∑ i : Fin 3, D.C d b c i * D.alpha i)) -
        ∑ i : Fin 3, D.C d b c i * (D.eps * D.alpha a * D.alpha i) =
      D.eps * D.J d a * D.J b c) := by
  constructor
  · intro a b c
    have hcb : D.J c b = -(D.J b c) := D.J_skew c b
    have hba : D.J b a = -(D.J a b) := D.J_skew b a
    have htw := D.twist_free a b c
    rw [hcb, hba]
    have hsum : -(D.alpha c * D.J a b) - D.alpha b * D.J c a = D.alpha a * D.J b c := by
      linarith
    calc (1 / 3 : ℝ) *
          (D.eps * (D.J b c * D.alpha a + D.alpha c * -D.J a b) -
           D.eps * (-D.J b c * D.alpha a + D.alpha b * D.J c a))
        = (1 / 3 : ℝ) * (D.eps * (2 * (D.alpha a * D.J b c) +
            (-(D.alpha c * D.J a b) - D.alpha b * D.J c a))) := by ring
      _ = (1 / 3 : ℝ) * (D.eps * (2 * (D.alpha a * D.J b c) + D.alpha a * D.J b c)) := by
            rw [hsum]
      _ = D.eps * D.alpha a * D.J b c := by ring
  · intro d a b c
    have hpull : ∑ i : Fin 3, D.C d b c i * (D.eps * D.alpha a * D.alpha i) =
        D.eps * D.alpha a * ∑ i : Fin 3, D.C d b c i * D.alpha i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpull]
    ring

end BurnsMatveev.Proofs
