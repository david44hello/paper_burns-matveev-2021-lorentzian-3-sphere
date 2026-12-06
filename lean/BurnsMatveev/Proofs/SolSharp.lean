module

/-
Assemble the Sol example from its covering, invariant metrics, complete
geodesics, and common Killing field calculation.
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/

public import BurnsMatveev.Proofs.SolFlatAndTopology

public section
namespace BurnsMatveev.Proofs

open scoped ContDiff Matrix

theorem sol_sharp_of_complete_and_killing
    (hcomplete : IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar)
    (hkilling : ∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ X →
      IsKillingFieldCoords solG X Set.univ →
      IsKillingFieldCoords solGbar X Set.univ →
      (∀ (x : Fin 3 → ℝ) (m : Fin 2 → ℤ),
        X ![x 0, x 1 + (m 0 : ℝ), x 2 + (m 1 : ℝ)] = X x) →
      (∀ x : Fin 3 → ℝ,
        let JA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 17, 24; 0, 12, 17]
        X ![x 0 + 2, 17 * x 1 + 24 * x 2, 12 * x 1 + 17 * x 2] = JA.mulVec (X x)) →
      ∀ x : Fin 3 → ℝ, X x = 0) :
    (IsQuotientCoveringMap (Quotient.mk solPi1Setoid) SolPi1 ∧
      SimplyConnectedSpace (ℝ × (Fin 2 → ℝ)) ∧
      CompactSpace SolSemiBundle ∧
      T2Space SolSemiBundle ∧
      Infinite SolPi1 ∧
      (∀ φ : SolPi1 → ℝ, (∀ a b : SolPi1, φ (a * b) = φ a + φ b) → ∀ g : SolPi1, φ g = 0) ∧
      (¬ ∃ (H : Subgroup SolIndexTwoPi1), H.Normal ∧ Nonempty (H ≃* Multiplicative ℤ))) ∧
    (∀ i j : Fin 3, ContDiff ℝ ∞ (fun x => solG x i j) ∧ ContDiff ℝ ∞ (fun x => solGbar x i j)) ∧
    (∀ x : Fin 3 → ℝ, IsLorentzian3 (solG x) ∧ IsLorentzian3 (solGbar x)) ∧
    (∀ γ ∈ SolPi1, ∀ x : Fin 3 → ℝ,
      let J := solDeckJac γ x
      J.det = 1 ∧
      Jᵀ * solG (solDeckCoords γ x) * J = solG x ∧
      Jᵀ * solGbar (solDeckCoords γ x) * J = solGbar x ∧
      (∀ v : Fin 2 → ℝ, solFutureCone v →
        solFutureCone ![J 1 1 * v 0 + J 1 2 * v 1, J 2 1 * v 0 + J 2 2 * v 1])) ∧
    IsProjectivelyEquivCoords solG solGbar Set.univ ∧
    ¬ IsAffinelyEquivCoords solG solGbar Set.univ ∧
    (IsGeodesicallyCompleteCoords solG ∧ IsGeodesicallyCompleteCoords solGbar) ∧
    (∀ X : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ X →
      IsKillingFieldCoords solG X Set.univ →
      IsKillingFieldCoords solGbar X Set.univ →
      (∀ (x : Fin 3 → ℝ) (m : Fin 2 → ℤ),
        X ![x 0, x 1 + (m 0 : ℝ), x 2 + (m 1 : ℝ)] = X x) →
      (∀ x : Fin 3 → ℝ,
        let JA : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 17, 24; 0, 12, 17]
        X ![x 0 + 2, 17 * x 1 + 24 * x 2, 12 * x 1 + 17 * x 2] = JA.mulVec (X x)) →
      ∀ x : Fin 3 → ℝ, X x = 0) := by
  obtain ⟨hs,hb,hL,_,hproj,hnonaff,hdeck⟩ := prop_1_4_sol_projective_nonaffine
  exact ⟨prop_1_4_sol_topology_and_cohomology,fun i j => ⟨hs i j,hb i j⟩,
    hL,hdeck,hproj,hnonaff,hcomplete,hkilling⟩

end BurnsMatveev.Proofs
