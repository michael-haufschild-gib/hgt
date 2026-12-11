import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests.PhysicalForest
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PhysicalReturn

/-! # A fixed catalogue covers the earliest physical post-crossing scalar collision -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open PrescribedTimes EmptyVisitFlux SharpOccupation Real MeasureTheory Finset Filter Set
open PrecisionReturns PrecisionReturns.LatticeWindows.CollisionSpacings
open scoped Classical

/-- A centre chosen from a short, draw-independent list fixes an entire full-rank
box at the earliest affordable collision from the original crossing. -/
theorem gaussian_original_catalogued_box :
    ∃ G : (n T : ℕ) → Finset (Bits (n+2)→ℝ),
      (∀ n T, let B := max (n+2) T
        let p := Fintype.card (PrefixIndex n)
        let D := 2^(n+2)
        let L := 1024*D*(p+1)*(B+1)
        (G n T).card  ≤  D*(2*B*L+1)^(p+1)) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let K := k+3
        let H : selfAdjoint (PrecisionReturns.Register K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
        let E := H.2.isHermitian.eigenvalues
        let w := fun j => -E j/(2*π)
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
          let v := firstVisit H σ 0 (1/10)
          ∃ t, IsLeast {s | σ ≤ s ∧ orbitCircuitDistance H 0 s ≤ 1/10 ∧ ¬Function.Injective (flow w s)} t ∧
            v ≤ t ∧ (t-v)*(circuitHamiltonianSpectralWidth H/(2*π)) ≤ 2*physicalArc (1/10) ∧
            ∃ a b, w b < w a ∧ flow w t a=flow w t b ∧ ∀ T : ℕ, t/(2*π) ≤ T → ∃ z∈G (k+1) T,
              certifies z E a b t ∧
              LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b (centreOrder Subtype.val (eraseOrder (k+1) a) z))) := by
  obtain ⟨G,hG,hcover⟩ := gaussian_collision_forests
  refine ⟨G,hG,?_⟩
  filter_upwards [hcover,gaussian_original_full_winding_box,gaussian_path_all_prefixes_maximally_projective] with ω hω hfirst hmax
  filter_upwards [hω,hfirst] with k hg htrue
  intro K H E w P
  obtain ⟨σ,hσ,hcross,hpre,t,ht,hvt,hdelay,_⟩ := htrue
  refine ⟨σ,hσ,hcross,hpre,t,ht,hvt,hdelay,?_⟩
  have hcol := ht.1.2.2
  simp only [Function.Injective,not_forall] at hcol
  obtain ⟨i,j,hij,hne⟩ := hcol
  have hmw : MaximallyProjectiveEnergy w := by
    simpa only [w,div_eq_inv_mul] using (maximallyProjectiveEnergy_neg (hmax k)).const_mul (inv_ne_zero two_pi_pos.ne')
  have make (a b : Bits K) (hba : w b < w a) (hc : flow w t a=flow w t b) :
      ∀ T : ℕ, t/(2*π) ≤ T → ∃ z∈G (k+1) T, certifies z E a b t ∧
        LinearIndependent ℚ (Fin.cons (1:ℝ) (direction w b (centreOrder Subtype.val (eraseOrder (k+1) a) z))) := by
    intro T hT
    have hab : a ≠ b := fun e => hba.ne (congrArg w e.symm)
    have hh : |t/(2*π)|  ≤  T := by rw [abs_of_nonneg (div_nonneg (hσ.le.trans ht.1.1) two_pi_pos.le)]; exact hT
    obtain ⟨z,hz,h⟩ := hg T t hh ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr ht.1.2.1) a
    exact ⟨z,hz,h b hab hc,independent_directions w hmw hba _⟩
  rcases lt_or_gt_of_ne (hmw.injective.ne hne) with h|h
  · exact ⟨j,i,h,hij.symm,make j i h hij.symm⟩
  · exact ⟨i,j,h,hij,make i j h hij⟩

#print axioms gaussian_original_catalogued_box
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
