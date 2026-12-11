import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.CollisionDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.SelectedGap

/-! # Explicit exceptional tolerances of the first scalar return clock -/

open Set MeasureTheory Filter Topology Real
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
open EmptyVisitFlux SharpOccupation PrecisionReturns
open private at_arc_entry from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.FirstReading.ScalarBranch
open private first_at_nearby_width from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PrecisionResponse.SelectedGap
noncomputable section

private theorem strict_of_injective {I : Type*} (w : I → ℝ) {t r : ℝ} {i j : I}
    (hi : Function.Injective (flow w t)) (hf : pairFace (forwardUnitArc r) w r t i j) :
    inwardFace w r t i j := by
  refine ⟨hf.1,hf.2.1,fun k hki hkj => ?_⟩
  obtain ⟨x,hx,hphase⟩ := hf.2.2 k hki hkj
  have hlo : x≠0 := by
    rintro rfl
    exact hki (hi (sub_eq_zero.mp (hphase.symm.trans (AddCircle.coe_zero 1))))
  have hhi : x≠r := by
    rintro rfl
    exact hkj (hi (sub_left_inj.mp (hphase.symm.trans hf.2.1.symm)))
  exact ⟨x,⟨lt_of_le_of_ne hx.1 hlo.symm,lt_of_le_of_ne hx.2 hhi⟩,hphase⟩

/-- Before a fixed deadline, a jump or change of local slope at an
outside origin requires the error of an actual pair collision. The same
finite set works at every origin, including origins selected from the draw. -/
theorem gaussian_first_scalar_collision_errors :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (PrecisionReturns.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let w (j : Fin K → Bool) := -H.2.isHermitian.eigenvalues j/(2*π)
      ∀ T : ℝ, let F := (collisionDates w T).image (orbitCircuitDistance H 0)
        F.card ≤ ∑ p : (Fin K → Bool)×(Fin K → Bool), ⌊T*max 0 (w p.1-w p.2)⌋₊ ∧
        ∀ e ∈ Ioo (0:ℝ) (sqrt 2), e∉F → ∀ a > (0:ℝ), e<orbitCircuitDistance H 0 a →
          let v := firstVisit H a 0 e
          v≤T → ∃ i j, w j<w i ∧ ∀ᶠ q in 𝓝 (physicalArc e),
            firstVisit H a 0 (zeroGateArcTolerance q)=v+(physicalArc e-q)/(w i-w j) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω k
  intro K H w T F
  refine ⟨Finset.card_image_le.trans (card_collisionDates w T),?_⟩
  intro e he hmiss a ha hout v hvT
  obtain ⟨hav,hentry⟩ := FirstGate.first_empty_entry_of_outside H he.1 he.2 hout
  have hr := physicalArc_spec he.1 he.2
  have hlevel : orbitCircuitDistance H 0 v=e := (at_arc_entry H hr.1 hentry).trans hr.2
  have hfree : v∉collisionDates w T := fun hh => hmiss (Finset.mem_image.mpr ⟨v,hh,hlevel⟩)
  have hw : Function.Injective w := by
    intro i j hij
    apply (maximallyProjectiveEnergy_neg (hω k)).injective
    exact (div_left_inj' (ne_of_gt (by positivity : (0:ℝ)<2*π))).mp hij
  have hi := injective_off_collisionDates w hw (ha.trans hav) hvT hfree
  obtain ⟨i,j,hface⟩ := (entry_iff_closed_face w hr.1.1.le hr.1.2).mp hentry
  exact ⟨i,j,hface.1,first_at_nearby_width H a he.1 he.2 hout (strict_of_injective w hi hface)⟩

#print axioms gaussian_first_scalar_collision_errors
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.PrecisionResponse
