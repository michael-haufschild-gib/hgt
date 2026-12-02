import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PhysicalClocks

/-! # Disjoint gap sets for the two signs of a terminal bond -/

open Filter Set MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open NestedPrefixes
noncomputable section

/-- A terminal bond of strength y gives the two smaller-chain fields
+y and −y in the two spin sectors. Beyond a finite cutoff both spectra
avoid every prescribed finite list of oriented gaps, including zero.
The list may be chosen after seeing the entire smaller chain. -/
theorem gaussian_opposite_field_gaps :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (C : Finset ℝ), ∀ᶠ y : ℝ in atTop,
      ∀ (i j : Config k), i≠j → ∀ b : C,
        orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j≠b.val ∧
        orderedBoundaryEnergy ω k (-y) i-orderedBoundaryEnergy ω k (-y) j≠b.val := by
  classical
  filter_upwards [gaussian_finite_anchored_levels] with ω hfin k C
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i=j
  · exact .of_forall fun _ hn => (hn hij).elim
  let l : {v : Config k // v≠j} := ⟨i,hij⟩
  let δ (p : {v : Config k // v≠j}) : ℤ := if p=l then 1 else 0
  have hn : δ≠0 := fun he => by simpa [δ] using congrFun he l
  have h (b : C) : {t : ℝ | orderedBoundaryEnergy ω k t i-orderedBoundaryEnergy ω k t j=b.val}.Finite := by
    simpa [δ,apply_ite,ite_mul,l,fieldGaps] using hfin k j δ hn b.val
  have he (b : C) : ∀ᶠ y : ℝ in atTop,
      orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j≠b.val ∧
      orderedBoundaryEnergy ω k (-y) i-orderedBoundaryEnergy ω k (-y) j≠b.val := by
    obtain ⟨M,hM⟩ := (h b).bddAbove
    obtain ⟨m,hm⟩ := (h b).bddBelow
    filter_upwards [eventually_gt_atTop M,eventually_gt_atTop (-m)] with y hy hy'
    have hylo : -y < m := by linarith only [hy']
    exact ⟨fun hh => hy.not_ge (hM hh),fun hh => hylo.not_ge (hm hh)⟩
  filter_upwards [eventually_all.mpr he] with y hy
  exact fun _ => hy

#print axioms gaussian_opposite_field_gaps
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
