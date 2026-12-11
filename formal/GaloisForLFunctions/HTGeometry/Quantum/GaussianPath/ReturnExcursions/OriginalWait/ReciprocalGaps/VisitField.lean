import GaloisForLFunctions.HTGeometry.BigradedCorank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.PrescribedConstants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ClosingTurn
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.FirstEntry

/-! # Normalized scalar entries over the field of the frozen couplings -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Filter MeasureTheory Set Real
open SpectralJets.SelectedDates SpectralJets.SelectedDates.AlgebraicTimes
open SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open EntrySensitivity.PrescribedCharacters

/-- A prescribed transcendental constant stays transcendental over every sampled prefix field. -/
theorem gaussian_constant (c : ℂ) (hc : Transcendental ℚ c) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let u := pathPauliDisorderShell ω (k+1)
      Transcendental (IntermediateField.adjoin ℚ (range fun i => (u (pathCoeffEquiv (k+1) i):ℂ))) c := by
  let z := fun _ : Unit => c
  let F := IntermediateField.adjoin ℚ (range z)
  letI : Countable F := (countable_intermediateFieldAdjoin (countable_range z)).to_subtype
  have hz : AlgebraicIndependent ℚ z := algebraicIndependent_unique_type_iff.mpr hc
  filter_upwards [gaussian_sample_coordinates F] with ω hω k
  let x := fun i => (pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i):ℂ)
  have hzx := (algebraicIndependent_sumElim_intermediateField_iff z x).mpr ⟨hz,hω k⟩
  have hxz : AlgebraicIndependent ℚ (Sum.elim z x) :=
    (algebraicIndependent_equiv' (Equiv.sumComm _ _) (by funext j; cases j <;> rfl :
        Sum.elim x z ∘ (Equiv.sumComm _ _) = Sum.elim z x)).mpr hzx
  exact algebraicIndependent_unique_type_iff.mp ((algebraicIndependent_sumElim_intermediateField_iff x z).mp hxz).2

/-- In units of a full turn every scalar entry at error one tenth is transcendental
over the disorder field, simultaneously over all positive outside origins. -/
theorem gaussian_normalized_entries :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let u := pathPauliDisorderShell ω (k+1)
      let F := IntermediateField.adjoin ℚ (range fun i => (u (pathCoeffEquiv (k+1) i):ℂ))
      let H : selfAdjoint (SharpOccupation.Register (k+3)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      ∀ b > (0:ℝ), 1/10<orbitCircuitDistance H 0 b →
        Transcendental F ((PrecisionReturns.firstVisit H b 0 (1/10)/(2*π):ℝ):ℂ) := by
  let r := SharpOccupation.physicalArc (1/10)
  have hr : Transcendental ℚ (r:ℂ) := fun h => tenth_closing_turn_transcendental
    ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective).mp h)
  have he : (0:ℝ)<1/10 := by norm_num
  have hs : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [gaussian_constant (r:ℂ) hr,gaussian_first_entry_character ∅ countable_empty _ he hs] with ω hω hent k
  intro u F H b hb₀ hb
  let E := H.2.isHermitian.eigenvalues
  let v := PrecisionReturns.firstVisit H b 0 (1/10)
  let L := algebraicClosure F ℂ
  obtain ⟨i,j,_,⟨q,hq⟩,_⟩ := hent k b hb₀ hb
  have hq' : v/(2*π)*(E i-E j)-(q:ℝ)=r := by
    change v*(E i-E j)=2*π*((q:ℝ)+r) at hq
    rw [div_mul_eq_mul_div, hq, mul_div_cancel_left₀ _ two_pi_pos.ne',add_sub_cancel_left]
  have hE := (frozen_matrix_entries k ω).2.2
  intro hv
  have hval : ((v/(2*π):ℝ):ℂ)∈L := mem_algebraicClosure_iff.mpr hv
  push_cast at hval
  apply hω k
  apply mem_algebraicClosure_iff.mp
  rw [←hq']
  push_cast
  exact L.sub_mem (L.mul_mem hval (L.sub_mem (hE i) (hE j))) (L.intCast_mem q)

#print axioms gaussian_normalized_entries
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
