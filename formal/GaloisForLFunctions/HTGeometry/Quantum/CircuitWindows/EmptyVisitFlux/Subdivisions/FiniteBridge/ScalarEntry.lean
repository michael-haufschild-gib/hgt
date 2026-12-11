import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Bounds.ClockGrowth
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.Reflections.VariablePrecision
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnSpacing.PhysicalComponents.CrossingRecords
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # Genuine scalar entries whose midpoints track prescribed spectral signs -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation SpectralJets ReturnSpacing.PhysicalComponents
noncomputable section

/-- Every interval of length 1+2G contains an actual scalar entry whose midpoint
precedes a visit to the prescribed spectral sign by at most half a time unit. -/
theorem gaussian_sign_near_scalar_entry :
    ∃ q : ℕ, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let G := (2:ℝ)^((2^K:ℕ)^q)
      ∃ e : (Fin K → Bool) ≃ Fin ((2^K-1)+1), ∀ (a : ℝ) (x : Fin (2^K-1) → Bool),
        ∃ t u : ℝ, t ∈ Icc a (a+1+2*G) ∧ Entry (visitSet H 0 (1/10)) t ∧
          u ∈ Icc (t/2) (t/2+1/2) ∧ ∃ z : ℂ, ‖z‖ = 1 ∧
          ‖unitaryEvolution H.val u-z • anchoredSpectralBooleanReflection e
            (hermitianEigenbasisUnitary H.2.isHermitian) x‖ ≤ 1/80 := by
  obtain ⟨q,hG⟩ := derivativePhaseHorizon_double_upper
  refine ⟨q,?_⟩
  filter_upwards [gaussian_path_derivative_phase_filling,eventual_unit_separation] with ω hf hs
  filter_upwards [hf,(tendsto_add_atTop_nat 1).eventually hs] with k hf hs
  intro K H G
  obtain ⟨e,he⟩ := hf
  refine ⟨e,?_⟩
  intro a x
  let b := (a+1)/2
  obtain ⟨u,hu,z,hz,hclose⟩ := phase_interval_approaches_reflection_at_error
    (by norm_num : (0:ℝ) ≤ 1/80) e H b (b+derivativePhaseHorizon k) (he b) x
  let w : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨v,hv,C,hC,herr⟩ := spectral_sign_doubled_time_zero_gate e _ x H u w
  change _ ≤ 2*‖unitaryEvolution H.val u-z •
    anchoredSpectralBooleanReflection e (hermitianEigenbasisUnitary H.2.isHermitian) x‖ at herr
  have hhit : 2*u ∈ visitSet H 0 (1/10) := ⟨v,hv,C,hC,by linarith only [herr,hclose]⟩
  -- A unit step backwards from the doubled visit lies outside the scalar tube.
  have hout : 2*u-1 ∉ visitSet H 0 (1/10) := fun h =>
    (hs (1/10) ⟨by norm_num,le_rfl⟩).1 _ h (by simpa only [sub_add_cancel] using hhit)
  let t := PrecisionReturns.firstVisit H (2*u-1) 0 (1/10)
  have hfirst := PrecisionReturns.firstVisit_isLeast H (2*u-1) 0 (by norm_num : (0:ℝ)<1/10)
  have hleft : 2*u-1 < t := lt_of_le_of_ne hfirst.1.1 (fun h => hout (h ▸ hfirst.1.2))
  have hright : t ≤ 2*u := hfirst.2 ⟨by linarith only,hhit⟩
  have hentry : Entry (visitSet H 0 (1/10)) t := by
    refine ⟨hfirst.1.2,t-(2*u-1),sub_pos.mpr hleft,?_⟩
    intro y hy hfit
    exact hy.2.not_ge (hfirst.2 ⟨by linarith only [hy.1],hfit⟩)
  have hlo := hu.1
  have hup := hu.2.trans (add_le_add le_rfl (hG k))
  dsimp only [b] at hlo hup
  refine ⟨t,u,⟨by linarith only [hlo,hleft],by linarith only [hup,hright]⟩,hentry,
    ⟨by linarith only [hright],by linarith only [hleft]⟩,z,hz,hclose⟩

#print axioms gaussian_sign_near_scalar_entry
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
