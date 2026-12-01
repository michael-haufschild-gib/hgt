import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.PhysicalRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.Correction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralEnclosingArc

/-! # Strict improvement of the optimal circuit error throughout a physical record -/

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
open PrecisionReturns ReturnExcursions.LocalTangents.Multiplicity
noncomputable section

/-- Gate budget for correcting the maximal singular space of an optimal fit. -/
def correctionBudget (K s : ℕ) := s+(32*s+6)^2*(2*K+1)

/-- Every subthreshold budget has positive error at every nonzero time.
A polynomial increase in budget strictly improves that error, uniformly
by a positive amount on each compact record avoiding zero. -/
theorem gaussian_compact_budget_improvement :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      ∀ s : ℕ, 16*s+3<2^K → ∀ T : Set ℝ, IsCompact T → 0∉T →
        ∃ δ>(0:ℝ), ∀ t∈T, orbitCircuitDistance H (correctionBudget K s) t+δ≤orbitCircuitDistance H s t := by
  filter_upwards [gaussian_all_date_circuit_multiplicity] with ω hm k
  intro K u H s hs T hT hzero
  rcases T.eq_empty_or_nonempty with h|hne
  · subst T
    exact ⟨1,zero_lt_one,fun _ ht => ht.elim⟩
  let large := correctionBudget K s
  let gain (t : ℝ) := orbitCircuitDistance H s t-orbitCircuitDistance H large t
  have hc : Continuous gain := (orbitCircuitDistance_lipschitz H s).continuous.sub
    (orbitCircuitDistance_lipschitz H large).continuous
  obtain ⟨t,ht,hmin⟩ := hT.exists_isMinOn hne hc.continuousOn
  have hr := hm k t (fun h => hzero (h ▸ ht))
  let U := unitaryEvolution H.val t
  let d := orbitCircuitDistance H s t
  obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist U s d).mpr le_rfl
  let X := U-z • C.eval.val
  have hpos : 0<‖X‖ := by
    by_contra! h
    have he : X=0 := norm_le_zero_iff.mp h
    have hR := (hr C).1 z
    change 2^K-2≤C.gateCount*16+1+X.rank at hR
    rw [he,Matrix.rank_zero,add_zero] at hR
    omega
  have hcut : ‖X‖<2 := by
    let e := orbitCircuitDistance H 0 t
    obtain ⟨w,hw,B,hB,hf⟩ := (hasProjectiveCircuitApproximation_iff_infDist U 0 e).mpr le_rfl
    have hd : d≤e := (hasProjectiveCircuitApproximation_iff_infDist U s e).mp
      ⟨w,hw,B,hB.trans (Nat.zero_le s),hf⟩
    exact hfit.trans_lt (hd.trans_lt (orbitCircuitDistance_zeroGate_lt_two H t))
  let V : unitary (Register K) := ⟨U,unitaryEvolution_mem_unitary H.2 t⟩
  obtain ⟨B,hB,w,hw,hbetter⟩ := rank_correction (N:=K) (by dsimp only [K]; omega) V C hz hpos hcut
  have hactive : activeRank X≤2*(C.gateCount*16+3) := (hr C).2 z hz
  have hcost : B.gateCount≤large := hB.trans (Nat.add_le_add hC (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (show activeRank X≤32*s+6 by omega) 2)))
  have hgain : 0<gain t := sub_pos.mpr (lt_of_le_of_lt ((hasProjectiveCircuitApproximation_iff_infDist ..).mp
    ⟨w,hw,B,hcost,le_rfl⟩) (hbetter.trans_le hfit))
  refine ⟨gain t,hgain,fun v hv => ?_⟩
  exact (le_sub_iff_add_le'.mp (isMinOn_iff.mp hmin v hv))

#print axioms gaussian_compact_budget_improvement
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
