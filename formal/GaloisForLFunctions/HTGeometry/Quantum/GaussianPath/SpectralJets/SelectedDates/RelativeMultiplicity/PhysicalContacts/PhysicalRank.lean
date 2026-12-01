import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.GateRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.RelativeMultiplicity.PhysicalContacts.NormingKernel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliFields.FrozenEntries

/-! # A linear bound on the active error multiplicity at every nonzero date -/

open Matrix Module Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
open PrecisionReturns AlgebraicTimes DifferentialPhases.AnalyticDates ReturnExcursions.LocalTangents.Multiplicity
noncomputable section

/-- Each relative eigenvalue of a g-gate circuit against the physical
evolution has multiplicity at most 16g+3, even at a date selected by
the circuit. The norming directions of a phased fit span at most twice
that dimension. -/
theorem gaussian_all_date_circuit_multiplicity :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register N) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N, let U := unitaryEvolution H.val t
        (∀ a : ℂ, 2^N-2≤C.gateCount*16+1+(U-a • C.eval.val).rank) ∧
          ∀ z : ℂ, ‖z‖=1 → activeRank (U-z • C.eval.val)≤2*(C.gateCount*16+3) := by
  filter_upwards [gaussian_all_date_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hh hm k
  intro N u H t ht C U
  obtain ⟨b,σ,hi⟩ := hh k t ht
  let x := fun i => u (pathCoeffEquiv (k+1) i)
  let K := algebraicClosure (sampledField ℚ x) ℂ
  obtain ⟨_,hM,hE⟩ := frozen_matrix_entries k ω
  have hR (a : ℂ) := circuit_residual_rank K H hM hE (hm k).injective t b σ hi.algebraicClosure C a
  refine ⟨hR,?_⟩
  intro z hz
  have hzu : z∈unitary ℂ := by
    have he : star z*z=1 := by rw [Complex.star_def,Complex.conj_mul',hz]; norm_num
    exact Unitary.mem_iff.mpr ⟨he,(mul_comm ..).trans he⟩
  let Q : unitary (Register N) := ⟨z • C.eval.val,Unitary.smul_mem_of_mem hzu C.eval.2⟩
  let V : unitary (Register N) := ⟨U,unitaryEvolution_mem_unitary H.2 t⟩
  let R := star Q.val*U
  have bound (a : ℂ) : finrank ℂ (LinearMap.ker (R-a • 1).mulVecLin)≤C.gateCount*16+3 := by
    have he : Q.val*(R-a • 1)=U-(a*z) • C.eval.val := by
      dsimp only [R]
      rw [mul_sub,←Matrix.mul_assoc,(Unitary.mem_iff.mp Q.2).2,one_mul,Matrix.mul_smul,mul_one]
      exact congrArg (U-·) (smul_smul a z C.eval.val)
    have hr := rank_mul_le_right Q.val (R-a • 1)
    rw [he] at hr
    have hf := (R-a • 1).mulVecLin.finrank_range_add_finrank_ker
    change (R-a • 1).rank+finrank ℂ (LinearMap.ker (R-a • 1).mulVecLin)=finrank ℂ ((Fin N → Bool) → ℂ) at hf
    rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hf
    have hcost := hR (a*z)
    change 2^N-2≤C.gateCount*16+1+(U-(a*z) • C.eval.val).rank at hcost
    omega
  obtain ⟨a,b,hbound⟩ := active_rank_two_chords V Q
  exact hbound.trans ((Nat.add_le_add (bound a) (bound b)).trans_eq (two_mul _).symm)

#print axioms gaussian_all_date_circuit_multiplicity
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
