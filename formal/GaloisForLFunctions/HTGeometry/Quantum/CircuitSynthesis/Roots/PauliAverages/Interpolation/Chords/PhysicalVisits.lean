import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints

/-! # Filling the interval between two affordable physical dates -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
open private projectiveApproximation_smul_iff norm_scalarCenteredHamiltonian from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem evolution_packet {K : ℕ} (H : selfAdjoint (Reg K)) (t : ℝ) :
    unitaryEvolution H.val t=packet H.2.isHermitian.eigenvectorUnitary
      (fun i => -t*H.2.isHermitian.eigenvalues i) := by
  rw [unitaryEvolution_spectral H.2.isHermitian]
  apply congrArg (fun z => inBasis H.2.isHermitian.eigenvectorUnitary (diagonal z))
  funext i
  unfold phaseValue
  congr 1
  push_cast
  ring

/-- Between two tenth-error visits separated by bandwidth times lag at
most 0.402, a budget linear in the endpoint costs at fixed register size
stays strictly below the 9/80 crossing distance on the whole interval. -/
theorem short_visit_interval {K r s : ℕ} (hK : 2≤K) (H : selfAdjoint (Reg K)) (a h : ℝ)
    (hh : 0≤h) (hw : h*circuitHamiltonianSpectralWidth H≤201/500)
    (h₀ : HasProjectiveCircuitApproximation K (1/10) r (unitaryEvolution H.val a))
    (h₁ : HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val (a+h)))
    {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    orbitCircuitDistance H (r+40*(K+1)*200000^3*(r+s+2*K+1)) (a+u*h)<9/80 := by
  obtain ⟨c,hc,_⟩ := exists_optimal_scalarCenteredHamiltonian H
  let V := H.2.isHermitian.eigenvectorUnitary
  let E := H.2.isHermitian.eigenvalues
  let φ (i : Fin K → Bool) := -h*(E i-c)
  let S : unitary (Reg K) := ⟨unitaryEvolution H.val a,unitaryEvolution_mem_unitary H.2 _⟩
  have hφ (i) : |φ i|≤201/1000 := by
    rw [norm_scalarCenteredHamiltonian] at hc
    have hi := norm_le_pi_norm (fun j => (E j:ℂ)-(c:ℂ)) i
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hi
    have hm := mul_le_mul_of_nonneg_left (hi.trans_eq hc) hh
    rw [show |φ i|=h*|E i-c| by simp only [φ,abs_mul,abs_neg,abs_of_nonneg hh]]
    linarith only [hm,hw]
  have he (v : ℝ) : unitaryEvolution H.val (a+v*h)=
      phaseValue (-(v*h*c)) • (S.val*packet V (fun i => v*φ i)) := by
    rw [evolution_packet,show S.val=packet V (fun i => -a*E i) from evolution_packet H a,
      packet_add,←packet_shift]
    apply congrArg (packet V)
    funext i
    dsimp only [E,φ]
    ring
  have h₁' := he 1
  simp only [one_mul] at h₁'
  rw [h₁'] at h₁
  have hg := (projectiveApproximation_smul_iff (Complex.norm_exp_ofReal_mul_I _) _).mp h₁
  obtain ⟨z,hz,C,hC,hfit⟩ := circuit_arc hK S V φ hφ h₀ hg hu.1 hu.2
  let w := phaseValue (-(u*h*c))
  have hwa : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hnorm : ‖unitaryEvolution H.val (a+u*h)-(w*z) • C.eval.val‖<9/80 := by
    rw [he,←smul_smul,←smul_sub,norm_smul,hwa,one_mul]
    exact hfit
  apply lt_of_le_of_lt ?_ hnorm
  exact (hasProjectiveCircuitApproximation_iff_infDist (unitaryEvolution H.val (a+u*h)) _ _).mp
    ⟨w*z,by rw [norm_mul,hwa,hz,one_mul],C,hC,le_rfl⟩

#print axioms short_visit_interval
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
