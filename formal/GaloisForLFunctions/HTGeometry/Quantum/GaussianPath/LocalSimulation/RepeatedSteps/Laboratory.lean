import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.FrequencyResolution
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.SpectralRatios.IndependentPairs
import GaloisForLFunctions.HTGeometry.ProjectiveOperatorNormReturnTarget

/-! # Algebraic gate cost of a repeatable step at fixed operator error -/

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
open CircuitSynthesis.PauliAverages.Interpolation ExactContacts.CoarseVisits
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem inBasis_comp {I : Type*} [Fintype I] [DecidableEq I] (V S : unitary (Matrix I I ℂ))
    (A : Matrix I I ℂ) : inBasis V (inBasis (V⁻¹*S) A)=inBasis S A := by
  let Q := V⁻¹*S
  have h : V*Q=S := by dsimp only [Q]; group
  have hm : V.val*Q.val=S.val := congrArg Subtype.val h
  have hs : star Q.val*star V.val=star S.val := by rw [←star_mul,hm]
  change V.val*(Q.val*A*star Q.val)*star V.val=S.val*A*star S.val
  rw [←mul_assoc V.val,←mul_assoc V.val,hm,mul_assoc _ (star Q.val),hs]

/-- Tracking every power at error below one half forces every physical
eigenphase ratio to occur among the simulator's eigenvalue ratios. -/
theorem tracked_ratio {K : ℕ} (H : selfAdjoint (Reg K)) (t : ℝ) (W : unitary (Reg K))
    {e : ℝ} (he : e<1/2) (hf : ∀ n : ℕ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution H.val ((n:ℝ)*t)-z • (W.val^n)‖≤e) (i r : Fin K → Bool) :
    ∃ a ∈ spectrum ℂ W.val, ∃ b ∈ spectrum ℂ W.val,
      a/b=anchorPhase H.2.isHermitian.eigenvalues i t/anchorPhase H.2.isHermitian.eigenvalues r t := by
  classical
  let E := H.2.isHermitian.eigenvalues
  let p (i) := anchorPhase E i t
  let V := H.2.isHermitian.eigenvectorUnitary
  obtain ⟨S,y,hy,hS⟩ := SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis W
  let Q := V⁻¹*S
  have hp (i) : ‖p i‖=1 := by
    dsimp only [p,anchorPhase]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hphase (n : ℕ) : unitaryEvolution H.val ((n:ℝ)*t)=inBasis V (diagonal fun i => p i^n) := by
    rw [unitaryEvolution_spectral H.2.isHermitian]
    apply congrArg (inBasis V)
    congr 1
    funext i
    dsimp only [p,anchorPhase,E]
    rw [←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hfit (n : ℕ) : fitsPower Q p y n e := by
    obtain ⟨z,hz,hz'⟩ := hf n
    rw [hphase,basis_power S W y hS,←inBasis_comp V S,
      inBasis_smul,inBasis_sub,inBasis,l2_opNorm_unitary_conj_eq V.2] at hz'
    exact ⟨z,hz,hz'⟩
  have hspec (j) : y j∈spectrum ℂ W.val := by
    have heq : (W.val).charpoly=(diagonal y).charpoly := by
      rw [←hS,Matrix.charpoly_mul_comm (star S.val*W.val),←mul_assoc,
        (Unitary.mem_iff.mp S.2).2,one_mul]
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,heq,←Matrix.mem_spectrum_iff_isRoot_charpoly,spectrum_diagonal]
    exact ⟨j,rfl⟩
  have hm := exact_mass Q p y hp hy i r hfit
  have hpos : 0<1-2*e := by linarith only [he]
  by_contra hbad
  have hn (ab : (Fin K → Bool)×(Fin K → Bool)) : y ab.1/y ab.2≠p i/p r :=
    fun h => hbad ⟨y ab.1,hspec _,y ab.2,hspec _,h⟩
  simp only [hn,Finset.filter_false,Finset.sum_empty] at hm
  exact hpos.not_ge hm

/-- If one s-gate circuit tracks all integer multiples of a physical
date, each algebraically independent eigenphase ratio costs part of
its sixteen generators per gate, even at fixed positive error. -/
theorem repeated_gate_floor {K : ℕ} {J : Type} [Fintype J] (H : selfAdjoint (Reg K))
    (t : ℝ) (C : TwoQubitCircuit K) (r : Fin K → Bool) (f : J → (Fin K → Bool))
    (hi : AlgebraicIndependent ℚ (fun j => anchorPhase H.2.isHermitian.eigenvalues (f j) t /
      anchorPhase H.2.isHermitian.eigenvalues r t)) {e : ℝ} (he : e<1/2)
    (hf : ∀ n : ℕ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution H.val ((n:ℝ)*t)-z • (C.eval.val^n)‖≤e) :
    Fintype.card J≤C.gateCount*16 := by
  choose a ha b hb hh using fun j => tracked_ratio H t C.eval he hf (f j) r
  apply spectral_pair_gate_bound C b hb a ha
  simpa only [hh] using hi

#print axioms repeated_gate_floor
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
