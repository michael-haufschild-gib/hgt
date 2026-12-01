import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Arc
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.EndpointGeometry

/-! # Physical circuit interpolation on a short orbit segment -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
open private projectiveApproximation_smul_iff from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitCellAverage
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem arc_for_phased_circuit {K : ℕ} (hK : 2≤K) (C : TwoQubitCircuit K)
    (T : unitary (Reg K)) (θ : (Fin K → Bool) → ℝ) {z : ℂ} (hz : ‖z‖=1)
    (he : packet T θ=z • C.eval.val) (hθ : ∀ i, |θ i|≤21/50)
    {u : ℝ} (hu : 0≤u) (hu' : u≤1) :
    HasProjectiveCircuitApproximation K (1/400) (40*(K+1)*200000^3*(C.gateCount+2*K+1))
      (packet T (fun i => u*θ i)) := by
  obtain ⟨a,ha⟩ := (Complex.norm_eq_one_iff (conj z)).mp ((Complex.norm_conj z).trans hz)
  have hc : C.eval.val=packet T (fun i => a+θ i) := by
    rw [packet_shift,he,smul_smul,show phaseValue a=conj z from ha,Complex.conj_mul',hz]
    simp
  have hw (i j) : |(a+θ i)-(a+θ j)|≤1 := by
    rw [add_sub_add_left_eq_sub]
    rw [sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    linarith only [hθ i,hθ j]
  have h := arc_power_chord hK C T _ hc hw hu hu'
  have hshift : (fun i => u*(a+θ i))=(fun i => u*a+u*θ i) := funext fun _ => mul_add ..
  rw [hshift,packet_shift] at h
  exact (projectiveApproximation_smul_iff (Complex.norm_exp_ofReal_mul_I _) _).mp h

private def phased {K : ℕ} (C : TwoQubitCircuit K) (z : ℂ) (hz : ‖z‖=1) : unitary (Reg K) :=
  ⟨z • C.eval.val, by
    have h := Unitary.mem_iff.mp C.eval.2
    have h₁ : conj z*z=1 := by rw [Complex.conj_mul',hz]; norm_num
    have h₂ : z*conj z=1 := (mul_comm ..).trans h₁
    exact Unitary.mem_iff.mpr (by
      constructor <;> simp only [star_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
        Complex.star_def,h.1,h.2,h₁,h₂,one_smul])⟩

/-- Two affordable endpoints bound the entire physical arc at robust
crossing precision. The interpolating circuits act on the given register. -/
theorem circuit_arc {K r s : ℕ} (hK : 2≤K) (S V : unitary (Reg K)) (φ : (Fin K → Bool) → ℝ)
    (hφ : ∀ i, |φ i|≤201/1000) (h₀ : HasProjectiveCircuitApproximation K (1/10) r S.val)
    (h₁ : HasProjectiveCircuitApproximation K (1/10) s (S.val*packet V φ)) {u : ℝ}
    (hu : 0≤u) (hu' : u≤1) :
    ∃ z : ℂ, ‖z‖=1 ∧ ∃ C : TwoQubitCircuit K,
      C.gateCount≤r+40*(K+1)*200000^3*(r+s+2*K+1) ∧
        ‖S.val*packet V (fun i => u*φ i)-z • C.eval.val‖<9/80 := by
  obtain ⟨a,ha,C,hC,hfitC⟩ := h₀
  obtain ⟨b,hb,D,hD,hfitD⟩ := h₁
  let A := phased C a ha
  let B := phased D b hb
  obtain ⟨T,θ,hθ,hbound,hclose⟩ := fitted_arc A B S V φ hφ hfitC hfitD
  let Q := C.adjoint.mul D
  have hq : packet T θ=(b*conj a) • Q.eval.val := by
    rw [←hθ]
    change star (a • C.eval.val)*(b • D.eval.val)=_
    rw [star_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    simp only [Q,TwoQubitCircuit.mul_eval,TwoQubitCircuit.adjoint_eval,Complex.star_def] <;> rfl
  have h := arc_for_phased_circuit hK Q T θ (by rw [norm_mul,Complex.norm_conj,ha,hb,one_mul]) hq hbound hu hu'
  have hA : HasProjectiveCircuitApproximation K 0 r A.val :=
    ⟨a,ha,C,hC,by change ‖a • C.eval.val-a • C.eval.val‖≤0; simp⟩
  obtain ⟨z,hz,F,hF,hfit⟩ := LocalPatches.approx_product (packet_unitary T _) hA h
  refine ⟨z,hz,F,?_,?_⟩
  · apply hF.trans
    refine Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ ?_)
    simp only [Q,TwoQubitCircuit.mul_gateCount]
    change D.gateCount+C.gateCount+2*K+1≤_
    omega
  · rw [zero_add] at hfit
    exact (norm_sub_le_norm_sub_add_norm_sub _ (A.val*packet T (fun i => u*θ i)) _).trans_lt
      (lt_of_le_of_lt (add_le_add le_rfl hfit) (hclose u ⟨hu,hu'⟩))

#print axioms circuit_arc
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Interpolation.Chords
