import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.LocalTangents.Multiplicity.BoundedCorrections.WeightedSweep

/-! # A sparse Pauli tangent realized with a bounded number of physical gates -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
noncomputable section

/-- One ordered sweep of d arbitrary Pauli rotations realizes the affine
rotation to quadratic error using at most d(2N+1) extra two-qubit gates,
without auxiliary qubits. -/
theorem sparse_sweep {n d : ℕ} (hn : 2≤n) (w : Fin d → Fin n → Option (Fin 3)) (a : Fin d → ℝ)
    (C : TwoQubitCircuit n) {v : ℂ} (hv : ‖v‖=1) :
    let B := ∑ i, a i • finitePauliSelfAdjoint (w i)
    let Q := v • C.eval.val
    ∃ M≥(0:ℝ), ∀ r : ℝ, ∃ D : TwoQubitCircuit n, D.gateCount≤C.gateCount+d*(2*n+1) ∧
      ∃ z : ℂ, ‖z‖=1 ∧ ‖Q+(r:ℂ) • ((Complex.I • B.val)*Q)-z • D.eval.val‖≤M*r^2 := by
  intro B Q
  refine ⟨(∑ i, |a i|)^2/2,by positivity,?_⟩
  intro r
  obtain ⟨D,hD,z,hz,he⟩ := sparse_sweep_bound hn w a C hv r
  exact ⟨D,hD,z,hz,he.trans_eq (by ring)⟩

#print axioms sparse_sweep
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.LocalTangents.Multiplicity
