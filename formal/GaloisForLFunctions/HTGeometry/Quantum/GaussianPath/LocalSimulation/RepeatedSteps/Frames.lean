import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Readings
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Packets
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.DensityWitnesses.Polar.UnitaryBasis
import GaloisForLFunctions.RHTower.UnitaryEulerFactorRigidity
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-! # Energy rows of successive powers of the same circuit -/

open Complex Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
open CircuitSynthesis.PauliAverages.Interpolation
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- The weights in one row are the probabilities of the circuit eigenmodes
as measured in a physical energy eigenstate. -/
def rowWeight (Q : unitary (Mat I)) (i j : I) : ℝ := Complex.normSq (Q.val i j)

omit [Nonempty I] in
private theorem diag_reading (Q : unitary (Mat I)) (y : I → ℂ) (n : ℕ) (i : I) :
    (inBasis Q (diagonal fun j => y j^n)) i i=reading (rowWeight Q i) y n := by
  rw [inBasis,Matrix.mul_apply,reading]
  apply sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def,rowWeight,←Complex.mul_conj]
  ring

omit [Nonempty I] in
theorem basis_power (Q W : unitary (Mat I)) (y : I → ℂ)
    (h : star Q.val*W.val*Q.val=diagonal y) (n : ℕ) :
    W.val^n=inBasis Q (diagonal fun j => y j^n) := by
  have hW : W.val=inBasis Q (diagonal y) := by
    rw [inBasis,←h,←mul_assoc Q.val,←mul_assoc Q.val,(Unitary.mem_iff.mp Q.2).2,
      one_mul,mul_assoc,(Unitary.mem_iff.mp Q.2).2,mul_one]
  induction n with
  | zero => simp [inBasis,(Unitary.mem_iff.mp Q.2).2]
  | succ n ih =>
    rw [pow_succ,ih,hW,inBasis_mul,Matrix.diagonal_mul_diagonal]
    rfl

/-- A common global phase per observation produces the relative power
test for every pair of physical energy rows, with probability weights. -/
theorem frame_reading (Q : unitary (Mat I)) (p y : I → ℂ) (hp : ∀ i, ‖p i‖=1)
    (hy : ∀ j, ‖y j‖=1) (i r : I) (n : ℕ) {e : ℝ}
    (hf : ∃ z : ℂ, ‖z‖=1 ∧
      ‖diagonal (fun l => p l^n)-z • inBasis Q (diagonal fun j => y j^n)‖≤e) :
    1-2*e ≤ ∑ jk : I×I, (rowWeight Q i jk.1*rowWeight Q r jk.2)*
      ((conj (p i*conj (p r))*(y jk.1*conj (y jk.2)))^n).re := by
  obtain ⟨z,hz,hfit⟩ := hf
  apply relative_reading (rowWeight Q i) (rowWeight Q r) (fun _ => Complex.normSq_nonneg _)
    (RHTower.sum_normSq_row_of_mem_unitary Q.2 i) y hy _ _ (hp i) (hp r)
  have hh (l : I) : ‖p l^n-z*reading (rowWeight Q l) y n‖≤e := by
    have h := (norm_entry_le_l2_opNorm
      (diagonal (fun a => p a^n)-z • inBasis Q (diagonal fun j => y j^n)) l l).trans hfit
    simpa only [Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul,diag_reading] using h
  exact ⟨z,hz,hh i,hh r⟩

#print axioms frame_reading
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
