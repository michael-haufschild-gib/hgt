import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.Stationarity

/-! # Two-spin correlations from separated local frequencies -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
open private commutator_diagonal from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.Stationarity
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- A fast local probe with an approximate commutator inverse decorrelates
from any slow probe. Stationarity is applied to their product. -/
theorem pair_signal (H : selfAdjoint (Mat I)) (A L B : Mat I) (i : I) :
    ‖energyDiagonal H (A*B) i‖ ≤
      ‖A-(H.val*L-L*H.val)‖*‖B‖ + ‖L‖*‖H.val*B-B*H.val‖ := by
  letI : Nonempty I := ⟨i⟩
  let V := H.2.isHermitian.eigenvectorUnitary
  let E := (A-(H.val*L-L*H.val))*B-L*(H.val*B-B*H.val)
  have he : A*B=E+(H.val*(L*B)-(L*B)*H.val) := by
    simp only [E,Matrix.sub_mul,Matrix.mul_sub,mul_assoc]
    abel
  have hadd (X Y : Mat I) : energyDiagonal H (X+Y) i=energyDiagonal H X i+energyDiagonal H Y i := by
    simp only [energyDiagonal,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  rw [he,hadd,commutator_diagonal,add_zero]
  calc
    _ ≤ ‖star V.val*E*V.val‖ := norm_entry_le_l2_opNorm _ i i
    _ = ‖E‖ := by
      simpa only [star_star] using l2_opNorm_unitary_conj_eq (Unitary.star_mem V.2) E
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- A local replacement controls the commutator in operator norm, hence
also when a second, possibly correlated, spin is measured. -/
theorem commutator_change (H J L : Mat I) :
    ‖(J*L-L*J)-(H*L-L*H)‖≤2*‖J-H‖*‖L‖ := by
  rw [show (J*L-L*J)-(H*L-L*H)=(J-H)*L-L*(J-H) by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))

#print axioms pair_signal
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
