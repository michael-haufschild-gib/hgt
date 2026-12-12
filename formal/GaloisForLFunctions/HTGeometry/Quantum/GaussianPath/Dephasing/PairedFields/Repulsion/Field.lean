import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Costs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Spread

/-! # Testing the frozen eigenbasis by a Gaussian direction -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}

abbrev Index (n : ℕ) := Fin (n+2) → Bool
abbrev MatPath (n : ℕ) := Matrix (Index n) (Index n) ℂ

def energies (x : Coeff n) := (generator x).2.isHermitian.eigenvalues

def matrix (x : Coeff n) (l : PathLabel n) : MatPath n :=
  frame (generator x) (finitePauliMatrix (pathWord l))

def perturbation (x y : Coeff n) := frame (generator x) (generator y).val

theorem linear_field (x y : Coeff n) (i j : Index n) :
    perturbation x y i j = ∑ l, (y l:ℂ)*matrix x l i j := by
  unfold perturbation matrix frame
  let U := (generator x).2.isHermitian.eigenvectorUnitary
  change (U.valᴴ * pathHamiltonian (WithLp.toLp 2 y) * U.val) i j = _
  rw [pathHamiltonian_eq_sum,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]

private theorem rotated_generator (x y : Coeff n) (a b : ℝ) :
    (generator (rotated a b (fun i => (x i,y i)))).val =
      a • (generator x).val+b • (generator y).val := by
  let u (z : Coeff n) := WithLp.toLp 2 z
  change pathHamiltonianLM n (u (rotated a b (fun i => (x i,y i)))) =
    a • pathHamiltonianLM n (u x)+b • pathHamiltonianLM n (u y)
  rw [←map_smul,←map_smul,←map_add]
  apply congrArg (pathHamiltonianLM n)
  apply WithLp.ofLp_injective 2
  rfl

theorem curvature_bound (x y : Coeff n) :
    ENNReal.ofReal (stress (energies x) (perturbation x y)) ≤
      curvature (fun l => (x l,y l)) := by
  have h := certificate_limit (energies x) (frame_hermitian (generator x) (generator y))
    cosine_one step_zero
  exact (ENNReal.tendsto_ofReal h).liminf_eq.ge.trans
    (liminf_le_liminf (Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (pair_test (generator x) (generator y) _ _ (step_pos m).ne'
        (rotated_generator x y (cosine m) (step m)) (rotated_generator x y (cosine m) (-step m)))))

#print axioms curvature_bound
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
