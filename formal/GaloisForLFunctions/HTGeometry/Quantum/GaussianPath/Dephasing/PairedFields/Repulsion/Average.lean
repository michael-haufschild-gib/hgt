import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Field
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Quadratic

/-! # Mean inverse gap weighted by local Pauli transitions

Average only the auxiliary field. The resulting sum controls every
local direction, including directions chosen from the frozen chain. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}

def strength (x : Coeff n) (i j : Index n) := ∑ l, ‖matrix x l i j‖^2

def weighted (x : Coeff n) :=
  ∑ i, ∑ j, penalty (energies x) i j * strength x i j

theorem strength_nonneg (x : Coeff n) (i j : Index n) : 0 ≤ strength x i j :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_nonneg (x : Coeff n) : 0 ≤ weighted x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (penalty_nonneg _ i j) (strength_nonneg x i j)

private theorem one_entry (x : Coeff n) (i j : Index n) :
    let f := fun y => penalty (energies x) i j * ‖perturbation x y i j‖^2
    Integrable f (fieldLaw n) ∧
      (∫ y, f y ∂fieldLaw n) = penalty (energies x) i j * strength x i j := by
  intro f
  obtain ⟨hi,he⟩ := complex_square fun l => matrix x l i j
  unfold f
  simp_rw [linear_field]
  exact ⟨hi.const_mul _,by rw [integral_const_mul,he]; rfl⟩

theorem direction_average (x : Coeff n) :
    let f := fun y => stress (energies x) (perturbation x y)
    Integrable f (fieldLaw n) ∧ (∫ y, f y ∂fieldLaw n) = weighted x := by
  let term (i j : Index n) (y : Coeff n) :=
    penalty (energies x) i j * ‖perturbation x y i j‖^2
  have hi (i) : Integrable (fun y => ∑ j, term i j y) (fieldLaw n) :=
    integrable_finsetSum _ fun j _ => (one_entry x i j).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i,?_⟩
  change (∫ y, ∑ i, ∑ j, term i j y ∂fieldLaw n) = _
  rw [integral_finsetSum _ (fun i _ => hi i),weighted]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (one_entry x i j).1)]
  exact sum_congr rfl fun j _ => (one_entry x i j).2

theorem weighted_le (x : Coeff n) :
    ENNReal.ofReal (weighted x) ≤ allowance x := by
  obtain ⟨hi,he⟩ := direction_average x
  have hp : 0 ≤ᵐ[fieldLaw n] (fun y => stress (energies x) (perturbation x y)) :=
    ae_of_all _ fun y => sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (penalty_nonneg _ i j) (sq_nonneg _)
  rw [←he,ofReal_integral_eq_lintegral_ofReal hi hp]
  exact lintegral_mono fun y => curvature_bound x y

/-- The same bound holds for the nonnegative integral. The measurable
majorant also bounds outer probabilities. -/
theorem mean_weighted (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (weighted x) ∂fieldLaw n) ≤
      ENNReal.ofReal (((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))) :=
  (lintegral_mono weighted_le).trans (mean_allowance n)

#print axioms direction_average
#print axioms mean_weighted

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
