import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.OrderedResponse.Frame
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.UniformResponse.Physical

/-! # Total first-order error for the ordered levels of the physical chain

The prediction uses longitudinal and transverse fields and all bond
terms in a single frame. Even the label of a chosen adjacent gap
may depend on the perturbation. -/

open Matrix Finset MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
noncomputable section
open Repulsion UniformResponse
variable {n : ℕ}

abbrev Rank (n : ℕ) := Place (Index n)
def level (x : Coeff n) := ranked (energies x)
def shift (x y : Coeff n) (i : Rank n) :=
  ∑ l, y l*localValue x l (numbering (energies x) i)
def error (x y : Coeff n) (i : Rank n) := level x i+shift x y i-level (x+y) i

theorem level_eq (x : Coeff n) (i : Rank n) : level x i = shift x x i :=
  FirstGate.energy_from_local_expectations (WithLp.toLp 2 x) _

theorem shift_le (x y : Coeff n) (i : Rank n) : |shift x y i| ≤ mass y := by
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (local_bound x l _)

theorem shift_smul (x y : Coeff n) (a : ℝ) (i : Rank n) :
    shift x (a • y) i = a*shift x y i := by
  simp only [shift,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

private theorem linear (x y : Coeff n) (i : Rank n) :
    diagonalEnergy (generator x).2.isHermitian.eigenvectorUnitary (generator (x+y)).val
      (numbering (energies x) i) = level x i + shift x y i := by
  rw [diagonal_form,level_eq]
  simp only [shift,Pi.add_apply,add_mul,sum_add_distrib]

theorem ordered_cost (x y : Coeff n) :
    2*((∑ i, |error x y i|)+(∑ i, |error x (-y) i|)) ≤ rise variation x y := by
  have h := paired_loss (generator x) (generator (x+y)) (generator (x+ -y))
  let E := energies x
  let U := (generator x).2.isHermitian.eigenvectorUnitary
  let f (z : Coeff n) := diagonalEnergy U (generator (x+z)).val ∘ numbering E
  have he (z : Coeff n) (i) : f z i = level x i + shift x z i := linear x z i
  have hsum (i) : f y i + f (-y) i = 2*ranked E i := by
    rw [he,he]
    have hn : shift x (-y) i = -shift x y i := by
      simp only [shift,Pi.neg_apply,neg_mul,sum_neg_distrib]
    rw [hn]
    change level x i + shift x y i + (level x i + -shift x y i) = 2*level x i
    ring
  have hcost : 2*((∑ i, |f y i-level (x+y) i|)+(∑ i, |f (-y) i-level (x+ -y) i|)) ≤
      variation (x+y)+variation (x+ -y)-2*variation x := h hsum
  simp only [he] at hcost
  rw [rise,sub_eq_add_neg x y]
  exact hcost

theorem total_cost (x : Coeff n) (h : ∀ z, rise variation x z ≤ rate n*mass z^2)
    (y : Coeff n) : 2*(∑ i, |error x y i|) ≤ rate n*mass y^2 := by
  apply le_trans _ ((ordered_cost x y).trans (h y))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => abs_nonneg _)) two_pos.le

theorem gaussian_ranks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let x := draw n ω
      ∀ y : Coeff n, 2*(∑ i, |level x i+shift x y i-level (x+y) i|) ≤
        ((2:ℝ)^(n+2))^2*((n+2:ℕ):ℝ)^3*mass y^2 := by
  filter_upwards [gaussian_spread] with ω hw
  filter_upwards [hw] with n hn
  exact total_cost _ hn

#print axioms ordered_cost
#print axioms gaussian_ranks

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
