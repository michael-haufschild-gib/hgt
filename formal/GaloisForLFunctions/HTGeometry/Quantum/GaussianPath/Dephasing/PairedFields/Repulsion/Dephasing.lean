import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Gaussian
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.TrigonometricSumWindowMean

/-! # Uniform local dephasing on a frozen chain

The first bound is for squared Hilbert–Schmidt error of the mean.
The second controls the error paired with the local observable,
with absolute values before summing. Both hold on every interval. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}

/-- Squared Euclidean norm of the local coefficients. -/
def power (y : Coeff n) := ∑ l, y l^2

theorem power_nonneg (y : Coeff n) : 0 ≤ power y :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem square_field (x y : Coeff n) (i j : Index n) :
    ‖perturbation x y i j‖^2 ≤ power y * strength x i j := by
  rw [linear_field]
  have h := norm_sum_le univ fun l => (y l:ℂ)*matrix x l i j
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [sq_abs,power,strength] using
    sum_mul_sq_le_sq_mul_sq univ (fun l => |y l|) (fun l => ‖matrix x l i j‖)

theorem stress_le (x y : Coeff n) :
    stress (energies x) (perturbation x y) ≤ power y * weighted x := by
  rw [stress,weighted]
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm (power y)]
  exact mul_le_mul_of_nonneg_left (square_field x y i j) (penalty_nonneg ..)

/-- An individual close pair carries very little local strength. -/
theorem doublet (x : Coeff n) {i j : Index n} (h : energies x i ≠ energies x j) :
    2 * strength x i j ≤ weighted x * |energies x i-energies x j| := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  rw [←div_le_iff₀ hp,←div_mul_eq_mul_div]
  have hn (k l : Index n) := mul_nonneg (penalty_nonneg (energies x) k l)
    (strength_nonneg x k l)
  apply (mul_le_mul_of_nonneg_right (penalty_min _ i j) (strength_nonneg x i j)).trans
  exact (single_le_sum (fun l _ => hn i l) (mem_univ j)).trans
    (single_le_sum (fun k _ => sum_nonneg fun l _ => hn k l) (mem_univ i))

#print axioms stress_le
#print axioms doublet

/-! ## Oscillatory integrals in the frozen eigenbasis -/
open scoped ComplexConjugate

def evolved (x y : Coeff n) (t : ℝ) : MatPath n :=
  let U := unitaryEvolution (generator x).val t
  frame (generator x) (U*(generator y).val*star U)

/-- Integrated error from pinching onto exactly equal energies. -/
def remainder (x y : Coeff n) (a T : ℝ) (i j : Index n) : ℂ :=
  (∫ t in a..a+T, evolved x y t i j) -
    if energies x i = energies x j then (T:ℂ)*perturbation x y i j else 0

private def phase (g t : ℝ) := Complex.exp (Complex.I * ((g:ℂ)*t))

theorem motion (x y : Coeff n) (i j : Index n) (t : ℝ) :
    evolved x y t i j = perturbation x y i j * phase (energies x j-energies x i) t := by
  let V := (generator x).2.isHermitian.eigenvectorUnitary
  let U := unitaryEvolution (generator x).val t
  let p (l : Index n) := Complex.exp (-(Complex.I*((t:ℂ)*energies x l)))
  have he := evolved_reporter_conj V.property (energies x)
    (isHermitian_eq_conj_diagonal (generator x).2.isHermitian) (generator y).val t
  change U*(generator y).val*star U =
    V.val*(diagonal p*perturbation x y*star (diagonal p))*star V.val at he
  change (star V.val*(U*(generator y).val*star U)*V.val) i j=_
  rw [he,star_conj_cancel V.property,diagonal_conj_entry,mul_comm (p i),mul_assoc]
  congr 1
  unfold p phase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofReal]
  ring

private theorem integral_bound (g a T : ℝ) (ht : 0 ≤ T) :
    ‖∫ t in a..a+T, phase g t‖ ≤ T := by
  have h (s : ℝ) (_ : s ∈ Set.uIoc a (a+T)) : ‖phase g s‖ ≤ 1 := by
    simp [phase,Complex.norm_exp]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
  rw [add_sub_cancel_left,abs_of_nonneg ht,one_mul]

theorem bounds (x y : Coeff n) (a T : ℝ) (ht : 0 ≤ T) (i j : Index n) :
    ‖remainder x y a T i j‖ ≤ T*‖perturbation x y i j‖ ∧
    ‖remainder x y a T i j‖ ≤ penalty (energies x) i j*‖perturbation x y i j‖ := by
  by_cases h : energies x i = energies x j
  · have hz : remainder x y a T i j = 0 := by
      simp only [remainder,motion,h,sub_self,phase,Complex.ofReal_zero,zero_mul,mul_zero,
        Complex.exp_zero,mul_one,if_true,intervalIntegral.integral_const,
        add_sub_cancel_left,Complex.real_smul]
    rw [hz,norm_zero]
    exact ⟨mul_nonneg ht (norm_nonneg _),mul_nonneg (penalty_nonneg ..) (norm_nonneg _)⟩
  simp only [remainder,if_neg h,sub_zero,motion,intervalIntegral.integral_const_mul,norm_mul]
  rw [mul_comm]
  refine ⟨mul_le_mul_of_nonneg_right (integral_bound _ a T ht) (norm_nonneg _),?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (penalty_min ..)
  rw [abs_sub_comm]
  exact TrigSum.norm_integral_exp_I_mul_le _ (sub_ne_zero.mpr (Ne.symm h)) a T

/-- Both estimates use the very same sum of inverse gaps. -/
theorem finite_response (x y : Coeff n) (a T : ℝ) (ht : 0 ≤ T) :
    (∑ i, ∑ j, ‖remainder x y a T i j‖^2) ≤ T*(power y*weighted x) ∧
    (∑ i, ∑ j, ‖remainder x y a T i j‖*‖perturbation x y i j‖) ≤ power y*weighted x := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left (stress_le x y) ht)
    simp only [stress,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    obtain ⟨h,k⟩ := bounds x y a T ht i j
    rw [sq]
    exact (mul_le_mul h k (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).trans_eq (by ring)
  · apply le_trans _ (stress_le x y)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (bounds x y a T ht i j).2 (norm_nonneg _)

#print axioms finite_response

/-! ## Normalized means on one draw -/

def discrepancy (x y : Coeff n) (a T : ℝ) (i j : Index n) :=
  remainder x y a T i j / (T:ℂ)

theorem mean_square (x y : Coeff n) (a T : ℝ) (ht : 0 < T) :
    (∑ i, ∑ j, ‖discrepancy x y a T i j‖^2) ≤ power y*weighted x/T := by
  simp only [discrepancy,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    div_pow,←Finset.sum_div]
  rw [div_le_div_iff₀ (by positivity : 0<T^2) ht]
  exact (mul_le_mul_of_nonneg_right (finite_response x y a T ht.le).1 ht.le).trans_eq (by ring)

theorem pairing (x y : Coeff n) (a T : ℝ) (ht : 0 < T) :
    (∑ i, ∑ j, ‖discrepancy x y a T i j‖*‖perturbation x y i j‖) ≤
      power y*weighted x/T := by
  simp only [discrepancy,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    div_mul_eq_mul_div,←Finset.sum_div]
  exact div_le_div_of_nonneg_right (finite_response x y a T ht.le).2 ht.le

/-- Simultaneous on one draw, including adaptive origins and durations. -/
theorem gaussian_dephasing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop, ∀ (y : Coeff n) (a T : ℝ), 0 < T →
      let x := draw n ω
      (∑ i, ∑ j, ‖discrepancy x y a T i j‖^2) ≤ power y*cap n/T ∧
      (∑ i, ∑ j, ‖discrepancy x y a T i j‖*‖perturbation x y i j‖) ≤ power y*cap n/T := by
  filter_upwards [gaussian_weighted] with ω hw
  filter_upwards [hw] with n hn
  intro y a T ht
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn.le (power_nonneg y)) ht.le
  exact ⟨(mean_square _ y a T ht).trans h,(pairing _ y a T ht).trans h⟩

#print axioms gaussian_dephasing

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
