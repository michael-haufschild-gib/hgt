import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Cost of a linear change of date under a field perturbation

The quadratic error and the product of the changes of time and
field are both small throughout a full interval of amplitudes. -/

open Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
noncomputable section
variable {D M t B z u a : ℝ}

private theorem tiny (hd : 4 ≤ D) :
    4/D^11 ≤ (1/160:ℝ)^2 ∧ 1/D^18 ≤ (1/160:ℝ) := by
  have hp : 0 < D := by linarith only [hd]
  constructor
  · apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (by positivity : (0:ℝ) < 4^11) (pow_le_pow_left₀ (by norm_num) hd 11)).trans
    norm_num
  · apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : (0:ℝ) < 4^18) (pow_le_pow_left₀ (by norm_num) hd 18)).trans
    norm_num

theorem scaled (hd : 4 ≤ D) (hm : 1 ≤ M) (hb : 1 ≤ B)
    (ht : D^20*(M*B^2) ≤ t) (hz : z ∈ Icc (0:ℝ) B) (ha : |a|+|u| ≤ M) :
    0 < t ∧
    2*|t+a*z+u| * (D^5*(z/t*D^2)^2) ≤ (1/160:ℝ)^2 ∧
    |(t+a*z+u)*(z/t)-z| *D^2 ≤ 1/160 := by
  have hp : 0 < D := by linarith only [hd]
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hD : 1 ≤ D^20 := one_le_pow₀ (by linarith only [hd])
  have hB : B ≤ B^2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hb
  have h0 : M*B ≤ t := by
    apply le_trans _ ht
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hD)
  have hA : |a*z+u| ≤ M*B := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hz.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _))
      (le_mul_of_one_le_right (abs_nonneg _) hb)
  have hs : |t+a*z+u| ≤ 2*t := by
    rw [add_assoc,two_mul]
    apply (abs_add_le ..).trans
    exact add_le_add (abs_of_pos ht').le (hA.trans h0)
  have hv : 0 ≤ z/t*D^2 := mul_nonneg (div_nonneg hz.1 ht'.le) (sq_nonneg _)
  have hz' : z/t*D^2 ≤ B/t*D^2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz.2 ht'.le) (sq_nonneg _)
  refine ⟨ht',?_,?_⟩
  · apply le_trans _ (tiny hd).1
    calc
      _ ≤ 2*(2*t)*(D^5*(B/t*D^2)^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs two_pos.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hz' 2) (by positivity))
          (by positivity) (by positivity)
      _ = 4*(D^20*B^2)/(t*D^11) := by field_simp; norm_num
      _ ≤ 4/D^11 := by
        have h := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg B) hm)
          (by positivity : 0 ≤ D^20)).trans ht
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ D^11)]
  · have he : (t+a*z+u)*(z/t)-z = (a*z+u)*(z/t) := by field_simp; ring
    rw [he,abs_mul,abs_of_nonneg (div_nonneg hz.1 ht'.le),mul_assoc]
    apply (mul_le_mul hA hz' hv (by positivity)).trans
    apply le_trans _ (tiny hd).2
    rw [show M*B*(B/t*D^2)=D^20*(M*B^2)/(t*D^18) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)

#print axioms scaled

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Retimed
