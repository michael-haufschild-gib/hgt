import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.PowerAverages

/-! # Relative eigenphase tests with independent measurements in two rows -/

open Complex Finset
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
noncomputable section
variable {I : Type*} [Fintype I]

/-- An energy eigenvector measured in the step circuit's eigenbasis
gives one weighted sum of its eigenvalues raised to the observed power. -/
def reading (b : I → ℝ) (y : I → ℂ) (n : ℕ) : ℂ := ∑ i, (b i:ℂ)*y i^n

theorem reading_norm (b : I → ℝ) (hb : ∀ i, 0≤b i) (hB : ∑ i, b i=1)
    (y : I → ℂ) (hy : ∀ i, ‖y i‖=1) (n : ℕ) : ‖reading b y n‖≤1 := by
  calc
    ‖reading b y n‖ ≤ ∑ i, ‖(b i:ℂ)*y i^n‖ := norm_sum_le ..
    _ = ∑ i, b i := sum_congr rfl fun i _ => by
      rw [norm_mul,norm_pow,hy,one_pow,mul_one,Complex.norm_real,Real.norm_of_nonneg (hb i)]
    _ = 1 := hB

private theorem mixed_floor {u v a b c : ℂ} {e : ℝ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc : ‖c‖=1) (ha : ‖a‖≤1) (h₁ : ‖u-c*a‖≤e) (h₂ : ‖v-c*b‖≤e) :
    1-2*e≤(conj (u*conj v)*(a*conj b)).re := by
  have hprod : ‖u*conj v-a*conj b‖≤2*e := by
    have hid : u*conj v-a*conj b=(u-c*a)*conj v+(c*a)*conj (v-c*b) := by
      have hcc : c*conj c=1 := by rw [Complex.mul_conj',hc]; norm_num
      rw [map_sub,map_mul]
      linear_combination a*conj b*hcc
    rw [hid]
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_conj,hv,hc,mul_one,one_mul]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ha (norm_nonneg (v-c*b))]
  let t := u*conj v
  have ht : ‖t‖=1 := by simp only [t,norm_mul,norm_conj,hu,hv,mul_one]
  have he : ‖1-conj t*(a*conj b)‖≤2*e := by
    have hct : conj t*t=1 := by rw [Complex.conj_mul',ht]; norm_num
    rw [←hct,←mul_sub,norm_mul,norm_conj,ht,one_mul]
    exact hprod
  have hr := (re_le_norm _).trans he
  rw [sub_re,one_re] at hr
  linarith only [hr]

/-- The global scalar at the observation date cancels between rows. -/
theorem relative_reading (b c : I → ℝ) (hb : ∀ i, 0≤b i) (hB : ∑ i, b i=1)
    (y : I → ℂ) (hy : ∀ i, ‖y i‖=1) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (n : ℕ) {e : ℝ} (hfit : ∃ z : ℂ, ‖z‖=1 ∧ ‖u^n-z*reading b y n‖≤e ∧
      ‖v^n-z*reading c y n‖≤e) :
    1-2*e ≤ ∑ jk : I×I, (b jk.1*c jk.2)*((conj (u*conj v)*(y jk.1*conj (y jk.2)))^n).re := by
  obtain ⟨z,hz,h₁,h₂⟩ := hfit
  have h := mixed_floor (by simp only [norm_pow,hu,one_pow] : ‖u^n‖=1)
    (by simp only [norm_pow,hv,one_pow] : ‖v^n‖=1) hz (reading_norm b hb hB y hy n) h₁ h₂
  apply h.trans_eq
  have he : conj (u^n*conj (v^n))*(reading b y n*conj (reading c y n))=
      ∑ jk : I×I, (((b jk.1*c jk.2:ℝ):ℂ))*(conj (u*conj v)*(y jk.1*conj (y jk.2)))^n := by
    simp only [reading,map_sum,map_mul,map_pow,Complex.conj_conj,Complex.conj_ofReal,Fintype.sum_prod_type,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    push_cast
    simp only [mul_pow]
    ring
  rw [he,Complex.re_sum]
  exact sum_congr rfl fun jk _ => by simp only [Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

#print axioms relative_reading
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
