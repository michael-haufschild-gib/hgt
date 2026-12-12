import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Density
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Rays
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Scale

/-! # Short lines through nearby Gaussian configurations

An exceptional set of K/L² coordinates costs O(K/L) in ℓ¹ by
the energy bound. Adding Gaussian noise of size 1/K preserves
this estimate. We can therefore continue a distance L along
the complexified line while keeping its ℓ¹ norm linear. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open Growth Polynomial
variable {I : Type} [Fintype I] {K : ℕ} {x y g : I → ℝ} {a : ℝ}

def perturb (K : ℕ) (a : ℝ) (x g : I → ℝ) := fun i => a*x i + (1/(K:ℝ))*g i

def aim (K : ℕ) (a : ℝ) (x y : I → ℝ) := fun i => (K:ℝ)*(y i-a*x i)

theorem aim_energy (hK : 2 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : energy x ≤ 64*(K:ℝ)) (hy : energy y ≤ 1024*(K:ℝ)) :
    energy (aim K a x y) ≤ (K:ℝ)^21 := by
  have h (i : I) : (y i-a*x i)^2 ≤ 2*((y i)^2+(x i)^2) := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ ha ha' (n:=2)) (sq_nonneg (x i))
    nlinarith only [h₁,sq_nonneg (y i+a*x i)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  have hb : (∑ i, (y i-a*x i)^2) ≤ 2176*(K:ℝ) := by
    unfold energy at hx hy
    linarith only [hh,hx,hy]
  unfold energy aim
  simp_rw [mul_pow]
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
  have hk : (2176:ℝ) ≤ (K:ℝ)^18 :=
    (by norm_num : (2176:ℝ) ≤ 2^18).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hK) _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg K))
    (sq_nonneg _)).trans_eq (by ring)

omit [Fintype I] in
theorem step_line (hK : 0 < K) (a : ℝ) (x y g : I → ℝ) (u : ℝ) (i : I) :
    (line (perturb K a x g) y i).eval ((-u:ℝ):ℂ) =
      (perturb K a x (step u (aim K a x y) g) i:ℂ) := by
  rw [line_value]
  simp only [perturb,step,aim,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  have hk : (K:ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp [hk]
  ring

theorem mass_le (v : I → ℝ) : ∑ i, |v i| ≤ energy v + (Fintype.card I:ℝ) := by
  have h (i) : |v i| ≤ (v i)^2+1 := by
    nlinarith only [sq_abs (v i),sq_nonneg (|v i|-1),sq_nonneg (v i)]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans_eq
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,energy]

private theorem sparse [DecidableEq I] (s : Finset I)
    (hs : (s.card:ℝ) ≤ (K:ℝ)/radius K^2) (hl : 1 ≤ radius K)
    (he : ∀ i ∉ s, y i = x i) :
    radius K * (∑ i, |y i-x i|) ≤ 2*(K:ℝ)+energy y+energy x := by
  have hd (z : ℝ) : radius K * |z| ≤ radius K^2+z^2 := by
    nlinarith only [sq_abs z,sq_nonneg (radius K-|z|),sq_nonneg z,sq_nonneg (radius K)]
  have h (i) : radius K * |y i-x i| ≤
      (if i ∈ s then 1 else 0)* (2*radius K^2) + (y i)^2+(x i)^2 := by
    by_cases hi : i ∈ s
    · rw [if_pos hi,one_mul]
      linarith only [hd (y i),hd (x i),mul_le_mul_of_nonneg_left
        (abs_sub (y i) (x i)) (radius_nonneg K)]
    · rw [if_neg hi,he i hi,sub_self,abs_zero,mul_zero,zero_mul]
      positivity
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_boole,
    Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hp : 0 < radius K := zero_lt_one.trans_le hl
  rw [le_div_iff₀ (by positivity)] at hs
  unfold energy
  linarith only [hs]

theorem radius_bound (hK : 2 ≤ K) (hl : 1 ≤ radius K) :
    radius K * (1/(K:ℝ)) ≤ 1 := by
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact le_trans (by simpa only [pow_one] using pow_le_pow_right₀ hl (by norm_num : 1 ≤ 8))
    (radius_pow K).le

theorem distance [DecidableEq I] (hK : 2 ≤ K) (hl : 1 ≤ radius K)
    (hn : (Fintype.card I:ℝ) ≤ 12*(K:ℝ))
    (ha : |1-a| ≤ 1/(K:ℝ)) (hx : energy x ≤ 64*(K:ℝ))
    (hy : energy y ≤ 1024*(K:ℝ)) (hg : energy g ≤ 64*(K:ℝ))
    (s : Finset I) (hs : (s.card:ℝ) ≤ (K:ℝ)/radius K^2) (he : ∀ i ∉ s, y i = x i) :
    radius K * (∑ i, |y i-perturb K a x g i|) ≤ 1242*(K:ℝ) := by
  have hr := radius_bound hK hl
  have h (i) : radius K * |y i-perturb K a x g i| ≤
      radius K*|y i-x i|+|x i|+|g i| := by
    rw [show y i-perturb K a x g i = y i-x i+(1-a)*x i-(1/(K:ℝ))*g i
      by unfold perturb; ring]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (radius_nonneg K)).trans
    rw [mul_add,abs_mul (1/(K:ℝ)),abs_of_nonneg (by positivity : 0 ≤ 1/(K:ℝ)),
      ←mul_assoc (radius K) (1/(K:ℝ))]
    apply add_le_add _ (mul_le_of_le_one_left (abs_nonneg _) hr)
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (radius_nonneg K)).trans
    rw [mul_add,abs_mul,←mul_assoc]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul_of_nonneg_left ha (radius_nonneg K)).trans hr))
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith only [sparse s hs hl he,hx,hy,hg,mass_le x,mass_le g,hn]

theorem disk (hl : 1 ≤ radius K) (hn : (Fintype.card I:ℝ) ≤ 12*(K:ℝ))
    (hy : energy y ≤ 1024*(K:ℝ)) {z : I → ℝ}
    (hd : radius K * (∑ i, |y i-z i|) ≤ 1242*(K:ℝ)) {w : ℂ}
    (hw : ‖w-1‖ = 2*radius K+4) :
    (∑ i, ‖(line z y i).eval w‖) ≤ 10000*(K:ℝ) := by
  have h (i) : ‖(line z y i).eval w‖ ≤ |y i|+|y i-z i| * ‖w-1‖ := by
    rw [line_value,show (z i:ℂ) + (y i-z i)*w = y i + (((y i-z i:ℝ):ℂ))*(w-1)
      by push_cast; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans
  rw [Finset.sum_add_distrib,←Finset.sum_mul,hw]
  have h₁ : 2*radius K+4 ≤ 6*radius K := by linarith only [hl]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Finset.sum_nonneg
    (s:=Finset.univ) fun i _ => abs_nonneg (y i-z i))
  linarith only [mass_le y,hy,hn,h₂,hd,Nat.cast_nonneg (α:=ℝ) K]

#print axioms aim_energy
#print axioms step_line
#print axioms disk

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
