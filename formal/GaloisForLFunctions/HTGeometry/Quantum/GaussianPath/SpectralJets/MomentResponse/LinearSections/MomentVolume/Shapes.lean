import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Prices
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.TemplateFit
import GaloisForLFunctions.RHTower.Matveev.PerturbedPower

/-! # Shape coordinates without a time or phase origin

The winding can be translated, scaled or permuted. Its even moments
after centering and normalization retain enough precision to predict
the true trace moments once one scalar bin is specified. -/

open Finset Filter MeasureTheory
open scoped BigOperators
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
open ReturnExcursions.SpectralShape
variable {K d B n : ℕ} {I : Type} [Fintype I] [Nonempty I]
open private centered_error from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.SpectralShape.TemplateFit

def profile (d : ℕ) (E : I → ℝ) : Inputs d := fun i => 𝔼 j, E j ^ (2*i.val+1+1)

def unitShape (b : I → ℝ) : I → ℝ := fun j => b j / ‖b‖

def shapeRecord (d : ℕ) (b : I → ℝ) := profile d (unitShape (centered b))

def rescale (q : Inputs d) (B l : ℕ) : Inputs d :=
  fun i => ((l:ℝ)/B)^(2*i.val+1+1) * q i

omit [Nonempty I] in
private theorem unitShape_spec (b : I → ℝ) (j : I) :
    |unitShape b j| ≤ 1 ∧ ‖b‖ * unitShape b j = b j := by
  by_cases h : b=0
  · simp [h,unitShape]
  have hn := norm_pos_iff.mpr h
  rw [unitShape,abs_div,abs_of_pos hn,div_le_one hn]
  exact ⟨norm_le_pi_norm b j,mul_div_cancel₀ _ hn.ne'⟩

private theorem scale_bin {b : I → ℝ} {t : ℝ} (hk : 64 ≤ (K:ℝ)) (hb : 0 < (B:ℝ))
    (ht : 0 < t) (h : ∀ i, |b i/t| ≤ (K:ℝ)^3) :
    ∃ l : Fin (bins K B), (l.val:ℝ)/B ≤ (K:ℝ)^3 ∧
      ∀ i, |b i/t - ((l.val:ℝ)/B)*unitShape b i| ≤ 1/(B:ℝ) := by
  let a := ‖b‖/t
  let m := ⌊a*B⌋₊
  have ha : a ≤ (K:ℝ)^3 := by
    apply (div_le_iff₀ ht).mpr
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi := h i
    rw [abs_div,abs_of_pos ht] at hi
    exact (div_le_iff₀ ht).mp hi
  have hm : (m:ℝ) ≤ a*B := Nat.floor_le (by unfold a; positivity)
  have hK : 1 < (K:ℝ) := by linarith only [hk]
  have hlt : m < bins K B := by
    have he := hm.trans_lt (mul_lt_mul_of_pos_right
      (ha.trans_lt (pow_lt_pow_right₀ hK (by norm_num : 3<4))) hb)
    unfold bins
    exact_mod_cast he
  have hd : (m:ℝ)/B ≤ a := (div_le_iff₀ hb).mpr hm
  refine ⟨⟨m,hlt⟩,hd.trans ha,fun i => ?_⟩
  have he : b i/t = a*unitShape b i := by
    unfold a
    rw [div_mul_eq_mul_div,(unitShape_spec b i).2]
  change |b i/t - ((m:ℝ)/B)*unitShape b i| ≤ _
  rw [he,←sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hd)]
  apply (mul_le_of_le_one_right (sub_nonneg.mpr hd) (unitShape_spec b i).1).trans
  rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hb,add_comm]
  exact (Nat.lt_floor_add_one _).le

private theorem power_change {x y : ℝ} {r : ℕ}
    (hk : 64 ≤ (K:ℝ)) (hb : 0 < (B:ℝ)) (hd : 0 < d) (hdk : d ≤ K) (hr : r ≤ 2*d)
    (hx : |x| ≤ (K:ℝ)^3) (hy : |y| ≤ (K:ℝ)^3)
    (hxy : |x-y| ≤ 17/(B:ℝ)) :
    |x^r - y^r| ≤ (K:ℝ)^(9*d)/(B:ℝ) := by
  have hK : 1 ≤ (K:ℝ) := by linarith only [hk]
  have h₁ : (r:ℝ) ≤ (K:ℝ)^2 := by
    have hr' : (r:ℝ) ≤ 2*K := by exact_mod_cast (hr.trans (Nat.mul_le_mul_left 2 hdk))
    rw [sq]
    exact hr'.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) (Nat.cast_nonneg _))
  apply (GaloisForLFunctions.RHTower.Matveev.abs_pow_sub_pow_le hx hy r).trans
  calc
    _ ≤ (K:ℝ)^2*((K:ℝ)^3)^(r-1)*((K:ℝ)/B) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity))
        (hxy.trans (div_le_div_of_nonneg_right (by linarith only [hk]) hb.le)) (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←mul_div_assoc,←pow_succ]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hb.le

private theorem record_change {q : Inputs d} {E v : I → ℝ} {l : ℕ}
    (hk : 64 ≤ (K:ℝ)) (hb : 0 < (B:ℝ)) (hd : 0 < d) (hdk : d ≤ K)
    (hu : (l:ℝ)/B ≤ (K:ℝ)^3) (he : ∀ i, |E i| ≤ (K:ℝ)^3)
    (hv : ∀ i, |v i| ≤ 1) (h : ∀ i, |E i - ((l:ℝ)/B)*v i| ≤ 17/(B:ℝ))
    (hq : close (1/(B:ℝ)) (profile d v) q) :
    close (error K d B) (profile d E) (rescale q B l) := by
  let u := (l:ℝ)/B
  have hu' : 0 ≤ u := by unfold u; positivity
  have hK : 1 ≤ (K:ℝ) := by linarith only [hk]
  intro i
  let r := 2*i.val+1+1
  have hr : r ≤ 2*d := by unfold r; omega
  have h₁ : |profile d E i-u^r*profile d v i| ≤ (K:ℝ)^(9*d)/(B:ℝ) := by
    change |(𝔼 j, E j^r)-u^r*(𝔼 j, v j^r)| ≤ _
    rw [mul_expect,←expect_sub_distrib]
    apply (abs_expect_le ..).trans (expect_le univ_nonempty ?_)
    intro j _
    rw [←mul_pow]
    apply power_change hk hb hd hdk hr (he j) _ (h j)
    rw [abs_mul,abs_of_nonneg hu']
    exact (mul_le_of_le_one_right hu' (hv j)).trans hu
  have h₂ : |u^r*profile d v i-u^r*q i| ≤ (K:ℝ)^(9*d)/(B:ℝ) := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hu' _)]
    apply le_trans (mul_le_mul (pow_le_pow_left₀ hu' hu r) (hq i) (abs_nonneg _) (by positivity))
    rw [←pow_mul,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hK (by omega)) hb.le
  apply (abs_sub_le _ (u^r*profile d v i) _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [error,←add_div,←two_mul]
  apply div_le_div_of_nonneg_right _ hb.le
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ (K:ℝ) by linarith only [hk])
    (show 0 ≤ (K:ℝ)^(9*d) by positivity)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ hK (by omega)

/-- One shape prediction covers arbitrary dates above B, with a
single scalar index accounting for all possible speed normalizations. -/
theorem forecast (E b : I → ℝ) {q : Inputs d} (hk : 64 ≤ (K:ℝ)) (hb : 0 < B)
    (hd : 0 < d) (hdk : d ≤ K) (hE : ∀ i, |E i| ≤ (K:ℝ)^2) (hm : (𝔼 i, E i)=0)
    {t p : ℝ} (ht : (B:ℝ) ≤ t) (hfit : ∀ i, |t*E i-b i-p| ≤ 8)
    (hq : close (1/(B:ℝ)) (shapeRecord d b) q) :
    ∃ l : Fin (bins K B), close (error K d B) (profile d E) (rescale q B l.val) := by
  have h₁ : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have hb' := zero_lt_one.trans_le h₁
  have ht' := hb'.trans_le ht
  let v := centered b
  have h (i) : |E i - v i/t| ≤ 16/(B:ℝ) := by
    rw [abs_sub_comm,div_sub' ht'.ne',abs_div,abs_of_pos ht']
    apply div_le_div₀ (by norm_num) _ hb' ht
    exact (centered_error E b hm t p 8 hfit i).trans (by norm_num)
  have he : (K:ℝ)^2 + 16/(B:ℝ) ≤ (K:ℝ)^3 := by
    have hk' : 1 ≤ (K:ℝ) := by linarith only [hk]
    rw [pow_succ _ 2]
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (K:ℝ)),
      one_le_pow₀ (n:=2) hk',div_le_self (by norm_num : (0:ℝ) ≤ 16) h₁]
  have hv (i) : |v i/t| ≤ (K:ℝ)^3 := by
    rw [show |v i/t|=|v i/t-0| by rw [sub_zero]]
    apply (abs_sub_le _ (E i) _).trans
    rw [abs_sub_comm,sub_zero,add_comm]
    exact (add_le_add (hE i) (h i)).trans he
  obtain ⟨l,hl,hv'⟩ := scale_bin hk hb' ht' hv
  refine ⟨l,record_change hk hb' hd hdk hl
    (fun i => (hE i).trans ((le_add_of_nonneg_right (by positivity)).trans he))
    (fun i => (unitShape_spec v i).1) ?_ hq⟩
  intro i
  apply (abs_sub_le _ (v i/t) _).trans ((add_le_add (h i) (hv' i)).trans ?_)
  rw [←add_div]
  norm_num

#print axioms forecast

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
