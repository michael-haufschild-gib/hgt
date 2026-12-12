import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Conditional
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Parameters

/-! # Number of forecasts at a given resolution

Each normalized shape costs one additional scalar bin. The same
binning covers the entire half-line beyond the cutoff. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d n : ℕ}
open Exponential
variable {K B : ℕ}

def horizon (K : ℕ) : ℕ := 2^(K/2)
def order (K : ℕ) := depth K / 1024
def slots (B d : ℕ) := B^(d/2)
def bins (K B : ℕ) := K^4*B
def error (K d B : ℕ) : ℝ := (K:ℝ)^(10*d)/(B:ℝ)

theorem horizon_bounds (hK : 4096 ≤ K) (ho : d ≤ order K) :
    d ≤ K ∧ K^(128*d) ≤ horizon K ∧ horizon K ≤ 2^(K-10*K.sqrt) := by
  have hk₄ : 4 ≤ K := by omega
  obtain ⟨he,_,hh⟩ := depth_bounds hk₄
  have hd : d*1024 ≤ depth K := (Nat.le_div_iff_mul_le (by norm_num : 0<1024)).mp ho
  refine ⟨by omega,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by norm_num : 8≠0)).mp
    rw [horizon,←pow_mul,←pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0<K) (by omega : 128*d*8 ≤ depth K)).trans
      (hh.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  apply Nat.pow_le_pow_right (by norm_num)
  have hs : 20 ≤ K.sqrt := Nat.le_sqrt.mpr (by omega)
  have hc := (Nat.mul_le_mul_right K.sqrt hs).trans (Nat.sqrt_le K)
  omega

theorem order_large : Tendsto order atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [depth_large.eventually (eventually_ge_atTop (m*1024))] with K hK
  exact (Nat.le_div_iff_mul_le (by norm_num : 0<1024)).mpr hK

private theorem charge_bound (hk : 64 ≤ K) (hd : 4 ≤ d) (hdk : d ≤ K) (B : ℕ) :
    charge K d (error K d B) ≤ (K:ℝ)^(20*d^2)/(B:ℝ)^d := by
  have hk' : 64 ≤ (K:ℝ) := by exact_mod_cast hk
  have hK : 1 ≤ (K:ℝ) := by linarith only [hk']
  have hK' : 2 ≤ (K:ℝ) := by linarith only [hk']
  have h : (d:ℝ)^2+1 ≤ (K:ℝ)^3 := by
    have hd' : (d:ℝ) ≤ K := by exact_mod_cast hdk
    rw [pow_succ _ 2]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2,
      mul_le_mul_of_nonneg_left hK' (sq_nonneg (K:ℝ)),one_le_pow₀ (n:=2) hK]
  unfold charge error
  rw [←mul_div_assoc,div_pow,←mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((K:ℝ)^3)^d*((K:ℝ)*(K:ℝ)^(10*d))^d*((K:ℝ)^6)^(d^2) := by gcongr
    _ ≤ _ := by
      rw [←pow_mul,←pow_succ',←pow_mul,←pow_mul,←pow_add,←pow_add]
      apply pow_le_pow_right₀ hK
      nlinarith only [Nat.mul_le_mul_right d hd]

private theorem absorb (hk : 64 ≤ K) (hd : 16 ≤ d) (hb : K^(128*d) ≤ B) :
    (K:ℝ)^(8+20*d^2)*(B:ℝ)^(d/2+3) ≤ (B:ℝ)^d := by
  let m := d-(d/2+3)
  have he : m + (d/2+3) = d := by unfold m; omega
  have hm : d ≤ 4*m := by unfold m; omega
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have h : (K:ℝ)^(128*d) ≤ B := by exact_mod_cast hb
  have hx : 8+20*d^2 ≤ 128*d*m := by
    nlinarith only [Nat.mul_le_mul_left d hm,hd,Nat.mul_le_mul hd hd]
  apply le_trans _ (show (B:ℝ)^m*(B:ℝ)^(d/2+3) ≤ (B:ℝ)^d by rw [←pow_add,he])
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h m)
  rw [←pow_mul]
  exact pow_le_pow_right₀ hk' hx

theorem list_price (hk : 64 ≤ K) (hd : 16 ≤ d) (hdk : d ≤ K) (hb : K^(128*d) ≤ B) :
    ((slots B d*bins K B:ℕ):ℝ)*charge K d (error K d B) ≤ 1/(K:ℝ)^4 * (1/(B:ℝ)^2) := by
  have hk' : 0 < K := by omega
  have hb' : 0 < B := lt_of_lt_of_le (by positivity) hb
  apply (mul_le_mul_of_nonneg_left (charge_bound hk (by omega) hdk B) (Nat.cast_nonneg _)).trans
  rw [slots,bins,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    ←mul_div_assoc,div_mul_div_comm,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ (absorb hk hd hb)
  rw [pow_add (K:ℝ),pow_add (B:ℝ),show (K:ℝ)^8=(K:ℝ)^4*(K:ℝ)^4 by rw [←pow_add]]
  exact le_of_eq (by ring)

#print axioms list_price
#print axioms horizon_bounds

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
