import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Scale
import Mathlib.Data.Nat.Log

/-! # A moment order adapted to an exponential record

Taking d just above K divided by its binary logarithm gives
2^K ≤ K^d ≤ 2^(3K). The two inequalities pay respectively for the
spectral dimension and for the duration of a translated record. -/

open Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
noncomputable section

def depth (K : ℕ) := K/Nat.log 2 K+1
def radius (K d : ℕ) : ℝ := 1/(K:ℝ)^(8*d)

private theorem cube_price {L : ℕ} (hL : 16 ≤ L) : L^3 ≤ 2^L := by
  have h : L ≤ 2^(3+L/8) := by
    rw [pow_add]
    have h := Nat.lt_two_pow_self (n:=L/8)
    change L ≤ 8*2^(L/8)
    omega
  apply (Nat.pow_le_pow_left h 3).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem depth_bounds {K : ℕ} (hK : 4 ≤ K) :
    depth K ≤ K ∧ 2^K ≤ K^depth K ∧ K^depth K ≤ 2^(3*K) := by
  let L := Nat.log 2 K
  have hl : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (show 2^2 ≤ K from hK)
  have hl' : L ≤ K := Nat.log_le_self _ _
  have hld : K < L*depth K := Nat.lt_mul_div_succ K (by omega : 0 < L)
  have htot : L*depth K ≤ K+L := by
    unfold depth
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le K L) _
  have hd : depth K ≤ K := by
    have := Nat.mul_le_mul_right (depth K) hl
    omega
  refine ⟨hd,?_,?_⟩
  · apply (Nat.pow_le_pow_right (by norm_num : 0<2) hld.le).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  · have h : K ≤ 2^(L+1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) K).le
    apply (Nat.pow_le_pow_left h _).trans
    rw [←pow_mul,add_mul,one_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem log_sq_lt_depth {K : ℕ} (hK : 2^16 ≤ K) : (Nat.log 2 K)^2 < depth K := by
  let L := Nat.log 2 K
  have hl : 16 ≤ L := Nat.le_log_of_pow_le (by norm_num) hK
  have hh := (cube_price hl).trans (Nat.pow_log_le_self 2 (by omega : K ≠ 0))
  have hld : K < L*depth K := Nat.lt_mul_div_succ K (by omega : 0 < L)
  exact Nat.lt_of_mul_lt_mul_left (show L*L^2 < L*depth K by
    rw [←pow_succ']; exact hh.trans_lt hld)

theorem depth_large : Tendsto depth atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (2^N),eventually_ge_atTop (2^16)] with K hn hk
  have hL : N ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by norm_num) hn
  have h : Nat.log 2 K ≤ (Nat.log 2 K)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.log_pos (by norm_num) (by omega))
  exact hL.trans (h.trans (log_sq_lt_depth hk).le)

theorem horizon_le {K : ℕ} (hK : 4 ≤ K) :
    (K:ℝ)^(160*depth K) ≤ (2:ℝ)^(480*K) := by
  have hx : (K:ℝ)^depth K ≤ (2:ℝ)^(3*K) := by exact_mod_cast (depth_bounds hK).2.2
  rw [Nat.mul_comm 160,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hx 160).trans
  rw [←pow_mul,show 3*K*160=480*K by ring]

theorem truncated_record {K d : ℕ} (hK : 3 ≤ K) (hd : 0 < d)
    {T : ℝ} (ht : (K:ℝ)^(160*d) ≤ T) :
    2*((4:ℝ)^d)^2 ≤ T*radius K d^19 := by
  have h₂ : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
  have hk : 1 ≤ (K:ℝ) := by linarith only [h₂]
  have hp : 0 < (K:ℝ) := zero_lt_one.trans_le hk
  have he : (K:ℝ)^(160*d) * radius K d^19 = (K:ℝ)^(8*d) := by
    rw [radius,div_pow,one_pow,←pow_mul,←mul_div_assoc,mul_one,
      div_eq_iff (by positivity),←pow_add]
    congr 1
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by unfold radius; positivity))
  rw [he]
  have h₄ : 4 ≤ (K:ℝ)^2 := by nlinarith only [h₂]
  calc
    _ ≤ (K:ℝ) * (((K:ℝ)^2)^d)^2 := by gcongr
    _ = (K:ℝ)^(2*d*2+1) := by rw [pow_succ' (K:ℝ) (2*d*2),pow_mul _ (2*d),pow_mul _ 2]
    _ ≤ _ := pow_le_pow_right₀ hk (by omega)

#print axioms depth_bounds
#print axioms depth_large
#print axioms horizon_le
#print axioms truncated_record
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
