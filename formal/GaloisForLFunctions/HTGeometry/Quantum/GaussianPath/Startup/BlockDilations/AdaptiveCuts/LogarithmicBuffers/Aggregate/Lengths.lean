import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.GaussianPrices
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.LengthScales

/-! # Choosing logarithmically many buffers for summable Gaussian and circuit tails -/

open Filter Real Topology
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

private theorem log_power_bound {C : ℝ} (hC : 0<C) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, C*log (k:ℝ)^d≤k := by
  have ht : Tendsto (fun x : ℝ => log x^d/x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero
  filter_upwards [(ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const (one_div_pos.mpr hC),
    eventually_gt_atTop 0] with k hk hk₀
  have hh : log (k:ℝ)^d/(k:ℝ)<1/C := hk
  linarith only [(div_lt_div_iff₀ (Nat.cast_pos.mpr hk₀) hC).mp hh]

/-- On each large prefix the real packet count controls Gaussian Jacobian
losses, and the number of complete buffers pays for a summable failure
probability. The largest subset box then lies within the density floor. -/
theorem aggregate_buffer_lengths {f c : ℝ} (hf : 0<f) (hc : 0<c) (U V : ℝ) :
    ∃ A>0, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let N := logBufferCandidates A (n+2)
      let r := (n+1)/(3*N)
      let q := K/(3*(N:ℝ))
      0<log K ∧ K≤3*A*log K*N ∧ q≤A*log K ∧
        U≤6*(N:ℝ) ∧ V≤q ∧ 8*log K≤c*q ∧ 8*log K≤(r:ℝ) ∧
        (r:ℝ)≤q ∧ typicalBox f N*sqrt (sqrt (r:ℝ))≤1 := by
  let A := max 24 (max (16/c) (2*V))
  have hA₁ : 24≤A := le_max_left ..
  have hA : 0<A := (by norm_num : (0:ℝ)<24).trans_le hA₁
  have h₁ : 16/c≤A := (le_max_left ..).trans (le_max_right ..)
  have h₂ : 2*V≤A := (le_max_right ..).trans (le_max_right ..)
  let Z := max (3*A*max 1 U) (3*A^10/f^9)
  have hZ : 0<Z := (div_pos (by positivity : 0<3*A^10) (pow_pos hf _)).trans_le (le_max_right ..)
  have ht : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  refine ⟨A,hA,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 2).eventually (log_power_bound hZ 10),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with n hlarge hl
  intro K N r q
  let l := log K
  have hl₁ : 1≤l := hl
  have hlp := zero_lt_one.trans_le hl₁
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have hN : 0<N := Nat.succ_pos _
  have hNp : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hden : 0<3*A*l := by positivity
  let x := K/(3*A*l)
  have hxl : max 1 U≤x := by
    apply (le_div_iff₀ hden).mpr
    have hpow : l≤l^10 := by simpa only [pow_one] using pow_le_pow_right₀ hl₁ (by decide : 1≤10)
    calc
      _ = (3*A*max 1 U)*l := by ring
      _ ≤ Z*l := mul_le_mul_of_nonneg_right (le_max_left ..) hlp.le
      _ ≤ Z*l^10 := mul_le_mul_of_nonneg_left hpow hZ.le
      _ ≤ K := hlarge
  have hx := (le_max_left ..).trans hxl
  have hxN : x≤(N:ℝ) := by
    change x≤((⌊x⌋₊+1:ℕ):ℝ)
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have hNx : (N:ℝ)≤2*x := by
    change ((⌊x⌋₊+1:ℕ):ℝ)≤2*x
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hx),hx]
  have hKN : K≤3*A*l*N := by simpa only [mul_comm (N:ℝ)] using (div_le_iff₀ hden).mp hxN
  have hNK := mul_le_mul_of_nonneg_right hNx hden.le
  have hxe : x*(3*A*l)=K := div_mul_cancel₀ _ hden.ne'
  have hq₀ : A*l/2≤q := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hNp)).mpr
    nlinarith only [hNK,hxe]
  have hq₁ : q≤A*l := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hNp)).mpr
    linarith only [hKN,show (A*l)*(3*(N:ℝ))=3*A*l*N by ring]
  have hM : 0<3*N := Nat.mul_pos (by decide) hN
  have hn := (packet_number (n:=n) hM).1
  change K/((3*N:ℕ):ℝ)≤((r+1:ℕ):ℝ) at hn
  push_cast at hn
  have hr : (r:ℝ)≤q := Nat.cast_div_le.trans
    (by push_cast; exact div_le_div_of_nonneg_right (show (n:ℝ)+1≤K by dsimp only [K]; push_cast; linarith) (by positivity))
  have hqlog := mul_le_mul_of_nonneg_right hA₁ hlp.le
  have hAl : A≤A*l := le_mul_of_one_le_right hA.le hl₁
  refine ⟨hlp,hKN,hq₁,by linarith only [(le_max_right 1 U).trans (hxl.trans hxN),hNp],
    by linarith only [h₂,hAl,hq₀],
    by nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h₁) hlp.le,
      mul_le_mul_of_nonneg_left hq₀ hc.le],
    by linarith only [hn,hq₀,hqlog,hl₁,show K/(3*(N:ℝ))=q from rfl],hr,?_⟩
  have hAl₁ : 1≤A*l := by linarith only [hA₁,hAl]
  have hroot := sqrt_le_self_iff.mpr (Or.inr hAl₁)
  have hs : sqrt (sqrt (r:ℝ))≤A*l :=
    (sqrt_le_sqrt (sqrt_le_sqrt (hr.trans hq₁))).trans ((sqrt_le_sqrt hroot).trans hroot)
  have hninth : (A*l)^9≤(f*seamWeight N^2)^9 := by
    have hlow := (mul_le_mul_of_nonneg_right (le_max_right (3*A*max 1 U) (3*A^10/f^9))
      (pow_nonneg hlp.le 10)).trans (show Z*l^10≤K from hlarge)
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hf 9)] at hlow
    have hrootpow : (seamWeight N^2)^9=(N:ℝ) := by
      rw [←pow_mul,show (2:ℕ)*9=18 by decide]
      exact seamWeight_pow
    rw [mul_pow f,hrootpow]
    apply le_of_mul_le_mul_left _ hden
    nlinarith only [hlow,mul_le_mul_of_nonneg_right hKN (pow_nonneg hf.le 9)]
  have hsize := (pow_le_pow_iff_left₀ (mul_nonneg hA.le hlp.le)
    (mul_nonneg hf.le (sq_nonneg _)) (by decide : 9≠0)).mp hninth
  change 1/(f*seamWeight N^2)*sqrt (sqrt (r:ℝ))≤1
  rw [one_div,←div_eq_inv_mul,div_le_one (mul_pos hf (sq_pos_of_pos (seamWeight_pos hN)))]
  exact hs.trans hsize

#print axioms aggregate_buffer_lengths
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
