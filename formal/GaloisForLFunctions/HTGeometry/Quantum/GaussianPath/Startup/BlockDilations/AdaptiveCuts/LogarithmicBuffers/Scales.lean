import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Length, width and time scales for logarithmically many weak seams -/

open Real Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section

/-- One candidate per three bonds, with about A log K full buffers. -/
def logBufferCandidates (A : ℝ) (K : ℕ) : ℕ := ⌊(K:ℝ)/(3*A*log K)⌋₊+1

/-- Radius of the nine-dimensional box used to select a weak bond. -/
def logBufferRadius (B K : ℝ) : ℝ := B*(log K)^(2/9:ℝ)/K^(1/9:ℝ)

/-- Time horizon from imposing a small-box cutoff on every selected seam. -/
def weakSeamHorizon (K : ℝ) : ℝ := K^(10/9:ℝ)/(log K)^(49/18:ℝ)

private theorem power_of_root {x : ℝ} (hx : 0≤x) (a : ℝ) (m : ℕ) :
    (x^a)^m=x^(a*(m:ℝ)) := by rw [rpow_mul hx,rpow_natCast]

private theorem radius_ninth {K : ℝ} (B : ℝ) (hK : 0<K) (hl : 0≤log K) :
    (logBufferRadius B K)^9=B^9*(log K)^2/K := by
  rw [logBufferRadius,div_pow,mul_pow,power_of_root hl,power_of_root hK.le]
  norm_num

private theorem horizon_price {K : ℝ} (A B : ℝ) (hK : 0<K) (hl : 0<log K) :
    weakSeamHorizon K*(A*log K)*(3*logBufferRadius B K)*(3*sqrt (log K))=
      9*A*B*K/log K := by
  let S := K^(1/9:ℝ)
  let z := (log K)^(1/18:ℝ)
  have hS := rpow_pos_of_pos hK (1/9:ℝ)
  have hz := rpow_pos_of_pos hl (1/18:ℝ)
  have h₁ : S^9=K := by dsimp only [S]; rw [power_of_root hK.le]; norm_num
  have h₂ : S^10=K^(10/9:ℝ) := by dsimp only [S]; rw [power_of_root hK.le]; norm_num
  have h₃ : z^18=log K := by dsimp only [z]; rw [power_of_root hl.le]; norm_num
  have h₄ : z^4=(log K)^(2/9:ℝ) := by dsimp only [z]; rw [power_of_root hl.le]; norm_num
  have h₅ : z^9=sqrt (log K) := by dsimp only [z]; rw [sqrt_eq_rpow,power_of_root hl.le]; norm_num
  have h₆ : z^49=(log K)^(49/18:ℝ) := by dsimp only [z]; rw [power_of_root hl.le]; norm_num
  change K^(10/9:ℝ)/(log K)^(49/18:ℝ)*(A*log K)*(3*(B*(log K)^(2/9:ℝ)/S))*
    (3*sqrt (log K))=9*A*B*K/log K
  rw [←h₂,←h₆,←h₄,←h₅,←h₃,←h₁]
  field_simp [show S≠0 from hS.ne',show z≠0 from hz.ne']; ring

private theorem eventually_log_square {C : ℝ} (hC : 0<C) :
    ∀ᶠ k : ℕ in atTop, C*log (k:ℝ)^2≤k := by
  have ht : Tendsto (fun x : ℝ => log x^2/x) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  filter_upwards [(ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const (one_div_pos.mpr hC),
    eventually_gt_atTop 0] with k hk hk₀
  have hh : log (k:ℝ)^2/(k:ℝ)<1/C := hk
  have hh' := (div_lt_div_iff₀ (Nat.cast_pos.mpr hk₀) hC).mp hh
  linarith only [hh']

theorem weakSeamHorizon_le_sq {δ : ℝ} (hd : δ≤1) :
    ∀ᶠ k : ℕ in atTop, δ*weakSeamHorizon k≤(k:ℝ)^2 := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  filter_upwards [hl,eventually_ge_atTop 1] with k hl hk
  have h₁ : 1≤(k:ℝ) := by exact_mod_cast hk
  change 1≤log (k:ℝ) at hl
  have hden : 1≤(log (k:ℝ))^(49/18:ℝ) := calc
    1 = (log (k:ℝ))^(0:ℝ) := (rpow_zero _).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hpos := rpow_pos_of_pos (zero_lt_one.trans_le h₁) (10/9:ℝ)
  unfold weakSeamHorizon
  apply (mul_le_of_le_one_left (div_nonneg hpos.le (zero_le_one.trans hden)) hd).trans
  apply (div_le_self hpos.le hden).trans
  simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le h₁ (by norm_num : (10/9:ℝ)≤((2:ℕ):ℝ))

/-- Logarithmically many independent packets pay for a polynomial grid.
The ninth power of the bond radius pays for all buffer misses. The
remaining boundary perturbation permits the stated physical horizon. -/
theorem log_buffer_scales {f c η : ℝ} (hf : 0<f) (hc : 0<c) (hη : 0<η) (U V : ℝ) :
    ∃ A B δ : ℝ, δ∈Ioc (0:ℝ) 1 ∧ ∀ᶠ k : ℕ in atTop,
      let K : ℝ := k
      let N : ℝ := logBufferCandidates A k
      let q := K/(3*N)
      let w := logBufferRadius B K
      w∈Icc (0:ℝ) 1 ∧ 4*log K≤N*(2*f*w)^9 ∧ U≤6*N ∧ V≤q ∧ 6*log K≤c*q ∧
        ∀ t : ℝ, t≤δ*weakSeamHorizon K → t*q*(3*w)*(3*sqrt (log K))≤η*(6*N) := by
  let A := max 1 (max (12/c) (2*V))
  let B := (12*A)/(2*f)
  let δ := min 1 (η/(9*A^2*B))
  have hA₁ : 1≤A := le_max_left ..
  have hA := zero_lt_one.trans_le hA₁
  have hB : 0<B := by dsimp only [B]; positivity
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hη (by positivity))
  refine ⟨A,B,δ,⟨hδ,min_le_left ..⟩,?_⟩
  let M := max (B^9) (3*A*max 1 U)
  have hM : 0<M := (pow_pos hB 9).trans_le (le_max_left ..)
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_log_square hM,hl,eventually_gt_atTop 0] with k hlarge hl hk
  intro K N q w
  let l := log K
  have hl₁ : 1≤l := hl
  have hlp := zero_lt_one.trans_le hl₁
  have hK : 0<K := Nat.cast_pos.mpr hk
  let x := K/(3*A*l)
  have hden : 0<3*A*l := by positivity
  have hx : max 1 U≤x := by
    apply (le_div_iff₀ hden).mpr
    have hlin : l≤l^2 := by nlinarith only [mul_le_mul_of_nonneg_left hl₁ hlp.le]
    calc
      _ = (3*A*max 1 U)*l := by ring
      _ ≤ M*l := mul_le_mul_of_nonneg_right (le_max_right ..) hlp.le
      _ ≤ M*l^2 := mul_le_mul_of_nonneg_left hlin hM.le
      _ ≤ K := hlarge
  have hx₁ : 1≤x := (le_max_left ..).trans hx
  have hN₀ : x≤N := by
    change x≤((⌊x⌋₊+1:ℕ):ℝ)
    simpa only [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one x).le
  have hN₁ : N≤2*x := by
    change ((⌊x⌋₊+1:ℕ):ℝ)≤2*x
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hx₁),hx₁]
  have hNp := (zero_lt_one.trans_le hx₁).trans_le hN₀
  have h3N : 0<3*N := by positivity
  have hbase : x*(3*A*l)=K := div_mul_cancel₀ K hden.ne'
  have hqlo : A*l/2≤q := by
    apply (le_div_iff₀ h3N).mpr
    nlinarith only [hbase,mul_le_mul_of_nonneg_right hN₁ hden.le]
  have hqhi : q≤A*l := by
    apply (div_le_iff₀ h3N).mpr
    nlinarith only [hbase,mul_le_mul_of_nonneg_right hN₀ hden.le]
  have hw : 0≤w := div_nonneg (mul_nonneg hB.le (rpow_pos_of_pos hlp _).le) (rpow_pos_of_pos hK _).le
  have hw₉ : w^9=B^9*l^2/K := radius_ninth B hK hlp.le
  have hsmall : w≤1 := by
    apply (pow_le_pow_iff_left₀ hw zero_le_one (by decide : 9≠0)).mp
    rw [one_pow,hw₉,div_le_one hK]
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg l)).trans hlarge
  have hcoef : 12*A≤(2*f*B)^9 := by
    have hmul : 2*f*B=12*A := by dsimp only [B]; field_simp
    rw [hmul]
    have hh : 1≤12*A := by linarith only [hA₁]
    simpa only [pow_one] using pow_le_pow_right₀ hh (by decide : 1≤9)
  have hr : (2*f*w)^9=(2*f*B)^9*l^2/K := by rw [mul_pow,hw₉,mul_pow]; ring
  have hcount : 4*l≤N*(2*f*w)^9 := by
    rw [hr]
    calc
      _ = x*(12*A*l^2/K) := by dsimp only [x]; field_simp; ring
      _ ≤ x*((2*f*B)^9*l^2/K) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg l)) hK.le) (zero_le_one.trans hx₁)
      _ ≤ _ := mul_le_mul_of_nonneg_right hN₀ (by positivity)
  have hUL : U≤6*N := by linarith only [(le_max_right 1 U).trans (hx.trans hN₀),hNp]
  have hAc : 12/c≤A := (le_max_left ..).trans (le_max_right ..)
  have hAV : 2*V≤A := (le_max_right ..).trans (le_max_right ..)
  have hAl : A≤A*l := le_mul_of_one_le_right hA.le hl₁
  have hcost := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hAc) hlp.le
  refine ⟨⟨hw,hsmall⟩,hcount,hUL,by linarith only [hAV,hAl,hqlo],
    by nlinarith only [hcost,mul_le_mul_of_nonneg_left hqlo hc.le],?_⟩
  intro t ht
  have hH : 0≤weakSeamHorizon K := div_nonneg (rpow_pos_of_pos hK _).le (rpow_pos_of_pos hlp _).le
  have hp := mul_le_mul ht hqhi (div_nonneg hK.le h3N.le) (mul_nonneg hδ.le hH)
  have hp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (by norm_num : (0:ℝ)≤3) hw)) (mul_nonneg (by norm_num : (0:ℝ)≤3) (sqrt_nonneg l))
  apply hp'.trans
  have he := horizon_price A B hK hlp
  change weakSeamHorizon K*(A*l)*(3*w)*(3*sqrt l)=9*A*B*K/l at he
  calc
    _ = δ*(9*A*B*K/l) := by rw [←he]; ring
    _ = (δ*(9*A^2*B))*(K/(A*l)) := by field_simp
    _ ≤ η*(K/(A*l)) := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0<9*A^2*B)).mp (min_le_right 1 _)) (by positivity)
    _ = η*(3*x) := by dsimp only [x]; field_simp
    _ ≤ η*(6*N) := mul_le_mul_of_nonneg_left (by linarith only [hN₀,hNp]) hη.le

#print axioms log_buffer_scales
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
