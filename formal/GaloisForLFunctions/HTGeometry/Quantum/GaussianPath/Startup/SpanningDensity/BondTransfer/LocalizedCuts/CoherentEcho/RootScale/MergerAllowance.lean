import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.Reciprocal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.WeakBondDeficit.Counts.PhysicalBonds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.MovingDates.Scales.CoordinateCap

/-! # Negligible fractional merger loss above inverse-square-root time -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
open WeakBondDeficit RepeatedGates.Temporal RepeatedGates.Temporal.Feedback
noncomputable section

/-- For a prescribed merger loss choose a fixed weak-edge radius.
At Nt²≥1 the reciprocal cut charge divided by N is at most 2t/h.
The vanishing-time window also controls the local variance. -/
theorem gaussian_root_merger_allowance {δ : ℝ} (hδ : 0<δ) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      let u := pathPauliDisorderShell ω n
      ∀ t∈Ioc (0:ℝ) ((1/(prefixIndex n:ℝ))^12), 1≤N*t^2 →
        ∀ (C : TwoQubitCircuit (n+2)) (z : ℂ), ‖z‖=1 →
          ‖unitaryEvolution (pathHamiltonian u) t-z • C.eval.val‖≤1/4 →
          N+(redundant (circuitWord C):ℝ)≤(C.gateCount:ℝ)+δ*N := by
  obtain ⟨_,_,A,hA,hweak⟩ := gaussian_weak_edge_counts
  obtain ⟨B,_,hcap⟩ := gaussian_coordinate_window
  let h := min 1 (δ/(16*A))
  have hh : 0<h := lt_min zero_lt_one (div_pos hδ (by positivity))
  have h₁ : h≤1 := min_le_left ..
  have hah : h*(16*A)≤δ := (le_div_iff₀ (by positivity : 0<16*A)).mp (min_le_right ..)
  obtain ⟨k,hk⟩ := exists_nat_ge (max (4*2^20/h^20) (8/δ))
  obtain ⟨j,hj⟩ := exists_nat_ge (max (2000000/h) (8/(δ*h)))
  filter_upwards [hweak,hcap] with ω hw hx
  filter_upwards [hw,hx,eventually_ge_atTop k,prefixIndex_tendsto.eventually_ge_atTop j,eventually_ge_atTop (3:ℕ)]
    with n hw hx hk' hj' hn
  intro N u t ht hsize C z hz hfit
  let J : ℝ := prefixIndex n
  have hJ₁ : (1:ℝ)≤(prefixIndex n:ℝ) := by exact_mod_cast (show 1≤prefixIndex n from (prefixIndex_bounds n hn).1)
  have hJ : 0<J := zero_lt_one.trans_le hJ₁
  have hN : 0≤N := Nat.cast_nonneg _
  have hK : ((n+2:ℕ):ℝ)≤2*N := by dsimp only [N]; exact_mod_cast (by omega : n+2≤2*(n+1))
  have hnk : max (4*2^20/h^20) (8/δ)≤N := hk.trans (Nat.cast_le.mpr (show k≤n+1 by omega))
  have hgrid := (div_le_iff₀ (pow_pos hh 20)).mp ((le_max_left ..).trans
    (hnk.trans (Nat.cast_le.mpr (Nat.le_succ (n+1)))))
  have hweakN := (hw h hh h₁ hgrid).2
  have h9 : h^9≤h := by simpa only [pow_one] using pow_le_pow_of_le_one hh.le h₁ (by decide : 1≤9)
  have hcut : ((weakEdges u h).card:ℝ)≤δ*N/8 := by
    have hcoef : A*h^9≤δ/16 := by linarith only [hah,mul_le_mul_of_nonneg_left h9 hA.le]
    change ((weakEdges u h).card:ℝ)≤A*((n+2:ℕ):ℝ)*h^9 at hweakN
    have hh' := mul_le_mul hcoef hK (Nat.cast_nonneg _) (by positivity : 0≤δ/16)
    linarith only [hweakN,hh']
  have hjbig : max (2000000/h) (8/(δ*h))≤J := hj.trans (Nat.cast_le.mpr hj')
  have hv := (div_le_iff₀ hh).mp ((le_max_left ..).trans hjbig)
  have hr := (div_le_iff₀ (mul_pos hδ hh)).mp ((le_max_right ..).trans hjbig)
  have hJinv := (one_div_pos.mpr hJ).le
  have hinv : 1/J≤1 := (div_le_one hJ).mpr hJ₁
  have ht₃ : t*J^3≤1 := by
    apply (le_div_iff₀ (pow_pos hJ 3)).mp
    rw [←one_div_pow]
    exact ht.2.trans (pow_le_pow_of_le_one hJinv hinv (by decide : 3≤12))
  have ht₁ : t≤1/J := ht.2.trans (by simpa only [pow_one] using pow_le_pow_of_le_one hJinv hinv (by decide : 1≤12))
  have hb₀ : 0≤coordinateCap B n := add_nonneg zero_le_one (mul_nonneg (by norm_num) (sqrt_nonneg _))
  have hb : 43*coordinateCap B n≤J := by change _≤(prefixIndex n:ℝ); linarith only [hx.2,hb₀]
  have hvar : 2000000*(43*coordinateCap B n)^2*t≤h := by
    have hb' := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤43) hb₀) hb 2
    linarith only [mul_le_mul_of_nonneg_right hb' ht.1.le,mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg J) ht.1.le),
      mul_le_mul_of_nonneg_left ht₃ hh.le]
  have hth : t*h≤1 := (mul_le_mul (ht₁.trans hinv) h₁ hh.le zero_le_one).trans_eq (one_mul 1)
  have hmerge := echo_reciprocal_allowance u C ht.1 hh hb₀ hx.1 hth hvar z hz hfit
  have htδ : 8*t≤δ*h := by
    have h := (le_div_iff₀ hJ).mp ht₁
    linarith only [mul_le_mul_of_nonneg_right hr ht.1.le,mul_le_mul_of_nonneg_left h (mul_nonneg hδ.le hh.le)]
  have hrep : 2/(t*h)≤δ*N/4 := (div_le_iff₀ (mul_pos ht.1 hh)).mpr (by
    linarith only [mul_le_mul_of_nonneg_right htδ (mul_nonneg hN ht.1.le),hsize])
  have hconst := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hnk)
  linarith only [hmerge,hcut,hrep,hconst,mul_nonneg hδ.le hN]

#print axioms gaussian_root_merger_allowance
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
