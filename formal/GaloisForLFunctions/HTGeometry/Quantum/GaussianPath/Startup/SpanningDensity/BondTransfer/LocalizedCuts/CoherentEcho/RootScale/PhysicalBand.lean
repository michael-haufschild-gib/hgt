import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.ComponentOrder.PhysicalRepeats
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.LocalizedCuts.CoherentEcho.RootScale.MergerAllowance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.MovingDates.EighthPower.MergerSlack.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.PhysicalBand

/-! # An extensive excess above one bond sweep -/

open Filter MeasureTheory Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
open RepeatedGates.PhysicalBlocks.CollectiveSignals RepeatedGates.Temporal RepeatedGates.Temporal.Feedback
noncomputable section

/-- At quarter error, all circuits exceed one sweep by a fixed
fraction throughout the band A ≤ (K−1)t², t ≤ 1. -/
theorem gaussian_root_scale_gate_band :
    ∃ b>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      ∀ t∈Ioc (0:ℝ) 1, A≤N*t^2 → ∀ k : ℕ,
        HasProjectiveCircuitApproximation (n+2) (1/4) k
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) →
        (1+b)*N<(k:ℝ) := by
  obtain ⟨c,hc,A,hA,hrep⟩ := gaussian_extensive_short_repeats
  obtain ⟨T,hT,_,hmid⟩ := gaussian_eighth_merger_slack hc
  obtain ⟨d,hd,hlate⟩ := gaussian_fixed_band_eighth_power
  let a := min T (1/1024)
  have ha : 0<a := lt_min hT (by norm_num)
  let b := min 1 (min (c/2) (d*a^8))
  have hb : 0<b := lt_min zero_lt_one (lt_min (half_pos hc) (mul_pos hd (pow_pos ha 8)))
  refine ⟨b,hb,max 1 A,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hrep,gaussian_root_merger_allowance (half_pos hc),hmid,hlate] with ω hr hs hm hl
  filter_upwards [hr,hs,hm,hl a ha] with n hr hs hm hl
  intro N t ht htime k hk
  have hN : 0≤N := Nat.cast_nonneg _
  by_cases hat : a≤t
  · have hb' : b≤d*t^8 := ((min_le_right ..).trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hat 8) hd.le)
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb') hN).trans_lt (hl t ⟨hat,ht.2⟩ k hk)
  obtain ⟨z,hz,C,hC,hfit⟩ := hk
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr hC)
  by_cases hg : (C.gateCount:ℝ)≤2*N
  · have hta := (lt_of_not_ge hat).le
    have hrepeat := hr t ⟨ht.1,hta.trans (min_le_right ..)⟩ ((le_max_right ..).trans htime) C z hz hg hfit
    have hmerge : N+(redundant (circuitWord C):ℝ)≤(C.gateCount:ℝ)+c/2*N := by
      by_cases hj : t≤(1/(prefixIndex n:ℝ))^12
      · exact hs t ⟨ht.1,hj⟩ ((le_max_left ..).trans htime) C z hz hfit
      have hh := hm.2.2.2.2 t ⟨(lt_of_not_ge hj).le,hta.trans (min_le_left ..)⟩ C z hz hfit
      have hpow := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2 (n:=8)) (mul_nonneg (half_pos hc).le hN)
      change N+_+1<(C.gateCount:ℝ)+c/2*N*t^8 at hh
      linarith only [hh,hpow]
    have hb' : b≤c/2 := (min_le_right ..).trans (min_le_left ..)
    change c*N<(redundant (circuitWord C):ℝ) at hrepeat
    linarith only [hmerge,hrepeat,mul_le_mul_of_nonneg_right hb' hN]
  · have hb' : b≤1 := min_le_left ..
    linarith only [lt_of_not_ge hg,mul_le_mul_of_nonneg_right hb' hN]

#print axioms gaussian_root_scale_gate_band
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
