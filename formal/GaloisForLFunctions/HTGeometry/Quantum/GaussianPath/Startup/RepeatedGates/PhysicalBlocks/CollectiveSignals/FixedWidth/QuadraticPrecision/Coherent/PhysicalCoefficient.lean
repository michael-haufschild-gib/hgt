import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.Coherent.GateCharge
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.CutCounts.QuadraticPrecision.InitialCoefficient
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.CutCounts.QuadraticPrecision.MergerAllowance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.Sampling.GuardedFamily
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.PhysicalBand

/-! # An extensive quadratic coefficient above one sweep on the frozen chain -/

open MeasureTheory Set Filter Real Topology Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
open RepeatedGates.Temporal RepeatedGates.Temporal.Feedback RepeatedGates.PhysicalBlocks.CollectiveSignals
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- Close to the identity, every missing gate below the stated
fractional excess is charged proportionally to squared time in
projective operator error. -/
theorem gaussian_coherent_gate_error_exchange :
    ∃ a>(0:ℝ), ∃ b>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      ∀ t∈Ioc (0:ℝ) 1, ∀ (ε : ℝ) (k : ℕ), ε≤a*t →
        HasProjectiveCircuitApproximation (n+2) ε k
          (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t) →
          ((1+b)*N-(k:ℝ))*t^2<16*ε := by
  obtain ⟨c,hc,hfamily⟩ := gaussian_guarded_family
  obtain ⟨h,hh,hcuts⟩ := gaussian_merger_allowance hc
  obtain ⟨d,hd,hfixed⟩ := gaussian_fixed_band_eighth_power
  let a := min (h/2) (1/100)
  let b := min (c/4) (d*h^8)
  refine ⟨a,lt_min (half_pos hh.1) (by norm_num),b,lt_min (by positivity) (mul_pos hd (pow_pos hh.1 8)),?_⟩
  filter_upwards [hfamily,hcuts,hfixed] with ω hf hm hl
  filter_upwards [hf,hm,hl h hh.1] with n hn hcut hlate
  intro N t ht ε k hε hfit
  change ε ≤ min (h/2) (1/100)*t at hε
  obtain ⟨z,hz,C,hC,he⟩ := hfit
  have hsmall : ε≤t/100 := hε.trans ((mul_le_mul_of_nonneg_right (min_le_right ..) ht.1.le).trans_eq (by ring))
  have hN : 0<N := Nat.cast_pos.mpr (Nat.succ_pos _)
  rcases le_total t h with htime|htime
  · obtain ⟨F,e,f,hcount,hadj,hdis,hcal⟩ := hn
    have hsignal : 2*ε≤t*h := by linarith only [hε,mul_le_mul_of_nonneg_right (min_le_left (h/2) (1/100)) ht.1.le]
    have hmerge := hcut t ⟨ht.1,htime⟩ ε hsignal C z hz he
    have hrep := coherent_error_charge e f hadj _ t ht C z hz hsmall he hdis hcal
    rw [Fintype.card_coe] at hrep
    change c*N≤(F.card:ℝ) at hcount
    change N+(redundant (circuitWord C):ℝ)≤(C.gateCount:ℝ)+c*N/16 at hmerge
    have hg := hmerge.trans (add_le_add (Nat.cast_le.mpr hC) le_rfl)
    have hbN : b*N≤(c/4)*N := mul_le_mul_of_nonneg_right (min_le_left ..) hN.le
    linarith only [hrep,mul_le_mul_of_nonneg_right hcount (sq_nonneg t),
      mul_le_mul_of_nonneg_right hg (sq_nonneg t),mul_le_mul_of_nonneg_right hbN (sq_nonneg t),
      mul_pos (mul_pos hc hN) (sq_pos_of_pos ht.1)]
  · have hlate' := hlate t ⟨htime,ht.2⟩ k ⟨z,hz,C,hC,he.trans (by linarith only [ht.2,hsmall])⟩
    have hb := (min_le_right (c/4) (d*h^8)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le htime 8) hd.le)
    have hk : (1+b)*N<(k:ℝ) := (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) hN.le).trans_lt hlate'
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hk) (sq_pos_of_pos ht.1)).trans_le
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans he))

/-- The error has order Kt² uniformly through inverse-size time.
Beyond that scale the linear-in-time lower bound persists throughout
a fixed initial interval. One physical bond sweep gives the upper bound. -/
theorem gaussian_uniform_quadratic_profile :
    ∃ c>(0:ℝ), ∃ b>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      let H : selfAdjoint (Reg (n+2)) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ k : ℕ, n+1≤k → (k:ℝ)≤(1+b)*N → ∀ t∈Ioc (0:ℝ) 1,
        orbitCircuitDistance H k t∈Ioc (c*min t (N*t^2)) (A*((n+2:ℕ):ℝ)*t^2) := by
  obtain ⟨a,ha,b,hb,hx⟩ := gaussian_coherent_gate_error_exchange
  obtain ⟨_,A,_,hA,hmass⟩ := gaussian_path_eventual_coefficient_mass
  let c := min a (b/32)
  refine ⟨c,lt_min ha (by positivity),b/2,half_pos hb,84*A,by positivity,?_⟩
  filter_upwards [hx,hmass] with ω hω hμ
  filter_upwards [hω,hμ] with n hn hm
  intro N H k hk hcap t ht
  have hN : 0≤N := Nat.cast_nonneg _
  have hmin : 0 ≤ min t (N*t^2) := le_min ht.1.le (mul_nonneg hN (sq_nonneg t))
  constructor
  · by_contra! hfit
    have herr := mul_le_mul (min_le_left a (b/32)) (min_le_left t (N*t^2)) hmin ha.le
    have he := hn t ht _ k herr ((hasProjectiveCircuitApproximation_iff_infDist ..).mpr hfit)
    have hprice := mul_le_mul (min_le_right a (b/32)) (min_le_right t (N*t^2)) hmin (by positivity)
    linarith only [he,hprice,mul_le_mul_of_nonneg_right hcap (sq_nonneg t)]
  · let u := pathPauliDisorderShell ω n
    obtain ⟨z,hz,C,hC,hfit⟩ := BondProducts.bond_sweep_error u t ht.1.le 1 one_pos
    have hcount : C.gateCount≤n+1 := by simpa only [one_mul] using hC.le
    have hf : HasProjectiveCircuitApproximation (n+2) (t^2*(84*‖u‖^2)) k (unitaryEvolution H.val t) :=
      ⟨z,hz,C,hcount.trans hk,by simpa only [Nat.cast_one,div_one] using hfit⟩
    apply ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hf).trans
    have hmass' := hm.2
    change ‖u‖^2≤A*((n+2:ℕ):ℝ) at hmass'
    linarith only [mul_le_mul_of_nonneg_right hmass' (sq_nonneg t)]

/-- The exact optimal quadratic coefficient has order K, uniformly
from one bond sweep through a fixed fractional gate excess. -/
theorem gaussian_extensive_quadratic_coefficient :
    ∃ c>(0:ℝ), ∃ b>(0:ℝ), ∃ A>(0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let N : ℝ := (n+1:ℕ)
      let H : selfAdjoint (Reg (n+2)) := ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
      ∀ k : ℕ, n+1≤k → (k:ℝ)≤(1+b)*N →
        ∃ v∈Icc (c*N) (A*((n+2:ℕ):ℝ)),
          Tendsto (fun t => orbitCircuitDistance H k t/t^2) (𝓝[≠] 0) (𝓝 v) := by
  obtain ⟨c,hc,b,hb,A,hA,hprofile⟩ := gaussian_uniform_quadratic_profile
  obtain ⟨s,hs,hexists⟩ := gaussian_sweep_quadratic_coefficient
  refine ⟨c,hc,min b s,lt_min hb hs,A,hA,?_⟩
  filter_upwards [hprofile,hexists] with ω hω hω'
  filter_upwards [hω,hω'] with n hn hl
  intro N H k hlo hhi
  have hN : 0<N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm (y : ℝ) (hy : min b s≤y) : (k:ℝ)≤(1+y)*N :=
    hhi.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hy) hN.le)
  obtain ⟨v,_,ht⟩ := hl k hlo (hm s (min_le_right ..))
  have hsub : Ioi (0:ℝ)⊆({0}:Set ℝ)ᶜ := fun x hx => (show 0<x from hx).ne'
  have hlim := ht.mono_left (nhdsWithin_mono 0 hsub)
  have hrad : 0 < min (1:ℝ) (1/N) := lt_min zero_lt_one (one_div_pos.mpr hN)
  have hbounds : ∀ᶠ t in 𝓝[>] (0:ℝ), orbitCircuitDistance H k t/t^2∈Icc (c*N) (A*((n+2:ℕ):ℝ)) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hrad)] with t ht₀ ht₁
    have hp : 0<t := ht₀
    have hprof := hn k hlo (hm b (min_le_left ..)) t ⟨hp,ht₁.le.trans (min_le_left ..)⟩
    have hscale : t*N≤1 := (le_div_iff₀ hN).mp (ht₁.le.trans (min_le_right ..))
    have hsmall : N*t^2≤t := by linarith only [mul_le_mul_of_nonneg_right hscale hp.le]
    rw [min_eq_right hsmall] at hprof
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hp)).mpr (by linarith only [hprof.1]),
      (div_le_iff₀ (sq_pos_of_pos hp)).mpr hprof.2⟩
  exact ⟨v,⟨ge_of_tendsto hlim (hbounds.mono fun _ h => h.1),
    le_of_tendsto hlim (hbounds.mono fun _ h => h.2)⟩,ht⟩

#print axioms gaussian_coherent_gate_error_exchange
#print axioms gaussian_uniform_quadratic_profile
#print axioms gaussian_extensive_quadratic_coefficient
end
end GaloisForLFunctions.HTGeometry.SpanningDensity.BondTransfer
