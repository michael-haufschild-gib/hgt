import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Blind.Catalogue
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.FrozenDisorder

/-! # Late winding forecasts from two full frozen configurations

A single hidden angle mixes all couplings of the two chains.
The start of each spectral interval may be chosen on a different
scale after the arrays are known. The width statement includes
the first visit after the original physical crossing. -/

open Set MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section
open Dephasing.PairedFields OrderedResponse UniformResponse Repulsion Orbit
open FiniteDates SharpOccupation PrescribedTimes.HiddenAngle
open private endpoints from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Gaussian
variable {n : ℕ}

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

def chain (a : ℝ) (z : Arrays) := mixedDisorder (Real.arctan (-a)) z

theorem field_eq (n : ℕ) (z : Arrays) (a : ℝ) : field n z a = draw n (chain a z) := by
  have he (i) : chain a z i = normalize a*(z.1 i-a*z.2 i) := by
    simp only [chain,mixedDisorder,Real.cos_arctan,Real.sin_arctan,neg_sq,normalize,div_eq_mul_inv]
    ring
  funext i
  rcases i with ⟨i,b⟩|⟨i,b⟩
  · exact (he (i.val,.inl b)).symm
  exact (he (i.val,.inr b)).symm

private theorem measurable_chain : Measurable (fun z : ℝ × Arrays => chain z.1 z.2) := by
  have hc : Continuous Real.arctan :=
    continuous_iff_continuousAt.mpr fun a => (Real.hasDerivAt_arctan a).continuousAt
  have hg : Measurable (fun z : ℝ × Arrays => Real.arctan (-z.1)) :=
    hc.measurable.comp (measurable_fst : Measurable (Prod.fst : ℝ × Arrays → ℝ)).neg
  let f (z : ℝ × Arrays) := (Real.arctan (-z.1),z.2)
  have hf : Measurable f := hg.prodMk measurable_snd
  change Measurable ((fun z : ℝ × Arrays => mixedDisorder z.1 z.2) ∘ f)
  exact measurable_mixedDisorder.comp hf

theorem ae_chain {Q : PathPauliDisorder → Prop} (hq : ∀ᵐ ω ∂pathPauliDisorderLaw, Q ω) :
    ∀ᵐ z ∂twoChains, ∀ᵐ a : ℝ ∂volume, Q (chain a z) := by
  let B := {ω | ¬Q ω}
  let Z := toMeasurable pathPauliDisorderLaw B
  have hm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hn : pathPauliDisorderLaw Z = 0 := (measure_toMeasurable B).trans (ae_iff.mp hq)
  have hcol : ∀ᵐ a : ℝ ∂volume, ∀ᵐ z ∂twoChains, chain a z ∉ Z :=
    ae_of_all _ fun a => (mixedDisorder_law (Real.arctan (-a))).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hn)
  filter_upwards [(Measure.ae_ae_comm (μ:=volume) (ν:=twoChains)
    (p:=fun a z => chain a z ∉ Z) (hm.compl.preimage measurable_chain)).mp hcol] with z hz
  filter_upwards [hz] with a h
  by_contra he
  exact h (subset_toMeasurable _ _ he)

abbrev Forecast (n : ℕ) := Rank n × Rank n × ℕ × ℕ

def gain (n m : ℕ) : ℝ := min (m:ℝ) ((2:ℝ)^(n+1))

private theorem gain_mass (i j : Rank n) (m : ℕ) :
    mass (pair i j (gain n m)) ≤ 2^(n+2) := by
  apply (pair_mass ..).trans
  rw [abs_of_nonneg (show 0 ≤ gain n m from le_min (Nat.cast_nonneg _) (by positivity)),pow_succ']
  exact mul_le_mul_of_nonneg_left (min_le_right ..) two_pos.le

private def request (n : ℕ) (f : Forecast n) : Request n :=
  ⟨(pair f.1 f.2.1 (gain n f.2.2.1),max (deadline (n+2)) (f.2.2.2:ℝ)),
    gain_mass _ _ _,le_max_left ..⟩

/-- All ranked pairs, including gaps on the scale 1/D, occur in
the same countable catalogue. Multiplication by a bounded integer
allows small gaps to pass the lower cutoff on the reading speed. -/
theorem gaussian_pairs :
    ∀ᵐ z ∂twoChains, ∀ f : ∀ k, Slots (k+1) → Forecast (k+1), ∀ᵐ a : ℝ ∂volume,
      a ∈ Icc (0:ℝ) 1 → ∀ᶠ k in atTop,
        let n := k+1
        let x := draw n (chain a z)
        ∀ l, let q := f k l
             let u : ℝ := q.2.2.2
             let d := gain n q.2.2.1*(level x q.1-level x q.2.1)
             deadline (n+2) ≤ u → 2 ≤ d → ∀ t : ℝ, t*d ∈ Icc u (u+width (n+2)/8) →
              t ∉ visitSet (generator x) (budget (n+2)) (1/10) := by
  filter_upwards [gaussian_catalogue (I:=fun k => Forecast (k+1)) (fun k => request (k+1))]
    with z hz f
  filter_upwards [hz f] with a ha h₀
  filter_upwards [ha h₀] with k hk n x l q u d hd hgap t ht hf
  apply hk l
  rw [field_eq]
  change draw n (chain a z) ∈ event (pair q.1 q.2.1 (gain n q.2.2.1))
    (max (deadline (n+2)) u)
  rw [max_eq_right hd]
  unfold event
  simp only [pair_clock]
  exact ⟨hgap,t,ht,hf⟩

/-- The hidden angle need not be resampled as the chain grows.
For almost every value, all forecasts eventually miss every first
visit, with any origin chosen even after revealing the angle. -/
theorem gaussian_first :
    ∀ᵐ z ∂twoChains, ∀ u : ∀ k, Slots (k+1) → ℕ, ∀ᵐ a : ℝ ∂volume,
      a ∈ Icc (0:ℝ) 1 → ∀ᶠ k in atTop,
        let K := k+3
        let H := generator (draw (k+1) (chain a z))
        let W := circuitHamiltonianSpectralWidth H
        ∀ j, deadline K ≤ (u k j:ℝ) → ∀ s ≤ budget K, ∀ b : ℝ,
          firstCircuitVisit H s b * W ∉ Icc (u k j:ℝ) ((u k j:ℝ)+width K/8) := by
  choose i j he using endpoints
  obtain ⟨c,_,hc,_,hw⟩ := FirstAscent.gaussian_initial_clock
  obtain ⟨N,hN⟩ := exists_nat_gt (2/c)
  filter_upwards [gaussian_pairs,ae_chain hw] with z hz hw' u
  let f (k : ℕ) (l : Slots (k+1)) : Forecast (k+1) :=
    (i (k+1),j (k+1),1,u k l)
  filter_upwards [hz f,hw'] with a ha h h₀
  filter_upwards [ha h₀,(tendsto_add_atTop_nat 1).eventually h,eventually_ge_atTop N]
    with k hk hl hK K H W l hu s hs b ht
  have hW : 2 ≤ W := by
    apply le_trans _ hl.1
    have hn : 2/c ≤ (K:ℝ) := hN.le.trans (Nat.cast_le.mpr (by unfold K; omega))
    exact (div_le_iff₀' hc).mp hn
  have hg : gain (k+1) 1=1 := by
    rw [gain,Nat.cast_one,min_eq_left (one_le_pow₀ (by norm_num))]
  have hp := hk l
  have hpair := he (k+1) (draw (k+1) (chain a z))
  rw [pair_clock] at hpair
  simp only [f,hg,hpair] at hp
  apply hp hu hW _ ht
  obtain ⟨d,hd,C,hC,herr⟩ :=
    (PrecisionReturns.firstVisit_isLeast H b s (by norm_num : (0:ℝ)<1/10)).1.2
  exact ⟨d,hd,C,hC.trans hs,herr⟩

#print axioms gaussian_pairs
#print axioms gaussian_first

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
