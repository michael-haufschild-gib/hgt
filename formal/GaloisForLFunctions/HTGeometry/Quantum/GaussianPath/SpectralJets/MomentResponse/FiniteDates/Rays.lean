import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Occupation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.LateScalarProbability

/-! # Early snapshot bounds from a single well-separated spectral section

The good event is imposed on the observation, not on the starting
point of a Gaussian ray. If the ray meets the event, the same orbit
controls all its observations, with a rescaled time parameter. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open PrescribedTimes PrescribedTimes.ResonantDraws SharpOccupation
noncomputable section
open Dephasing.PairedFields

def cutoff (K : ℕ) := 2049*record K

def labels (n : ℕ) (x : PrefixIndex n → ℝ) : Coeff n :=
  fun l => x ((pathCoeffEquiv n).symm l)

def good (n : ℕ) : Set (PrefixIndex n → ℝ) :=
  labels n ⁻¹' (misses n)ᶜ

theorem good_measurable (n : ℕ) : MeasurableSet (good n) :=
  (misses_measurable n).compl.preimage (measurable_pi_lambda _ fun _ => measurable_pi_apply _)

theorem numbered_labels (n : ℕ) (x : PrefixIndex n → ℝ) :
    numberedGenerator n x = (generator (labels n x)).val := by
  change _ = pathHamiltonian (WithLp.toLp 2 (labels n x))
  rw [pathHamiltonian_eq_sum]
  rfl

private theorem long_enough {K : ℕ} {t a : ℝ} (ha : a ∈ Icc 1 edge)
    (ht : cutoff K ≤ t) : record K ≤ (edge-1)*(t/a) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha.1
  rw [←mul_div_assoc,le_div_iff₀ ha']
  calc
    _ ≤ record K*edge := mul_le_mul_of_nonneg_left ha.2 (by unfold record; positivity)
    _ = (edge-1)*cutoff K := by unfold edge cutoff; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr one_lt_edge.le)

private theorem rescaled_ray {n : ℕ} (o : (PrefixIndex n → ℝ) → ℝ)
    (hcov : ∀ a > (0:ℝ), ∀ x, a*o (a • x)=o x) {t : ℝ} (ht : cutoff (n+2) ≤ t)
    (x : PrefixIndex n → ℝ) {a : ℝ} (ha : a ∈ Icc 1 edge)
    (h : sparse (generator (labels n (a • x)))) :
    rayMass edge {y | pathGateDistance n (budget (n+2)) y (o y+t) ≤ 1/8} x ≤
      (edge-1)*(1/(2:ℝ)^(n+2+(n+2)/8)) := by
  let H := generator (labels n (a • x))
  let A := {v : ℝ | o (a • x)+v ∈ visitSet H (budget (n+2)) (1/8)}
  have ha' : 0 < a := zero_lt_one.trans_le ha.1
  have ht' : 0 < t/a := div_pos (lt_of_lt_of_le (by unfold cutoff record; positivity) ht) ha'
  have he : {v | pathGateDistance n (budget (n+2)) x (o x+v) ≤ 1/8} =
      (fun v : ℝ => v/a) ⁻¹' A := by
    ext v
    change _ ↔ HasProjectiveCircuitApproximation (n+2) (1/8) (budget (n+2))
      (unitaryEvolution H.val (o (a • x)+v/a))
    rw [hasProjectiveCircuitApproximation_iff_infDist,show H.val = _ from (numbered_labels n (a • x)).symm]
    change _ ↔ pathGateDistance n (budget (n+2)) (a • x) (o (a • x)+v/a) ≤ 1/8
    rw [distance_dilate,mul_add,hcov _ ha',mul_div_cancel₀ _ ha'.ne']
    rfl
  rw [rayMass_of_covariant_origin n _ o hcov,he,←preimage_comp]
  have hh : (fun v : ℝ => v/a) ∘ (fun u => u*t) = fun u => u*(t/a) := by
    funext u
    exact mul_div_assoc u t a
  rw [hh,dilation_interval_volume A 1 edge ht',one_mul,
    show edge*(t/a)=t/a+(edge-1)*(t/a) by ring,←div_eq_inv_mul,div_le_iff₀ ht']
  apply (h.shift le_rfl (by norm_num : (1/8:ℝ) ≤ 11/80) (o (a • x)) (t/a) _
    (long_enough ha ht)).trans_eq
  ring

/-- For a fixed delay, the probability of an affordable visit together
with a separated spectral section decays faster than 2^(-K). -/
theorem snapshot_price :
    ∀ᶠ n : ℕ in atTop, ∀ o : (PrefixIndex n → ℝ) → ℝ, Measurable o →
      (∀ a > (0:ℝ), ∀ x, a*o (a • x)=o x) → ∀ t : ℝ, cutoff (n+2) ≤ t →
      let K := n+2
      (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real
        (good n ∩ {y | pathGateDistance n (budget K) y (o y+t) ≤ 1/8}) ≤
          1/(2:ℝ)^(K+K/12) := by
  filter_upwards [(tendsto_add_atTop_nat 2).eventually sparse_of_section,
    eventually_ge_atTop 128] with n hn hn' o ho hcov t ht K
  have hm := (good_measurable n).inter (measurable_origin_event n (budget K) (1/8) t o ho)
  have hc : (Fintype.card (PrefixIndex n):ℝ) ≤ 12*(K:ℝ) := by
    rw [Fintype.card_congr (pathCoeffEquiv n)]
    exact field_count n
  apply le_trans (ray_price hm one_lt_edge
    (by positivity : 0 ≤ 1/(2:ℝ)^(K+K/8)) ?_)
  · apply le_trans (mul_le_mul_of_nonneg_right (jacobian_price hc) (by positivity))
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold K; omega)
  · intro x a ha hax
    have hs : sparse (generator (labels n (a • x))) := hn _ (not_not.mp hax.1)
    exact (measureReal_mono (preimage_mono inter_subset_right)).trans
      (rescaled_ray o hcov ht x ha hs)

#print axioms snapshot_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
