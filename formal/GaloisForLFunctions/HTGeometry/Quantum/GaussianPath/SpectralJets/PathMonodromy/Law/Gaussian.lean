import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Submersion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Differential
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Ratios
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Longitudinal

/-! # Joint densities of sorted Gaussian energy readings and winding frequencies -/

open MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets.IsospectralFrames

variable {k r : ℕ}

/-- Fixed real linear readings of the sorted spectrum of a prefix. -/
def observables (k : ℕ) (c : Fin r → Fin (2^(k+3)) → ℝ) (ω : PathPauliDisorder) :=
  readings (chainPauliFin_isHermitian (k+3)) c (sample k ω)

theorem prefix_density (k : ℕ) :
    Measure.QuasiMeasurePreserving (sample k) pathPauliDisorderLaw volume := by
  have h := gaussian_pauli_prefix_coordinates_law (k+1)
  refine ⟨h.measurable,h.quasiMeasurePreserving.absolutelyContinuous.trans ?_⟩
  exact productGaussian_absolutelyContinuous _ one_ne_zero _

theorem measurable_observables (k : ℕ) (c : Fin r → Fin (2^(k+3)) → ℝ) :
    Measurable (observables k c) :=
  (continuous_readings _ c).measurable.comp (prefix_density k).measurable

/-- For K≥3 every fixed collection of at most 2K−1 real readings
independent modulo the trace has a joint Lebesgue density. -/
theorem gaussian_observables (hr : r ≤ 2*(k+3)-1)
    {c : Fin r → Fin (2^(k+3)) → ℝ} (hc : independentModConstants c) :
    pathPauliDisorderLaw.map (observables k c) ≪ volume := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Longitudinal (k+1)) := by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨x,hx,hf⟩ := field_rank_witness a a.injective
  have h := gaussian_pairing k (fieldWords (k+1) a) c hc x hx hf
  refine law_of_submersion (prefix_density k)
    (continuous_readings (chainPauliFin_isHermitian (k+3)) c).measurable
    (directions (field (k+1) ∘ a)) ?_
  filter_upwards [simple_prefix,h] with ω hs hω
  exact submersion_readings _ (hs k) _ c (hω 1)

/-- The pivot and at most 2K−2 independent readings in its units have
a joint density, even though they use the same random denominator. -/
theorem gaussian_clocks (hr : r ≤ 2*(k+3)-2)
    {c : Fin (r+1) → Fin (2^(k+3)) → ℝ} (hc : independentModConstants c) :
    pathPauliDisorderLaw.map (fun ω => (observables k c ω 0, ratios (observables k c ω))) ≪ volume ∧
    pathPauliDisorderLaw.map (fun ω => ratios (observables k c ω)) ≪ volume := by
  have h := gaussian_observables (by omega) hc
  have hm := measurable_observables k c
  have hq : Measurable (ratios (r := r)) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).div (measurable_pi_apply 0)
  have h₁ := joint_ratios_ac h
  have h₂ := ratios_ac h
  rw [Measure.map_map ((measurable_pi_apply 0).prodMk hq) hm] at h₁
  rw [Measure.map_map hq hm] at h₂
  exact ⟨h₁,h₂⟩

#print axioms gaussian_observables
#print axioms gaussian_clocks
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
