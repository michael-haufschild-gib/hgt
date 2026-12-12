import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Separation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Tubes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.FiniteDates.Entropy

/-! # Early finite records with exponentially sparse low-cost visits -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open SharpOccupation
noncomputable section

/-- A translated record, with slack in the simulation error. -/
def sparse {K : ℕ} (H : selfAdjoint (Register K)) : Prop :=
  ∀ s ≤ budget K, ∀ ε ≤ (11/80:ℝ), ∀ u T : ℝ, record K ≤ T →
    volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ 1/(2:ℝ)^(K+K/8)*T

theorem sparse_of_section :
    ∀ᶠ K : ℕ in atTop, ∀ H : selfAdjoint (Register K),
      rich K H.2.isHermitian.eigenvalues (scale K^19) → sparse H := by
  obtain ⟨F,_,hf⟩ := scalar_net
  filter_upwards [eventually_ge_atTop (128*(F.card+1))] with K hK
  intro H h s hs ε hε u T hT
  have hp : 0 < K := by omega
  have ht : 0 < T := lt_of_lt_of_le (by unfold record; positivity) hT
  exact (tube_duration H (by omega) h F hf s hε u T hT).trans
    (mul_le_mul_of_nonneg_right (entropy_price hK hs) ht.le)

/-- The same realization, simultaneously for every interval of length
at least K^(160 K), every smaller budget and every tighter tolerance. -/
theorem gaussian_sparse :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      sparse (K:=k+3) ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩ := by
  filter_upwards [gaussian_section] with ω hw
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually sparse_of_section] with k hk hs
  exact hs _ hk

theorem sparse.shift {K : ℕ} {H : selfAdjoint (Register K)} (h : sparse H)
    {s : ℕ} (hs : s ≤ budget K) {ε : ℝ} (he : ε ≤ 11/80) (o u T : ℝ) (ht : record K ≤ T) :
    volume.real ({v | o+v ∈ visitSet H s ε} ∩ Icc u (u+T)) ≤
      1/(2:ℝ)^(K+K/8)*T := by
  let A := visitSet H s ε ∩ Icc (o+u) (o+u+T)
  have hsub : {v | o+v ∈ visitSet H s ε} ∩ Icc u (u+T) ⊆ (fun t => o+t) ⁻¹' A := by
    rintro t ⟨hv,hl,hr⟩
    exact ⟨hv,add_le_add_right hl o,by rw [add_assoc]; exact add_le_add_right hr o⟩
  have hp := measurePreserving_add_left (volume : Measure ℝ) o
  have hm := Measure.le_map_apply (μ:=volume) hp.measurable.aemeasurable A
  rw [hp.map_eq] at hm
  have hf : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  apply le_trans _ (h s hs ε he (o+u) T ht)
  exact ENNReal.toReal_mono hf ((measure_mono hsub).trans hm)

#print axioms gaussian_sparse
#print axioms sparse.shift
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
