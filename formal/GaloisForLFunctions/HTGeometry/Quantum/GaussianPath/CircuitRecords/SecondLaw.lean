import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.RampCeiling.GaussianRamp
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.OrderedTransfers.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.PhysicalHorizon
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.MultiplexedPhases.UnitaryCompiler
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Original
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.FullRange.PhysicalRates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.TypicalCrossing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary

/-!
# The gate-count second law on finite records at one error

One draw of the Gaussian chain, one complexity measure: the fewest two-qubit gates C(t) fitting
e^{-itH} up to phase in operator norm at error 1/10, on the prefix of K sites, D = 2^K. Almost
surely, for all large K, the following hold together.

* Growth. C(t) ≤ K(t+1) exp(25 √(log(10K(t+1))) + 105) at every date t ≥ 0. On every fixed
  compact positive interval C(t) > (2 - η)K, and C(t) > τK from inverse size through
  K^{10/9}/(log K)^{19/9}.
* Plateau. C(t) ≤ 35D² at every date. On every record of length at least
  W = 2^{1100K³D}, from any origin, the time with C ≤ D/(32(K+1)) is at most a fraction 2^{-D}.
* Returns. For every budget s = o(D/K), the fraction of every record of length 2 · 2^{D^c} with
  C ≤ s lies in (l^D, b^D) for l < x < b, x = 2 arcsin(1/20)/π. In particular every such
  record contains a return to the identity. Outside a fraction 2^{-3D/16} of the origins of every
  long interval, the next cheap visit after the robust crossing is more than 2^{D/4} away.
  From the actual first crossing σ ≤ 2^{-D} W of the near-Hilbert budget, every budget is
  visited within 32^D W, and the wait at budgets below P - 2^{αK} lies in (2^{γK}, 2^{D^C}].

What remains open is the Kt floor through exponential dates, the onset σ ≤ exp(O(K)), and a
doubly exponential lower bound on the wait from σ itself.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
noncomputable section

/-- **The gate-count second law on finite records of one Gaussian chain, at error 1/10.**
Growth bounds, the exponential plateau on every long record, occupation of polynomial budgets
on every record with returns to the identity, typical excursion windows, and the returns from
the actual crossing. -/
theorem gaussian_gate_second_law :
    ∃ c C q : ℕ, ∃ τ A₀ δ : ℝ, 0 < τ ∧ 0 < A₀ ∧ 0 < δ ∧
    ∀ γ α : ℝ, 0 ≤ γ → γ < α → α < 1 →
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ A T η : ℝ, 0 < A → 0 < η →
    ∀ s : ℕ → ℕ, SharpOccupation.subcriticalBudget s →
    ∀ l b : ℝ, 0 < l → l < SharpOccupation.physicalArc (1/10) →
      SharpOccupation.physicalArc (1/10) < b →
    ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.prefixCrossing k ω
      let L := ⌊(2:ℝ)^(α*(K:ℝ))⌋₊
      let W := SpectralJets.PrunedSpectrum.window K
      (∀ t : ℝ, 0 ≤ t → HasProjectiveCircuitApproximation K (1/10)
          ⌊(K:ℝ)*(t+1)*Real.exp (25*√(Real.log ((K:ℝ)*(t+1)/(1/10)))+105)⌋₊
          (unitaryEvolution H.val t)) ∧
      (∀ t ∈ Icc A T, ∀ r : ℕ,
        HasProjectiveCircuitApproximation K (1/10) r (unitaryEvolution H.val t) →
          (2-η)*(K:ℝ) < r) ∧
      (∀ t : ℝ, A₀ ≤ (K:ℝ)*|t| → |t| ≤ δ*BlockDilations.AdaptiveCuts.aggregateSeamHorizon K →
        ∀ r : ℕ, HasProjectiveCircuitApproximation K (1/10) r (unitaryEvolution H.val t) →
          τ*(K:ℝ) < r) ∧
      (∀ t : ℝ, HasProjectiveCircuitApproximation K (1/10) (35*D^2) (unitaryEvolution H.val t)) ∧
      (∀ u T' : ℝ, W ≤ T' →
        volume.real (SharpOccupation.visitSet H (D/(32*(K+1))) (1/10) ∩ Icc u (u+T')) ≤
          (1/2:ℝ)^D*T') ∧
      (∀ j ≤ s K, ∀ a T' : ℝ, 2*(2:ℝ)^(D^c) ≤ T' →
        l^D < SharpOccupation.visitFraction H j (1/10) a (a+T') ∧
          SharpOccupation.visitFraction H j (1/10) a (a+T') < b^D) ∧
      (∀ a T' : ℝ, 0 ≤ T' →
        (2:ℝ)^(3*D/16) * volume.real ({u | ¬ ReturnExcursions.IsExcursionWindow H P u
          ((2:ℝ)^(D/4)) ((2:ℝ)^(D^q))} ∩ Icc a (a+T')) ≤ T'+(2:ℝ)^(D^q)) ∧
      σ ≤ (1/2:ℝ)^D*W ∧
      (∀ r : ℕ, PrecisionReturns.firstVisit H σ r (1/10) ≤ (32:ℝ)^D*W) ∧
      L ≤ P ∧ ∀ r ≤ P - L,
        PrecisionReturns.firstVisit H σ r (1/10) - σ ∈ Ioc ((2:ℝ)^(γ*(K:ℝ))) ((2:ℝ)^(D^C)) := by
  obtain ⟨c, hrates⟩ := SharpOccupation.FiniteRecords.gaussian_finite_physical_rates_full
  obtain ⟨q, hexc⟩ := ReturnExcursions.gaussian_first_crossing_excursion_occupation
  obtain ⟨C, -, -, -, -, -, hwait, -⟩ := SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.gaussian_original_crossing_precision_and_corridor_wait
  obtain ⟨τ, hτ, A₀, hA₀, δ, hδ, hagg⟩ := BlockDilations.AdaptiveCuts.gaussian_aggregate_gate_floor
  refine ⟨c, C, q, τ, A₀, δ, hτ, hA₀, hδ, fun γ α hγ hγα hα => ?_⟩
  filter_upwards [hrates, hexc, hwait hγ hγα hα, hagg, RampCeiling.gaussian_ramp_ceiling,
    OrderedTransfers.gaussian_gate_floor, SpectralJets.PrunedSpectrum.gaussian_early_occupation,
    SpectralJets.PrunedSpectrum.gaussian_original_deadline] with ω hr he hw ha hc hf ho hd
  intro A T η hA hη s hs l b hl hlx hxb
  have h110 : (1/10:ℝ) ∈ Ioo (0:ℝ) 2 := ⟨by norm_num, by norm_num⟩
  filter_upwards [hr s hs (1/10) h110 l b hl hlx hxb, he, hw,
    (tendsto_add_atTop_nat 1).eventually ha, (tendsto_add_atTop_nat 1).eventually hc,
    (tendsto_add_atTop_nat 1).eventually (hf A T η (1/10) hA hη (by norm_num)), ho, hd]
    with k hrk hek hwk hak hck hfk hok hdk
  intro K D H P σ L W
  have hKc : ((k+1:ℕ):ℝ)+2 = ((k+3:ℕ):ℝ) := by push_cast; ring
  refine ⟨fun t ht => ?_, fun t ht r hr => hfk t ht r hr, fun t h1 h2 r hr => ?_, fun t => ?_,
    fun u T' hT' => hok _ le_rfl (1/10) (by norm_num) u T' hT',
    fun j hj a T' hT' => (hrk j hj a).1 T' hT', fun a T' hT' => ?_, hdk.2.1,
    fun r => (hdk.2.2.2.2 r).1, hwk⟩
  · have h := hck t ht (1/10) (by norm_num) (by norm_num)
    rw [hKc] at h
    exact h
  · exact hak t h1 h2 r (RampCeiling.approx_mono hr (by norm_num) le_rfl)
  · obtain ⟨z, hz, W', hW', heq⟩ := DiagonalSynthesis.MultiplexedPhases.quadratic_unitary_gate_cap
      (n := K) (by omega) ⟨unitaryEvolution H.val t, unitaryEvolution_mem_unitary H.2 t⟩
    refine ⟨z, hz, W', hW', ?_⟩
    have heq' : unitaryEvolution H.val t = z • (W'.eval : SharpOccupation.Register K) := heq
    rw [heq', sub_self, norm_zero]
    norm_num
  · have hc16 : 16*(D/4+3*D/16) ≤ 7*D := by omega
    exact hek.1 (D/4) (3*D/16) hc16 a T' hT'

#print axioms gaussian_gate_second_law

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
