import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.MedianClock
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.ProfileBudget
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.GaussianMaximumQuantiles

/-! # The physical upper median and the maximum on a single frozen chain -/

open Matrix Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open SharpOccupation CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
noncomputable section
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ

def medianBudget {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1)) (H : selfAdjoint (Reg K)) (g : ℝ) :=
  let s := upperMedian hK e (hermitianEigenbasisUnitary H.2.isHermitian)
  let l := s+s
  let b := unresolvedCount H.2.isHermitian.eigenvalues g*(35*2^K)+driftCost hK H (resolvingWindow g)
  localizedBudget K (b+(l+l)+b)

private theorem every_phase_median {K d : ℕ} (hK : 2≤K) (e : Bits K ≃ Fin (d+1))
    (H : selfAdjoint (Reg K)) (g : ℝ) (hg : 0<g) (z : Fin d → UnitAddCircle) :
    HasProjectiveCircuitApproximation K (1/10) (medianBudget hK e H g)
      (projectiveSpectralMatrix e (hermitianEigenbasisUnitary H.2.isHermitian) z) := by
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let E := H.2.isHermitian.eigenvalues
  obtain ⟨S,F,hS,ha,hsep⟩ := retuned_levels E hg
  let J := fromLevels V F
  let b := driftCost hK H (resolvingWindow g)
  have hsim (t : ℝ) (ht : |t|≤resolvingWindow g) :
      HasProjectiveCircuitApproximation K (1/100000) (S.card*(35*2^K)+b) (unitaryEvolution J.val t) :=
    retuned_date hK H S F ha t _ (driftCost_spec hK H _ t ht)
  have h := median_clock hK e V J F rfl hg hsep hsim z
  rw [hS] at h
  exact h

/-- The least circuit budget affordable on a strict majority of all
times controls every physical date. The occupation limit allows arbitrary
moving origins and every positive separation scale on the same draw. -/
theorem gaussian_physical_upper_median :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      let s := upperMedian hK e V
      IsLeast {j : ℕ | ∃ p : ℝ, 1/2<p ∧ ∀ a : ℝ → ℝ,
        Tendsto (fun T => visitFraction H j (1/10) (a T) (a T+T)) atTop (𝓝 p)} s ∧
      ∀ g > (0:ℝ), ∀ t : ℝ, HasProjectiveCircuitApproximation K (1/10)
        (medianBudget hK e H g) (unitaryEvolution H.val t) := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hocc k
  intro K H V e hK s
  constructor
  · refine ⟨⟨_,upperMedian_spec hK e V,fun a => hocc k s (1/10) a⟩,?_⟩
    intro j hj
    obtain ⟨p,hp,hj⟩ := hj
    by_contra! h
    have he := tendsto_nhds_unique (hj (fun _ => 0)) (hocc k j (1/10) (fun _ => 0))
    exact (upperMedian_min hK e V h).not_gt (hp.trans_eq he)
  · intro g hg t
    apply (physical_circuit_approximation_iff_spectral_capture e H _ _ t).mpr
    exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr (every_phase_median hK e H g hg _)

/-- The recurrent maximum itself obeys the bounds obtained from the
upper median and the actual resolving costs. -/
theorem gaussian_recurrent_maximum_median :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ g > (0:ℝ), m ≤ medianBudget hK e H g := by
  filter_upwards [gaussian_physical_upper_median,gaussian_pauli_prefix_maximum_and_occupation_quantiles] with ω hcost hmax
  filter_upwards [hmax] with k hk
  intro K H e hK
  obtain ⟨m,hlo,hm,_⟩ := hk (1/10) (by constructor <;> norm_num)
  refine ⟨m,hlo,hm,?_⟩
  obtain ⟨_,w,_,hw,hv⟩ := hm.2
  obtain ⟨t,_,ht⟩ := hv 0
  intro g hg
  obtain ⟨z,hz,C,hC,hfit⟩ := (hcost k).2 g hg t
  exact (ht t ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ z hz C hfit).trans hC

#print axioms gaussian_physical_upper_median
#print axioms gaussian_recurrent_maximum_median
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
