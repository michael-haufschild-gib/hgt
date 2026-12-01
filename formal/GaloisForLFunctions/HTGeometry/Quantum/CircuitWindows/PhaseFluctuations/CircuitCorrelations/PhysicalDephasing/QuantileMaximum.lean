import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.ProfileBudget
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.GaussianMaximumQuantiles

/-! # The actual circuit quantile and maximum of the frozen chain at one tenth -/

open Matrix Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open SharpOccupation
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The least budget observed for at least 99.999 percent of physical time
controls the uniform gate bound after charging the true simulation cost and
the optimal number of unresolved levels. Every positive resolving scale is valid. -/
theorem gaussian_quantile_maximum :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      let s := phaseQuantile hK e V
      IsLeast {j : ℕ | ∃ p : ℝ, 99999/100000≤p ∧ ∀ a : ℝ → ℝ,
        Tendsto (fun T => visitFraction H j (1/10) (a T) (a T+T)) atTop (𝓝 p)} s ∧
      ∀ g > (0:ℝ), ∀ t : ℝ, HasProjectiveCircuitApproximation K (1/10)
        (profileBudget hK e H g) (unitaryEvolution H.val t) := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hocc k
  intro K H V e hK s
  constructor
  · refine ⟨⟨_,phaseQuantile_spec hK e V,fun a => hocc k s (1/10) a⟩,?_⟩
    intro j hj
    obtain ⟨p,hp,hj⟩ := hj
    by_contra! h
    have he := tendsto_nhds_unique (hj (fun _ => 0)) (hocc k j (1/10) (fun _ => 0))
    exact (phaseQuantile_min hK e V h).not_ge (hp.trans_eq he)
  · intro g hg t
    apply (physical_circuit_approximation_iff_spectral_capture e H _ _ t).mpr
    exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr (every_phase_profile hK e H g hg _)

/-- The maximum attained on recurrent intervals obeys all the
separation-profile bounds simultaneously at the original physical tolerance. -/
theorem gaussian_recurrent_maximum_profile :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ g > (0:ℝ), m ≤ profileBudget hK e H g := by
  filter_upwards [gaussian_quantile_maximum,gaussian_pauli_prefix_maximum_and_occupation_quantiles] with ω hcost hmax
  filter_upwards [hmax] with k hk
  intro K H e hK
  obtain ⟨m,hlo,hm,_⟩ := hk (1/10) (by constructor <;> norm_num)
  refine ⟨m,hlo,hm,?_⟩
  obtain ⟨_,w,_,hw,hv⟩ := hm.2
  obtain ⟨t,_,ht⟩ := hv 0
  intro g hg
  obtain ⟨z,hz,C,hC,hfit⟩ := (hcost k).2 g hg t
  exact (ht t ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ z hz C hfit).trans hC

#print axioms gaussian_quantile_maximum
#print axioms gaussian_recurrent_maximum_profile
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
