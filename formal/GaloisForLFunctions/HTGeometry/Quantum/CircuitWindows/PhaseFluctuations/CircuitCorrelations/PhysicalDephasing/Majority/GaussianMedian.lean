import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.PhysicalMedian
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GaussianProfile

/-! # An observed median and the energy spacings bound the plateau maximum -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open private volume_bits_exist from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GaussianProfile
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- At every resolving scale the physical upper median bounds the
recurrent maximum after charging the explicit local simulation and
the minimum number of unresolved energies. -/
theorem gaussian_maximum_from_median_and_spacing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      let s := upperMedian hK e V
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ g > (0:ℝ), let r := unresolvedCount H.2.isHermitian.eigenvalues g
          let b := r*(35*2^K)+windowGateBound K (resolvingWindow g)
          m ≤ localizedBudget K (b+((s+s)+(s+s))+b) := by
  classical
  filter_upwards [gaussian_recurrent_maximum_median,LocalPatches.gaussian_binary_precision_compiler] with ω hmax hsim
  filter_upwards [hmax,(tendsto_add_atTop_nat 1).eventually hsim] with k hk hs
  intro K H V e hK s
  obtain ⟨m,hlo,hm,hbudget⟩ := hk
  refine ⟨m,hlo,hm,?_⟩
  intro g hg r b
  let T := resolvingWindow g
  let d := volumeBits K T
  obtain ⟨hKd,hvol⟩ := Nat.find_spec (volume_bits_exist K T)
  have hb : driftCost hK H T ≤ windowGateBound K T := by
    unfold driftCost
    apply Nat.find_min'
    intro t ht
    have hsize : (K:ℝ)*(1+|t|)≤K*(1+T) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Nat.cast_nonneg K)
    have hv := (mul_le_mul_of_nonneg_left hsize (show 0≤(2:ℝ)^17 by positivity)).trans hvol
    obtain ⟨j,hf,hj⟩ := hs t 17 d hKd hv
    apply LocalPatches.approx_enlarge hf (by norm_num)
    exact Nat.le_floor (hj.trans (mul_le_mul_of_nonneg_right hsize (by positivity)))
  apply (hbudget g hg).trans
  have hmono (x y : ℕ) (h : x≤y) : localizedBudget K x≤localizedBudget K y := by
    dsimp only [localizedBudget]
    gcongr
  apply hmono
  have hprice := Nat.add_le_add_left hb (r*(35*2^K))
  exact Nat.add_le_add (Nat.add_le_add_right hprice ((s+s)+(s+s))) hprice

#print axioms gaussian_maximum_from_median_and_spacing
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
