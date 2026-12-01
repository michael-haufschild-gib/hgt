import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.FormFactor.PhysicalTrace
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.GaussianMedian

/-! # A two-date trace measurement and the physical median bound the maximum -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Interval
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- Triangular time average of the squared physical trace minus its
diagonal contribution, in units of one unordered close-pair charge. -/
def traceRepairCount {K : ℕ} (H : selfAdjoint (Reg K)) (T : ℝ) :=
  ⌊(18/25)*((∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    ((‖(unitaryEvolution H.val (2*T*(v-u))).trace‖^2:ℝ):ℂ)).re-(2:ℝ)^K)⌋₊

/-- Only the physical median and the ordinary trace at time differences
of size at most twice T enter the bound, simultaneously at every T. -/
theorem gaussian_maximum_from_median_and_trace :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      let s := upperMedian hK e V
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ T > (0:ℝ), let b := traceRepairCount H T*(35*2^K)+windowGateBound K (resolvingWindow T⁻¹)
          m ≤ localizedBudget K (b+((s+s)+(s+s))+b) := by
  filter_upwards [gaussian_maximum_from_median_and_spacing] with ω hx
  filter_upwards [hx] with k hk
  intro K H V e hK s
  obtain ⟨m,hlo,hm,hcost⟩ := hk
  refine ⟨m,hlo,hm,?_⟩
  intro T hT b
  have hr : unresolvedCount H.2.isHermitian.eigenvalues T⁻¹≤traceRepairCount H T := by
    apply Nat.le_floor
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
      unresolved_from_physical_trace H hT
  apply (hcost T⁻¹ (inv_pos.mpr hT)).trans
  have hmono (x y : ℕ) (h : x≤y) : localizedBudget K x≤localizedBudget K y := by
    dsimp only [localizedBudget]
    gcongr
  apply hmono
  have hprice := Nat.add_le_add_right (Nat.mul_le_mul_right (35*2^K) hr)
    (windowGateBound K (resolvingWindow T⁻¹))
  exact Nat.add_le_add (Nat.add_le_add_right hprice ((s+s)+(s+s))) hprice

#print axioms gaussian_maximum_from_median_and_trace
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
