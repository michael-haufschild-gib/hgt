import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.PositiveBand
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.OriginalWait

/-! # Unit-deadline energy moments of the original fixed-error first return -/

open MeasureTheory Set Real Filter Topology
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
open ShortWindows
open private prefix_dimension from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.OriginalWait
noncomputable section

private theorem prefix_bounds (k : ℕ) (A : Set (PrefixIndex (k+1) → ℝ)) (hA : MeasurableSet A)
    {T : ℝ} (hT : 2≤T) :
    let m := Fintype.card (ChainLabel (k+3))
    0≤band A T ∧ pathPauliDisorderLaw.real {ω | T • prefixPoint k ω∈A}-band A T ∈
      Icc 0 ((3/4:ℝ)^m+(20/21:ℝ)^m) := by
  intro m
  let B := (fun x : PrefixIndex (k+1) → ℝ => T • x) ⁻¹' A
  have hm : MeasurableSet B := hA.preimage (measurable_id.const_smul T)
  rw [show pathPauliDisorderLaw.real {ω | T • prefixPoint k ω∈A}=(law (PrefixIndex (k+1))).real B from
    (gaussian_pauli_prefix_coordinates_law (k+1)).measureReal_preimage hm.nullMeasurableSet]
  simpa only [PrefixIndex,Fintype.card_fin] using band_bounds A hA hT

/-- Positive energy moments on draws whose first elapsed wait at error `1/10` is at most one. -/
def firstWaitEnergyBand (k s : ℕ) (T : ℝ) : ℝ :=
  let P := nearHilbertContinuousCircuitBudget (k+3)
  band {x | crossingWait (k+1) P s x≤1} T

/-- Positive unit-deadline energy moments bound the late first-wait CDF at every gate budget. -/
theorem gaussian_first_wait_energy_band (k s : ℕ) {T : ℝ} (hT : 2≤T) :
    let m := Fintype.card (ChainLabel (k+3))
    0≤firstWaitEnergyBand k s T ∧
      firstWaitCDF k s T-firstWaitEnergyBand k s T∈Icc 0 ((3/4:ℝ)^m+(20/21:ℝ)^m) := by
  intro m
  let P := nearHilbertContinuousCircuitBudget (k+3)
  let F := crossingWait (k+1) P s
  let A := {x | F x≤1}
  have ht : 0<T := by linarith only [hT]
  have hA : MeasurableSet A := measurableSet_le (measurable_crossingWait ..) measurable_const
  have he (x : PrefixIndex (k+1) → ℝ) : T • x∈A ↔ F x≤T := by
    have hom : T*F (T • x)=F x := smul_crossingWait (k+1) P s ht x
    change F (T • x)≤1 ↔ F x≤T
    rw [←hom]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ ht (b:=F (T • x)) (c:=(1:ℝ))).symm
  change 0≤band A T ∧ pathPauliDisorderLaw.real {ω | F (prefixPoint k ω)≤T}-band A T∈
    Icc 0 ((3/4:ℝ)^m+(20/21:ℝ)^m)
  simpa only [he,m] using prefix_bounds k A hA hT

/-- At the doubly exponential physical deadline, the absolute error is summable
on the sequence of prefixes, uniformly in the choice of circuit budgets. -/
theorem gaussian_double_exponential_energy_error (s : ℕ → ℕ) :
    let T (k : ℕ) : ℝ := 2^(2^(k+3):ℕ)
    Summable (fun k => |firstWaitCDF k (s k) (T k)-firstWaitEnergyBand k (s k) (T k)|) := by
  intro T
  have hgeom (b : ℝ) (hb : b∈Ioo (0:ℝ) 1) := summable_geometric_of_lt_one hb.1.le hb.2
  apply ((hgeom (3/4) (by constructor <;> norm_num)).add
    (hgeom (20/21) (by constructor <;> norm_num))).of_norm_bounded_eventually_nat
  filter_upwards with k
  have ht : 2≤T k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
      (show 1≤2^(k+3) from Nat.two_pow_pos _)
  have h := (gaussian_first_wait_energy_band k (s k) ht).2
  rw [Real.norm_of_nonneg (abs_nonneg _),abs_of_nonneg h.1]
  exact h.2.trans (add_le_add (pow_le_pow_of_le_one (by norm_num) (by norm_num) (prefix_dimension k))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (prefix_dimension k)))

#print axioms gaussian_first_wait_energy_band
#print axioms gaussian_double_exponential_energy_error
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
