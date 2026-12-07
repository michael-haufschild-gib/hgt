import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.BudgetIntervals.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.PrefixProbability

/-! # Early physical returns force nearly equal first waits across many gate budgets -/

open Set MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
open PrescribedTimes PrescribedTimes.ShortWindows
noncomputable section

open Classical in
private theorem repeated_event_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (E : Set X) (hE : MeasurableSet E) (F : ℕ → Set X)
    (hF : ∀ i, MeasurableSet (F i)) (q b : ℕ)
    (h : ∀ x ∈ E, b ≤ ((range q).filter fun i => x ∈ F i).card) :
    (b:ℝ)*μ.real E ≤ ∑ i ∈ range q, μ.real (F i) := by
  classical
  let Y (i : ℕ) := (F i).indicator (1 : X → ℝ)
  let Z := E.indicator (1 : X → ℝ)
  have hY (i : ℕ) : Integrable (Y i) μ := (integrable_const 1).indicator (hF i)
  have hZ : Integrable Z μ := (integrable_const 1).indicator hE
  have hcount (x : X) : (∑ i ∈ range q, Y i x)=(((range q).filter fun i => x ∈ F i).card:ℝ) := by
    simp only [Y,indicator_apply,Pi.one_apply,Finset.sum_boole]
  have hpoint (x : X) : (b:ℝ)*Z x ≤ ∑ i ∈ range q, Y i x := by
    rw [hcount]
    by_cases hx : x ∈ E
    · simp only [Z,indicator_of_mem hx,Pi.one_apply,mul_one]
      exact_mod_cast h x hx
    · simp only [Z,indicator_of_notMem hx,mul_zero,Nat.cast_nonneg]
  have hh := integral_mono (hZ.const_mul (b:ℝ)) (integrable_finsetSum _ fun i _ => hY i) hpoint
  change (∫ x, (b:ℝ)*Z x ∂μ) ≤ ∫ x, ∑ i ∈ range q, Y i x ∂μ at hh
  rw [integral_const_mul,show (∫ x, Z x ∂μ)=μ.real E from integral_indicator_one hE,
    integral_finsetSum _ (fun i _ => hY i)] at hh
  have hI (i : ℕ) : (∫ x, Y i x ∂μ)=μ.real (F i) := integral_indicator_one (hF i)
  simpa only [hI] using hh

/-- Gate increment used for the doubly exponential first-return deadline. -/
def blockGates (K : ℕ) := 2^(K/5)

/-- In the original chain, the probability of a first visit by 2^M is
bounded by the aggregate probability of short relative gains when M gates
are added. All budgets are tested from the very same first crossing. -/
theorem gaussian_early_return_budget_intervals (k s : ℕ) :
    let K := k+3
    let m := blockGates K
    let P := nearHilbertContinuousCircuitBudget K
    let Δ (ω : PathPauliDisorder) := crossingWait (k+1) P s (prefixPoint k ω)
    let w (ω : PathPauliDisorder) := waitAt (k+1) P s m (prefixPoint k ω)
    ((m^3-m^2:ℕ):ℝ)*pathPauliDisorderLaw.real {ω | Δ ω ≤ (2:ℝ)^m} ≤
      ∑ i ∈ range (m^3), pathPauliDisorderLaw.real {ω | w ω i < (1+1/(m:ℝ))*w ω (i+1)} := by
  classical
  intro K m P Δ w
  let r := 1+1/(m:ℝ)
  have hm : 0 < m := by dsimp only [m,blockGates]; positivity
  have hx := (gaussian_pauli_prefix_coordinates_law (k+1)).measurable
  have hΔ : Measurable Δ := (measurable_crossingWait (k+1) P s).comp hx
  have hw (i : ℕ) : Measurable (fun ω => w ω i) :=
    measurable_const.max ((measurable_crossingWait (k+1) P (s+i*m)).comp hx)
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  apply repeated_event_mass pathPauliDisorderLaw _ (measurableSet_le hΔ measurable_const)
    (fun i => {ω | w ω i < r*w ω (i+1)}) (fun i => measurableSet_lt (hw i) ((hw (i+1)).const_mul r))
  intro ω h
  have hc := early_first_wait_few_advances (k+1) P s m hm (prefixPoint k ω) h
  have he := Finset.card_filter_add_card_filter_not (s:=range (m^3))
    (fun i => r*w ω (i+1) ≤ w ω i)
  simp only [not_le,card_range] at he
  change ((range (m^3)).filter fun i => r*w ω (i+1) ≤ w ω i).card ≤ m^2 at hc
  change m^3-m^2 ≤ ((range (m^3)).filter fun i => w ω i < r*w ω (i+1)).card
  omega

#print axioms gaussian_early_return_budget_intervals
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
