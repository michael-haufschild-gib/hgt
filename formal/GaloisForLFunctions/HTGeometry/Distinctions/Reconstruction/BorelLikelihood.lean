import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelDuality
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Likelihood ratios from rational prior overlap tests

For priors t in (0,1), adding t times the first law to both weighted
inputs changes the test into a comparison with t times the sum. Zero
defect transports an observed likelihood bound back to every measurable
subset of its source preimage. Rational bounds recover the full density
of the first law with respect to the sum, even for singular inputs.
-/

open scoped Classical ENNReal NNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open MarkedMeasure (omega omega_apply)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν ρ : Measure X} {f : X → Y}

/-- Rational thresholds interpreted as nonnegative weights. -/
def weight (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

/-- Zero total defect for every strictly positive rational prior on the two inputs. -/
def AllPriors (f : X → Y) (μ ν : Measure X) : Prop :=
  ∀ q : ℚ, 0 < weight q → weight q < 1 →
    omega f ((1 - weight q) • μ) (weight q • ν) univ = 0

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

omit [IsFiniteMeasure ν] in
theorem zero_defect_iff (h : Measurable f) :
    omega f μ ν univ = 0 ↔ capacity f μ ν = (μ ⊓ ν) univ := by
  rw [omega_apply h _ _ MeasurableSet.univ, Measure.map_apply h MeasurableSet.univ,
    preimage_univ, tsub_eq_zero_iff_le]
  have e := Measure.le_iff'.mp (base_le h μ ν) univ
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ] at e
  exact ⟨fun k => le_antisymm k e, fun k => k.le⟩

omit [IsFiniteMeasure ν] in
theorem zero_defect_map (h : Measurable f) (a : omega f μ ν univ = 0) :
    (μ ⊓ ν).map f = μ.map f ⊓ ν.map f := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  apply Measure.eq_of_le_of_measure_univ_eq (base_le h μ ν)
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ]
  exact ((zero_defect_iff h).mp a).symm

omit [IsFiniteMeasure ν] in
/-- Order on an observed region implies order on every piece of its preimage
when no common mass was gained. -/
theorem order_on_preimage (h : Measurable f) (a : omega f μ ν univ = 0)
    {C : Set Y} (m : MeasurableSet C) (e : (μ.map f).restrict C ≤ ν.map f) :
    μ.restrict (f ⁻¹' C) ≤ ν := by
  have k : (μ.map f ⊓ ν.map f) C = μ.map f C := by
    apply le_antisymm (Measure.le_iff'.mp inf_le_left _)
    rw [← Measure.restrict_apply_self (μ.map f) C]
    exact Measure.le_iff'.mp (le_inf Measure.restrict_le_self e) _
  rw [← zero_defect_map h a, Measure.map_apply h m, Measure.map_apply h m] at k
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have d : (μ ⊓ ν).restrict (f ⁻¹' C) = μ.restrict (f ⁻¹' C) := by
    apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_measure inf_le_left _)
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, k]
  rw [← d]
  exact Measure.restrict_le_self.trans inf_le_right

omit [IsFiniteMeasure ν] in
/-- A common additive term leaves the observed gain unchanged. -/
theorem add_common (h : Measurable f) (μ ν ρ : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ρ] : omega f (μ + ρ) (ν + ρ) = omega f μ ν := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have p := base_le h μ ν
  have a : omega f μ ν + (μ ⊓ ν).map f = μ.map f ⊓ ν.map f :=
    Measure.sub_add_cancel_of_le p
  rw [omega, Measure.map_add _ _ h, Measure.map_add _ _ h, ← common_add, ← common_add,
    Measure.map_add _ _ h, ← a, add_assoc, Measure.add_sub_cancel]

omit [IsFiniteMeasure ν] in
theorem change_prior (h : Measurable f) {t : ℝ≥0} (p : t ≤ 1) :
    omega f ((1 - t) • μ) (t • ν) = omega f μ (t • (μ + ν)) := by
  rw [← add_common h _ _ (t • μ), ← add_smul, tsub_add_cancel_of_le p, one_smul,
    add_comm (t • ν), smul_add]

private theorem restrict_derivative {s : Set X} (b : MeasurableSet s) {t : ℝ≥0}
    (e : μ.restrict s ≤ t • ρ) :
    ∀ᵐ x ∂ρ, x ∈ s → μ.rnDeriv ρ x ≤ (t : ℝ≥0∞) := by
  have a : (μ.restrict s).rnDeriv ρ ≤ᵐ[ρ] fun _ => (t : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro A _ _
    apply le_trans (Measure.setLIntegral_rnDeriv_le A)
    rw [setLIntegral_const]
    have p := Measure.le_iff'.mp e A
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at p
    exact p
  filter_upwards [a, Measure.rnDeriv_restrict μ ρ b] with x p d
  intro k
  rw [d, indicator_of_mem k] at p
  exact p

private theorem observed_bound (e : μ ≤ ρ) (t : ℝ≥0) :
    μ.restrict {x | μ.rnDeriv ρ x ≤ (t : ℝ≥0∞)} ≤ t • ρ := by
  apply Measure.le_iff.mpr
  intro A m
  rw [Measure.restrict_apply m, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le e)]
  apply le_trans (setLIntegral_mono (g := fun _ => (t : ℝ≥0∞))
    measurable_const (fun _ a => a.2))
  rw [setLIntegral_const]
  exact mul_le_mul_right (measure_mono inter_subset_left) _

theorem prior_bound (h : Measurable f) (a : AllPriors f μ ν) (q : ℚ)
    (l : 0 < weight q) (u : weight q < 1) :
    ∀ᵐ x ∂(μ + ν), (μ.map f).rnDeriv ((μ + ν).map f) (f x) ≤ (weight q : ℝ≥0∞) →
      μ.rnDeriv (μ + ν) x ≤ (weight q : ℝ≥0∞) := by
  have k := a q l u
  rw [change_prior h u.le] at k
  have m := measurableSet_le (Measure.measurable_rnDeriv (μ.map f) ((μ + ν).map f))
    (measurable_const (a := (weight q : ℝ≥0∞)))
  apply restrict_derivative (h m)
  apply order_on_preimage h k m
  rw [Measure.map_smul]
  exact observed_bound (Measure.map_mono (Measure.le_add_right le_rfl) h) _

/-- The source density with respect to the sum is bounded above by the
observed density. A strict inequality in the other direction would leave
a rational threshold between them. -/
theorem posterior_le (h : Measurable f) (a : AllPriors f μ ν) :
    μ.rnDeriv (μ + ν) ≤ᵐ[μ + ν] (μ.map f).rnDeriv ((μ + ν).map f) ∘ f := by
  have e (q : ℚ) : ∀ᵐ x ∂(μ + ν), 0 < weight q → weight q < 1 →
      (μ.map f).rnDeriv ((μ + ν).map f) (f x) ≤ (weight q : ℝ≥0∞) →
      μ.rnDeriv (μ + ν) x ≤ (weight q : ℝ≥0∞) := by
    by_cases k : 0 < weight q ∧ weight q < 1
    · exact (prior_bound h a q k.1 k.2).mono fun _ b _ _ => b
    exact Eventually.of_forall fun _ l u => (k ⟨l, u⟩).elim
  have w : μ.rnDeriv (μ + ν) ≤ᵐ[μ + ν] 1 := Measure.rnDeriv_le_one_of_le
    (Measure.le_add_right le_rfl)
  filter_upwards [ae_all_iff.mpr e, w] with x b c
  apply le_of_not_gt
  intro lt
  obtain ⟨q, _, l, u⟩ := ENNReal.lt_iff_exists_rat_btwn.mp lt
  have p : 0 < weight q := by
    apply ENNReal.coe_lt_coe.mp
    rw [ENNReal.coe_zero]
    exact lt_of_le_of_lt bot_le l
  have k : weight q < 1 := by
    apply ENNReal.coe_lt_coe.mp
    rw [ENNReal.coe_one]
    exact lt_of_lt_of_le u c
  exact (not_lt_of_ge (b q p k l.le)) u

/-- The missing factorization is derived from the scalar prior tests.
No absolute continuity between the two input laws is required. -/
theorem likelihood (h : Measurable f) (a : AllPriors f μ ν) :
    μ = (μ + ν).withDensity ((μ.map f).rnDeriv ((μ + ν).map f) ∘ f) := by
  have ac : μ ≪ μ + ν := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have p := withDensity_mono (posterior_le h a)
  rw [Measure.withDensity_rnDeriv_eq _ _ ac] at p
  apply Measure.eq_of_le_of_measure_univ_eq p
  have e := Measure.setLIntegral_rnDeriv (ac.map h) univ
  rw [Measure.restrict_univ, Measure.map_apply h MeasurableSet.univ, preimage_univ,
    lintegral_map (Measure.measurable_rnDeriv _ _) h] at e
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact e.symm

#print axioms order_on_preimage
#print axioms change_prior
#print axioms prior_bound
#print axioms posterior_le
#print axioms likelihood

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
