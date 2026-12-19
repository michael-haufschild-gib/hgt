import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MarkedMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A three-point detector of an omitted interval of priors

The observer merges points zero and one. The two laws give those points
posterior values a and b under their sum. With prior t there is positive
overlap gain precisely when t lies strictly between a and b.
-/

open scoped Classical ENNReal NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.ThreePoint

open MarkedMeasure (omega omega_apply)

theorem inf_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) (x : X) : (μ ⊓ ν) {x} = min (μ {x}) (ν {x}) := by
  apply le_antisymm
  · exact le_min (Measure.le_iff'.mp inf_le_left _) (Measure.le_iff'.mp inf_le_right _)
  rw [Measure.inf_apply (measurableSet_singleton _)]
  apply le_sInf
  rintro _ ⟨S, rfl⟩
  by_cases h : x ∈ S
  · rw [inter_singleton_of_mem h]
    exact (min_le_left _ _).trans le_self_add
  rw [inter_singleton_of_mem (show x ∈ Sᶜ from h)]
  exact (min_le_right _ _).trans le_add_self

def merge (x : Fin 3) : Bool := decide (x = 2)

theorem merge_measurable : Measurable merge := measurable_of_countable _

private theorem combine (μ : Measure (Fin 3)) :
    μ.map merge {false} = μ {0} + μ {1} := by
  have e : merge ⁻¹' {false} = {0} ∪ ({1} : Set (Fin 3)) := by
    ext x
    fin_cases x <;> simp [merge]
  rw [Measure.map_apply merge_measurable (measurableSet_singleton _), e,
    measure_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _)]

private theorem kept (μ : Measure (Fin 3)) : μ.map merge {true} = μ {2} := by
  have e : merge ⁻¹' {true} = ({2} : Set (Fin 3)) := by
    ext x
    fin_cases x <;> simp [merge]
  rw [Measure.map_apply merge_measurable (measurableSet_singleton _), e]

private theorem combine_real (μ : Measure (Fin 3)) [IsFiniteMeasure μ] :
    (μ.map merge).real {false} = μ.real {0} + μ.real {1} := by
  rw [measureReal_def, combine, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

private theorem min_real {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : X) :
    (μ ⊓ ν).real {x} = min (μ.real {x}) (ν.real {x}) := by
  rw [measureReal_def, inf_singleton, ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

private theorem aligned (x y z w : ℝ) :
    min (x + y) (z + w) ≤ min x z + min y w ↔
      (x ≤ z ∧ y ≤ w) ∨ (z ≤ x ∧ w ≤ y) := by
  rw [min_le_iff]
  constructor
  · rintro (e | e)
    · left
      exact ⟨by linarith only [e, min_le_right x z, min_le_left y w],
        by linarith only [e, min_le_left x z, min_le_right y w]⟩
    right
    exact ⟨by linarith only [e, min_le_left x z, min_le_right y w],
      by linarith only [e, min_le_right x z, min_le_left y w]⟩
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · exact Or.inl (by rw [min_eq_left a, min_eq_left b])
  exact Or.inr (by rw [min_eq_right a, min_eq_right b])

/-- Only the signs on the two merged points matter. -/
theorem merge_iff (μ ν : Measure (Fin 3)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    omega merge μ ν univ = 0 ↔
      (μ.real {0} ≤ ν.real {0} ∧ μ.real {1} ≤ ν.real {1}) ∨
      (ν.real {0} ≤ μ.real {0} ∧ ν.real {1} ≤ μ.real {1}) := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI : IsFiniteMeasure (μ.map merge ⊓ ν.map merge) :=
    isFiniteMeasure_of_le (μ.map merge) inf_le_left
  have e : (univ : Set Bool) = {false} ∪ {true} := by ext b; cases b <;> decide
  have z : omega merge μ ν {true} = 0 := by
    rw [omega_apply merge_measurable _ _ (measurableSet_singleton _), inf_singleton, kept, kept,
      kept, inf_singleton, tsub_self]
  rw [e, measure_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _), z,
    add_zero, omega_apply merge_measurable _ _ (measurableSet_singleton _), tsub_eq_zero_iff_le,
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change (μ.map merge ⊓ ν.map merge).real {false} ≤ ((μ ⊓ ν).map merge).real {false} ↔ _
  rw [min_real, combine_real, combine_real, combine_real, min_real, min_real, aligned]

/-- Probabilities with first two masses a/2 and b/2. -/
def law (a b : ℝ≥0) : Measure (Fin 3) :=
  (a / 2) • Measure.dirac 0 + (b / 2) • Measure.dirac 1 +
    (((1 - a) + (1 - b)) / 2) • Measure.dirac 2

variable {a b t : ℝ≥0}

instance finite (a b : ℝ≥0) : IsFiniteMeasure (law a b) := by
  unfold law
  infer_instance

theorem probability (ha : a ≤ 1) (hb : b ≤ 1) : IsProbabilityMeasure (law a b) := by
  constructor
  simp only [law, Measure.add_apply, Measure.smul_apply, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
  apply congrArg (fun v : ℝ≥0 => (v : ℝ≥0∞))
  apply NNReal.eq
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub ha, NNReal.coe_sub hb, NNReal.coe_one]
  norm_num
  ring

theorem zero_mass (a b : ℝ≥0) : (law a b).real {0} = (a : ℝ) / 2 := by
  simp [law, measureReal_def]

theorem one_mass (a b : ℝ≥0) : (law a b).real {1} = (b : ℝ) / 2 := by
  simp [law, measureReal_def]

private theorem compare (ha : a ≤ 1) (ht : t ≤ 1) :
    (↑(1 - t) * ((a : ℝ) / 2) ≤ ↑t * (↑(1 - a) / 2) ↔ a ≤ t) ∧
    (↑t * (↑(1 - a) / 2) ≤ ↑(1 - t) * ((a : ℝ) / 2) ↔ t ≤ a) := by
  rw [NNReal.coe_sub ht, NNReal.coe_sub ha, NNReal.coe_one,
    ← NNReal.coe_le_coe (r₁ := a) (r₂ := t), ← NNReal.coe_le_coe (r₁ := t) (r₂ := a)]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- This one fixed observer detects exactly the given open interval. -/
theorem silent (e : a < b) (hb : b ≤ 1) (ht : t ≤ 1) :
    omega merge ((1 - t) • law a b) (t • law (1 - a) (1 - b)) univ = 0 ↔
      ¬ (a < t ∧ t < b) := by
  rw [merge_iff]
  simp only [measureReal_nnreal_smul_apply, zero_mass, one_mass]
  rw [(compare (e.le.trans hb) ht).1, (compare hb ht).1,
    (compare (e.le.trans hb) ht).2, (compare hb ht).2]
  refine ⟨?_, fun n => ?_⟩
  · rintro (p | p) k
    · exact (not_lt_of_ge p.2) k.2
    exact (not_lt_of_ge p.1) k.1
  rcases le_or_gt t a with k | k
  · exact Or.inr ⟨k, k.trans e.le⟩
  exact Or.inl ⟨k.le, le_of_not_gt (fun u => n ⟨k, u⟩)⟩

theorem detects (e : a < b) (hb : b ≤ 1) (ht : t ≤ 1) :
    0 < omega merge ((1 - t) • law a b) (t • law (1 - a) (1 - b)) univ ↔
      a < t ∧ t < b := by
  rw [pos_iff_ne_zero, Ne, silent e hb ht, not_not]

#print axioms merge_iff
#print axioms probability
#print axioms silent
#print axioms detects

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.ThreePoint
