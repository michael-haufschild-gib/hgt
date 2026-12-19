import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorFibres

/-!
# The quantitative cost of a pairwise merger

A merger of two atoms supplies a triangular lower bound on the gain as
a function of the prior. A map merging only this pair attains the bound
where it is positive. The height is the posterior gap divided by the sum
of the reciprocals of the pooled masses.
-/

open scoped Classical ENNReal NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorPair

open PriorFibres
open ThreePoint (inf_singleton)
open MarkedMeasure (omega omega_apply)

variable {X Y : Type*} {x y : X}

def joinPair (x y z : X) := if z = y then x else z

theorem joined {x y a b : X} (e : joinPair x y a = joinPair x y b) :
    a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases p : a = y
  · by_cases q : b = y
    · exact Or.inl (p.trans q.symm)
    rw [joinPair, joinPair, if_pos p, if_neg q] at e
    exact Or.inr (Or.inr ⟨p, e.symm⟩)
  by_cases q : b = y
  · rw [joinPair, joinPair, if_neg p, if_pos q] at e
    exact Or.inr (Or.inl ⟨e, q⟩)
  rw [joinPair, joinPair, if_neg p, if_neg q] at e
  exact Or.inl e

variable [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
  {f : X → Y} {t : ℝ≥0}

def mass (μ ν : Measure X) (x : X) : ℝ := μ.real {x} + ν.real {x}

def peak (μ ν : Measure X) (x y : X) : ℝ :=
  ((posterior μ ν y : ℝ) - posterior μ ν x) / ((mass μ ν x)⁻¹ + (mass μ ν y)⁻¹)

def gain (f : X → Y) (μ ν : Measure X) (t : ℝ≥0) : ℝ :=
  (omega f ((1 - t) • μ) (t • ν)).real univ

theorem peak_pos (p : Active μ ν x) (q : Active μ ν y)
    (e : posterior μ ν x < posterior μ ν y) : 0 < peak μ ν x y :=
  div_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr e))
    (add_pos (inv_pos.mpr p) (inv_pos.mpr q))

theorem le_peak {r : ℝ} (p : Active μ ν x) (q : Active μ ν y) :
    r ≤ peak μ ν x y ↔
      (posterior μ ν x : ℝ) + r / mass μ ν x ≤ (posterior μ ν y : ℝ) - r / mass μ ν y := by
  have a : 0 < mass μ ν x := p
  have b : 0 < mass μ ν y := q
  rw [peak, le_div_iff₀ (add_pos (inv_pos.mpr a) (inv_pos.mpr b)),
    div_eq_mul_inv, div_eq_mul_inv]
  constructor <;> intro k <;> linarith only [k]

private theorem balance (p : Active μ ν x) (u : t ≤ 1) :
    ((1 - t) • μ).real {x} - (t • ν).real {x} =
      ((posterior μ ν x : ℝ) - t) * mass μ ν x := by
  rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, NNReal.coe_sub u,
    NNReal.coe_one, posterior, Real.coe_toNNReal _ (div_nonneg measureReal_nonneg p.le),
    mass, sub_mul (_ / _) (t : ℝ), div_mul_cancel₀ _ p.ne']
  ring

variable [Countable X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [Countable X] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [IsFiniteMeasure ν] in
private theorem finite_defect (f : X → Y) : IsFiniteMeasure (omega f μ ν) :=
  isFiniteMeasure_of_le (μ.map f) (Measure.sub_le.trans inf_le_left)

private theorem one (f : X → Y) (z : Y) :
    (omega f μ ν).real {z} = min (μ.real (f ⁻¹' {z})) (ν.real (f ⁻¹' {z})) -
      (μ ⊓ ν).real (f ⁻¹' {z}) := by
  have h := measurable_of_countable f
  have m := measurableSet_singleton z
  have k : (μ ⊓ ν).map f ≤ μ.map f ⊓ ν.map f :=
    le_inf (Measure.map_mono inf_le_left h) (Measure.map_mono inf_le_right h)
  letI : IsFiniteMeasure (μ.map f ⊓ ν.map f) :=
    isFiniteMeasure_of_le (μ.map f) inf_le_left
  rw [measureReal_def, omega_apply h _ _ m,
    ENNReal.toReal_sub_of_le (Measure.le_iff'.mp k _) (measure_ne_top _ _),
    inf_singleton, ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.map_apply h m, Measure.map_apply h m, Measure.map_apply h m]
  rfl

omit [Countable X] in
private theorem residual {A : Set X} (h : MeasurableSet A) (p : x ∈ A) :
    μ.real {x} - ν.real {x} ≤ μ.real A - (μ ⊓ ν).real A := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI : IsFiniteMeasure (μ - (μ ⊓ ν)) := isFiniteMeasure_of_le μ Measure.sub_le
  have e := measureReal_mono (μ := μ - (μ ⊓ ν)) (singleton_subset_iff.mpr p)
  have k : μ ⊓ ν ≤ μ := inf_le_left
  rw [measureReal_def, measureReal_def, Measure.sub_apply (measurableSet_singleton _) k,
    Measure.sub_apply h k, ENNReal.toReal_sub_of_le (Measure.le_iff'.mp k _) (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (Measure.le_iff'.mp k _) (measure_ne_top _ _)] at e
  exact (sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top ν _)
    (Measure.le_iff'.mp inf_le_right _)) _).trans e

private theorem lower_raw (e : f x = f y) :
    min (ν.real {x} - μ.real {x}) (μ.real {y} - ν.real {y}) ≤ (omega f μ ν).real univ := by
  letI := finite_defect (μ := μ) (ν := ν) f
  apply le_trans _ (measureReal_mono (μ := omega f μ ν) (subset_univ {f y}))
  rw [one, ← min_sub_sub_right, min_comm]
  have m := (measurable_of_countable f) (measurableSet_singleton (f y))
  apply min_le_min (residual m (show y ∈ f ⁻¹' {f y} from rfl))
  rw [inf_comm μ ν]
  exact residual m (show x ∈ f ⁻¹' {f y} from e)

/-- The gain at any map merging x,y dominates the two-point triangle. -/
theorem lower (e : f x = f y) (p : Active μ ν x) (q : Active μ ν y) (u : t ≤ 1) :
    min (((t : ℝ) - posterior μ ν x) * mass μ ν x)
      (((posterior μ ν y : ℝ) - t) * mass μ ν y) ≤ gain f μ ν t := by
  have h := lower_raw (μ := (1 - t) • μ) (ν := t • ν) e
  rw [← neg_sub, balance p u, balance q u, ← neg_mul, neg_sub] at h
  exact h

private theorem localized (μ ν : Measure X) [IsFiniteMeasure μ] (x y : X) :
    omega (joinPair x y) μ ν univ = omega (joinPair x y) μ ν {x} := by
  let ρ := omega (joinPair x y) μ ν
  have e : ρ = ρ {x} • Measure.dirac x := by
    apply Measure.ext_of_singleton
    intro z
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases p : x = z
    · subst z
      rw [Measure.dirac_apply_of_mem (mem_singleton _), mul_one]
    rw [Measure.dirac_apply, indicator_of_notMem (show x ∉ ({z} : Set X) from p), mul_zero]
    have h := measurable_of_countable (joinPair x y)
    have m := measurableSet_singleton z
    have k : joinPair x y ⁻¹' {z} = if z = y then ∅ else {z} := by
      ext a
      by_cases w : z = y
      · subst z
        by_cases l : a = y <;> simp [joinPair, l, p]
      by_cases l : a = y
      · subst a
        simp [joinPair, w, show y ≠ z from fun k => w k.symm, p]
      simp [joinPair, l, w]
    unfold ρ
    rw [omega_apply h _ _ m, inf_singleton, Measure.map_apply h m, Measure.map_apply h m,
      Measure.map_apply h m, k]
    split
    · simp
    rw [inf_singleton, tsub_self]
  change ρ univ = ρ {x}
  conv_lhs => rw [e, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

private theorem pair_gain (n : x ≠ y) :
    (omega (joinPair x y) μ ν).real univ =
      min (μ.real {x} + μ.real {y}) (ν.real {x} + ν.real {y}) -
        (min (μ.real {x}) (ν.real {x}) + min (μ.real {y}) (ν.real {y})) := by
  have k : joinPair x y ⁻¹' {x} = {x} ∪ ({y} : Set X) := by
    ext a
    by_cases e : a = y <;> simp [joinPair, e]
  have u : (omega (joinPair x y) μ ν).real univ =
      (omega (joinPair x y) μ ν).real {x} := congrArg ENNReal.toReal (localized μ ν x y)
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have d := disjoint_singleton.mpr n
  have m := measurableSet_singleton y
  rw [u, one, k, measureReal_union d m, measureReal_union d m, measureReal_union d m]
  simp only [measureReal_def, inf_singleton,
    ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)]

omit [Countable X] [MeasurableSingletonClass X] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem upper_raw {a b c d : ℝ} (p : Active μ ν x) (q : Active μ ν y)
    (e : posterior μ ν x < posterior μ ν y)
    (l : a - c = ((posterior μ ν x : ℝ) - t) * mass μ ν x)
    (r : b - d = ((posterior μ ν y : ℝ) - t) * mass μ ν y) :
    min (a+b) (c+d) - (min a c + min b d) ≤ peak μ ν x y := by
  have u : 0 < mass μ ν x := p
  have v : 0 < mass μ ν y := q
  have h := (peak_pos p q e).le
  have m := NNReal.coe_lt_coe.mpr e
  rcases le_or_gt (t : ℝ) (posterior μ ν x : ℝ) with i | i
  · have L : c ≤ a := sub_nonneg.mp (l.symm ▸ mul_nonneg (sub_nonneg.mpr i) u.le)
    have R : d ≤ b := sub_nonneg.mp (r.symm ▸ mul_nonneg (sub_nonneg.mpr (i.trans m.le)) v.le)
    rw [min_eq_right L, min_eq_right R, min_eq_right (add_le_add L R), sub_self]
    exact h
  rcases le_or_gt (posterior μ ν y : ℝ) (t : ℝ) with j | j
  · have L : a ≤ c := sub_nonpos.mp (l.symm ▸ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (m.le.trans j)) u.le)
    have R : b ≤ d := sub_nonpos.mp (r.symm ▸ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr j) v.le)
    rw [min_eq_left L, min_eq_left R, min_eq_left (add_le_add L R), sub_self]
    exact h
  have L : a ≤ c := sub_nonpos.mp (l.symm ▸ mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr i.le) u.le)
  have R : d ≤ b := sub_nonneg.mp (r.symm ▸ mul_nonneg (sub_nonneg.mpr j.le) v.le)
  rw [min_eq_left L, min_eq_right R, le_peak p q]
  apply le_trans (b := (t : ℝ))
  · have g : min (a+b) (c+d) - (a+d) ≤ ((t : ℝ) - posterior μ ν x) * mass μ ν x := by
      linarith only [l, min_le_right (a+b) (c+d)]
    linarith only [(div_le_iff₀ u).mpr g]
  have g : min (a+b) (c+d) - (a+d) ≤ ((posterior μ ν y : ℝ) - t) * mass μ ν y := by
    linarith only [r, min_le_left (a+b) (c+d)]
  linarith only [(div_le_iff₀ v).mpr g]

/-- No prior gives more than the triangle height on the single merger. -/
theorem upper (p : Active μ ν x) (q : Active μ ν y)
    (e : posterior μ ν x < posterior μ ν y) (u : t ≤ 1) :
    gain (joinPair x y) μ ν t ≤ peak μ ν x y := by
  have n : x ≠ y := fun b => e.ne (congrArg (posterior μ ν) b)
  rw [gain, pair_gain n]
  exact upper_raw p q e (balance p u) (balance q u)

#print axioms le_peak
#print axioms lower
#print axioms upper

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorPair
