import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.ThreePoint

/-!
# Detecting a merged pair by its posteriors

On a countable discrete source a weighted overlap defect is positive
exactly when one answer class contains two active atoms whose posterior
levels strictly straddle the tested prior. Zero-mass points impose no
condition, and equality to the prior does not constitute a conflict.
-/

open scoped Classical ENNReal NNReal
open MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorFibres

open ThreePoint (inf_singleton)
open MarkedMeasure (omega omega_apply)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
  {t : ℝ≥0}

/-- Only atoms of positive pooled mass have a relevant posterior. -/
def Active (μ ν : Measure X) (x : X) : Prop := 0 < μ.real {x} + ν.real {x}

def posterior (μ ν : Measure X) (x : X) : ℝ≥0 :=
  Real.toNNReal (μ.real {x} / (μ.real {x} + ν.real {x}))

theorem posterior_le_one {x : X} (p : Active μ ν x) : posterior μ ν x ≤ 1 := by
  rw [← NNReal.coe_le_coe, posterior,
    Real.coe_toNNReal _ (div_nonneg measureReal_nonneg p.le), NNReal.coe_one, div_le_one p]
  exact le_add_of_nonneg_right measureReal_nonneg

private theorem compare (x : X) (u : t ≤ 1) :
    (((1 - t) • μ).real {x} < (t • ν).real {x} ↔
      Active μ ν x ∧ posterior μ ν x < t) ∧
    ((t • ν).real {x} < ((1 - t) • μ).real {x} ↔
      Active μ ν x ∧ t < posterior μ ν x) := by
  rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  by_cases p : Active μ ν x
  · rw [and_iff_right p, and_iff_right p, ← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      posterior, Real.coe_toNNReal _ (div_nonneg measureReal_nonneg p.le),
      NNReal.coe_sub u, NNReal.coe_one, div_lt_iff₀ p, lt_div_iff₀ p]
    constructor <;> constructor <;> intro a <;> linarith only [a]
  have k := le_of_not_gt p
  have l : μ.real {x} = 0 := le_antisymm
    ((le_add_of_nonneg_right measureReal_nonneg).trans k) measureReal_nonneg
  have r : ν.real {x} = 0 := le_antisymm
    ((le_add_of_nonneg_left measureReal_nonneg).trans k) measureReal_nonneg
  simp [p, l, r]

variable [MeasurableSingletonClass X]

private theorem atoms (μ : Measure X) (A : Set X) (c : A.Countable) :
    μ A = ∑' x : A, μ {(x : X)} := by
  have p : A.PairwiseDisjoint (fun x : X => ({x} : Set X)) := by
    intro x _ y _ e
    simpa [Function.onFun] using e
  have a : (⋃ x ∈ A, ({x} : Set X)) = A := by ext; simp
  conv_lhs => rw [← a]
  exact measure_biUnion c p (fun _ _ => measurableSet_singleton _)

variable [Countable X] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private theorem ordered (A : Set X) :
    μ A ≤ (μ ⊓ ν) A ↔ ∀ x ∈ A, μ {x} ≤ ν {x} := by
  constructor
  · intro h x k
    letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    have e : (μ ⊓ ν).restrict A = μ.restrict A := by
      apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_measure inf_le_left _)
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact le_antisymm (Measure.le_iff'.mp inf_le_left _) h
    have p := congrArg (fun ρ : Measure X => ρ {x}) e
    rw [Measure.restrict_apply (measurableSet_singleton _),
      Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr k)] at p
    exact p.ge.trans (Measure.le_iff'.mp inf_le_right _)
  intro h
  rw [atoms μ A (Set.to_countable _), atoms (μ ⊓ ν) A (Set.to_countable _)]
  apply ENNReal.tsum_le_tsum
  intro x
  rw [inf_singleton, min_eq_left (h x x.property)]

variable [MeasurableSingletonClass Y]

private theorem one_answer (f : X → Y) (y : Y) :
    omega f μ ν {y} = 0 ↔
      (∀ x, f x = y → μ {x} ≤ ν {x}) ∨ (∀ x, f x = y → ν {x} ≤ μ {x}) := by
  have h := measurable_of_countable f
  have m := measurableSet_singleton y
  rw [omega_apply h _ _ m, tsub_eq_zero_iff_le, inf_singleton, Measure.map_apply h m,
    Measure.map_apply h m, Measure.map_apply h m, min_le_iff, ordered, inf_comm μ ν, ordered]
  rfl

/-- A strict conflict within a single answer class is exactly the
obstruction to zero gain. -/
theorem no_conflict (f : X → Y) :
    omega f μ ν univ = 0 ↔
      ∀ x y, f x = f y → μ.real {x} < ν.real {x} → ν.real {y} < μ.real {y} → False := by
  simp only [measureReal_def, ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  constructor
  · intro h x y k p q
    have e := (one_answer f (f y)).mp (measure_mono_null (subset_univ _) h)
    exact e.elim (fun r => (not_lt_of_ge (r y rfl)) q) (fun r => (not_lt_of_ge (r x k)) p)
  intro n
  have c := Set.countable_range f
  have h := measurable_of_countable f
  have e : omega f μ ν (range f)ᶜ = 0 := by
    have a : μ.map f (range f)ᶜ = 0 := by
      rw [Measure.map_apply h c.measurableSet.compl]
      simp
    rw [omega_apply h _ _ c.measurableSet.compl, tsub_eq_zero_iff_le]
    exact (Measure.le_iff'.mp inf_le_left _).trans (a.trans_le bot_le)
  rw [← measure_add_measure_compl c.measurableSet, e, add_zero,
    atoms (omega f μ ν) _ c, ENNReal.tsum_eq_zero]
  intro z
  apply (one_answer f _).mpr
  by_cases k : ∀ x, f x = z.val → μ {x} ≤ ν {x}
  · exact Or.inl k
  push Not at k
  obtain ⟨y, b, q⟩ := k
  exact Or.inr fun x a => le_of_not_gt fun p => n x y (a.trans b.symm) p q

theorem silent (f : X → Y) (u : t ≤ 1) :
    omega f ((1 - t) • μ) (t • ν) univ = 0 ↔ ∀ x y, f x = f y →
      Active μ ν x → Active μ ν y → posterior μ ν x < t → t < posterior μ ν y → False := by
  rw [no_conflict]
  constructor
  · intro h x y k p q l r
    exact h x y k ((compare _ u).1.mpr ⟨p, l⟩) ((compare _ u).2.mpr ⟨q, r⟩)
  intro h x y k l r
  obtain ⟨p, a⟩ := (compare _ u).1.mp l
  obtain ⟨q, b⟩ := (compare _ u).2.mp r
  exact h x y k p q a b

#print axioms posterior_le_one
#print axioms no_conflict
#print axioms silent

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.PriorFibres
