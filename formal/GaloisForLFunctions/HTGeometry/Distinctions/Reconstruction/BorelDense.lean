import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelRecovery
import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.ThreePoint

/-!
# Exactly which priors suffice?

An arbitrary set of prior weights decides common recovery for every
binary experiment precisely when it meets every open interval in the
unit interval. For necessity one fixed three-point observer suffices.
For sufficiency, a test slightly to the right bounds the missed gain by
the mesh times the sum of the input masses.
-/

open scoped Classical ENNReal NNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open MarkedMeasure (omega)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν ρ : Measure X} {f : X → Y} {S : Set ℝ≥0} {s t : ℝ≥0}

/-- The set of queried prior weights meets each nonempty open subinterval. -/
def DensePriors (S : Set ℝ≥0) : Prop :=
  ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ t ∈ S, a < t ∧ t < b

def Passes (S : Set ℝ≥0) (f : X → Y) (μ ν : Measure X) : Prop :=
  ∀ t ∈ S, t ≤ 1 → omega f ((1 - t) • μ) (t • ν) univ = 0

theorem rational_dense : DensePriors (range weight) := by
  intro a b p _
  obtain ⟨q, _, u, v⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (ENNReal.coe_lt_coe.mpr p)
  exact ⟨weight q, mem_range_self q, ENNReal.coe_lt_coe.mp u, ENNReal.coe_lt_coe.mp v⟩

theorem DensePriors.infinite (d : DensePriors S) : S.Infinite := by
  intro e
  let T := insert 0 (e.toFinset.filter fun t => t < 1)
  have k : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have h : T.max' k < 1 := by
    rcases Finset.mem_insert.mp (T.max'_mem k) with b | b
    · rw [b]; exact zero_lt_one
    exact (Finset.mem_filter.mp b).2
  obtain ⟨t, a, u, v⟩ := d _ _ h le_rfl
  have p : t ∈ T := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨e.mem_toFinset.mpr a, v⟩)
  exact (not_lt_of_ge (T.le_max' _ p)) u

private theorem scale_le (p : t ≤ s) (ρ : Measure X) : t • ρ ≤ s • ρ := by
  apply Measure.le_iff'.mpr
  intro B
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr p) _

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

/-- Comparing to a slightly larger reference measure can decrease the
defect by at most the extra reference mass. -/
theorem interpolation (h : Measurable f) (p : t ≤ s) :
    omega f μ (t • ρ) univ ≤ omega f μ (s • ρ) univ + ((s - t) • ρ) univ := by
  have z : (s - t) • ρ + t • ρ = s • ρ := by rw [← add_smul, tsub_add_cancel_of_le p]
  have l : μ ⊓ s • ρ ≤ (μ ⊓ t • ρ) + (s - t) • ρ := by
    rw [common_add, add_comm (t • ρ), z]
    exact le_inf (Measure.le_add_right inf_le_left) inf_le_right
  have b : μ.map f ⊓ (t • ρ).map f ≤ μ.map f ⊓ (s • ρ).map f :=
    le_inf inf_le_left (inf_le_right.trans (Measure.map_mono (scale_le p ρ) h))
  have d := Measure.le_iff'.mp (base_le h μ (s • ρ)) univ
  rw [Measure.map_apply h MeasurableSet.univ, preimage_univ] at d
  rw [MarkedMeasure.omega_apply h _ _ MeasurableSet.univ,
    MarkedMeasure.omega_apply h _ _ MeasurableSet.univ,
    Measure.map_apply h MeasurableSet.univ, Measure.map_apply h MeasurableSet.univ,
    preimage_univ, tsub_le_iff_right, add_right_comm, add_assoc]
  exact (Measure.le_iff'.mp b univ).trans ((tsub_add_cancel_of_le d).symm.trans_le
    (add_le_add_right (Measure.le_iff'.mp l univ) _))

private theorem swap_gain (f : X → Y) (μ ν : Measure X) :
    omega f μ ν = omega f ν μ := by
  rw [omega, omega, inf_comm μ ν, inf_comm (μ.map f) (ν.map f)]

/-- On a mesh of priors, either endpoint bounds the gain at the other.
The error is at most the mesh width times the sum of the two masses. -/
theorem mesh (h : Measurable f) (p : t ≤ s) (u : s ≤ 1) :
    omega f ((1 - t) • μ) (t • ν) univ ≤
      omega f ((1 - s) • μ) (s • ν) univ + ((s - t) • (μ + ν)) univ ∧
    omega f ((1 - s) • μ) (s • ν) univ ≤
      omega f ((1 - t) • μ) (t • ν) univ + ((s - t) • (μ + ν)) univ := by
  have v := p.trans u
  constructor
  · rw [change_prior h v, change_prior h u]
    exact interpolation h p
  have k : 1 - t - (1 - s) = s - t := by
    apply NNReal.eq
    rw [NNReal.coe_sub (tsub_le_tsub_left p 1), NNReal.coe_sub v,
      NNReal.coe_sub u, NNReal.coe_sub p]
    ring
  have a := interpolation (μ := ν) (ρ := ν + μ) h (tsub_le_tsub_left p 1)
  rw [← change_prior h (tsub_le_self (a := (1 : ℝ≥0)) (b := s)),
    ← change_prior h (tsub_le_self (a := (1 : ℝ≥0)) (b := t)),
    tsub_tsub_cancel_of_le u, tsub_tsub_cancel_of_le v, k, add_comm ν μ,
    swap_gain f (s • ν), swap_gain f (t • ν)] at a
  exact a

private theorem approach (d : DensePriors S) (k : t < 1) {x y z : ℝ} (z0 : 0 ≤ z)
    (p : ∀ s ∈ S, t < s → s < 1 → x ≤ y + ((s : ℝ) - t) * z) : x ≤ y := by
  by_contra! b
  let r := (x - y) / (z + 1)
  have a : 0 < z + 1 := by linarith only [z0]
  have r0 : 0 < r := div_pos (sub_pos.mpr b) a
  let w : ℝ≥0 := ⟨r, r0.le⟩
  have w0 : 0 < w := NNReal.coe_pos.mp r0
  obtain ⟨s, u, l, v⟩ := d t (min 1 (t + w))
    (lt_min k (lt_add_of_pos_right _ w0)) (min_le_left _ _)
  have g := p s u l (v.trans_le (min_le_left _ _))
  have small := NNReal.coe_lt_coe.mpr (v.trans_le (min_le_right _ _))
  rw [NNReal.coe_add] at small
  have e : r * (z + 1) = x - y := div_mul_cancel₀ _ a.ne'
  have j : (s : ℝ) - t < r := by
    change (s : ℝ) < t + r at small
    linarith only [small]
  linarith only [g, e, r0, mul_le_mul_of_nonneg_right j.le z0]

theorem DensePriors.exact (d : DensePriors S) (h : Measurable f)
    (e : Passes S f μ ν) (k : t < 1) : omega f ((1 - t) • μ) (t • ν) univ = 0 := by
  rw [change_prior h k.le, MarkedMeasure.omega_apply h _ _ MeasurableSet.univ,
    Measure.map_apply h MeasurableSet.univ, preimage_univ, tsub_eq_zero_iff_le]
  let ρ := μ + ν
  change capacity f μ (t • ρ) ≤ (μ ⊓ t • ρ) univ
  letI : IsFiniteMeasure (μ ⊓ t • ρ) := isFiniteMeasure_of_le μ inf_le_left
  rw [← ENNReal.toReal_le_toReal (capacity_finite _ _ _) (measure_ne_top _ _)]
  apply approach d k (z := (ρ univ).toReal) ENNReal.toReal_nonneg
  intro s u l v
  have b := e s u v.le
  rw [change_prior h v.le] at b
  have a := interpolation (μ := μ) (ρ := μ + ν) h l.le
  rw [b, zero_add, MarkedMeasure.omega_apply h _ _ MeasurableSet.univ,
    Measure.map_apply h MeasurableSet.univ, preimage_univ, tsub_le_iff_left] at a
  change capacity f μ (t • ρ) ≤ (μ ⊓ t • ρ) univ + ((s - t) • ρ) univ at a
  have g := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩) a
  have z := measureReal_nnreal_smul_apply (μ := ρ) (s := univ) (s - t)
  rw [measureReal_def, measureReal_def, NNReal.coe_sub l.le] at z
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), z] at g
  exact g

omit [IsFiniteMeasure ν] in
theorem Decodable.passes (a : Decodable f μ ν) (h : Measurable f) (S : Set ℝ≥0) :
    Passes S f μ ν := fun _ _ _ => (a.scale _ _).zero h

theorem DensePriors.decodable [StandardBorelSpace X] [Nonempty X] (d : DensePriors S)
    (h : Measurable f) : Passes S f μ ν ↔ Decodable f μ ν :=
  ⟨fun a => (decoder_iff h).mpr fun _ _ u => d.exact h a u, fun b => b.passes h S⟩

open ThreePoint (merge law merge_measurable)

/-- Three points and one fixed two-answer map suffice to test necessity
of the full density condition, even for probability measures. -/
theorem prior_design_iff :
    (∀ (μ ν : Measure (Fin 3)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Passes S merge μ ν ↔ Decodable merge μ ν) ↔ DensePriors S := by
  refine ⟨fun a x y e b => ?_, fun d _ _ _ _ => d.decodable merge_measurable⟩
  letI := ThreePoint.probability (e.le.trans b) b
  letI := ThreePoint.probability (tsub_le_self (a := (1 : ℝ≥0)) (b := x))
    (tsub_le_self (a := (1 : ℝ≥0)) (b := y))
  by_contra n
  have p : Passes S merge (law x y) (law (1 - x) (1 - y)) := by
    intro t u k
    exact (ThreePoint.silent e b k).mpr fun w => n ⟨t, u, w⟩
  have q := (a _ _).mp p
  obtain ⟨t, r, w⟩ := rational_dense x y e b
  have l := w.2.le.trans b
  exact (ThreePoint.silent e b l).mp (q.passes merge_measurable _ t r l) w

theorem finite_design_fails (k : S.Finite) :
    ∃ μ ν : Measure (Fin 3), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Passes S merge μ ν ∧ ¬ Decodable merge μ ν := by
  by_contra n
  apply (prior_design_iff.mp ?_).infinite k
  intro μ ν l r
  exact ⟨fun p => Classical.byContradiction fun b => n ⟨μ, ν, l, r, p, b⟩,
    fun a => a.passes merge_measurable S⟩

#print axioms rational_dense
#print axioms interpolation
#print axioms mesh
#print axioms DensePriors.decodable
#print axioms prior_design_iff
#print axioms finite_design_fails

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
