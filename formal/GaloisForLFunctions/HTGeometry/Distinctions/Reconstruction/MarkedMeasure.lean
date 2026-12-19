import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Towers
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Directed observation of a probability measure against one marked point

For a marked point the full lattice defect is concentrated at one answer.
Its coefficient is the measure of the rest of the marked fibre. A directed
family recovers the terminal mass precisely when a countable increasing
sequence of stages covers that fibre up to a null set.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MarkedMeasure

open Atomic

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The lattice difference on the actual output space. -/
def omega (f : X → Y) (μ ν : Measure X) : Measure Y :=
  (μ.map f ⊓ ν.map f) - (μ ⊓ ν).map f

theorem omega_apply {f : X → Y} (h : Measurable f) (μ ν : Measure X)
    [IsFiniteMeasure μ] {s : Set Y} (hs : MeasurableSet s) :
    omega f μ ν s = (μ.map f ⊓ ν.map f) s - ((μ ⊓ ν).map f) s := by
  have p : (μ ⊓ ν).map f ≤ μ.map f := Measure.map_mono inf_le_left h
  letI : IsFiniteMeasure ((μ ⊓ ν).map f) := isFiniteMeasure_of_le (μ.map f) p
  exact Measure.sub_apply hs (le_inf p (Measure.map_mono inf_le_right h))

variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
  {f : X → Y} {g : X → Z} {F : J → X → Y}

theorem inf_dirac (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    μ ⊓ Measure.dirac x = μ {x} • Measure.dirac x := by
  apply le_antisymm
  · apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases e : x ∈ s
    · rw [Measure.dirac_apply_of_mem e, mul_one, Measure.inf_apply hs]
      apply sInf_le
      refine ⟨{x}, ?_⟩
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr e)]
      simp [Measure.dirac_apply]
    have q : Measure.dirac x s = 0 := by simp [Measure.dirac_apply, e]
    rw [q, mul_zero]
    exact (Measure.le_iff'.mp (inf_le_right (a := μ) (b := Measure.dirac x)) s).trans_eq q
  apply le_inf
  · rw [← Measure.restrict_singleton]
    exact Measure.restrict_le_self
  apply Measure.le_iff'.mpr
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left bot_le prob_le_one

/-- Members of the marked fibre except the marked atom itself. -/
def acquired (f : X → Y) (x : X) : Set X := (f ⁻¹' {f x}) \ {x}

theorem acquired_measurable (h : Measurable f) (x : X) : MeasurableSet (acquired f x) :=
  (h (measurableSet_singleton _)).diff (measurableSet_singleton _)

theorem marked (h : Measurable f) (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    omega f μ (Measure.dirac x) = μ (acquired f x) • Measure.dirac (f x) := by
  letI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map h.aemeasurable
  have sub : {x} ⊆ f ⁻¹' {f x} := singleton_subset_iff.mpr rfl
  apply Measure.ext
  intro s hs
  rw [omega_apply h _ _ hs, Measure.map_dirac, inf_dirac, inf_dirac,
    Measure.map_smul, Measure.map_dirac, Measure.smul_apply, Measure.smul_apply,
    Measure.smul_apply, Measure.map_apply h (measurableSet_singleton _)]
  by_cases e : f x ∈ s
  · rw [Measure.dirac_apply_of_mem e, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, mul_one, acquired,
      measure_sdiff sub (measurableSet_singleton _).nullMeasurableSet (measure_ne_top μ _)]
  simp [Measure.dirac_apply, e]

def mass (f : X → Y) (μ : Measure X) (x : X) : ℝ≥0∞ := omega f μ (Measure.dirac x) univ

theorem mass_eq (h : Measurable f) (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    mass f μ x = μ (acquired f x) := by
  rw [mass, marked h, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- Mapping the stage defect to a coarser answer puts this entire mass at
the coarser answer of the mark. -/
theorem project_marked (h : Measurable f) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (r : Y → Z) :
    (omega f μ (Measure.dirac x)).map r = mass f μ x • Measure.dirac (r (f x)) := by
  rw [marked h, Measure.map_smul, Measure.map_dirac, mass_eq h]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
theorem acquired_subset (p : Refines f g) (x : X) : acquired f x ⊆ acquired g x :=
  fun y h => ⟨p y x h.1, h.2⟩

variable [Preorder J]

omit [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
theorem acquired_mono (h : Coarsening F) (x : X) : Monotone (fun i => acquired (F i) x) :=
  fun i j e => acquired_subset (h i j e) x

/-- Countably generated index filters suffice for arbitrary input probabilities
when no equality is acquired at the terminal observer alone. -/
theorem countable_limit [(atTop : Filter J).IsCountablyGenerated] (h : Coarsening F)
    (p : ∀ i, Refines (F i) g) (r : Realized F g) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    Tendsto (fun i => mass (F i) μ x) atTop (𝓝 (mass g μ x)) := by
  have e : (⋃ i, acquired (F i) x) = acquired g x := by
    refine Subset.antisymm (iUnion_subset fun i => acquired_subset (p i) x) ?_
    intro y a
    obtain ⟨i, b⟩ := r y x a.1
    exact mem_iUnion.mpr ⟨i, b, a.2⟩
  have a := tendsto_measure_iUnion_atTop (μ := μ) (acquired_mono h x)
  rw [mass_eq q, ← e]
  exact a.congr fun i => (mass_eq (m i) μ x).symm

variable [IsDirectedOrder J] [Nonempty J]

omit [Nonempty J] in
private theorem increasing_above (r : ℕ → J) : ∃ t : ℕ → J, Monotone t ∧ ∀ n, r n ≤ t n := by
  have pair (a b : J) := exists_ge_ge a b
  let t : ℕ → J := Nat.rec (r 0) (fun n z => (pair z (r (n+1))).choose)
  refine ⟨t, monotone_nat_of_le_succ (fun n => (pair (t n) (r (n+1))).choose_spec.1), ?_⟩
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact (pair (t n) (r (n+1))).choose_spec.2

omit [MeasurableSingletonClass X] in
/-- In a directed family the supremum of the masses is attained by
the union along a single increasing sequence, even without a cofinal sequence. -/
theorem sequence_mass (μ : Measure X) {s : J → Set X} (h : Monotone s) :
    ∃ t : ℕ → J, Monotone t ∧ μ (⋃ n, s (t n)) = ⨆ i, μ (s i) := by
  obtain ⟨w, _, _, p, e⟩ := (isLUB_iSup (f := fun i => μ (s i))).exists_seq_monotone_tendsto
    (range_nonempty _)
  have choose (n : ℕ) : ∃ i, μ (s i) = w n := e n
  obtain ⟨r, a⟩ := Classical.axiomOfChoice choose
  obtain ⟨t, ht, b⟩ := increasing_above r
  refine ⟨t, ht, le_antisymm ?_ (le_of_tendsto p ?_)⟩
  · have mono : Monotone fun n => s (t n) := h.comp ht
    rw [mono.measure_iUnion]
    exact iSup_le fun n => le_iSup (fun i => μ (s i)) (t n)
  exact Eventually.of_forall fun n =>
    (a n).symm.trans_le (measure_mono ((h (b n)).trans (subset_iUnion (fun k => s (t k)) n)))

/-- The exact repair for arbitrary directed towers and arbitrary probability
measures against a marked point. A countable sequence must see almost the
entire acquired terminal fibre. -/
theorem continuity_iff (h : Coarsening F) (p : ∀ i, Refines (F i) g)
    (m : ∀ i, Measurable (F i)) (q : Measurable g)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) :
    Tendsto (fun i => mass (F i) μ x) atTop (𝓝 (mass g μ x)) ↔
      ∃ t : ℕ → J, Monotone t ∧
        μ (acquired g x \ ⋃ n, acquired (F (t n)) x) = 0 := by
  have a := acquired_mono h x
  have b : Monotone (fun i => μ (acquired (F i) x)) := fun _ _ e => measure_mono (a e)
  have d := tendsto_atTop_iSup b
  have c : Tendsto (fun i => mass (F i) μ x) atTop (𝓝 (⨆ i, μ (acquired (F i) x))) :=
    d.congr fun i => (mass_eq (m i) μ x).symm
  have sub (t : ℕ → J) : (⋃ n, acquired (F (t n)) x) ⊆ acquired g x :=
    iUnion_subset fun n => acquired_subset (p (t n)) x
  rw [mass_eq q]
  constructor
  · intro k
    obtain ⟨t, ht, e⟩ := sequence_mass μ a
    have sm := MeasurableSet.iUnion fun n => acquired_measurable (m (t n)) x
    refine ⟨t, ht, ?_⟩
    rw [measure_sdiff (sub t) sm.nullMeasurableSet (measure_ne_top μ _), e,
      tendsto_nhds_unique c k, tsub_self]
  rintro ⟨t, ht, e⟩
  have z : μ (acquired g x) = ⨆ i, μ (acquired (F i) x) := by
    apply le_antisymm
    · have mono : Monotone fun n => acquired (F (t n)) x := a.comp ht
      rw [← measure_eq_measure_of_null_sdiff (sub t) e, mono.measure_iUnion]
      exact iSup_le fun n => le_iSup (fun i => μ (acquired (F i) x)) (t n)
    exact iSup_le fun i => measure_mono (acquired_subset (p i) x)
  rw [z]
  exact c

/-- Concentration on a countable set of points. -/
def Concentrated (μ : Measure X) : Prop := ∃ s : Set X, s.Countable ∧ μ sᶜ = 0

/-- A countably supported law does not need a countable index set. -/
theorem concentrated_limit (h : Coarsening F) (p : ∀ i, Refines (F i) g)
    (r : Realized F g) (m : ∀ i, Measurable (F i)) (q : Measurable g)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Concentrated μ) (x : X) :
    Tendsto (fun i => mass (F i) μ x) atTop (𝓝 (mass g μ x)) := by
  obtain ⟨s, hs, z⟩ := hμ
  obtain ⟨w, hw⟩ := (hs.insert x).exists_eq_range ⟨x, mem_insert _ _⟩
  have choose (n : ℕ) : ∃ i, w n ∈ acquired g x → w n ∈ acquired (F i) x := by
    by_cases k : w n ∈ acquired g x
    · obtain ⟨i, a⟩ := r (w n) x k.1
      exact ⟨i, fun _ => ⟨a, k.2⟩⟩
    exact ⟨Classical.arbitrary J, fun e => (k e).elim⟩
  obtain ⟨j, b⟩ := Classical.axiomOfChoice choose
  obtain ⟨t, ht, c⟩ := increasing_above j
  apply (continuity_iff h p m q μ x).mpr
  refine ⟨t, ht, measure_mono_null ?_ z⟩
  intro y k ys
  have yw : y ∈ range w := hw ▸ mem_insert_of_mem _ ys
  obtain ⟨n, rfl⟩ := yw
  exact k.2 (mem_iUnion.mpr ⟨n, acquired_mono h x (c n) (b n k.1)⟩)

#print axioms marked
#print axioms countable_limit
#print axioms continuity_iff
#print axioms project_marked
#print axioms concentrated_limit

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.MarkedMeasure
