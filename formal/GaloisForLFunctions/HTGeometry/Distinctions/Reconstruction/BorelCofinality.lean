import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelChain

/-!
# The common mass seen by a directed tower

The supremum of the stage capacities is attained by a subcoupling
concentrated on a countable increasing union of stage equivalences.
This yields a coverage criterion for the limit. Countable cofinality makes
the test pointwise for universal continuity.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableEq Y] [MeasurableEq Z] [Preorder J]
  {F : J → X → Y} {g : X → Z} {μ ν : Measure X} {γ : Measure (X × X)}

/-- Coverage by one increasing sequence of stages, which need not be cofinal. -/
def Covered (F : J → X → Y) (γ : Measure (X × X)) : Prop :=
  ∃ t : ℕ → J, Monotone t ∧ ∀ᵐ z ∂γ, z ∈ ⋃ n, agreementSet (F (t n))

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
theorem event_mono (h : Coarsening F) : Monotone fun i => agreementSet (F i) :=
  fun _ _ e => agreementSet_mono (h _ _ e)

theorem covered_bound (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (p : Subplan μ ν γ) (s : Covered F γ) : γ univ ≤ ⨆ i, capacity (F i) μ ν := by
  obtain ⟨t, ht, e⟩ := s
  have a : Monotone fun n => agreementSet (F (t n)) := (event_mono h).comp ht
  rw [← full_measure e, a.measure_iUnion]
  exact iSup_le fun n => (p.agreement (m _)).trans (le_iSup (fun i => capacity (F i) μ ν) (t n))

variable [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem cap_limit (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun i => capacity (F i) μ ν) atTop (𝓝 (⨆ i, capacity (F i) μ ν)) :=
  tendsto_atTop_iSup (fun i j e => capacity_mono (m i) (m j) (h i j e) μ ν)

variable [IsDirectedOrder J] [Nonempty J]

/-- Select a sequence of stage capacities tending to their supremum, then
take successive common upper bounds of indices. -/
private theorem select_indices (w : J → ℝ≥0∞) (h : Monotone w) :
    ∃ t : ℕ → J, Monotone t ∧ Tendsto (fun n => w (t n)) atTop (𝓝 (⨆ i, w i)) := by
  obtain ⟨x, _, _, p, e⟩ := (isLUB_iSup (f := w)).exists_seq_monotone_tendsto
    (range_nonempty w)
  have choose (n : ℕ) : ∃ i, w i = x n := e n
  obtain ⟨r, q⟩ := Classical.axiomOfChoice choose
  have pair (a b : J) := exists_ge_ge a b
  let t : ℕ → J := Nat.rec (r 0) (fun n z => (pair z (r (n+1))).choose)
  have upper (n : ℕ) : r n ≤ t n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact (pair (t n) (r (n+1))).choose_spec.2
  refine ⟨t, monotone_nat_of_le_succ (fun n => (pair (t n) (r (n+1))).choose_spec.1), ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le p tendsto_const_nhds
    (fun n => (q n).symm.trans_le (h (upper n))) (fun n => le_iSup w (t n))

/-- The largest mass supported by countably many stages is attained. -/
theorem maximum (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ γ : Measure (X × X), Subplan μ ν γ ∧ Covered F γ ∧
      γ univ = ⨆ i, capacity (F i) μ ν := by
  obtain ⟨t, ht, p⟩ := select_indices (fun i => capacity (F i) μ ν)
    (fun i j e => capacity_mono (m i) (m j) (h i j e) μ ν)
  have a : Coarsening (F ∘ t) := fun _ _ e => h _ _ (ht e)
  have b : ∀ n, Measurable ((F ∘ t) n) := fun n => m (t n)
  let γ := joint (F ∘ t) μ ν
  have q : Subplan μ ν γ := joint_plan b
  have s : Covered F γ := ⟨t, ht, joint_support b⟩
  refine ⟨γ, q, s, le_antisymm (covered_bound h m q s) (le_of_tendsto p ?_)⟩
  exact Eventually.of_forall fun n =>
    (joint_agrees (μ := μ) (ν := ν) a b n).symm.trans_le (measure_mono (subset_univ _))

omit [MeasurableEq Z] [Preorder J] [IsDirectedOrder J] [Nonempty J] in
theorem sup_le (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (⨆ i, capacity (F i) μ ν) ≤ capacity g μ ν :=
  iSup_le fun i => capacity_mono (m i) q (p i) μ ν

omit [MeasurableEq Z] in
/-- For a fixed pair, it suffices that one maximal terminal matching be
covered almost everywhere by an increasing sequence of stage matchings. -/
theorem coverage_iff (h : Coarsening F) (m : ∀ i, Measurable (F i)) (q : Measurable g)
    (p : ∀ i, Refines (F i) g) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun i => capacity (F i) μ ν) atTop (𝓝 (capacity g μ ν)) ↔
      ∃ γ : Measure (X × X), Subplan μ ν γ ∧ Covered F γ ∧ γ univ = capacity g μ ν := by
  have a := cap_limit h m μ ν
  constructor
  · intro e
    rw [← tendsto_nhds_unique a e]
    exact maximum h m μ ν
  rintro ⟨γ, k, s, e⟩
  rw [← le_antisymm (sup_le m q p μ ν) (e.symm.trans_le (covered_bound h m k s))]
  exact a

/-- In a countably generated tower, realization of each terminal pair
makes the terminal lift approximable by stage agreements. -/
theorem countable_cap [(atTop : Filter J).IsCountablyGenerated] (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g)
    (r : Realized F g) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun i => capacity (F i) μ ν) atTop (𝓝 (capacity g μ ν)) := by
  have e : (⋃ i, agreementSet (F i)) = agreementSet g := by
    refine Subset.antisymm (iUnion_subset fun i => agreementSet_mono (p i)) ?_
    exact fun z k => mem_iUnion.mpr (r z.1 z.2 k)
  have a : (lift g μ ν) (⋃ i, agreementSet (F i)) = capacity g μ ν := by
    rw [e, full_measure (lift_support q μ ν), lift_mass]
  have t := tendsto_measure_iUnion_atTop (μ := lift g μ ν) (event_mono h)
  rw [a] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
    (fun i => (lift_plan q μ ν).agreement (m i)) (fun i => capacity_mono (m i) q (p i) μ ν)

omit [StandardBorelSpace X] [Nonempty X] in
theorem atom_capacity [MeasurableSingletonClass X] (f : X → Y) (x y : X) :
    capacity f (Measure.dirac x) (Measure.dirac y) = if f x = f y then 1 else 0 := by
  rw [capacity, Measure.map_dirac, Measure.map_dirac, MarkedMeasure.inf_dirac,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  by_cases e : f x = f y <;> simp [Measure.dirac_apply, e]

/-- For a countably generated directed tower, fixed pairs of atoms decide
continuity for all pairs of finite Borel measures, including diffuse laws. -/
theorem universal_cap [(atTop : Filter J).IsCountablyGenerated] (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      Tendsto (fun i => capacity (F i) μ ν) atTop (𝓝 (capacity g μ ν))) ↔ Realized F g := by
  refine ⟨fun t x y e => ?_, fun r => countable_cap h m q p r⟩
  by_contra n
  have a := t (Measure.dirac x) (Measure.dirac y)
  rw [atom_capacity, if_pos e] at a
  have k : Tendsto (fun i => capacity (F i) (Measure.dirac x) (Measure.dirac y)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun i => by
      rw [atom_capacity, if_neg (fun c => n ⟨i, c⟩)]
  exact zero_ne_one (tendsto_nhds_unique k a)

#print axioms maximum
#print axioms coverage_iff
#print axioms countable_cap
#print axioms universal_cap

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
