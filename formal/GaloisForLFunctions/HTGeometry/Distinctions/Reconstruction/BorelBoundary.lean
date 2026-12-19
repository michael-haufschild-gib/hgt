import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelVariation

/-!
# The missing defect as residual common mass

Take any maximum matching covered by countably many stages. Its unmatched
marginals are separated at every stage. Their terminal common mass is
exactly the boundary measure. The remaining part of the terminal defect
is the variation limit of the projected stage defects.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic (Refines Coarsening)
open MarkedMeasure (omega)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [Preorder J] {F : J → X → Y} {g : X → Z}
  {μ ν : Measure X} {γ δ : Measure (X × X)}

omit [MeasurableSpace Y] [MeasurableSpace Z] in
theorem Covered.support (a : Covered F γ) (p : ∀ i, Refines (F i) g) :
    ∀ᵐ z ∂γ, z ∈ agreementSet g := by
  obtain ⟨t, _, e⟩ := a
  exact e.mono fun _ k => iUnion_subset (fun n => agreementSet_mono (p (t n))) k

variable [IsDirectedOrder J]

omit [MeasurableSpace Y] in
theorem Covered.append (a : Covered F γ) (h : Coarsening F) (i : J)
    (s : ∀ᵐ z ∂δ, z ∈ agreementSet (F i)) : Covered F (γ + δ) := by
  obtain ⟨t, _, e⟩ := a
  have pair (r j : J) := exists_ge_ge r j
  let w : ℕ → J := Nat.rec i (fun n j => (pair j (t n)).choose)
  refine ⟨w, monotone_nat_of_le_succ (fun n => (pair (w n) (t n)).choose_spec.1),
    ae_add_measure_iff.mpr ⟨e.mono ?_, s.mono fun _ k => mem_iUnion.mpr ⟨0, k⟩⟩⟩
  intro z k
  obtain ⟨n, b⟩ := mem_iUnion.mp k
  exact mem_iUnion.mpr ⟨n+1, event_mono h (pair (w n) (t n)).choose_spec.2 b⟩

/-- A maximum covered matching. -/
def Optimal (F : J → X → Y) (μ ν : Measure X) (γ : Measure (X × X)) : Prop :=
  Subplan μ ν γ ∧ Covered F γ ∧ γ univ = ⨆ i, capacity (F i) μ ν

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The variation limit after subtracting direct source agreement. -/
def accumulated (g : X → Z) (μ ν : Measure X) (γ : Measure (X × X)) : Measure Z :=
  γ.fst.map g - (μ ⊓ ν).map g

/-- The terminal overlap of the unmatched marginals. -/
def boundary (g : X → Z) (μ ν : Measure X) (γ : Measure (X × X)) : Measure Z :=
  (μ - γ.fst).map g ⊓ (ν - γ.snd).map g

omit [IsDirectedOrder J] [IsFiniteMeasure ν] in
theorem Optimal.common (a : Optimal F μ ν γ) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    boundary g μ ν γ + γ.fst.map g = μ.map g ⊓ ν.map g := by
  letI := a.1.finite
  have l : (μ - γ.fst).map g + γ.fst.map g = μ.map g := by
    rw [← Measure.map_add _ _ q, Measure.sub_add_cancel_of_le a.1.1]
  have r : (ν - γ.snd).map g + γ.fst.map g = ν.map g := by
    rw [projected_equal q (a.2.1.support p), ← Measure.map_add _ _ q,
      Measure.sub_add_cancel_of_le a.1.2]
  rw [boundary, common_add, l, r]

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]

/-- No stage can identify any positive mass of the residual pair. -/
theorem Optimal.separated (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (i : J) :
    capacity (F i) (μ - γ.fst) (ν - γ.snd) = 0 := by
  letI := a.1.finite
  have e := covered_bound h m (step_plan a.1 (m i))
    (a.2.1.append h i (lift_support (m i) (μ - γ.fst) (ν - γ.snd)))
  rw [Measure.add_apply, increment, lift_mass, ← a.2.2] at e
  apply le_antisymm _ bot_le
  exact (ENNReal.add_le_add_iff_left (measure_ne_top γ univ)).mp (e.trans_eq (add_zero _).symm)

omit [IsDirectedOrder J] in
theorem covered_le (a : Subplan μ ν γ) (b : Covered F γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g)
    {s : Set Z} (hs : MeasurableSet s) :
    γ.fst.map g s ≤ ⨆ i, seen g (F i) μ ν s := by
  obtain ⟨t, ht, e⟩ := b
  have mono : Monotone fun n => agreementSet (F (t n)) := (event_mono h).comp ht
  rw [Measure.map_apply q hs, Measure.fst_apply (q hs),
    ← Measure.restrict_eq_self_of_ae_mem e,
    Measure.restrict_iUnion_apply_eq_iSup mono.directed_le (measurable_fst (q hs))]
  apply iSup_le
  intro n
  have c := Measure.le_iff'.mp ((a.of_le Measure.restrict_le_self).seen_le
    (m (t n)) q (p (t n)) (ae_restrict_mem (measurable_agreementSet (m (t n))))) s
  rw [Measure.map_apply q hs, Measure.fst_apply (q hs)] at c
  exact c.trans (le_iSup (fun i => seen g (F i) μ ν s) (t n))

/-- Every maximum gives the same observed measure. On each measurable
region it realizes the supremum of the common masses seen at the stages. -/
theorem Optimal.local_sup (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g)
    {s : Set Z} (hs : MeasurableSet s) :
    γ.fst.map g s = ⨆ i, seen g (F i) μ ν s := by
  letI := a.1.finite
  refine le_antisymm (covered_le a.1 a.2.1 h m q p hs) ?_
  apply (ENNReal.add_le_add_iff_right (measure_ne_top (γ.fst.map g) sᶜ)).mp
  rw [measure_add_measure_compl hs, Measure.map_apply q MeasurableSet.univ, preimage_univ,
    Measure.fst_univ, a.2.2]
  apply le_trans (add_le_add le_rfl (covered_le a.1 a.2.1 h m q p hs.compl))
  rw [ENNReal.iSup_add_iSup]
  · apply iSup_le
    intro i
    rw [measure_add_measure_compl hs, seen_mass q]
    exact le_iSup (fun j => capacity (F j) μ ν) i
  intro i j
  obtain ⟨k, u, v⟩ := exists_ge_ge i j
  exact ⟨k, add_le_add
    (Measure.le_iff'.mp (seen_mono (m i) (m k) q (h i k u) (p k)) s)
    (Measure.le_iff'.mp (seen_mono (m j) (m k) q (h j k v) (p k)) sᶜ)⟩

theorem Optimal.stage_le (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) (i : J) :
    seen g (F i) μ ν ≤ γ.fst.map g := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [a.local_sup h m q p hs]
  exact le_iSup (fun j => seen g (F j) μ ν s) i

theorem Optimal.projected_le (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) (i : J) :
    projected g (F i) μ ν ≤ accumulated g μ ν γ := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI := seen_finite (μ := μ) (ν := ν) q (F i)
  exact difference_le (base_le_seen (m i) q (p i)) (a.stage_le h m q p i)

variable [Nonempty J]

/-- The exact positive decomposition on the terminal label space. -/
theorem Optimal.decompose (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    boundary g μ ν γ + accumulated g μ ν γ = omega g μ ν := by
  letI := a.1.finite
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  let i := Classical.arbitrary J
  have e := (base_le_seen (m i) q (p i)).trans (a.stage_le h m q p i)
  have d := difference e (a.1.common q (a.2.1.support p))
  rw [← a.common q p, Measure.add_sub_cancel] at d
  rw [omega, ← a.common q p]
  exact d

/-- Existence of the variation limit requires no terminal continuity assumption. -/
theorem Optimal.converges (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    Tendsto (fun i => (accumulated g μ ν γ - projected g (F i) μ ν) univ) atTop (𝓝 0) := by
  letI := a.1.finite
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have e := cap_limit h m μ ν
  rw [← a.2.2] at e
  apply (tendsto_difference (measure_ne_top γ univ) e).congr
  intro i
  letI := seen_finite (μ := μ) (ν := ν) q (F i)
  rw [accumulated, projected, variation_eq (base_le_seen (m i) q (p i)) (a.stage_le h m q p i),
    seen_mass q, Measure.map_apply q MeasurableSet.univ, preimage_univ, Measure.fst_univ]

omit [IsDirectedOrder J] [Nonempty J] [IsFiniteMeasure ν] [MeasurableEq Y]
  [StandardBorelSpace X] [Nonempty X] in
theorem Optimal.mass (a : Optimal F μ ν γ) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    capacity g (μ - γ.fst) (ν - γ.snd) + γ univ = capacity g μ ν := by
  have e := congrArg (fun η : Measure Z => η univ) (a.common q p)
  change (boundary g μ ν γ + γ.fst.map g) univ = _ at e
  rw [Measure.add_apply, Measure.map_apply q MeasurableSet.univ,
    preimage_univ, Measure.fst_univ] at e
  exact e

theorem Optimal.continuity_iff (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 0) ↔
      capacity g (μ - γ.fst) (ν - γ.snd) = 0 := by
  letI := a.1.finite
  rw [gap_iff h m q p]
  have e := cap_limit h m μ ν
  rw [← a.2.2] at e
  constructor
  · intro b
    apply (ENNReal.add_left_inj (measure_ne_top γ univ)).mp
    rw [a.mass q p, zero_add, tendsto_nhds_unique e b]
  intro b
  rw [← a.mass q p, b, zero_add]
  exact e

#print axioms Optimal.separated
#print axioms Optimal.local_sup
#print axioms Optimal.decompose
#print axioms Optimal.converges
#print axioms Optimal.continuity_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
