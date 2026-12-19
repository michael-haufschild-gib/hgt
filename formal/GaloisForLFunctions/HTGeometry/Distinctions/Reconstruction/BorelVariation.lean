import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelCofinality

/-!
# Comparing the observed defects on the terminal answers

Match the common output mass and read its first marginal at the terminal
observer. This prescription is canonical and equals ordinary pushforward
whenever a measurable transition is specified. The projected defect is
dominated by the terminal one, so their variation distance is the mass of
their positive difference. The common source mass cancels exactly.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic (Refines Coarsening Realized)
open MarkedMeasure (omega)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {f k : X → Y} {g : X → Z} {μ ν : Measure X} {γ : Measure (X × X)}

theorem base_le (h : Measurable f) (μ ν : Measure X) :
    (μ ⊓ ν).map f ≤ μ.map f ⊓ ν.map f :=
  le_inf (Measure.map_mono inf_le_left h) (Measure.map_mono inf_le_right h)

/-- The common submeasure disappears from the comparison. -/
theorem difference {a b c : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (p : a ≤ b) (q : b ≤ c) : c - b + (b - a) = c - a := by
  have e : c - b + (b - a) + a = c - a + a := by
    rw [add_assoc, Measure.sub_add_cancel_of_le p, Measure.sub_add_cancel_of_le q,
      Measure.sub_add_cancel_of_le (p.trans q)]
  exact le_antisymm (cancel_right e.le) (cancel_right e.ge)

theorem difference_le {a b c : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (p : a ≤ b) (q : b ≤ c) : b - a ≤ c - a :=
  (Measure.le_add_left le_rfl).trans_eq (difference p q)

theorem variation_eq {a b c : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (p : a ≤ b) (q : b ≤ c) :
    (c - a - (b - a)) univ = c univ - b univ := by
  rw [← difference p q, Measure.add_sub_cancel, Measure.sub_apply MeasurableSet.univ q]

theorem capacity_finite (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] :
    capacity f μ ν ≠ ∞ :=
  ((Measure.le_iff'.mp (inf_le_left (a := μ.map f) (b := ν.map f)) univ).trans_lt
    (measure_lt_top _ _)).ne

variable [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Common answers at the finer stage, expressed on the terminal label space. -/
def seen (g : X → Z) (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure Z := (lift f μ ν).fst.map g

def projected (g : X → Z) (f : X → Y) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Measure Z := seen g f μ ν - (μ ⊓ ν).map g

theorem seen_mass (q : Measurable g) (f : X → Y) :
    seen g f μ ν univ = capacity f μ ν := by
  rw [seen, Measure.map_apply q MeasurableSet.univ, preimage_univ, Measure.fst_univ, lift_mass]

theorem seen_finite (q : Measurable g) (f : X → Y) : IsFiniteMeasure (seen g f μ ν) :=
  ⟨(seen_mass q f).trans_lt (lt_top_iff_ne_top.mpr (capacity_finite f μ ν))⟩

variable [MeasurableEq Y]

/-- Order on observed measures persists under every measurable coarsening
of the fibres. A measurable map between the answer alphabets is unnecessary. -/
theorem push_le (h : Measurable f) (q : Measurable g) (p : Refines f g)
    (e : μ.map f ≤ ν.map f) : μ.map g ≤ ν.map g := by
  have a := lift_plan h μ ν
  letI := a.finite
  have b : (lift f μ ν).fst = μ := by
    apply Measure.eq_of_le_of_measure_univ_eq a.1
    rw [Measure.fst_univ, lift_mass, capacity, inf_eq_left.mpr e,
      Measure.map_apply h MeasurableSet.univ, preimage_univ]
  have c := projected_equal q ((lift_support h μ ν).mono fun _ t => agreementSet_mono p t)
  rw [b] at c
  exact c.trans_le (Measure.map_mono a.2 q)

theorem Subplan.seen_le (a : Subplan μ ν γ) (h : Measurable f) (q : Measurable g)
    (p : Refines f g) (s : ∀ᵐ z ∂γ, z ∈ agreementSet f) : γ.fst.map g ≤ seen g f μ ν := by
  letI := a.finite
  letI := (lift_plan h μ ν).finite
  apply push_le h q p
  rw [lift_full h]
  exact a.common h s

theorem seen_mono (h : Measurable f) (m : Measurable k) (q : Measurable g)
    (e : Refines f k) (p : Refines k g) :
    seen g f μ ν ≤ seen g k μ ν :=
  (lift_plan h μ ν).seen_le m q p ((lift_support h μ ν).mono fun _ t => agreementSet_mono e t)

theorem base_le_seen (h : Measurable f) (q : Measurable g) (p : Refines f g) :
    (μ ⊓ ν).map g ≤ seen g f μ ν := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI := (lift_plan h μ ν).finite
  apply push_le h q p
  rw [lift_full h]
  exact base_le h _ _

theorem seen_le (h : Measurable f) (q : Measurable g) (p : Refines f g) :
    seen g f μ ν ≤ μ.map g ⊓ ν.map g :=
  (lift_plan h μ ν).common q ((lift_support h μ ν).mono fun _ t => agreementSet_mono p t)

/-- With an actual transition on answer labels the canonical projection is
exactly pushforward of the measure-lattice defect. -/
theorem project_map (h : Measurable f) {r : Y → Z} (hr : Measurable r) :
    projected (r ∘ f) f μ ν = (omega f μ ν).map r := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have e : (omega f μ ν).map r + (μ ⊓ ν).map (r ∘ f) = seen (r ∘ f) f μ ν := by
    rw [seen, ← Measure.map_map hr h, ← Measure.map_map hr h, ← Measure.map_add _ _ hr,
      omega, Measure.sub_add_cancel_of_le (base_le h μ ν), lift_full h]
  rw [projected, ← e, Measure.add_sub_cancel]

theorem projected_le (h : Measurable f) (q : Measurable g) (p : Refines f g) :
    projected g f μ ν ≤ omega g μ ν := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI := seen_finite (μ := μ) (ν := ν) q f
  exact difference_le (base_le_seen h q p) (seen_le h q p)

/-- The variation norm of the positive remainder. -/
def gap (g : X → Z) (f : X → Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ℝ≥0∞ := (omega g μ ν - projected g f μ ν) univ

theorem gap_eq (h : Measurable f) (q : Measurable g) (p : Refines f g) :
    gap g f μ ν = capacity g μ ν - capacity f μ ν := by
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  letI := seen_finite (μ := μ) (ν := ν) q f
  rw [gap, omega, projected, variation_eq (base_le_seen h q p) (seen_le h q p), seen_mass q]
  rfl

variable [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J → X → Y}

omit [IsDirectedOrder J] [Nonempty J] in
theorem tendsto_difference {a : ℝ≥0∞} {b : J → ℝ≥0∞} (fin : a ≠ ∞)
    (e : Tendsto b atTop (𝓝 a)) : Tendsto (fun i => a - b i) atTop (𝓝 0) := by
  have t := (ENNReal.tendsto_sub (Or.inl fin)).comp (tendsto_const_nhds.prodMk_nhds e)
  rw [tsub_self] at t
  exact t

theorem gap_iff (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 0) ↔
      Tendsto (fun i => capacity (F i) μ ν) atTop (𝓝 (capacity g μ ν)) := by
  have a (i : J) := gap_eq (μ := μ) (ν := ν) (m i) q (p i)
  constructor
  · intro e
    have b := cap_limit h m μ ν
    have c : Tendsto (fun _ : J => capacity g μ ν) atTop
        (𝓝 (0 + ⨆ i, capacity (F i) μ ν)) :=
      (e.add b).congr fun i => by rw [a, tsub_add_cancel_of_le (capacity_mono (m i) q (p i) μ ν)]
    rw [zero_add] at c
    rw [← tendsto_nhds_unique c tendsto_const_nhds]
    exact b
  exact fun e => (tendsto_difference (capacity_finite g μ ν) e).congr fun i => (a i).symm

theorem continuity_iff (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 0) ↔
      ∃ η : Measure (X × X), Subplan μ ν η ∧ Covered F η ∧ η univ = capacity g μ ν :=
  (gap_iff h m q p).trans (coverage_iff h m q p μ ν)

/-- Universal convergence of projected defects in variation. -/
def ContinuousDefect (F : J → X → Y) (g : X → Z) : Prop :=
  ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 0)

theorem countable_iff [MeasurableEq Z] [(atTop : Filter J).IsCountablyGenerated]
    (h : Coarsening F) (m : ∀ i, Measurable (F i)) (q : Measurable g)
    (p : ∀ i, Refines (F i) g) : ContinuousDefect F g ↔ Realized F g := by
  rw [← universal_cap h m q p]
  exact ⟨fun a μ ν _ _ => (gap_iff h m q p).mp (a μ ν),
    fun a μ ν _ _ => (gap_iff h m q p).mpr (a μ ν)⟩

#print axioms push_le
#print axioms project_map
#print axioms projected_le
#print axioms gap_eq
#print axioms continuity_iff
#print axioms countable_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
