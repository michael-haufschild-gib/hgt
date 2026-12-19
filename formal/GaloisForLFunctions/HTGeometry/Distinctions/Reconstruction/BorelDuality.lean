import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelUnary

/-!
# Duality between matched pairs and surviving unary tests

The largest mass that can be matched at countably many stages equals the
smallest error of a single test readable separately at every stage. Both
extrema are attained. The terminal formula holds for every pair of laws
absolutely continuous with respect to a fixed reference iff every such
test is still readable at the terminal observer.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic (Coarsening Refines)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ ν ρ : Measure X} {γ : Measure (X × X)} {B : Set X}
  {f : X → Y} {g : X → Z} {F : J → X → Y}

/-- The cost of calling the second law on the region B. -/
def error (μ ν : Measure X) (B : Set X) : ℝ≥0∞ := μ B + ν Bᶜ

/-- One source test, with a possibly different decoder at each stage. -/
def Survives (ρ : Measure X) (F : J → X → Y) (B : Set X) : Prop :=
  MeasurableSet B ∧ ∀ i, Readable ρ (F i) B

/-- No surviving binary question disappears at the terminal observer. -/
def CompleteAt (ρ : Measure X) (F : J → X → Y) (g : X → Z) : Prop :=
  ∀ B, Survives ρ F B → Readable ρ g B

private theorem agree (a : Subplan μ ν γ) (u : μ ≪ ρ) (v : ν ≪ ρ) (r : Readable ρ f B) :
    ∀ᵐ z ∂γ, z ∈ agreementSet f → (z.1 ∈ B ↔ z.2 ∈ B) := by
  obtain ⟨C, _, e⟩ := r
  have l : ∀ᵐ x ∂γ.fst, x ∈ B ↔ f x ∈ C :=
    e.filter_mono ((ae_mono a.1).trans u.ae_le)
  have k : ∀ᵐ x ∂γ.snd, x ∈ B ↔ f x ∈ C :=
    e.filter_mono ((ae_mono a.2).trans v.ae_le)
  have d := ae_of_ae_map (μ := γ) measurable_fst.aemeasurable l
  have b := ae_of_ae_map (μ := γ) measurable_snd.aemeasurable k
  filter_upwards [d, b] with z i j
  intro h
  change f z.1 = f z.2 at h
  rw [i, j, h]

variable [Preorder J]

theorem Covered.error (a : Subplan μ ν γ) (c : Covered F γ)
    (u : μ ≪ ρ) (v : ν ≪ ρ) (r : Survives ρ F B) : error γ.fst γ.snd B = γ univ := by
  obtain ⟨t, _, w⟩ := c
  have e : ∀ᵐ z ∂γ, ∀ n, z ∈ agreementSet (F (t n)) → (z.1 ∈ B ↔ z.2 ∈ B) :=
    ae_all_iff.mpr fun n => agree a u v (r.2 (t n))
  have k : γ.fst B = γ.snd B := by
    rw [Measure.fst_apply r.1, Measure.snd_apply r.1]
    apply measure_congr
    filter_upwards [w, e] with z b d
    obtain ⟨n, p⟩ := mem_iUnion.mp b
    exact propext (d n p)
  rw [Borel.error, k, measure_add_measure_compl r.1, Measure.snd_univ]

theorem weak_duality (a : Subplan μ ν γ) (c : Covered F γ)
    (u : μ ≪ ρ) (v : ν ≪ ρ) (r : Survives ρ F B) : γ univ ≤ error μ ν B := by
  rw [← c.error a u v r]
  exact add_le_add (Measure.le_iff'.mp a.1 _) (Measure.le_iff'.mp a.2 _)

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  [IsDirectedOrder J] [Nonempty J]

/-- Every maximal covered plan admits a minimum error test. The two
marginal inequalities become equalities precisely on its error regions. -/
theorem Optimal.certificate (a : Optimal F μ ν γ) (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (u : μ ≪ ρ) (v : ν ≪ ρ) :
    ∃ B, Survives ρ F B ∧ error μ ν B = γ univ := by
  letI := a.1.finite
  obtain ⟨B, b, s, r⟩ := common_separator ρ h m (a.separated h m)
  have k : Survives ρ F B := ⟨b, r⟩
  refine ⟨B, k, le_antisymm ?_ (weak_duality a.1 a.2.1 u v k)⟩
  rw [separates_iff, Measure.sub_apply b a.1.1, Measure.sub_apply b.compl a.1.2,
    tsub_eq_zero_iff_le, tsub_eq_zero_iff_le] at s
  rw [← a.2.1.error a.1 u v k]
  exact add_le_add s.1 s.2

/-- A maximum and a minimum with a common value. The matching and the
decoder at a given stage need not themselves be optimal at that stage. -/
theorem duality (h : Coarsening F) (m : ∀ i, Measurable (F i)) (u : μ ≪ ρ) (v : ν ≪ ρ) :
    ∃ γ B, Subplan μ ν γ ∧ Covered F γ ∧ Survives ρ F B ∧
      γ univ = error μ ν B ∧ γ univ = ⨆ i, capacity (F i) μ ν := by
  obtain ⟨γ, a, c, e⟩ := maximum h m μ ν
  have k : Optimal F μ ν γ := ⟨a, c, e⟩
  obtain ⟨B, r, b⟩ := k.certificate h m u v
  exact ⟨γ, B, a, c, r, b.symm, e⟩

/-- The limiting variation gap is exactly the largest improvement over
the terminal testing cost achieved by one surviving yes/no question. -/
theorem maximal_improvement (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) (u : μ ≪ ρ) (v : ν ≪ ρ) :
    ∃ B, Survives ρ F B ∧ (∀ A, Survives ρ F A → error μ ν B ≤ error μ ν A) ∧
      Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 (capacity g μ ν - error μ ν B)) := by
  obtain ⟨γ, B, a, c, r, e, w⟩ := duality h m u v
  refine ⟨B, r, fun A s => e.symm.trans_le (weak_duality a c u v s), ?_⟩
  rw [← e, w]
  have t := (ENNReal.tendsto_sub (Or.inl (capacity_finite g μ ν))).comp
    (tendsto_const_nhds.prodMk_nhds (cap_limit h m μ ν))
  exact t.congr fun i => (gap_eq (m i) q (p i)).symm

/-- Tests and laws are quantified with respect to the same fixed reference.
There is no countability restriction on the directed index. -/
theorem reference_iff (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) (ρ : Measure X) [IsFiniteMeasure ρ] :
    (∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], μ ≪ ρ → ν ≪ ρ →
      Tendsto (fun i => gap g (F i) μ ν) atTop (𝓝 0)) ↔ CompleteAt ρ F g := by
  constructor
  · intro t B b
    rw [readable_iff q b.1]
    have k := (gap_iff h m q p).mp (t (ρ.restrict Bᶜ) (ρ.restrict B)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    have e : Tendsto (fun i => capacity (F i) (ρ.restrict Bᶜ) (ρ.restrict B))
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun i => ((readable_iff (m i) b.1).mp (b.2 i)).symm
    exact tendsto_nhds_unique k e
  intro t μ ν _ _ u v
  obtain ⟨γ, a, c, e⟩ := maximum h m μ ν
  have k : Optimal F μ ν γ := ⟨a, c, e⟩
  obtain ⟨B, b, s, r⟩ := common_separator ρ h m (k.separated h m)
  exact (k.continuity_iff h m q p).mpr ((t B ⟨b, r⟩).separates q s
    ((Measure.absolutelyContinuous_of_le Measure.sub_le).trans u)
    ((Measure.absolutelyContinuous_of_le Measure.sub_le).trans v))

theorem all_laws_iff (h : Coarsening F) (m : ∀ i, Measurable (F i))
    (q : Measurable g) (p : ∀ i, Refines (F i) g) :
    ContinuousDefect F g ↔ ∀ (ρ : Measure X) [IsFiniteMeasure ρ], CompleteAt ρ F g := by
  constructor
  · exact fun t ρ _ => (reference_iff h m q p ρ).mp fun μ ν _ _ _ _ => t μ ν
  intro t μ ν _ _
  exact (reference_iff h m q p (μ + ν)).mpr (t _) μ ν
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))

#print axioms weak_duality
#print axioms duality
#print axioms maximal_improvement
#print axioms reference_iff
#print axioms all_laws_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
