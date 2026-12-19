import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.BorelBoundary

/-!
# Unary tests of a directed tower

A test is readable if membership is determined by the answer up to a null
set of the reference law. A pair separated by each observer admits one
source separator readable at every stage. Take the largest readable
separator at each stage and their essential intersection. Directedness
makes the latter readable from every finer answer.
-/

open scoped Classical ENNReal
open Filter Topology MeasureTheory Set
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel

open Atomic (Coarsening Refines)

variable {X Y Z J : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ ν ρ : Measure X} {B : Set X} {f : X → Y} {g : X → Z} {F : J → X → Y}

/-- The observer determines one yes/no question almost surely. -/
def Readable (ρ : Measure X) (f : X → Y) (B : Set X) : Prop :=
  ∃ C : Set Y, MeasurableSet C ∧ ∀ᵐ x ∂ρ, x ∈ B ↔ f x ∈ C

/-- Membership is false on the first law and true on the second. -/
def Separates (μ ν : Measure X) (B : Set X) : Prop :=
  (∀ᵐ x ∂μ, x ∉ B) ∧ ∀ᵐ x ∂ν, x ∈ B

theorem separates_iff : Separates μ ν B ↔ μ B = 0 ∧ ν Bᶜ = 0 := by
  change (Bᶜ ∈ ae μ ∧ B ∈ ae ν) ↔ _
  rw [mem_ae_iff, mem_ae_iff, compl_compl]

theorem zero_iff (h : Measurable f) :
    capacity f μ ν = 0 ↔ ∃ C, MeasurableSet C ∧ Separates μ ν (f ⁻¹' C) := by
  have e : capacity f μ ν = 0 ↔ μ.map f ⟂ₘ ν.map f := by
    rw [capacity, Measure.measure_univ_eq_zero, Measure.mutuallySingular_iff_disjoint, disjoint_iff]
    rfl
  rw [e, Measure.MutuallySingular]
  apply exists_congr
  intro C
  apply and_congr_right
  intro m
  rw [separates_iff, Measure.map_apply h m, Measure.map_apply h m.compl, preimage_compl]

theorem Separates.congr {A : Set X} (s : Separates μ ν B) (u : μ ≪ ρ) (v : ν ≪ ρ)
    (e : ∀ᵐ x ∂ρ, x ∈ B ↔ x ∈ A) : Separates μ ν A :=
  ⟨(s.1.and (e.filter_mono u.ae_le)).mono fun _ a b => a.1 (a.2.mpr b),
    (s.2.and (e.filter_mono v.ae_le)).mono fun _ a => a.2.mp a.1⟩

theorem Readable.separates (r : Readable ρ f B) (h : Measurable f) (s : Separates μ ν B)
    (u : μ ≪ ρ) (v : ν ≪ ρ) : capacity f μ ν = 0 := by
  obtain ⟨C, m, e⟩ := r
  exact (zero_iff h).mpr ⟨C, m, s.congr u v e⟩

theorem readable_iff (h : Measurable f) (b : MeasurableSet B) :
    Readable ρ f B ↔ capacity f (ρ.restrict Bᶜ) (ρ.restrict B) = 0 := by
  have s : Separates (ρ.restrict Bᶜ) (ρ.restrict B) B := by
    rw [separates_iff, Measure.restrict_apply b, Measure.restrict_apply b.compl,
      inter_compl_self, compl_inter_self, measure_empty]
    exact ⟨rfl, rfl⟩
  refine ⟨fun r => r.separates h s (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self), ?_⟩
  intro e
  obtain ⟨C, m, t⟩ := (zero_iff h).mp e
  refine ⟨C, m, ?_⟩
  rw [← Measure.restrict_compl_add_restrict (μ := ρ) b, ae_add_measure_iff]
  exact ⟨(s.1.and t.1).mono fun _ a => iff_of_false a.1 a.2,
    (s.2.and t.2).mono fun _ a => iff_of_true a.1 a.2⟩

theorem Readable.iUnion {A : ℕ → Set X} (r : ∀ n, Readable ρ f (A n)) :
    Readable ρ f (⋃ n, A n) := by
  choose C m e using r
  refine ⟨⋃ n, C n, MeasurableSet.iUnion m, (ae_all_iff.mpr e).mono fun x a => ?_⟩
  rw [mem_iUnion, mem_iUnion]
  exact exists_congr a

theorem Readable.iInter {A : ℕ → Set X} (r : ∀ n, Readable ρ f (A n)) :
    Readable ρ f (⋂ n, A n) := by
  choose C m e using r
  refine ⟨⋂ n, C n, MeasurableSet.iInter m, (ae_all_iff.mpr e).mono fun x a => ?_⟩
  rw [mem_iInter, mem_iInter]
  exact forall_congr' a

theorem Separates.iUnion {A : ℕ → Set X} (r : ∀ n, Separates μ ν (A n)) :
    Separates μ ν (⋃ n, A n) := by
  have e : ∀ᵐ x ∂μ, ∀ n, x ∉ A n := ae_all_iff.mpr fun n => (r n).1
  exact ⟨e.mono fun _ a b => (mem_iUnion.mp b).elim fun n t => a n t,
    (r 0).2.mono fun _ a => mem_iUnion.mpr ⟨0, a⟩⟩

theorem Separates.iInter {A : ℕ → Set X} (r : ∀ n, Separates μ ν (A n)) :
    Separates μ ν (⋂ n, A n) := by
  have e : ∀ᵐ x ∂ν, ∀ n, x ∈ A n := ae_all_iff.mpr fun n => (r n).2
  exact ⟨(r 0).1.mono fun _ a b => a (mem_iInter.mp b 0),
    e.mono fun _ a => mem_iInter.mpr a⟩

variable [IsFiniteMeasure ρ]

/-- A countable subfamily covers every member modulo null sets.
The exceptional set can depend on the member being covered. -/
theorem countable_cover [Nonempty J] {A : J → Set X} (m : ∀ i, MeasurableSet (A i))
    (ρ : Measure X) [IsFiniteMeasure ρ] :
    ∃ t : ℕ → J, ∀ i, ∀ᵐ x ∂ρ, x ∈ A i → x ∈ ⋃ n, A (t n) := by
  obtain ⟨D, d, c, a⟩ := Measure.exists_ae_subset_biUnion_countable ρ (C := range A)
    (by rintro _ ⟨i, rfl⟩; exact m i)
  let j := Classical.arbitrary J
  obtain ⟨w, e⟩ := (c.insert (A j)).exists_eq_range ⟨A j, mem_insert _ _⟩
  have sub (n : ℕ) : w n ∈ range A := by
    have k : w n ∈ insert (A j) D := e.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp k with u | u
    · exact ⟨j, u.symm⟩
    exact d u
  have choose (n : ℕ) : ∃ i, A i = w n := sub n
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice choose
  refine ⟨t, fun i => (a (A i) (mem_range_self i)).mono ?_⟩
  intro x k b
  obtain ⟨s, h, p⟩ := mem_sUnion.mp (k b)
  have z : s ∈ range w := e ▸ mem_insert_of_mem (A j) h
  obtain ⟨n, rfl⟩ := z
  exact mem_iUnion.mpr ⟨n, by rw [ht]; exact p⟩

/-- Largest readable separator up to null sets. -/
theorem largest (ρ : Measure X) [IsFiniteMeasure ρ] (h : Measurable f)
    (z : capacity f μ ν = 0) :
    ∃ A : Set X, MeasurableSet A ∧ Separates μ ν A ∧ Readable ρ f A ∧
      ∀ B : Set X, MeasurableSet B → Separates μ ν B → Readable ρ f B →
        ∀ᵐ x ∂ρ, x ∈ B → x ∈ A := by
  let K := {A : Set X // MeasurableSet A ∧ Separates μ ν A ∧ Readable ρ f A}
  obtain ⟨C, m, e⟩ := (zero_iff h).mp z
  letI : Nonempty K := ⟨⟨f ⁻¹' C, h m, e, C, m, Eventually.of_forall fun _ => Iff.rfl⟩⟩
  obtain ⟨t, a⟩ := countable_cover (A := fun i : K => i.val) (fun i => i.property.1) ρ
  exact ⟨⋃ n, (t n).val, MeasurableSet.iUnion fun n => (t n).property.1,
    Separates.iUnion fun n => (t n).property.2.1, Readable.iUnion fun n => (t n).property.2.2,
    fun B b s r => a ⟨B, b, s, r⟩⟩

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]

theorem Readable.finer (r : Readable ρ g B) (b : MeasurableSet B)
    (m : Measurable f) (q : Measurable g) (p : Refines f g) : Readable ρ f B := by
  rw [readable_iff m b]
  exact le_antisymm ((capacity_mono m q p _ _).trans_eq ((readable_iff q b).mp r)) bot_le

variable [Preorder J] [IsDirectedOrder J] [Nonempty J]

/-- A single separator works modulo the reference law at all stages.
No common exceptional set for uncountably many stages is asserted. -/
theorem common_separator (ρ : Measure X) [IsFiniteMeasure ρ] (h : Coarsening F)
    (m : ∀ i, Measurable (F i)) (z : ∀ i, capacity (F i) μ ν = 0) :
    ∃ B : Set X, MeasurableSet B ∧ Separates μ ν B ∧ ∀ i, Readable ρ (F i) B := by
  choose A a s r d using fun i => largest ρ (m i) (z i)
  have mono (i j : J) (p : i ≤ j) : ∀ᵐ x ∂ρ, x ∈ A j → x ∈ A i :=
    d i (A j) (a j) (s j) ((r j).finer (a j) (m i) (m j) (h i j p))
  obtain ⟨t, c⟩ := countable_cover (A := fun i => (A i)ᶜ) (fun i => (a i).compl) ρ
  have low (i : J) : ∀ᵐ x ∂ρ, x ∈ ⋂ n, A (t n) → x ∈ A i := by
    refine (c i).mono fun x e b => ?_
    by_contra k
    obtain ⟨n, u⟩ := mem_iUnion.mp (e k)
    exact u (mem_iInter.mp b n)
  refine ⟨⋂ n, A (t n), MeasurableSet.iInter fun n => a (t n),
    Separates.iInter fun n => s (t n), fun i => ?_⟩
  choose w u v using fun n => exists_ge_ge i (t n)
  have hi : ∀ n, Readable ρ (F i) (A (w n)) :=
    fun n => (r (w n)).finer (a _) (m i) (m _) (h _ _ (u n))
  obtain ⟨C, b, e⟩ := Readable.iInter hi
  have l : ∀ᵐ x ∂ρ, ∀ n, x ∈ ⋂ j, A (t j) → x ∈ A (w n) := ae_all_iff.mpr fun n => low _
  have k : ∀ᵐ x ∂ρ, ∀ n, x ∈ A (w n) → x ∈ A (t n) := ae_all_iff.mpr fun n => mono _ _ (v n)
  refine ⟨C, b, ?_⟩
  filter_upwards [l, k, e] with x l' k' e'
  exact Iff.trans ⟨fun b' => mem_iInter.mpr fun n => l' n b',
    fun b' => mem_iInter.mpr fun n => k' n (mem_iInter.mp b' n)⟩ e'

#print axioms readable_iff
#print axioms largest
#print axioms common_separator

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Borel
