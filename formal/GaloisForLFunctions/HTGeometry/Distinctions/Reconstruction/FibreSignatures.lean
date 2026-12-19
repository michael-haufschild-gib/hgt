import GaloisForLFunctions.HTGeometry.ConstitutiveTVConflictColoring
import GaloisForLFunctions.HTGeometry.Distinctions.DistanceOfTwoTests

/-!
# Identifying an observer from restricted overlap defects

Keep the table of pair defects at each output. Forget output labels, repetitions and
zero tables. The only possible obstruction is already visible among observers merging
a single region and leaving its exterior exact.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction

open _root_.HTGeometry Statements Tests

universe u

variable {X : Type u} {Y Z : Type*} {s t : Set X} {x y : X}

theorem read_eq_iff {f : X → Y} {g : X → Z} :
    read f = read g ↔ ∀ x y, f x = f y ↔ g x = g y := by
  rw [← Geometry.zero]
  change Geometry.distance (read f) (read g) = ∅ ↔ _
  simp only [Set.eq_empty_iff_forall_notMem, agrees_at]

/-- Collapse a single region. The remaining answers retain individual identities. -/
def merge (s : Set X) (x : X) : Option X := if x ∈ s then none else some x

theorem merge_none : merge s x = none ↔ x ∈ s := by simp [merge]

theorem merge_pair (h : x ≠ y) :
    merge s x = merge s y ↔ x ∈ s ∧ y ∈ s := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [merge, hx, hy, h]

theorem merge_injective_on_regions (hs : s.Nontrivial)
    (h : read (merge s) = read (merge t)) : s = t := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs
  have test (z : X) (hz : x ≠ z) : x ∈ s ∧ z ∈ s ↔ x ∈ t ∧ z ∈ t := by
    rw [← merge_pair hz, ← merge_pair hz, read_eq_iff.mp h]
  have ht := ((test y hxy).mp ⟨hx, hy⟩).1
  ext z
  by_cases hz : x = z
  · exact hz ▸ iff_of_true hx ht
  exact ⟨fun k => ((test z hz).mp ⟨hx, k⟩).2, fun k => ((test z hz).mpr ⟨ht, k⟩).2⟩

variable [Fintype X] [DecidableEq Y] [DecidableEq Z] (H : Set (X → ℝ))

/-- One table of defects on the prescribed family of source profiles. -/
def table (f : X → Y) (k : Y) : H → H → ℝ :=
  fun a b => finiteOverlapDefect a.val b.val f k

/-- The anonymous record. Adjoining zero makes empty and unused outputs immaterial. -/
def record (f : X → Y) : Set (H → H → ℝ) := insert 0 (Set.range (table H f))

/-- The table predicted for a proposed fibre, computed solely from its members. -/
def signature (s : Set X) := table H (merge s) none

theorem table_eq_signature (f : X → Y) (k : Y) :
    table H f k = signature H {x | f x = k} := by
  funext a b
  simp only [signature, table, finiteOverlapDefect, finiteSignedFiberMass, merge_none,
    Set.mem_setOf_eq]

/-- Exact readings have zero defect at every isolated output. -/
theorem singleton_table {f : X → Y} {k : Y} (h : {x | f x = k}.Subsingleton) :
    table H f k = 0 := by
  funext a b
  apply (finiteOverlapDefect_eq_zero_iff_fiberSignCompatible a.val b.val f k).mpr
  intro x y hx hy
  rw [show x = y from h hx hy]
  exact mul_self_nonneg _

theorem merge_outside (s : Set X) (x : X) : table H (merge s) (some x) = 0 := by
  apply singleton_table H
  intro y hy z hz
  have m (a : X) (ha : merge s a = some x) : a = x := by
    by_cases k : a ∈ s <;> simp [merge, k] at ha
    exact ha
  exact (m y hy).trans (m z hz).symm

theorem empty_signature : signature H ∅ = 0 := by
  apply singleton_table H
  intro x hx
  exact (merge_none.mp hx).elim

theorem merge_record (s : Set X) : record H (merge s) = {0, signature H s} := by
  ext r
  constructor
  · rintro (h | ⟨_ | x, rfl⟩)
    · exact Or.inl h
    · exact Or.inr rfl
    exact Or.inl (merge_outside H s x)
  rintro (h | h)
  · exact Or.inl h
  exact Or.inr ⟨none, Eq.symm h⟩

/-- Distinct candidate regions must have different tables whenever one contains a pair. -/
def SeparatesRegions : Prop :=
  ∀ ⦃s t : Set X⦄, s.Nontrivial → signature H s = signature H t → s = t

/-- The decoder reads off *all* nonsingleton fibres directly from the anonymous record. -/
theorem decode (h : SeparatesRegions H) (f : X → Y) (hs : s.Nontrivial) :
    signature H s ∈ record H f ↔ ∃ k, s = {x | f x = k} := by
  constructor
  · rintro (hz | ⟨k, hk⟩)
    · have e := h hs (hz.trans (empty_signature H).symm)
      obtain ⟨x, hx, _⟩ := hs
      exact (show x ∈ (∅ : Set X) from e ▸ hx).elim
    exact ⟨k, h hs (hk.symm.trans (table_eq_signature H f k))⟩
  rintro ⟨k, rfl⟩
  exact Or.inr ⟨k, table_eq_signature H f k⟩

private theorem carry (h : SeparatesRegions H) {p : X → Y} {q : X → Z}
    (d : record H p = record H q) {x y : X} (m : p x = p y) : q x = q y := by
  by_cases n : x = y
  · exact congrArg q n
  have hs : {z | p z = p y}.Nontrivial := ⟨x, m, y, rfl, n⟩
  have k := (decode H h p hs).mpr ⟨p y, rfl⟩
  rw [d] at k
  obtain ⟨b, hb⟩ := (decode H h q hs).mp k
  exact ((Set.ext_iff.mp hb x).mp m).trans ((Set.ext_iff.mp hb y).mp rfl).symm

theorem identify (h : SeparatesRegions H) {f : X → Y} {g : X → Z}
    (e : record H f = record H g) : read f = read g :=
  read_eq_iff.mpr fun _ _ => ⟨carry H h e, carry H h e.symm⟩

/-- A one-region experiment concentrates the entire defect at its collapsed label. -/
theorem merge_mass (s : Set X) (a b : H) :
    finiteOverlapDefectMass a.val b.val (merge s) = signature H s a b := by
  change (∑ k, table H (merge s) k a b) = table H (merge s) none a b
  apply Finset.sum_eq_single none
  · rintro (_ | x) _ h
    · exact (h rfl).elim
    rw [merge_outside]
    rfl
  · exact fun k => (k (Finset.mem_univ _)).elim

/-- Complete criterion. Checking all partitions reduces to testing single regions. -/
theorem reconstruction_iff :
    (∀ f g : X → Option X, record H f = record H g → read f = read g) ↔
      SeparatesRegions H := by
  constructor
  · intro h s t hs e
    apply merge_injective_on_regions hs
    apply h
    rw [merge_record, merge_record, e]
  exact fun h _ _ e => identify H h e

#print axioms decode
#print axioms identify
#print axioms reconstruction_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction
