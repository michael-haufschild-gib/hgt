import GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Distinguishable alternatives in arbitrary experiments

For an injective change of points one must preserve the counts of all
upward-closed conditions on positive answers. Hall's theorem proves this
sufficient. For isomorphism, equality of the counts of finite conjunctions
alone suffices, even when there are infinitely many questions.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility

variable {I X Y : Type*}

def profile (A : I → X → Prop) (x : X) : Set I := {i | A i x}

def Embeds (A : I → X → Prop) (B : I → Y → Prop) : Prop :=
  ∃ e : X ↪ Y, ∀ i x, A i x → B i (e x)

def Isomorphic (A : I → X → Prop) (B : I → Y → Prop) : Prop :=
  ∃ e : X ≃ Y, ∀ i x, A i x ↔ B i (e x)

def Upward (U : Set (Set I)) : Prop := ∀ ⦃a b⦄, a ∈ U → a ⊆ b → b ∈ U

section Comparison

variable [Fintype X] [Fintype Y]

def demand (A : I → X → Prop) (U : Set (Set I)) : Finset X :=
  univ.filter fun x => profile A x ∈ U

theorem mem_demand {A : I → X → Prop} {U : Set (Set I)} {x : X} :
    x ∈ demand A U ↔ profile A x ∈ U := by
  rw [demand, mem_filter, and_iff_right (mem_univ _)]

theorem embeds_iff (A : I → X → Prop) (B : I → Y → Prop) :
    Embeds A B ↔ ∀ U, Upward U → (demand A U).card ≤ (demand B U).card := by
  constructor
  · rintro ⟨e, h⟩ U up
    apply card_le_card_of_injOn e _ (fun _ _ _ _ eq => e.injective eq)
    intro x hx
    exact mem_demand.mpr (up (mem_demand.mp hx) (fun i hi => h i x hi))
  · intro counts
    let options (x : X) := univ.filter fun y => profile A x ⊆ profile B y
    have hall (s : Finset X) : s.card ≤ (s.biUnion options).card := by
      let U : Set (Set I) := {p | ∃ x ∈ s, profile A x ⊆ p}
      have up : Upward U := by
        rintro p q ⟨x, hx, h⟩ le
        exact ⟨x, hx, h.trans le⟩
      have l : s ⊆ demand A U := fun x hx => mem_demand.mpr ⟨x, hx, Set.Subset.rfl⟩
      have r : demand B U ⊆ s.biUnion options := by
        intro y hy
        obtain ⟨x, hx, h⟩ := mem_demand.mp hy
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      exact (card_le_card l).trans ((counts U up).trans (card_le_card r))
    obtain ⟨f, inj, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
    exact ⟨⟨f, inj⟩, fun i x hx => (mem_filter.mp (h x)).2 (show i ∈ profile A x from hx)⟩

end Comparison

/-- Inclusive count restricted to a finite sample of the points. -/
def jointCount (A : I → X → Prop) (p : Finset X) (s : Finset I) : ℕ :=
  (p.filter fun x => ∀ i ∈ s, A i x).card

theorem joint_empty (A : I → X → Prop) (p : Finset X) : jointCount A p ∅ = p.card := by
  simp [jointCount]

theorem joint_yes (A : I → X → Prop) (p : Finset X) (i : I) (s : Finset I) :
    jointCount A (p.filter (A i)) s = jointCount A p (insert i s) := by
  simp only [jointCount, filter_filter, forall_mem_insert]

theorem joint_split (A : I → X → Prop) (p : Finset X) (i : I) (s : Finset I) :
    jointCount A p (insert i s) + jointCount A (p.filter fun x => ¬ A i x) s =
      jointCount A p s := by
  rw [← joint_yes]
  unfold jointCount
  convert card_filter_add_card_filter_not (s := p.filter fun x => ∀ j ∈ s, A j x) (A i)
    using 2 <;> simp only [filter_filter, and_comm]

private theorem signed_counts {A : I → X → Prop} {B : I → Y → Prop}
    {p : Finset X} {q : Finset Y} (h : ∀ s, jointCount A p s = jointCount B q s)
    (w : Set I) (s : Finset I) :
    (p.filter fun x => ∀ i ∈ s, A i x ↔ i ∈ w).card =
    (q.filter fun y => ∀ i ∈ s, B i y ↔ i ∈ w).card := by
  induction s using Finset.induction_on generalizing p q with
  | empty => simpa only [jointCount, notMem_empty, false_implies, implies_true, filter_true]
      using h ∅
  | @insert i s _ ih =>
    by_cases hi : i ∈ w
    · have more (t) : jointCount A (p.filter (A i)) t = jointCount B (q.filter (B i)) t :=
        by rw [joint_yes, joint_yes, h]
      simpa only [filter_filter, forall_mem_insert, hi, iff_true] using ih more
    · have more (t) : jointCount A (p.filter fun x => ¬ A i x) t =
          jointCount B (q.filter fun y => ¬ B i y) t := by
        apply Nat.add_left_cancel (n := jointCount A p (insert i t))
        rw [joint_split, h (insert i t), joint_split, h]
      simpa only [filter_filter, forall_mem_insert, hi, iff_false] using ih more

variable [Fintype X] [Fintype Y]

/-- A single counterexample per point reduces testing an entire answer profile
to testing finitely many questions. -/
private theorem separating (A : I → X → Prop) (w : Set I) :
    ∃ s : Finset I, ∀ x, (∀ i ∈ s, A i x ↔ i ∈ w) → profile A x = w := by
  have each (x : X) : ∃ s : Finset I, (∀ i ∈ s, A i x ↔ i ∈ w) → profile A x = w := by
    by_cases e : profile A x = w
    · exact ⟨∅, fun _ => e⟩
    obtain ⟨i, hi⟩ := not_forall.mp (mt Set.ext e)
    exact ⟨{i}, fun h => (hi (h i (mem_singleton_self _))).elim⟩
  choose s hs using each
  exact ⟨univ.biUnion s, fun x h =>
    hs x (fun i hi => h i (mem_biUnion.mpr ⟨x, mem_univ _, hi⟩))⟩

theorem profile_counts {A : I → X → Prop} {B : I → Y → Prop}
    (h : ∀ s, jointCount A univ s = jointCount B univ s) (w : Set I) :
    Fintype.card {x // profile A x = w} = Fintype.card {y // profile B y = w} := by
  obtain ⟨s, hs⟩ := separating A w
  obtain ⟨t, ht⟩ := separating B w
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have l (x : X) : profile A x = w ↔ ∀ i ∈ s ∪ t, A i x ↔ i ∈ w :=
    ⟨fun e i _ => Set.ext_iff.mp e i, fun p => hs x fun i hi => p i (subset_union_left hi)⟩
  have r (y : Y) : profile B y = w ↔ ∀ i ∈ s ∪ t, B i y ↔ i ∈ w :=
    ⟨fun e i _ => Set.ext_iff.mp e i, fun p => ht y fun i hi => p i (subset_union_right hi)⟩
  simp only [l, r]
  exact signed_counts h w _

/-- Complete reconstruction of a finite set with any family of questions. -/
theorem isomorphic_iff (A : I → X → Prop) (B : I → Y → Prop) :
    Isomorphic A B ↔ ∀ s, jointCount A univ s = jointCount B univ s := by
  constructor
  · rintro ⟨e, h⟩ s
    apply card_equiv e
    intro x
    simp only [mem_filter, mem_univ, true_and, h]
  · intro h
    let f (w : Set I) := Fintype.equivOfCardEq (profile_counts h w)
    refine ⟨Equiv.ofFiberEquiv f, fun i x => ?_⟩
    exact (Set.ext_iff.mp (Equiv.ofFiberEquiv_map f x) i).symm

#print axioms embeds_iff
#print axioms profile_counts
#print axioms isomorphic_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Compatibility
