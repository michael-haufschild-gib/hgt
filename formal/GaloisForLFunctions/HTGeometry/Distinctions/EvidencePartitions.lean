import GaloisForLFunctions.HTGeometry.Distinctions.PositiveEvidence
import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfCuts

/-!
# What positive and negative witnesses recover

Positive witnesses forbid a single reported position on a triangle.
Every record is therefore the separation pattern of a unique
partition. A witness on the negative side rules out three reports
on one triangle, exactly the requirement of at most two classes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

open Observations Laws

variable {E : Type*} {C : Set (Set E)} {a : Set E}

def Negative (C : Set (Set E)) : Prop :=
  ∀ (p : Place C) (a : Set E), a ∈ C → ∀ x ∈ a, x ∉ p.val →
    ∃ q : Place C, x ∈ q.val ∧ ∀ y ∈ p.val, y ∈ q.val → y ∉ a

namespace Positive

variable (h : Positive C) {p q r : Place C}
include h

theorem sees (p : Place C) (i : a ∈ C) {x : E} (k : x ∈ a) :
    ∃ y ∈ p.val, y ∈ a := by
  obtain ⟨q,n,_,d⟩ := (h.2.2 p).2 a i x k
  obtain ⟨y,u,v⟩ := h.common n.symm
  exact ⟨y,u,d ⟨u,v⟩⟩

theorem empty : ∅ ∈ C := by
  obtain ⟨p⟩ := h.1
  obtain ⟨b,e⟩ := p.property.2.2 ∅
  have t : b.val = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x k
    obtain ⟨y,u,v⟩ := h.sees p b.property k
    exact ((Set.ext_iff.mp e ⟨y,u⟩).mp v).elim
  exact t ▸ b.property

theorem triangle (i : a ∈ C) (p : Place C) (n : q ≠ r) (k : link h.slots n ∈ a) :
    (∃ l : p ≠ q, link h.slots l ∈ a) ∨ ∃ l : p ≠ r, link h.slots l ∈ a := by
  obtain ⟨s,m,u,f⟩ := (h.2.2 p).2 a i _ k
  rcases (h.joined n s).mp u with rfl|rfl
  · exact .inl ⟨m.symm,f ⟨h.left _,h.right _⟩⟩
  exact .inr ⟨m.symm,f ⟨h.left _,h.right _⟩⟩

/-- Equality of the unobserved answers, obtained solely from a row. -/
abbrev read (i : a ∈ C) : Setoid (Place C) where
  r p q := ¬∃ n : p ≠ q, link h.slots n ∈ a
  iseqv := by
    have flip {p q : Place C} (n : p ≠ q) (k : link h.slots n ∈ a) :
        ∃ l : q ≠ p, link h.slots l ∈ a := ⟨n.symm,by rw [link_rev]; exact k⟩
    refine ⟨fun _ t => ?_,fun {_ _} l t => ?_,fun {p q r} l m t => ?_⟩
    · obtain ⟨n,_⟩ := t; exact n rfl
    · obtain ⟨n,k⟩ := t; exact l (flip n k)
    obtain ⟨n,k⟩ := t
    exact ((h.triangle i q n k).resolve_right m).elim fun u w => l (flip u w)

theorem related (i : a ∈ C) (n : p ≠ q) :
    h.read i p q ↔ link h.slots n ∉ a :=
  ⟨fun k u => k ⟨n,u⟩,fun k ⟨_,u⟩ => k u⟩

theorem pattern (i : a ∈ C) : apart h.slots (h.read i) = a := by
  ext x
  apply every_link h.slots _ x
  intro p q n
  rw [apart_at,h.related i n,not_not]

theorem unique_partition (i : a ∈ C) :
    ∃! s : Setoid (Place C), apart h.slots s = a :=
  ⟨_,h.pattern i,fun _ e => apart_injective _ (e.trans (h.pattern i).symm)⟩

theorem binary (m : Negative C) (i : a ∈ C) : Narrow (h.read i) := by
  intro p q r
  by_cases u : h.read i p q
  · exact .inl u
  by_cases v : h.read i p r
  · exact .inr (.inr v)
  refine .inr (.inl ?_)
  rintro ⟨n,k⟩
  have l : link h.slots n ∉ p.val := by
    rw [h.joined]
    rintro (rfl|rfl)
    · exact u ((h.read i).refl _)
    exact v ((h.read i).refl _)
  obtain ⟨s,b,t⟩ := m p _ i _ k l
  have j : h.read i p s := fun ⟨o,f⟩ => t _ (h.left o) (h.right o) f
  rcases (h.joined n s).mp b with rfl|rfl
  · exact u j
  exact v j

theorem negative_iff : Negative C ↔ ∀ a, ∀ i : a ∈ C, Narrow (h.read i) := by
  refine ⟨fun m _ i => h.binary m i,?_⟩
  intro t p a i x k l
  apply every_link h.slots (P := fun x => x ∈ a → x ∉ p.val →
    ∃ q : Place C, x ∈ q.val ∧ ∀ y ∈ p.val, y ∈ q.val → y ∉ a) _ x k l
  intro q r n u v
  have m {s : Place C} (w : h.read i p s) (j : link h.slots n ∈ s.val) :
      ∃ b : Place C, link h.slots n ∈ b.val ∧ ∀ y ∈ p.val, y ∈ b.val → y ∉ a := by
    have z : p ≠ s := fun e => v (e.symm ▸ j)
    refine ⟨s,j,fun y d g => ?_⟩
    rw [h.meet_unique z d g (h.left z) (h.right z)]
    exact (h.related i z).mp w
  rcases t a i p q r with w|w|w
  · exact m w (h.left n)
  · exact ((h.related i n).mp w u).elim
  exact m w (h.right n)

theorem binary_iff :
    Negative C ↔ C ⊆ cuts h.slots := by
  rw [h.negative_iff]
  constructor
  · intro k a i
    rw [← h.pattern i,apart_cut]
    exact k a i
  exact fun k _ i => (apart_cut _ _).mp (by rw [h.pattern]; exact k i)

end Positive

#print axioms Positive.empty
#print axioms Positive.triangle
#print axioms Positive.read
#print axioms Positive.pattern
#print axioms Positive.unique_partition
#print axioms Positive.negative_iff
#print axioms Positive.binary_iff

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
