import GaloisForLFunctions.HTGeometry.Distinctions.AllExplanationsOfOneBit

/-!
# Forgetting names, values and orientations

One bit records whether a sample fails to vary on at
least one reading. The maximal marked samples are the
visible sides of cuts. No choice of side is required.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}

open Statements.Experiments Statements.Experiments.Rows

variable {p q : X → X} {s t : Q → Q} {D E J : Set Q}


def sides (a : Q → Set X) := {A | ∃ i, A = a i ∨ A = (a i)ᶜ}

def missing (a : Q → Set X) :=
  {A : Set X | ∃ i, ∀ x ∈ A, ∀ y ∈ A, x ∈ a i ↔ y ∈ a i}

def opposite (a : Q → Set X) := fun i => (a i)ᶜ

theorem sides_closed (a : Q → Set X) : Paired (sides a) := by
  rintro A ⟨i,rfl|rfl⟩
  · exact ⟨i,.inr rfl⟩
  exact ⟨i,.inl (compl_compl _)⟩

theorem sides_opposite (a : Q → Set X) : sides (opposite a) = sides a := by
  ext A
  simp only [sides,Set.mem_setOf_eq,opposite,compl_compl,or_comm]

theorem by_sides (a : Q → Set X) : Explains (missing a) (sides a) := by
  refine ⟨sides_closed a,Set.ext fun A => ⟨?_,?_⟩⟩
  · rintro ⟨i,m⟩
    by_cases p : ∃ x ∈ A, x ∈ a i
    · obtain ⟨x,t,k⟩ := p
      exact ⟨_,⟨i,.inl rfl⟩,fun y v => (m _ t y v).mp k⟩
    exact ⟨_,⟨i,.inr rfl⟩,fun y v w => p ⟨y,v,w⟩⟩
  rintro ⟨B,⟨i,rfl|rfl⟩,u⟩
  · exact ⟨i,fun _ l _ k => iff_of_true (u l) (u k)⟩
  exact ⟨i,fun _ l _ k => iff_of_false (u l) (u k)⟩

theorem same_bits (t : sides a = sides c) : missing a = missing c := by
  rw [(by_sides a).2,t,← (by_sides c).2]

theorem sides_present (h : Paired H) : sides (Subtype.val : H → Set X) = H := by
  refine Set.ext fun A => ⟨?_,fun t => ⟨⟨A,t⟩,.inl rfl⟩⟩
  rintro ⟨i,rfl|rfl⟩
  · exact i.property
  exact h i.property

theorem bit_iff :
    (∃ H, Explains M H) ↔ ∃ H : Set (Set X), M = missing (Subtype.val : H → Set X) := by
  constructor
  · rintro ⟨H,t⟩
    exact ⟨H,by rw [(by_sides _).2,sides_present t.1,t.2]⟩
  rintro ⟨H,rfl⟩
  exact ⟨_,by_sides _⟩

theorem maximal_side (t : A ∈ sides a) :
    A ∈ frontier (missing a) ↔ ∀ B ∈ sides a, A ⊆ B → B = A := by
  refine ⟨fun h _ b => h.2 _ ((by_sides a).sub b),fun h => ⟨(by_sides a).sub t,?_⟩⟩
  intro B k l
  obtain ⟨D,d,g⟩ := show B ∈ below (sides a) from (by_sides a).2.le k
  exact Set.Subset.antisymm (g.trans (h D d (l.trans g)).le) l


#print axioms sides_closed
#print axioms sides_opposite
#print axioms by_sides
#print axioms same_bits
#print axioms sides_present
#print axioms bit_iff
#print axioms maximal_side

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
