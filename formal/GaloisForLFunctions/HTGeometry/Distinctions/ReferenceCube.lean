import GaloisForLFunctions.HTGeometry.Distinctions.CalibratedSamples

/-!
# Local agreement along one coordinate of a cube

For any one item vary the set of reference answers.
The result at a vertex includes at most one further
answer. It agrees along at least one incident edge,
returning the upper endpoint.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


def Owns (T : Sample X Z → Set Z) (f : X → Z) (U : Set Z) :=
  ∀ B, report f B = U → T B = U

def Along (h : Set Z → Set Z) (U : Set Z) (a : Z) :=
  ∀ V, insert a V = insert a U → h V = insert a U

def traceAt (T : Sample X Z → Set Z) (x : X) := fun U => T (testAt x U)

def Retains (T : Sample X Z → Set Z) :=
  ∀ x U, traceAt T x ∅ ⊆ traceAt T x U

def Binary (Z : Type*) := ∀ a b : Z, a ≠ b → ∀ c, c = a ∨ c = b

theorem Available.owner (h : Available F T) (A) :
    ∃ i, Owns T (F i) (report (F i) A) := h.localizes A

theorem available_iff :
    Available F T ↔ ∀ A, ∃ i, Owns T (F i) (report (F i) A) := by
  refine ⟨Available.owner,fun k => ⟨fun U => ?_,local_test.mpr fun A => ?_⟩⟩
  · obtain ⟨i,t⟩ := k (reference X U)
    exact (t _ rfl).trans (reference_report _ _)
  obtain ⟨i,t⟩ := k A
  exact ⟨i,fun B e => (t _ rfl).trans (t B e.symm).symm⟩

theorem Available.along (h : Available F T) (x : X) (U : Set Z) :
    ∃ i, Along (traceAt T x) U (F i x) := by
  obtain ⟨i,t⟩ := h.owner (testAt x U)
  rw [at_item] at t
  exact ⟨i,fun V e => t _ ((at_item _ _ _).trans e)⟩

theorem Available.answer (h : Available F T) (x : X) :
    ∃ a, traceAt T x ∅ = {a} := by
  obtain ⟨i,t⟩ := h.along x ∅
  exact ⟨F i x,(t _ rfl).trans (Set.singleton_union.symm.trans (Set.union_empty _))⟩

theorem Available.binary (h : Available F T) (b : Binary Z) : Retains T := by
  intro x U
  obtain ⟨a,l⟩ := h.answer x
  obtain ⟨i,t⟩ := h.along x U
  rw [l,Set.singleton_subset_iff]
  by_contra n
  have e := t U rfl
  rw [e] at n
  have p : a ≠ F i x := fun r => n (.inl r)
  have q : insert (F i x) ∅ = insert (F i x) U := by
    apply Set.Subset.antisymm
    · exact Set.insert_subset (.inl rfl) (Set.empty_subset _)
    apply Set.insert_subset (.inl rfl)
    intro z m
    exact (b _ _ p z).elim (fun r => (n (.inr (r ▸ m))).elim) fun r => .inl r
  exact p (Set.singleton_eq_singleton_iff.mp (l.symm.trans ((t _ q).trans
    (q.symm.trans (Set.singleton_union.symm.trans (Set.union_empty _))))))

theorem binary_prop : Binary Prop := by
  intro a b p c
  by_cases m : a
  · have q : ¬b := fun n => p (propext (iff_of_true m n))
    by_cases l : c
    · exact .inl (propext (iff_of_true l m))
    exact .inr (propext (iff_of_false l q))
  have q : b := by_contra fun n => p (propext (iff_of_false m n))
  by_cases l : c
  · exact .inr (propext (iff_of_true l q))
  exact .inl (propext (iff_of_false l m))

#print axioms Available.owner
#print axioms available_iff
#print axioms Available.along
#print axioms Available.answer
#print axioms Available.binary
#print axioms binary_prop

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
