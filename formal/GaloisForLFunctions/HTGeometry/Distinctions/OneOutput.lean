import GaloisForLFunctions.HTGeometry.Distinctions.PreservingAbsence

/-!
# Determinism on a single item

No restriction on the number of outputs, not even
nonemptiness, is imposed on the image of an item.
One target reading forces nonemptiness. Separating
target readings force a unique output item.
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

variable {G : J → Y → Z} {p q : X → Y}
  {M N : Sample X Z → Sample Y Z} {D : X → Set Y}
  {C : Set (Sample Y Z) → Set (Sample Y Z)}


def Realizes (M : Sample X Z → Sample Y Z) (p : X → Y) :=
  ∀ x, M {Sum.inl x} = {Sum.inl (p x)}

def Represents (G : J → Y → Z) (M : Sample X Z → Sample Y Z) (p : X → Y) :=
  ∀ j, report (G j) ∘ M = report (G j ∘ p)

theorem at_zero (x : X) : testAt x (∅ : Set Z) = {Sum.inl x} := by
  rw [testAt,reference,Set.image_empty]
  exact Set.singleton_union.symm.trans (Set.union_empty _)

theorem Actual.no_reference (h : Actual M) (x) (z) :
    Sum.inr z ∉ M {Sum.inl x} := by
  intro t
  have p : z ∈ marks (M {Sum.inl x}) := t
  rw [h x] at p
  exact p

theorem Acting.one (h : Acting (closure F) (closure G) M) (x) (j : J) :
    ∃ a, report (G j) (M {Sum.inl x}) = {a} := by
  obtain ⟨a,t⟩ := (h.project j).answer x
  simp only [traceAt,Function.comp_apply,at_zero] at t
  exact ⟨a,t⟩

theorem Acting.total [Nonempty J] (h : Acting (closure F) (closure G) M) (x) :
    ∃ y, Sum.inl y ∈ M {Sum.inl x} := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  obtain ⟨a,p⟩ := h.one x j
  obtain ⟨y|z,t,_⟩ := (show a ∈ report (G j) (M {Sum.inl x}) by rw [p]; exact rfl)
  · exact ⟨y,t⟩
  exact (h.2.1.no_reference _ _ t).elim

theorem Acting.same (h : Acting (closure F) (closure G) M)
    {y z} (a : Sum.inl y ∈ M {Sum.inl x}) (b : Sum.inl z ∈ M {Sum.inl x}) (j : J) :
    G j y = G j z := by
  obtain ⟨c,t⟩ := h.one x j
  have l {u} (p : Sum.inl u ∈ M {Sum.inl x}) : G j u = c := by
    apply Set.mem_singleton_iff.mp
    rw [← t]
    exact ⟨_,p,rfl⟩
  exact (l a).trans (l b).symm

theorem Realizes.unique (t : Realizes M p) (s : Realizes M q) : p = q :=
  funext fun x => Sum.inl_injective
    (Set.singleton_eq_singleton_iff.mp ((t x).symm.trans (s x)))

theorem Acting.unique [Nonempty J] (h : Acting (closure F) (closure G) M) (k : Faithful G) :
    ∃! p, Realizes M p := by
  choose p t using h.total
  have e : Realizes M p := by
    intro x
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨t x,?_⟩
    rintro (y|z) b
    · exact congrArg Sum.inl (k _ _ (h.same b (t x)))
    exact (h.2.1.no_reference _ _ b).elim
  exact ⟨p,e,fun _ r => r.unique e⟩

#print axioms at_zero
#print axioms Actual.no_reference
#print axioms Acting.one
#print axioms Acting.total
#print axioms Acting.same
#print axioms Realizes.unique
#print axioms Acting.unique

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
