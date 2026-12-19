import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeFromProfiles

/-!
# One copy forces all copies

When profiles permit arbitrary transpositions, one allowed
substitution between distinct questions forces them all.
Every pattern can then be matched on any finite set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem Symmetric.copy (h : Symmetric a) (t : Valid a (send i j)) (p q : Q) :
    Valid a (send (swap p q i) (swap p q j)) := by
  have e : send (swap p q i) (swap p q j) = swap p q ∘ send i j ∘ swap p q := by
    funext z
    rw [Function.comp_apply,Function.comp_apply]
    by_cases b : z = swap p q i
    · rw [b,sends,swap_apply_self,sends]
    have n : swap p q z ≠ i := fun e => b ((swap_apply_self p q z).symm.trans
      (congrArg (swap p q) e))
    rw [unchanged b,unchanged n,swap_apply_self]
  rw [e]
  exact (h p q).comp (t.comp (h p q))

theorem Symmetric.copies (h : Symmetric a) (n : i ≠ j) (t : Valid a (send i j))
    (m : p ≠ q) : Valid a (send p q) := by
  have e := h.copy t i p
  have l : p ≠ swap i p j := fun b => n ((swap i p).injective
    ((swap_apply_left i p).trans b))
  rw [swap_apply_left] at e
  have k := h.copy e (swap i p j) q
  rwa [swap_apply_of_ne_of_ne l m,swap_apply_left] at k

theorem Symmetric.oriented (d : Reduced a) (h : Symmetric a) (n : i ≠ j) :
    ∃ U, Pattern a U ∧ i ∈ U ∧ j ∉ U := by
  by_contra z
  apply n
  apply d.1
  apply Set.ext
  intro x
  have l (U) (p : Pattern a U) : i ∈ U → j ∈ U :=
    fun t => by_contra fun b => z ⟨_,p,t,b⟩
  have r := l _ (h i j _ ⟨x,rfl⟩)
  rw [Set.mem_preimage,Set.mem_preimage,swap_apply_left,swap_apply_right] at r
  exact ⟨l _ ⟨x,rfl⟩,r⟩

def Seed (U V : Set Q) :=
  ∀ i, ∃ j, (j ∈ U ↔ j ∈ V) ∧ (j ∈ V ↔ i ∈ V)

theorem seed [Nontrivial Q] (d : Reduced a) (h : Symmetric a) (V : Set Q) :
    ∃ U, Pattern a U ∧ Seed U V := by
  obtain ⟨i,j,n⟩ := exists_pair_ne Q
  by_cases p : V.Nonempty
  · obtain ⟨x,t⟩ := p
    by_cases l : Vᶜ.Nonempty
    · obtain ⟨y,s⟩ := l
      obtain ⟨U,k,g,b⟩ := h.oriented d (show x ≠ y from fun e => s (e ▸ t))
      refine ⟨_,k,fun z => ?_⟩
      by_cases q : z ∈ V
      · exact ⟨x,iff_of_true g t,iff_of_true t q⟩
      exact ⟨y,iff_of_false b s,iff_of_false s q⟩
    obtain ⟨U,k,g,_⟩ := h.oriented d n
    have m (z : Q) : z ∈ V := by_contra fun t => l ⟨z,t⟩
    exact ⟨_,k,fun z => ⟨i,iff_of_true g (m i),iff_of_true (m i) (m z)⟩⟩
  obtain ⟨U,k,_,m⟩ := h.oriented d n
  have r (z : Q) : z ∉ V := fun w => p ⟨z,w⟩
  exact ⟨_,k,fun z => ⟨j,iff_of_false m (r j),iff_of_false (r j) (r z)⟩⟩

#print axioms Symmetric.copy
#print axioms Symmetric.copies
#print axioms Symmetric.oriented
#print axioms seed

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
