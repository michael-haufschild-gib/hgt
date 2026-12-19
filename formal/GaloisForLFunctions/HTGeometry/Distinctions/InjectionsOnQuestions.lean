import GaloisForLFunctions.HTGeometry.Distinctions.SynchronizingQuestions
import GaloisForLFunctions.HTGeometry.Distinctions.ActionAtAMinimalSupport

/-!
# Substitutions seen through finite restrictions

An injection can always be matched on a finite set by a
sequence of transpositions. For closed tables this makes
every injection valid, and recovers inverses exactly.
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

theorem Symmetric.approximate (h : Symmetric a) (k : U.Finite) (l : Set.InjOn s U) :
    ∃ t, Valid a t ∧ Function.Injective t ∧ ∀ i ∈ U, t i = s i := by
  induction U,k using Set.Finite.induction_on with
  | empty => exact ⟨id,(unit a).valid,fun _ _ e => e,fun _ m => m.elim⟩
  | @insert i U n _ ih =>
    obtain ⟨t,k,b,c⟩ := ih (fun _ x _ y e => l (.inr x) (.inr y) e)
    refine ⟨_,(h (t i) (s i)).comp k,(swap _ _).injective.comp b,?_⟩
    rintro j (rfl|m)
    · rw [Function.comp_apply,swap_apply_left]
    have d : j ≠ i := fun e => n (e ▸ m)
    have p : t j ≠ t i := fun e => d (b e)
    have q : t j ≠ s i := fun e => d (l (.inr m) (.inl rfl) ((c _ m).symm.trans e))
    rw [Function.comp_apply,swap_apply_of_ne_of_ne p q,c j m]

theorem Symmetric.injections (h : Symmetric a) (u : ClosedPatterns a)
    (l : Function.Injective s) : Valid a s := by
  intro V t
  apply u
  intro U k
  obtain ⟨w,b,_,e⟩ := h.approximate (s := s) k (fun _ _ _ _ e => l e)
  exact ⟨_,b _ t,fun i m => by rw [Set.mem_preimage,Set.mem_preimage,e i m]⟩

theorem Code.invertible (d : Reduced a) (k : Code a f s)
    (h : Symmetric a) (u : ClosedPatterns a) :
    Reversible (Set.range a) Set.univ f ↔ Function.Bijective s := by
  constructor
  · rintro ⟨_,g,l,m,n⟩
    obtain ⟨t,c⟩ := admissible_iff.mp l.1
    have v := ((c.comp k).trivial d).mp m
    have w := ((k.comp c).trivial d).mp n
    exact ⟨fun x y e => (congrFun w x).symm.trans ((congrArg t e).trans (congrFun w y)),
      fun x => ⟨t x,congrFun v x⟩⟩
  intro e
  let r := Equiv.ofBijective _ e
  obtain ⟨g,l⟩ := Rows.valid.mp (h.injections u r.symm.injective)
  exact ⟨⟨k.admissible,Set.subset_univ _⟩,g,⟨l.admissible,Set.subset_univ _⟩,
    ((l.comp k).trivial d).mpr (funext r.apply_symm_apply),
    ((k.comp l).trivial d).mpr (funext r.symm_apply_apply)⟩

#print axioms Symmetric.approximate
#print axioms Symmetric.injections
#print axioms Code.invertible

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
