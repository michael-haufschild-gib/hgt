import GaloisForLFunctions.HTGeometry.Distinctions.ChoosingByTheReport

/-!
# When two readings both certify the same answer

A common answer certified by both readings cannot
contain two different values of the same item. Remove
one value, the other, then both from the reference set.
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


theorem duo_iff :
    Available (duo f g) T ↔
      ∀ A, Owns T f (report f A) ∨ Owns T g (report g A) := by
  rw [available_iff]
  refine ⟨fun h A => ?_,fun h A =>
    (h A).elim (fun m => ⟨false,m⟩) fun m => ⟨true,m⟩⟩
  obtain ⟨i,t⟩ := h A
  cases i
  · exact .inl t
  exact .inr t

theorem Available.either (h : Available (duo f g) T) (U : Set Z) :
    Owns T f U ∨ Owns T g U := by
  have k := duo_iff.mp h (reference X U)
  rwa [reference_report,reference_report] at k

theorem Owns.forbids (h : Owns T f U) (a : report f A = U) (d : report g A ≠ U) :
    ¬ Owns T g (report g A) := fun k => d ((k _ rfl).symm.trans (h _ a))

theorem Owns.excludes (h : Owns T f U) (a : f x ∈ U) (b : g x ∈ U)
    (n : f x ≠ g x) : ¬Owns T g (U \ {f x}) := by
  let B := testAt x (U \ {f x})
  have t : report f B = U := by
    rw [at_item,Set.insert_sdiff_singleton,Set.insert_eq_of_mem a]
  have k : report g B = U \ {f x} := by
    rw [at_item,Set.insert_eq_of_mem (show g x ∈ U \ {f x} from ⟨b,n.symm⟩)]
  intro p
  have v := (h _ t).symm.trans (p _ k)
  exact ((v ▸ a : f x ∈ U \ {f x})).2 rfl

theorem erase_both (a : f x ∈ U) (n : f x ≠ g x) :
    report f (testAt x ((U \ {f x}) \ {g x})) = U \ {g x} := by
  rw [at_item]
  apply Set.Subset.antisymm
  · exact Set.insert_subset ⟨a,n⟩ fun _ k => ⟨k.1.1,k.2⟩
  intro y k
  by_cases m : y = f x
  · exact .inl m
  exact .inr ⟨⟨k.1,m⟩,k.2⟩

theorem Available.no_internal (h : Available (duo f g) T)
    (p : Owns T f U) (q : Owns T g U) (a : f x ∈ U) (b : g x ∈ U) : f x = g x := by
  by_contra n
  have s : (U \ {g x}) \ {f x} = (U \ {f x}) \ {g x} :=
    Set.ext fun _ => ⟨fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩,fun k => ⟨⟨k.1.1,k.2⟩,k.1.2⟩⟩
  have d := duo_iff.mp h (testAt x ((U \ {f x}) \ {g x}))
  rw [erase_both a n,← s,erase_both b (Ne.symm n)] at d
  exact d.elim (q.excludes b a (Ne.symm n)) (p.excludes a b n)

#print axioms duo_iff
#print axioms Available.either
#print axioms Owns.forbids
#print axioms Owns.excludes
#print axioms erase_both
#print axioms Available.no_internal

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
