import GaloisForLFunctions.HTGeometry.Distinctions.TheChoiceOfTruth

/-!
# Changing which item stands for truth

Any tied maximal label can be exchanged with truth
without changing the answer partitions. Transporting
the whole logic then realizes that choice.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

open Refinements

theorem move_truth (k : regional S) (t : Highest (answers '' S) x) :
    ∃ e : B ≃ B, e x = ⊤ ∧ Preserves e (answers '' S) (answers '' S) := by
  by_cases a : Ample B
  · have l := top_unique ((implication a k).mp (t ⊤))
    exact ⟨Equiv.refl B,l,fun _ => Iff.rfl⟩
  refine ⟨Equiv.swap x ⊤,Equiv.swap_apply_left _ _,?_⟩
  by_cases h : Wide (⊤ : B)
  · have b := (square_comparison k ⟨a,h⟩).mp (t ⊤)
    exact (square_symmetries ⟨a,h⟩ ⟨a,h⟩ k k).mpr
      (Equiv.swap_apply_of_ne_of_ne (b.resolve_left h.1).symm h.1.symm)
  exact trivial_symmetries (trivial_iff.mpr h) (trivial_iff.mpr h) k k

theorem pullback_test {A : Set (Setoid B)} {D : Set (Setoid X)}
    (e : X ≃ B) (l : Legal A) (k : Preserves e D A) : @Legal X e.booleanAlgebra D := by
  letI := e.booleanAlgebra
  have t : ∀ x y : X, e x ≤ e y ↔ x ≤ y := fun _ _ => Iff.rfl
  let f := ordered e t
  obtain ⟨S,a,rfl⟩ := legal_iff.mp l
  let T := {u : Loss X | liftOrder f u ∈ S}
  have r : regional T := fun x => (show liftOrder f (forget x) ∈ S from by
    rw [lifted f x]; exact a _)
  apply legal_iff.mpr
  refine ⟨T,r,Set.ext fun R => ?_⟩
  rw [← k R]
  constructor
  · rintro ⟨u,b,rfl⟩
    exact ⟨_,b,(shift_loss t u).symm⟩
  rintro ⟨v,b,p⟩
  obtain ⟨u,rfl⟩ := (liftOrder f).surjective v
  exact ⟨u,b,(shift e).injective ((shift_loss t u).trans p)⟩

#print axioms move_truth
#print axioms pullback_test

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
