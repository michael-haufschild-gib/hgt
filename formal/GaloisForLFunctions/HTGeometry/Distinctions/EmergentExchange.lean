import GaloisForLFunctions.HTGeometry.Distinctions.FirstPartialProduct
import GaloisForLFunctions.HTGeometry.Distinctions.Origins

/-!
# Where the exchange geometry comes from

Take all questions about a first failure of simultaneous prediction.
Record which unary changes reverse each answer. The resulting record
family is forced to be precisely the even subsets. Its experiments,
pair supports, compatibility and reversible ambiguities therefore
follow without postulating any of them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def responses (F : I → X → X) (A : Set I) :=
  {T : Set A | ∃ P ∈ questions F A, flips F A P = Subtype.val '' T}

theorem sign_criterion [Nonempty X] (h : CommutingInvolutions F A) (T : Set A) :
    T ∈ responses F A ↔ Subtype.val '' T ∈ allowed F A := by
  constructor
  · rintro ⟨P,p,e⟩
    exact e ▸ flips_allowed h.onto p
  intro s
  exact ⟨_,assign_predicts h s ∅,assign_flips h s ∅⟩

namespace Obstruction

theorem all_responses (k : Obstruction F A) (h : CommutingInvolutions F A) :
    responses F A = evenReports A := by
  obtain ⟨x,_,_,_⟩ := k.partial_product h
  letI : Nonempty X := ⟨x⟩
  ext T
  rw [sign_criterion h,k.reversals h,Set.ncard_image_of_injective _ Subtype.val_injective]
  exact and_iff_right (by rintro _ ⟨i,_,rfl⟩; exact i.property)

theorem first_supports (k : Obstruction F A) (h : CommutingInvolutions F A) (T : Set A) :
    T ∈ changes (responses F A) ∧ T.Nonempty ∧
      (∀ D ∈ changes (responses F A), D ⊆ T → D.Nonempty → D = T) ↔ T.ncard = 2 := by
  letI : Finite A := k.finite
  rw [k.all_responses h]
  exact (even_completes A).least
    ⟨∅,show Even (∅ : Set A).ncard from by rw [Set.ncard_empty]; exact ⟨0,rfl⟩⟩

theorem exchange_system (k : Obstruction F A) (h : CommutingInvolutions F A) :
    Experiments.System (responses F A) := by
  letI : Finite A := k.finite
  rw [k.all_responses h]
  exact Experiments.even_system _

theorem emergence (k : Obstruction F A) (r : Surjections F A) (n : 2 < A.ncard) :
    CommutingInvolutions F A ∧ (∃ x y, move F A x = x ∧ move F A y ≠ y) ∧
    (∀ x y, answer F A y = answer F A x ↔ y = x ∨ y = move F A x) ∧
    responses F A = evenReports A ∧ Experiments.System (responses F A) :=
  let h := k.higher r n
  ⟨h,k.partial_product h,fun _ _ => k.loses_antipodes h,k.all_responses h,k.exchange_system h⟩

end Obstruction

#print axioms sign_criterion
#print axioms Obstruction.all_responses
#print axioms Obstruction.first_supports
#print axioms Obstruction.exchange_system
#print axioms Obstruction.emergence

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
