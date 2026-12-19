import GaloisForLFunctions.HTGeometry.Distinctions.InversionFromTests

/-!
# Transport of minimal functions

Changing the names of items preserves the comparison of
moved sets and the definition of first motion. The maximal
profiles moved by a function are transported exactly.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

variable {J : Set (Set Y)} {D P : Set X} {v : X ≃ Y} {φ ψ ξ : X → X}

def changeNames (v : X ≃ Y) (φ : X → X) := v ∘ φ ∘ v.symm

theorem apply_change (v : X ≃ Y) (φ : X → X) (x : X) :
    changeNames v φ (v x) = v (φ x) := by
  rw [changeNames,Function.comp_apply,Function.comp_apply,v.symm_apply_apply]

theorem undo_change (v : X ≃ Y) (φ : X → X) :
    changeNames v.symm (changeNames v φ) = φ := by
  funext x
  change v.symm (changeNames v φ (v x)) = φ x
  rw [apply_change,v.symm_apply_apply]

theorem different (v : X ≃ Y) : changeNames v φ ≠ id ↔ φ ≠ id := by
  apply not_congr
  refine ⟨fun k => funext fun x => v.injective ?_,?_⟩
  · rw [← apply_change,k]; rfl
  rintro rfl
  exact funext fun y => v.apply_symm_apply y

theorem change_inj (v : X ≃ Y) : Function.Injective (changeNames v) :=
  fun φ ψ e => (undo_change v φ).symm.trans
    ((congrArg (changeNames v.symm) e).trans (undo_change v ψ))

theorem below_change (v : X ≃ Y) (m : moved φ ⊆ moved ψ) :
    moved (changeNames v φ) ⊆ moved (changeNames v ψ) := by
  apply fewer.mpr
  intro y h
  obtain ⟨x,rfl⟩ := v.surjective y
  rw [apply_change] at h ⊢
  exact congrArg v (fewer.mp m x (v.injective h))

theorem max_change (k : Blocks.Carries v H J) (x : X) :
    MaximalAnswer J (v x) ↔ MaximalAnswer H x := by
  constructor
  · exact fun t y m => v.injective (t _ ((profiles k _ _).mpr m))
  intro t z a
  obtain ⟨y,rfl⟩ := v.surjective z
  exact congrArg v (t _ ((profiles k _ _).mp a))

theorem ends_change (k : Blocks.Carries v H J) (φ : X → X) :
    ends J (changeNames v φ) = v '' ends H φ := by
  ext y
  obtain ⟨x,rfl⟩ := v.surjective y
  rw [v.injective.mem_set_image,ends,ends,Set.mem_setOf_eq,Set.mem_setOf_eq,
    max_change k,apply_change,Ne,v.injective.eq_iff]

theorem change_admissible (k : Blocks.Carries v H J) (m : Admissible H φ) :
    Admissible J (changeNames v φ) :=
  compose (compose (carry k.symm) (show Preserves H H φ from m)) (carry k)

theorem transport (k : Blocks.Carries v H J) (m : FirstMove H φ) :
    FirstMove J (changeNames v φ) := by
  refine ⟨change_admissible k m.1,(different v).mpr m.2.1,?_⟩
  intro f t n p
  have g := below_change v.symm p
  rw [undo_change] at g
  have q := below_change v (m.2.2 _ (change_admissible k.symm t)
    ((different v.symm).mpr n) g)
  rwa [show changeNames v (changeNames v.symm f) = f from undo_change v.symm f] at q

theorem transported_iff (k : Blocks.Carries v H J) :
    FirstMove J (changeNames v φ) ↔ FirstMove H φ :=
  ⟨fun m => undo_change v φ ▸ transport k.symm m,transport k⟩

theorem commute_change (v : X ≃ Y) :
    Function.Commute (changeNames v φ) (changeNames v ψ) ↔ Function.Commute φ ψ := by
  constructor
  · intro k x
    have g := k (v x)
    rw [apply_change,apply_change,apply_change,apply_change] at g
    exact v.injective g
  intro k y
  obtain ⟨x,rfl⟩ := v.surjective y
  rw [apply_change,apply_change,apply_change,apply_change,k x]

#print axioms change_inj
#print axioms below_change
#print axioms max_change
#print axioms ends_change
#print axioms transported_iff
#print axioms commute_change

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
