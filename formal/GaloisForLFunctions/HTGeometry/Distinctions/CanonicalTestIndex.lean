import GaloisForLFunctions.HTGeometry.Distinctions.UniqueTestFamily

/-!
# One canonical identification of tests and items

The incidence table determines the unique assignment with
symmetric incidence and empty diagonal. Pulling back tests
through a function recovers its inverse under this indexing.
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

theorem Pass.member (h : Pass H) (k : Blocks.Carries e H (family B)) (x y : X) :
    x ∈ (h.index y).val ↔ e x ∈ row (e y) := by
  rw [← h.indexed k,e.injective.mem_set_image]

theorem Pass.symmetric (h : Pass H) : Symmetric h.index := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  intro x y
  rw [h.member k,h.member k,transpose]

theorem Pass.avoids (h : Pass H) : Avoids h.index := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  exact fun x => mt (h.member k x x).mp (no_diagonal _)

def renameTest (k : Blocks.Carries v H J) : H ≃ J where
  toFun D := ⟨v '' D.val,(k _).mpr D.property⟩
  invFun D := ⟨v.symm '' D.val,(k.symm _).mpr D.property⟩
  left_inv D := Subtype.ext (v.symm_image_image D.val)
  right_inv D := Subtype.ext (v.image_symm_image D.val)

def send (k : Blocks.Carries v H J) (t : X ≃ H) :=
  v.symm.trans (t.trans (renameTest k))

theorem send_apply (k : Blocks.Carries v H J) (t : X ≃ H) (x : X) :
    (send k t (v x)).val = v '' (t x).val := by
  rw [send,Equiv.trans_apply,v.symm_apply_apply]
  rfl

theorem send_symm (k : Blocks.Carries v H J) {t : X ≃ H} (m : Symmetric t) :
    Symmetric (send k t) := by
  intro i j
  obtain ⟨x,rfl⟩ := v.surjective i
  obtain ⟨y,rfl⟩ := v.surjective j
  rw [send_apply,send_apply,v.injective.mem_set_image,v.injective.mem_set_image,m]

theorem send_avoids (k : Blocks.Carries v H J) {t : X ≃ H} (m : Avoids t) :
    Avoids (send k t) := by
  intro i
  obtain ⟨x,rfl⟩ := v.surjective i
  rw [send_apply,v.injective.mem_set_image]
  exact m _

theorem Pass.unique_index (h : Pass H) (t : X ≃ H) : Symmetric t ∧ Avoids t ↔ t = h.index := by
  refine ⟨fun m => ?_,by rintro rfl; exact ⟨h.symmetric,h.avoids⟩⟩
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp h
  have a := canonical.mp ⟨send_symm k m.1,send_avoids k m.2⟩
  apply Equiv.ext
  intro x
  apply Subtype.ext
  apply e.injective.image_injective
  rw [← send_apply k,a,h.indexed k]
  rfl

theorem natural (a : Pass H) (b : Pass J) (k : Blocks.Carries v H J) (x : X) :
    v '' (a.index x).val = (b.index (v x)).val := by
  rw [← send_apply k,(b.unique_index _).mp ⟨send_symm k a.symmetric,send_avoids k a.avoids⟩]

theorem read_inverse (a : Pass H) (b : Pass J) {f : X → Y} (t : Preserves H J f) (y : Y) :
    ∃! x, f ⁻¹' (b.index y).val = (a.index x).val ∧ f x = y := by
  obtain ⟨v,⟨rfl,k⟩,_⟩ := (classification a b).mp t
  exact ⟨v.symm y,⟨by rw [← v.image_symm_eq_preimage,natural b a k.symm],v.apply_symm_apply y⟩,
    fun z l => v.injective (l.2.trans (v.apply_symm_apply y).symm)⟩

#print axioms Pass.symmetric
#print axioms Pass.avoids
#print axioms send_symm
#print axioms send_avoids
#print axioms Pass.unique_index
#print axioms natural
#print axioms read_inverse

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
