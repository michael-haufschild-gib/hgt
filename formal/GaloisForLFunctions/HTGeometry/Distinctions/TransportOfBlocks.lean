import GaloisForLFunctions.HTGeometry.Distinctions.LogicFromBlocks

/-!
# Relabelling the naked family of blocks

A bijection need only carry the family of subsets to the
other family. No identification of tests, labels, answers
or orientation of implication is supplied.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Blocks

variable {X Y : Type*} {H : Set (Set X)} {K : Set (Set Y)} {D E : Set X}
  {a b x y z w : X} {e : X ≃ Y}

def Carries (e : X ≃ Y) (H : Set (Set X)) (K : Set (Set Y)) :=
  ∀ D, e '' D ∈ K ↔ D ∈ H

namespace Carries

theorem symm (k : Carries e H K) : Carries e.symm K H := by
  intro L
  rw [← k,e.image_symm_image]

theorem span (k : Carries e H K) : e z ∈ Span K (e x) (e y) ↔ z ∈ Span H x y := by
  refine ⟨fun t D a l g => e.injective.mem_set_image.mp
    (t _ ((k D).mpr a) ⟨_,l,rfl⟩ ⟨_,g,rfl⟩),?_⟩
  intro t E a l g
  have h := t _ ((k.symm E).mpr a) (by rw [e.image_symm_eq_preimage]; exact l)
    (by rw [e.image_symm_eq_preimage]; exact g)
  rw [e.image_symm_eq_preimage] at h
  exact h

theorem opposite (k : Carries e H K) (t : Opposite H x y z w) :
    Opposite K (e x) (e y) (e z) (e w) := by
  refine ⟨k.span.mpr t.1,mt e.injective.eq_iff.mp t.2.1,mt e.injective.eq_iff.mp t.2.2.1,?_,?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [k.span,k.span,e.injective.eq_iff]
    exact t.2.2.2.1 _
  intro a
  obtain ⟨b,rfl⟩ := e.surjective a
  rw [k.span,k.span,e.injective.eq_iff]
  exact t.2.2.2.2 _

theorem linked (k : Carries e H K) (t : Linked H x y) : Linked K (e x) (e y) := by
  obtain ⟨n,⟨D,a,l,m⟩,h⟩ := t
  refine ⟨mt e.injective.eq_iff.mp n,⟨_,(k D).mpr a,⟨_,l,rfl⟩,⟨_,m,rfl⟩⟩,?_⟩
  intro b
  obtain ⟨z,rfl⟩ := e.surjective b
  rw [k.span,Ne,Ne,e.injective.eq_iff,e.injective.eq_iff]
  intro t p q
  obtain ⟨w,g⟩ := h _ t p q
  exact ⟨_,k.opposite g⟩

theorem active (k : Carries e H K) (t : Active H x) : Active K (e x) := by
  obtain ⟨y,a⟩ := t
  exact ⟨_,k.linked a⟩

theorem peak (k : Carries e H K) (t : Peak H D x) : Peak K (e '' D) (e x) := by
  refine ⟨⟨_,t.1,rfl⟩,k.active t.2.1,?_⟩
  rintro _ ⟨y,m,rfl⟩ a
  have b := k.symm.active a
  rw [e.symm_apply_apply] at b
  exact (t.2.2 _ m b).imp (congrArg e) k.linked

theorem implies (k : Carries e H K) (t : Implies H x y) : Implies K (e x) (e y) := by
  rcases t with h|a|⟨D,m,l,p⟩
  · exact .inl (congrArg e h)
  · right; left
    intro L b n
    exact a _ ((k.symm L).mpr b) (by rw [e.image_symm_eq_preimage]; exact n)
  exact .inr (.inr ⟨_,(k D).mpr m,⟨_,l,rfl⟩,k.peak p⟩)

theorem natural (k : Carries e H K) : Implies K (e x) (e y) ↔ Implies H x y :=
  ⟨fun t => by simpa only [e.symm_apply_apply] using k.symm.implies t,k.implies⟩

end Carries

#print axioms Carries.symm
#print axioms Carries.span
#print axioms Carries.opposite
#print axioms Carries.linked
#print axioms Carries.peak
#print axioms Carries.natural

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
