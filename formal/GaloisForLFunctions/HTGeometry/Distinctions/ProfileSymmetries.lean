import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityProfiles

/-!
# An unlabelled symmetry acts on the visible regions

The quotient of the visible losses by identical partner
profiles has a canonical order and complementation. It is
the order of regions divisible on both sides.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B C : Type*} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {u v w : Loss B} {x y r s : B}

namespace Profiles

variable {f : Loss B ≃ Loss C}

def Preserves.image (h : Preserves f) (r : Core B) : Core C :=
  ⟨_,Profiles.visible.mp ((h.visible _).mpr (region_visible r))⟩

theorem Preserves.image_at (h : Preserves f) (a : Visible u) :
    (h.image ⟨u.support,Profiles.visible.mp a⟩).val = (f u).support :=
  h.same (region_visible ⟨u.support,Profiles.visible.mp a⟩) a (supported_region (Profiles.visible.mp a).1)

theorem Preserves.image_le (h : Preserves f) (p q : Core B) :
    h.image p ≤ h.image q ↔ p ≤ q := by
  change (f (forget p.val)).support ≤ (f (forget q.val)).support ↔ p.val ≤ q.val
  rw [h.on_support (region_visible q),supported_region p.property.1,supported_region q.property.1]

theorem Preserves.image_back (h : Preserves f) (p : Core B) :
    h.symm.image (h.image p) = p := by
  apply Subtype.ext
  have a := (h.visible _).mpr (region_visible p)
  exact (h.symm.image_at a).trans (by rw [f.symm_apply_apply,supported_region p.property.1])

def Preserves.transfer (h : Preserves f) : Core B ≃o Core C where
  toFun := h.image
  invFun := h.symm.image
  left_inv := h.image_back
  right_inv := h.symm.image_back
  map_rel_iff' := by intro p q; exact h.image_le _ _

theorem Preserves.dual (h : Preserves f) : Dual h.transfer := by
  apply dual_iff.mpr
  intro p q
  change Disjoint (f (forget p.val)).support (f (forget q.val)).support ↔ _
  rw [← support_disjoint,h,support_disjoint,supported_region p.property.1,
    supported_region q.property.1]

theorem Preserves.equivalent (h : Preserves f) (a : Visible u) :
    (h.transfer ⟨u.support,Profiles.visible.mp a⟩).val = (f u).support :=
  h.image_at a

#print axioms Preserves.image_at
#print axioms Preserves.image_le
#print axioms Preserves.image_back
#print axioms Preserves.transfer
#print axioms Preserves.dual
#print axioms Preserves.equivalent

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
