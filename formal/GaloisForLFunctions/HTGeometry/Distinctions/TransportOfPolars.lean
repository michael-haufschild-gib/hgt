import GaloisForLFunctions.HTGeometry.Distinctions.ClosedPolarFamilies

/-!
# Compatibility isomorphisms induce complemented order isomorphisms

Transport the proper closed families by direct image. Their
order and opposite operation depend on the binary recovery
relation alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

namespace Cuts

open DedekindCut

variable {P Q R : DedekindCut B}

variable {S T : Set (Loss B)} {p q : Core (DedekindCut B)}

variable {f : Loss B ≃ Loss C}

def Symmetry (f : Loss B ≃ Loss C) := ∀ u v, (f u).Apart (f v) ↔ u.Apart v

namespace Symmetry

theorem symm (h : Symmetry f) : Symmetry f.symm := by
  intro u v
  rw [← h,f.apply_symm_apply,f.apply_symm_apply]

theorem zero (h : Symmetry f) (u : Loss B) : f u = ⊥ ↔ u = ⊥ := by
  rw [← self_apart,← self_apart,h]

theorem visible (h : Symmetry f) (u : Loss B) : Exposed (f u) ↔ Exposed u := by
  refine ⟨fun ⟨n,v,m,k⟩ => ?_,fun ⟨n,v,m,k⟩ => ?_⟩
  · obtain ⟨v,rfl⟩ := f.surjective v
    exact ⟨mt (h.zero u).mpr n,v,mt (h.zero v).mpr m,(h _ _).mp k⟩
  exact ⟨mt (h.zero u).mp n,_,mt (h.zero v).mp m,(h _ _).mpr k⟩

theorem active (h : Symmetry f) (a : Active S) : Active (f '' S) := by
  obtain ⟨u,t,n⟩ := a
  exact ⟨_,⟨u,t,rfl⟩,mt (h.zero u).mp n⟩

theorem natural (h : Symmetry f) (S : Set (Loss B)) :
    polar (f '' S) = f '' polar S := by
  ext z
  obtain ⟨u,rfl⟩ := f.surjective z
  constructor
  · intro k
    exact ⟨u,fun v b => (h _ _).mp (k _ ⟨v,b,rfl⟩),rfl⟩
  rintro ⟨v,k,e⟩ w ⟨x,b,rfl⟩
  rw [← e,h]
  exact k x b

theorem proper (h : Symmetry f) (k : Proper S) : Proper (f '' S) := by
  rw [Proper,h.natural,h.natural,k.2.2]
  exact ⟨h.active k.1,h.active k.2.1,rfl⟩

def sets (h : Symmetry f) : {S : Set (Loss B) // Proper S} ≃o {S : Set (Loss C) // Proper S} where
  toFun S := ⟨_,h.proper S.property⟩
  invFun S := ⟨_,h.symm.proper S.property⟩
  left_inv S := Subtype.ext (f.symm_image_image S.val)
  right_inv S := Subtype.ext (f.image_symm_image S.val)
  map_rel_iff' := by intro a b; exact Set.image_subset_image_iff f.injective

def regions (h : Symmetry f) : Core (DedekindCut B) ≃o Core (DedekindCut C) :=
  ((polarOrder B).trans h.sets).trans (polarOrder C).symm

theorem image (h : Symmetry f) (p : Core (DedekindCut B)) :
    cone (h.regions p).val = f '' cone p.val :=
  (h.proper (proper_cone p.property)).identified

theorem dual (h : Symmetry f) : Dual h.regions := by
  intro p
  apply (polarOrder C).injective
  apply Subtype.ext
  change cone (h.regions (flip p)).val = cone (h.regions p).valᶜ
  rw [h.image,← polar_cone (h.regions p).property.1,h.image,h.natural,
    polar_cone p.property.1]
  rfl

end Symmetry

#print axioms Symmetry.zero
#print axioms Symmetry.visible
#print axioms Symmetry.natural
#print axioms Symmetry.proper
#print axioms Symmetry.sets
#print axioms Symmetry.image
#print axioms Symmetry.dual

end Cuts

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
