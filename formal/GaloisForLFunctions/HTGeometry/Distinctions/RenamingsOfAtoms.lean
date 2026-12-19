import GaloisForLFunctions.HTGeometry.Distinctions.SwappingAcrossTheCut

/-!
# When a renaming of atoms extends uniquely

An atom bijection extends exactly when it preserves and reflects
the family of named subsets. Universal gluing is exactly unique
extension of every permutation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

variable {C : Type*} [BooleanAlgebra C] {e : Point B ≃ Point C} {g : B ≃o C}

def Extends (e : Point B ≃ Point C) (g : B ≃o C) :=
  ∀ i, g i.val = (e i).val

theorem extension : Extends e g ↔ ∀ x, points (g x) = e '' points x := by
  constructor
  · intro h x
    ext j
    rw [e.image_eq_preimage_symm,Set.mem_preimage,contains,contains,
      ← g.le_iff_le (x := (e.symm j).val) (y := x),h,e.apply_symm_apply]
  intro h i
  have r := h i.val
  rw [singleton,Set.image_singleton] at r
  have a : IsAtom (g i.val) := (g.isAtom_iff _).mpr i.property
  have b : (e i).val ≤ g i.val := contains.mp (by rw [r]; exact Set.mem_singleton _)
  exact ((a.le_iff_eq (e i).property.1).mp b).symm

theorem extension_iff [IsAtomic B] [IsAtomic C] (e : Point B ≃ Point C) :
    (∃! g, Extends e g) ↔ ∀ P, Represented P ↔ Represented (e '' P) := by
  constructor
  · rintro ⟨g,a,_⟩ P
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,extension.mp a x⟩
    rintro ⟨y,q⟩
    have k := extension.mp a (g.symm y)
    rw [g.apply_symm_apply,q] at k
    exact ⟨g.symm y,Set.Subset.antisymm ((Set.image_subset_image_iff e.injective).mp k.ge)
      ((Set.image_subset_image_iff e.injective).mp k.le)⟩
  intro t
  choose f r using fun x => (t _).mp (represented x)
  let v := OrderEmbedding.ofMapLEIff f fun x y => by
    rw [← inclusion,r,r,Set.image_subset_image_iff e.injective,inclusion]
  have onto : Function.Surjective v := by
    intro y
    obtain ⟨x,h⟩ := (t (e.symm '' points y)).mpr (by
      rw [e.image_symm_image]
      exact represented y)
    refine ⟨x,injective ?_⟩
    change points (f x) = _
    rw [r,h,e.image_symm_image]
  refine ⟨OrderIso.ofSurjective v onto,extension.mpr r,?_⟩
  intro p a
  ext x
  exact injective ((extension.mp a x).trans (r x).symm)

theorem all_renamings [IsAtomic B] :
    Joins B ↔ ∀ e : Equiv.Perm (Point B), ∃! g, Extends e g := by
  rw [gluing,under_permutations]
  constructor
  · intro k e
    apply (extension_iff e).mpr
    intro P
    constructor
    · rintro ⟨x,rfl⟩
      exact k e x
    rintro ⟨x,t⟩
    have s := k e.symm x
    rw [t,e.symm_image_image] at s
    exact s
  exact fun h e x => ((extension_iff e).mp (h e) _).mp (represented x)

#print axioms extension
#print axioms extension_iff
#print axioms all_renamings

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
