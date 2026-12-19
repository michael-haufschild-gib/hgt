import GaloisForLFunctions.HTGeometry.Distinctions.AllAtomSets

/-!
# Each threshold gives exactly one labelled logic

A named set of alternatives in the small or co-small algebra
is exactly a set that passes the size test. The atom labels
then fix every statement and the isomorphism.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

namespace Sizes

open Cardinal

variable {X : Type u} {κ : Cardinal.{u}} {A D : Set X}

variable {b : ℵ₀ ≤ κ}

theorem represented_image (b : ℵ₀ ≤ κ) (A : Set X) :
    Represented (labels X b '' A) ↔ Allowed κ A := by
  have u (a : model X b) : points a = labels X b '' a.val := by
    rw [← Equiv.preimage_eq_iff_eq_image]
    ext x
    exact single_le
  constructor
  · rintro ⟨a,h⟩
    rw [u] at h
    have k : a.val = A :=
      Set.Subset.antisymm ((Set.image_subset_image_iff (labels X b).injective).mp h.le)
        ((Set.image_subset_image_iff (labels X b).injective).mp h.ge)
    exact k ▸ (show Allowed κ a.val from a.property)
  intro g
  exact ⟨⟨A,g⟩,u _⟩

theorem model_threshold (X : Type u) (b : ℵ₀ ≤ κ) : Threshold (model X b) κ := by
  intro P
  let f := labels X b
  obtain ⟨A,rfl⟩ : ∃ A, f '' A = P := ⟨_,f.image_preimage P⟩
  rw [← f.image_compl, mk_image_eq f.injective, mk_image_eq f.injective]
  exact represented_image b A

theorem joins (X : Type u) (b : ℵ₀ ≤ κ) : Joins (model X b) := by
  letI := atomic X b
  exact gluing_threshold.mpr ⟨_,model_threshold X b⟩

theorem unique_model [IsAtomic B] (b : ℵ₀ ≤ κ) (h : Threshold B κ) :
    ∃! f, Extends (labels (Point B) b) f := by
  letI := atomic (Point B) b
  exact (extension_iff _).mpr fun P => (h P).trans (represented_image b P).symm

theorem normal_form [IsAtomic B] (m : Joins B) :
    ∃ κ, ∃ b : ℵ₀ ≤ κ, ∃! f, Extends (labels (Point B) b) f := by
  obtain ⟨κ,b,t⟩ := infinite_threshold.mp m
  exact ⟨κ,b,unique_model b t⟩

#print axioms represented_image
#print axioms model_threshold
#print axioms joins
#print axioms unique_model
#print axioms normal_form

end Sizes

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
