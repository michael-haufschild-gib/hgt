import GaloisForLFunctions.HTGeometry.Distinctions.RecognitionOfUnaryTables
import GaloisForLFunctions.HTGeometry.Distinctions.LawsOfFirstMoves

/-!
# Automatic inversion in the original presentation

A function between arbitrary recognized tables which pulls
available tests back to available tests is bijective. Its
inverse is admissible too, and it preserves all profile order.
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

theorem profiles (k : Blocks.Carries v H J) (x y : X) :
    Entails J (v x) (v y) ↔ Entails H x y :=
  ⟨profile k,fun m => profile k.symm (by rwa [v.symm_apply_apply,v.symm_apply_apply])⟩

theorem pull_back (k : Blocks.Carries v H J) (D : Set Y) :
    v ⁻¹' D ∈ H ↔ D ∈ J := by
  rw [← v.image_symm_eq_preimage,k.symm]

theorem compose {Z : Type*} {K : Set (Set Z)} {f : X → Y} {g : Y → Z}
    (a : Preserves H J f) (b : Preserves J K g) :
    Preserves H K (g ∘ f) := fun _ t => a _ (b _ t)

theorem carry (k : Blocks.Carries v H J) : Preserves H J v :=
  fun D t => (pull_back k D).mpr t

universe u w

theorem inversion {X : Type u} {Y : Type w} {H : Set (Set X)} {J : Set (Set Y)}
    (a : Pass H) (b : Pass J) {f : X → Y} (m : Preserves H J f) :
    ∃! g : Y → X, Preserves J H g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨B,i,e,k⟩ := (unary_recognition H).mp a
  obtain ⟨C,j,d,l⟩ := (unary_recognition J).mp b
  have p := compose (compose (carry k.symm) m) (carry l)
  obtain ⟨g,⟨r,s,t⟩,_⟩ := reversible p
  have z := compose (compose (carry l) r) (carry k.symm)
  have left : Function.LeftInverse (e.symm ∘ g ∘ d) f := by
    intro x
    have h := s (e x)
    simp only [Function.comp_apply,e.symm_apply_apply] at h
    rw [Function.comp_apply,Function.comp_apply,h,e.symm_apply_apply]
  have right : Function.RightInverse (e.symm ∘ g ∘ d) f := by
    intro y
    have h := t (d y)
    simp only [Function.comp_apply] at h
    exact d.injective h
  exact ⟨_,⟨z,left,right⟩,fun g w => funext fun y =>
    (congrArg g (right y).symm).trans (w.2.1 _)⟩

theorem bijective (a : Pass H) (b : Pass J) {f : X → Y} (m : Preserves H J f) :
    Function.Bijective f := by
  obtain ⟨g,⟨_,k,l⟩,_⟩ := inversion a b m
  exact ⟨fun _ _ e => (k _).symm.trans ((congrArg g e).trans (k _)),fun y => ⟨_,l y⟩⟩

theorem classification (a : Pass H) (b : Pass J) {f : X → Y} :
    Preserves H J f ↔ ∃! v : X ≃ Y, (⇑v = f) ∧ Blocks.Carries v H J := by
  constructor
  · intro m
    obtain ⟨g,⟨r,s,t⟩,_⟩ := inversion a b m
    let e : X ≃ Y := ⟨f,g,s,t⟩
    refine ⟨e,⟨rfl,fun D => ?_⟩,fun j p => Equiv.ext fun x => congrFun p.1 x⟩
    constructor
    · intro k
      exact (Set.preimage_image_eq D e.injective) ▸ (show e ⁻¹' (e '' D) ∈ H from m _ k)
    intro k
    rw [e.image_eq_preimage_symm]
    exact r _ k
  rintro ⟨e,⟨rfl,k⟩,_⟩
  exact carry k

#print axioms profiles
#print axioms pull_back
#print axioms inversion
#print axioms bijective
#print axioms classification

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
