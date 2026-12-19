import GaloisForLFunctions.HTGeometry.Distinctions.NoExtraMovingPoints

/-!
# Functions preserving the orbit of each question

Every singleton test has exactly one preimage, so the
function is a permutation. Normalize at the identity.
The image of any set containing the identity is one of its
translates by the inverse of a member.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

namespace Views

namespace Regular

variable {G : Type*} [Group G] {a b c d : G} {φ ψ : G → G} {A : Set G}

def Uniform (φ : G → G) := φ ∈ closure (translations G)

theorem translates :
    Uniform φ ↔ ∀ A : Set G, ∃ g, ∀ a, φ a ∈ A ↔ g * a ∈ A := by
  rw [Uniform,same_questions]
  apply forall_congr'
  intro D
  exact ⟨fun ⟨_,⟨g,rfl⟩,k⟩ => ⟨g,k⟩,fun ⟨g,k⟩ => ⟨_,⟨g,rfl⟩,k⟩⟩

theorem Uniform.injective (h : Uniform φ) : Function.Injective φ := by
  intro a b e
  obtain ⟨g,t⟩ := translates.mp h {φ a}
  have l : g * a = φ a := (t a).mp rfl
  have m : g * b = φ a := (t b).mp e.symm
  exact mul_left_cancel (l.trans m.symm)

theorem Uniform.surjective (h : Uniform φ) : Function.Surjective φ := by
  intro a
  obtain ⟨g,t⟩ := translates.mp h {a}
  exact ⟨g⁻¹ * a,(t _).mpr (mul_inv_cancel_left _ _)⟩

def normalize (φ : G → G) (a : G) := (φ 1)⁻¹ * φ a

theorem at_one (φ : G → G) : normalize φ 1 = 1 := inv_mul_cancel _

theorem Uniform.normalize (h : Uniform φ) : Uniform (Regular.normalize φ) :=
  (closed_under_composition (mult_closed G)).2 _ (extensive ⟨(φ 1)⁻¹,rfl⟩) _ h

theorem trivial_normalization :
    normalize φ = id ↔ φ ∈ translations G := by
  constructor
  · intro e
    exact ⟨φ 1,funext fun a =>
      (inv_mul_eq_iff_eq_mul.mp (show (φ 1)⁻¹ * φ a = a from congrFun e a)).symm⟩
  rintro ⟨g,rfl⟩
  exact funext fun a => by simp only [normalize,mul_one,inv_mul_cancel_left,id_eq]

theorem Uniform.at_subset (h : Uniform φ) (k : φ 1 = 1) (p : 1 ∈ A) :
    ∃ y ∈ A, ∀ z, z ∈ A ↔ y⁻¹ * z ∈ φ '' A := by
  obtain ⟨g,t⟩ := translates.mp h (φ '' A)
  have e (z : G) : z ∈ A ↔ g * z ∈ φ '' A := by
    rw [← t]
    exact ⟨Set.mem_image_of_mem _,fun ⟨x,m,l⟩ => h.injective l ▸ m⟩
  have l : g⁻¹ ∈ A := (e _).mpr ⟨1,p,k.trans (mul_inv_cancel g).symm⟩
  exact ⟨_,l,by rw [inv_inv]; exact e⟩

theorem Uniform.pair (h : Uniform φ) (k : φ 1 = 1) (a : G) :
    φ a = a ∨ φ a = a⁻¹ := by
  obtain ⟨x,d,t⟩ := h.at_subset k (show 1 ∈ ({1,a} : Set G) from .inl rfl)
  have m : x * φ a ∈ ({1,a} : Set G) :=
    (t _).mpr (by rw [inv_mul_cancel_left]; exact Set.mem_image_of_mem _ (.inr rfl))
  rcases d with d|d
  · rw [show x = 1 from d,one_mul] at m
    rcases m with l|l
    · exact .inl (by rw [h.injective ((show φ a = 1 from l).trans k.symm),k])
    exact .inl l
  rw [show x = a from d] at m
  rcases m with l|l
  · exact .inr (mul_eq_one_iff_inv_eq.mp l).symm
  have e := mul_left_cancel ((show a * φ a = a from l).trans (mul_one _).symm)
  exact .inl (e.trans (h.injective (e.trans k.symm)).symm)

#print axioms translates
#print axioms Uniform.injective
#print axioms Uniform.surjective
#print axioms Uniform.normalize
#print axioms trivial_normalization
#print axioms Uniform.at_subset
#print axioms Uniform.pair

end Regular

end Views

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
