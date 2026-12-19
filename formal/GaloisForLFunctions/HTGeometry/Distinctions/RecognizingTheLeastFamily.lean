import GaloisForLFunctions.HTGeometry.Distinctions.TheMaximalProfiles

/-!
# Recognition of a least collection of questions

Use only implications among profiles. Check the profile order
and ask that the available questions are precisely failures to
imply a maximal profile. This recognizes the least tables
without the atoms, the logic or the answers as extra data.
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

open Bases

def Sparse (H : Set (Set X)) :=
  ProfileOrder (Entails H) ∧ H = boundary H

theorem boundary_congr {K : Set (Set X)} (h : Entails H = Entails K) :
    boundary H = boundary K := by
  unfold boundary MaximalAnswer
  rw [h]

theorem Sparse.model (a : Sparse H) (n : Nonempty X) :
    ∃ (_ : BooleanAlgebra (Label (Entails H))) (_ : IsAtomic (Label (Entails H)))
      (e : X ≃ Item (Label (Entails H))),
      Blocks.Carries e H (basic (Label (Entails H))) ∧
      Blocks.Carries e (generate (Entails H)) (family (Label (Entails H))) := by
  obtain ⟨b,e,_,m⟩ := a.1.realized
  have h := inhabited.mp (n.map e)
  have t : Blocks.Carries e (generate (Entails H)) (family (Label (Entails H))) :=
    m.reports.mpr rfl
  have p := boundary_respects t
  rw [boundary_model h,← boundary_congr a.1.recovers.2.symm,← a.2] at p
  exact ⟨b,(boundary_order h).mp ((same_profiles p t).mp a.1.recovers.2.symm),e,p,t⟩

theorem sparse_necessary [IsAtomic B] (n : Nonempty X) (a : Blocks.Carries e H (basic B)) :
    Sparse H := by
  have h := inhabited.mp (n.map e)
  have k : Fits (Entails H) e := by
    intro x y
    rw [← profiles a,(boundary_order h).mpr (inferInstance : IsAtomic B)]
    exact (erasures B).order
  have t := k.realizes h
  refine ⟨⟨t.test,t.ample⟩,?_⟩
  have m : Blocks.Carries e (generate (Entails H)) (family B) := t.reports.mpr rfl
  have w : Entails H = Entails (generate (Entails H)) :=
    (same_profiles a m).mpr ((boundary_order h).mpr inferInstance)
  have u := boundary_respects m
  rw [boundary_model h,← boundary_congr w] at u
  exact Set.ext fun D => (a D).symm.trans (u D)

universe u

theorem sparse_recognition {X : Type u} (n : Nonempty X) (H : Set (Set X)) :
    Sparse H ↔ ∃ (B : Type u) (_ : BooleanAlgebra B) (_ : IsAtomic B) (e : X ≃ Item B),
      Blocks.Carries e H (basic B) := by
  refine ⟨fun k => ?_,fun ⟨_,_,_,_,t⟩ => sparse_necessary n t⟩
  obtain ⟨b,t,e,l,_⟩ := k.model n
  exact ⟨_,b,t,e,l⟩

#print axioms boundary_congr
#print axioms Sparse.model
#print axioms sparse_necessary
#print axioms sparse_recognition

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
