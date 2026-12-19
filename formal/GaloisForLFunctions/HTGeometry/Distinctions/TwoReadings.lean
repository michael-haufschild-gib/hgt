import GaloisForLFunctions.HTGeometry.Distinctions.UniformDiameter

/-!
# Exact rigidity of two readings

For distinct readings a uniform bound on the distance
between any two answers is necessary and sufficient.
All choices are constant on the classes of finite
Hausdorff distance of reported subsets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


theorem Bounded.rigid (d : Bounded f g) : Rigid (duo f g) := by
  intro T h
  obtain ⟨P,k,rfl⟩ := selection.mp h
  have e (A : Sample X Z) (m : A.Nonempty) :
      P (report f A) ↔ P Set.univ := common_iff.mp k _ _ (d.all (m.image _))
  by_cases l : P Set.univ
  · refine ⟨false,?_⟩
    change select f g P = report f
    funext B
    by_cases m : B.Nonempty
    · rw [select,if_pos ((e B m).mpr l)]
    have t : B = ∅ := by_contra fun p => m (Set.nonempty_iff_ne_empty.mpr p)
    simp only [t,select,report,Set.image_empty,ite_self]
  refine ⟨true,?_⟩
  change select f g P = report g
  funext B
  by_cases m : B.Nonempty
  · rw [select,if_neg (mt (e B m).mp l)]
  have t : B = ∅ := by_contra fun p => m (Set.nonempty_iff_ne_empty.mpr p)
  simp only [t,select,report,Set.image_empty,ite_self]

theorem two_rigid : Rigid (duo f g) ↔ f = g ∨ Bounded f g := by
  refine ⟨fun h => h.diameters false true,?_⟩
  rintro (rfl|t)
  · intro T h
    refine ⟨false,?_⟩
    funext A
    exact (duo_iff.mp h A).elim (fun p => p _ rfl) (fun p => p _ rfl)
  exact t.rigid

theorem two_all :
    Available (duo f g) T ↔
      ∃ P, (∀ U V, Close f g U V → (P U ↔ P V)) ∧ T = select f g P := by
  rw [selection]
  exact exists_congr fun _ => and_congr common_iff Iff.rfl

#print axioms Bounded.rigid
#print axioms two_rigid
#print axioms two_all

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
