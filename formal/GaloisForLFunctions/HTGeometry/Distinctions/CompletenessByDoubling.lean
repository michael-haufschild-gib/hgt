import GaloisForLFunctions.HTGeometry.Distinctions.UniversalExtension

/-!
# Doubling detects completeness

For two copies of one logic, the coordinate exchange displaces
an entire copy. Gluing subswaps of that exchange alone already
tests completeness of the original logic.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

theorem all_suprema (t : CompleteInside (⊤ : B)) : Joins B := by
  intro S k
  exact exists_iff.mpr ⟨k,hull_iff.mpr fun x =>
    t (reports S x) (fun _ _ => le_top)⟩

theorem first_copy (B : Type*) [BooleanAlgebra B] :
    Displaced ((⊤, ⊥) : B × B) := by
  let g : B × B ≃o B × B := OrderIso.prodComm
  have k : Function.Involutive g := fun _ => rfl
  obtain ⟨u,h,_⟩ := (order_involution g).mp k
  refine ⟨u,binary.mp (h.symm ▸ g.monotone),?_⟩
  rw [h]
  apply disjoint_iff.mpr
  exact Prod.ext (inf_bot_eq (⊤ : B)) (bot_inf_eq (⊤ : B))

theorem square_sums (a : BoundedJoins (B × B)) : CompleteInside (⊤ : B) := by
  intro A _
  let f : B → B × B := fun x => (x,⊥)
  have h : (⊤,⊥) ∈ upperBounds (f '' A) := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨le_top,le_rfl⟩
  obtain ⟨u,t⟩ := a.interior (first_copy B) _ h
  refine ⟨u.1,fun _ m => (t.1 (Set.mem_image_of_mem f m)).1,?_⟩
  intro z b
  have l : (z,⊤) ∈ upperBounds (f '' A) := by
    rintro _ ⟨x,m,rfl⟩
    exact ⟨b m,le_top⟩
  exact (t.2 l).1

theorem product_sums {C : Type*} [BooleanAlgebra C]
    (a : CompleteInside (⊤ : B)) (b : CompleteInside (⊤ : C)) :
    CompleteInside (⊤ : B × C) := by
  intro A _
  obtain ⟨x,p⟩ := a (Prod.fst '' A) (fun _ _ => le_top)
  obtain ⟨y,q⟩ := b (Prod.snd '' A) (fun _ _ => le_top)
  exact ⟨(x,y),isLUB_prod.mpr ⟨p,q⟩⟩

theorem double : Joins (B × B) ↔ CompleteInside (⊤ : B) :=
  ⟨fun h => square_sums h.bounded,fun h => all_suprema (product_sums h h)⟩

theorem bounded_double : BoundedJoins (B × B) ↔ CompleteInside (⊤ : B) :=
  ⟨square_sums,fun h => (double.mpr h).bounded⟩

#print axioms all_suprema
#print axioms first_copy
#print axioms square_sums
#print axioms product_sums
#print axioms double
#print axioms bounded_double

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
