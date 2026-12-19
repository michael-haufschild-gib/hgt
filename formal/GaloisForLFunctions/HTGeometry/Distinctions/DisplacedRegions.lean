import GaloisForLFunctions.HTGeometry.Distinctions.RigidExcess

/-!
# Completeness inside every displaced region

Exchange a region with a disjoint copy. Restrict this motion
to any chosen subregion and its image. At the complement of
the original region its upper answer adds just that subregion.
Thus gluing such restrictions constructs arbitrary suprema.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

def CompleteInside (r : B) :=
  ∀ A : Set B, r ∈ upperBounds A → ∃ z, IsLUB A z

def Displaced (r : B) :=
  ∃ w : Loss B, w.Binary ∧ Disjoint r (w.turn r)

theorem first_half (h : Disjoint r (w.turn r)) : r ≤ w.doubt r := by
  have l : r ≤ w.turn rᶜ := by rw [turn_neg]; exact h.le_compl_right
  exact le_inf (w.above r) (l.trans (le_sup_left.trans (w.turn_join _).le))

theorem piece_cut (b : w.Binary) (h : Disjoint r (w.turn r)) (k : z ≤ r) :
    (piece w z).may rᶜ = rᶜ ⊔ z := by
  have l : w.turn z ≤ w.turn r := binary.mpr b k
  rw [range,piece_doubt,doubt_neg]
  apply le_antisymm
  · have a : w.doubt z ≤ w.turn z ⊔ z := inf_le_left.trans (w.turn_join _).ge
    exact sup_le le_sup_left (inf_le_right.trans
      (a.trans (sup_le_sup (l.trans h.le_compl_left) le_rfl)))
  exact sup_le_sup le_rfl (le_inf (k.trans (first_half h))
    (first_half (Disjoint.mono k l h)))

/-- Completeness over a common binary upper bound suffices. -/
def BoundedJoins (B : Type*) [BooleanAlgebra B] :=
  ∀ S : Set (Loss B), ∀ w : Loss B, w.Binary → w ∈ upperBounds S →
    ∃ v, MinimalUpper S v

theorem BoundedJoins.interior (m : BoundedJoins B) (d : Displaced r) :
    CompleteInside r := by
  obtain ⟨w,b,h⟩ := d
  intro A a
  let S := piece w '' A
  have l : w ∈ upperBounds S := by
    rintro _ ⟨z,_,rfl⟩
    exact piece_le w z
  obtain ⟨v,k⟩ := m _ _ b l
  refine ⟨v.may rᶜ ⊓ r,?_,?_⟩
  · intro z p
    have t := k.hull.upper (Set.mem_image_of_mem (piece w) p) rᶜ
    rw [piece_cut b h (a p)] at t
    exact le_inf (le_sup_right.trans t) (a p)
  intro y n
  have t : v.may rᶜ ≤ rᶜ ⊔ y := by
    apply (k.hull _ _).mpr
    refine ⟨le_sup_left,?_⟩
    rintro _ ⟨z,p,rfl⟩
    rw [piece_cut b h (a p)]
    exact sup_le_sup le_rfl (n p)
  simpa only [compl_compl] using with_alternative.mp t

theorem Joins.bounded (m : Joins B) : BoundedJoins B :=
  fun S _ b t => m S (coherent_below b t)

theorem Joins.interior (m : Joins B) (d : Displaced r) :
    CompleteInside r := m.bounded.interior d

#print axioms first_half
#print axioms piece_cut
#print axioms BoundedJoins.interior
#print axioms Joins.bounded
#print axioms Joins.interior

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
