import GaloisForLFunctions.HTGeometry.Distinctions.NaturalReversal

/-!
# The local symmetry is unique even at four atoms

Fix each maximal failing family which does not contain the
chosen step. This intrinsic condition is expressible without
any names for atoms. It singles out the reflection as the
only nonidentity recovery symmetry.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

variable {f g : Equiv.Perm (Step B)} {e : Equiv.Perm (Point B)}

def Local (u : Step B) (f : Equiv.Perm (Step B)) :=
  Triples f ∧ ∀ S, MaximalFailure S → u ∉ S → f '' S = S

theorem local_reflection (a : AtLeastThree (Point B)) (u : Step B) : Local u (reflect u) := by
  refine ⟨symmetries u,?_⟩
  intro S m
  obtain ⟨p,rfl,_⟩ := (all_maximal a).mp m
  intro n
  exact (transport_stars (action u) p).trans (congrArg star (stationary_point.mpr n))

theorem Local.off (a : AtLeastThree (Point B)) (t : Local u f) (k : Relabels f e)
    (p : Point B) (n : p ∉ endpoints u) : e p = p :=
  (star_inclusion a).mp ((k p).symm.trans (t.2 _ (star_maximal a p) n)).le

theorem Local.at (a : AtLeastThree (Point B)) (t : Local u f) (k : Relabels f e) : f u = u := by
  apply determined
  ext p
  obtain ⟨q,rfl⟩ := e.surjective p
  rw [k.carries]
  constructor
  · intro b
    by_contra n
    apply n
    rw [e.injective (t.off a k _ n)]
    exact b
  intro b
  by_contra n
  exact n (t.off a k _ n ▸ b)

theorem local_iff (a : AtLeastThree (Point B)) :
    Local u f ↔ f = Equiv.refl _ ∨ f = reflect u := by
  constructor
  · intro t
    obtain ⟨e,k,_⟩ := (symmetry_iff a a).mp ((triple_criterion a.1 a.1).mpr t.1)
    rcases k.within (t.at a k) with g|g
    · left
      have m : e = Equiv.refl _ := Equiv.ext fun p =>
        (em (p ∈ endpoints u)).elim (g p) (t.off a k p)
      rw [k.only,m,transport_id]
    right
    have m : e = action u := Equiv.ext fun p =>
      (em (p ∈ endpoints u)).elim (g p) fun n =>
        (t.off a k p n).trans (stationary_point.mpr n).symm
    rw [k.only,m]
    rfl
  rintro (rfl|rfl)
  · refine ⟨(natural_id u).1,fun S _ _ => ?_⟩
    ext v
    exact ⟨fun ⟨w,l,h⟩ => (show w = v from h) ▸ l,fun h => ⟨v,h,rfl⟩⟩
  exact local_reflection a _

theorem unique_local (a : AtLeastThree (Point B)) (u : Step B) :
    ∃! f, Local u f ∧ f ≠ Equiv.refl _ :=
  ⟨_,⟨local_reflection a u,reflection_moves a u⟩,fun _ k =>
    ((local_iff a).mp k.1).resolve_left k.2⟩

theorem local_intrinsic (a : AtLeastThree (Point B)) (t : Local u f) : Intrinsic u f := by
  rcases (local_iff a).mp t with rfl|rfl
  · exact natural_id _
  exact natural_reflection _

#print axioms local_reflection
#print axioms Local.off
#print axioms Local.at
#print axioms local_iff
#print axioms unique_local
#print axioms local_intrinsic

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
