import GaloisForLFunctions.HTGeometry.Distinctions.TernaryAlgebra

/-!
# The involutory quandle of elementary losses

Each recovery reflection is itself a symmetry. It fixes
its own step, is its own inverse, and distributes over
all other reflections. On an overlapping pair the two
reflections obey the braid relation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

variable {f : Step B ≃ Step C} {e : Point B ≃ Point C}

theorem idempotent (u : Step B) : reflect u u = u := fixed_iff.mpr (.inl rfl)

theorem turn_point (u v : Step B) (p : Point B) :
    action (reflect u v) p = action u (action v (action u p)) :=
  Subtype.ext (conjugate u v p.val)

theorem distribute (u v w : Step B) :
    reflect u (reflect v w) = reflect (reflect u v) (reflect u w) := by
  apply Subtype.ext
  apply turn_injective
  funext x
  rw [conjugate,conjugate,conjugate,conjugate,conjugate,conjugate]
  rw [u.val.reversal,u.val.reversal]

theorem symmetries (u : Step B) : Triples (reflect u) :=
  ternary_algebra.mpr (distribute u)

theorem reflect_faithful (a : AtLeastThree (Point B)) :
    Function.Injective (reflect (B := B)) := by
  intro u v h
  apply action_faithful
  apply Equiv.ext
  intro p
  apply (star_inclusion a).mp
  rw [← transport_stars,← transport_stars]
  exact (congrArg (fun g : Equiv.Perm (Step B) => g '' star p) h).le

theorem reverse_merge (a : p ≠ q) : merge a.symm = merge a := by
  apply determined
  rw [merge_ends,merge_ends,Set.pair_comm]

theorem third (h : reflect u v ≠ v) : reflect u v = reflect v u := by
  have k := mt fixed_iff.mpr h
  obtain ⟨p,q,r,a,b,c,rfl,rfl⟩ := distinct_meet (fun t => k (.inl t)) (fun t => k (.inr t))
  rw [reflects_corner a b c,reflects_corner b a c.symm,reverse_merge]

theorem braid (h : reflect u v ≠ v) (w : Step B) :
    reflect u (reflect v (reflect u w)) = reflect v (reflect u (reflect v w)) := by
  rw [distribute,reflect_twice u,distribute v u,reflect_twice v,third h]

theorem independent (k : Adequate {u,v}) (w : Step B) :
    reflect u (reflect v w) = reflect v (reflect u w) := by
  rw [distribute,(pair_reflect.mp k).2]

theorem commute (a : AtLeastThree (Point B)) :
    Function.Commute (reflect u) (reflect v) ↔ u = v ∨ Adequate {u,v} := by
  rw [← fixed_iff]
  constructor
  · intro k
    apply reflect_faithful a
    apply Equiv.ext
    intro w
    have h := distribute u v (reflect u w)
    rw [k _,reflect_twice u] at h
    exact h.symm
  intro e w
  rw [distribute,e]

#print axioms idempotent
#print axioms turn_point
#print axioms distribute
#print axioms symmetries
#print axioms reflect_faithful
#print axioms third
#print axioms braid
#print axioms independent
#print axioms commute

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
