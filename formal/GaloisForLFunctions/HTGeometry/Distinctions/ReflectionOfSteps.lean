import GaloisForLFunctions.HTGeometry.Distinctions.AllStepSymmetries

/-!
# The action of a reversal on the steps

A step exchanges its two lost atoms and fixes all others.
Transporting elementary losses by this permutation is the
same as conjugating their reversals.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

def permute (u : Step B) (p : Point B) : Point B :=
  ⟨u.val.turn p.val,((elementary_binary u.property).orderIso.isAtom_iff _).mpr p.property⟩

theorem permute_twice (u : Step B) : Function.Involutive (permute u) :=
  fun p => Subtype.ext (u.val.reversal p.val)

def action (u : Step B) : Equiv.Perm (Point B) := (permute_twice u).toPerm _

theorem action_eq (u : Step B) (p : Point B) : (action u p).val = u.val.turn p.val := rfl

theorem stationary_point : action u p = p ↔ p ∉ endpoints u := by
  rw [Subtype.ext_iff,action_eq,stationary]
  exact not_not.symm

theorem action_left (n : p ≠ q) : action (merge n) p = q :=
  Subtype.ext (exchange_acts p.property q.property (mt Subtype.ext n))

theorem action_right (n : p ≠ q) : action (merge n) q = p :=
  (congrArg (action (merge n)) (action_left n).symm).trans (permute_twice _ _)

theorem action_faithful : Function.Injective (action (B := B)) := by
  intro u v e
  apply determined
  ext p
  exact not_iff_not.mp (by rw [← stationary_point,← stationary_point,e])

def reflect (u : Step B) := transport (action u)

theorem reflect_on_merge (u : Step B) (n : p ≠ q) :
    reflect u (merge n) = merge (show action u p ≠ action u q from
      fun k => n ((action u).injective k)) := on_merge _ n

theorem transported_step (u v : Step B) :
    (reflect u v).val = liftOrder (elementary_binary u.property).orderIso v.val := by
  obtain ⟨p,q,n,rfl⟩ := presentation v
  rw [reflect_on_merge]
  let i := (elementary_binary u.property).orderIso
  change forget (i p.val ⊔ i q.val) = liftOrder i (forget (p.val ⊔ q.val))
  rw [lifted i,i.map_sup]

theorem conjugate (u v : Step B) (x : B) :
    (reflect u v).val.turn x = u.val.turn (v.val.turn (u.val.turn x)) := by
  have t := (lifted (elementary_binary u.property).orderIso).turn v.val (u.val.turn x)
  rw [← transported_step,Binary.acts,Binary.acts,u.val.reversal] at t
  exact t

theorem reflect_twice (u : Step B) : Function.Involutive (reflect u) := by
  intro v
  apply Subtype.ext
  apply turn_injective
  funext x
  rw [conjugate,conjugate,u.val.reversal,u.val.reversal]

theorem reflect_fixed :
    reflect u v = v ↔ Function.Commute u.val.turn v.val.turn := by
  constructor
  · intro h x
    have k := conjugate u v (u.val.turn x)
    rw [h,u.val.reversal] at k
    exact k.symm
  intro k
  apply Subtype.ext
  apply turn_injective
  funext x
  rw [conjugate,k _,u.val.reversal]

theorem fixed_iff :
    reflect u v = v ↔ u = v ∨ Adequate {u,v} := by
  rw [reflect_fixed]
  by_cases n : u = v
  · subst v
    exact iff_of_true (fun _ => rfl) (.inl rfl)
  rw [elementary_commute u.property v.property (mt Subtype.ext n),or_iff_right n,
    Adequate,Set.image_pair]

#print axioms action_left
#print axioms action_right
#print axioms action_faithful
#print axioms transported_step
#print axioms conjugate
#print axioms reflect_twice
#print axioms reflect_fixed
#print axioms fixed_iff

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
