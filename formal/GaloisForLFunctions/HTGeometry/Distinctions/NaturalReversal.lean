import GaloisForLFunctions.HTGeometry.Distinctions.ExteriorSymmetries

/-!
# Classification of the intrinsic reversible motions of one step

A step admits the identity and its own reflection. Exactly
when it has a sole partner, two further motions are possible,
the reflection of that partner and their product.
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

theorem Intrinsic.realization (a : AtLeastThree (Point B)) (t : Intrinsic u f) :
    ∃ e : Equiv.Perm (Point B), Relabels f e := by
  obtain ⟨e,k,_⟩ := (rigid a a).mp t.1
  exact ⟨e,k.symm ▸ transport_stars e⟩

theorem Intrinsic.no_exterior (a : AtLeastThree (Point B)) (t : Intrinsic u f)
    (k : Relabels f e) (l : ∀ p, p ∉ endpoints u → e p = p) :
    f = Equiv.refl _ ∨ f = reflect u := by
  rcases k.within (t.fixes a (.inl rfl)) with h|h
  · have g : e = Equiv.refl _ := Equiv.ext fun p => (em (p ∈ endpoints u)).elim (h p) (l p)
    left
    rw [k.only,g,transport_id]
  have g : e = action u := Equiv.ext fun p =>
    (em (p ∈ endpoints u)).elim (h p) (fun n => (l p n).trans (stationary_point.mpr n).symm)
  right
  rw [k.only,g]
  rfl

theorem Intrinsic.exterior (a : AtLeastThree (Point B)) (t : Intrinsic u f)
    (k : Relabels f e) (l : SolePartner u v) (w : ∀ p, p ∉ endpoints u → e p = action v p) :
    f = reflect v ∨ f = (reflect v).trans (reflect u) := by
  have fixed (p) (b : p ∈ endpoints u) : action v p = p :=
    stationary_point.mpr (Set.disjoint_left.mp (pair_adequate.mp l.1) b)
  have m := t.fixes a (.inl rfl)
  rcases k.within m with h|h
  · have g : e = action v := Equiv.ext fun p =>
      (em (p ∈ endpoints u)).elim (fun n => (h p n).trans (fixed p n).symm) (w p)
    left
    rw [k.only,g]
    rfl
  have g : e = (action v).trans (action u) := by
    apply Equiv.ext
    intro p
    change e p = action u (action v p)
    by_cases n : p ∈ endpoints u
    · rw [fixed p n,h p n]
    rw [← w p n]
    exact (stationary_point.mpr (mt (k.stable m p).mp n)).symm
  right
  rw [k.only,g,transport_trans]
  rfl

theorem all_intrinsic (a : AtLeastThree (Point B)) :
    Intrinsic u f ↔ f = Equiv.refl _ ∨ f = reflect u ∨
      ∃ v, SolePartner u v ∧ (f = reflect v ∨ f = (reflect v).trans (reflect u)) := by
  constructor
  · intro t
    obtain ⟨e,k⟩ := t.realization a
    by_cases b : ∀ p, p ∉ endpoints u → e p = p
    · exact (t.no_exterior a k b).imp_right Or.inl
    obtain ⟨p,w⟩ := not_forall.mp b
    have z : p ∉ endpoints u := fun i => w (fun n => (n i).elim)
    obtain ⟨v,l,h⟩ := t.outside a k z (fun m => w (fun _ => m))
    exact .inr (.inr ⟨v,l,t.exterior a k l h⟩)
  rintro (rfl|rfl|⟨v,h,rfl|rfl⟩)
  · exact natural_id _
  · exact natural_reflection _
  · exact h.intrinsic
  exact h.intrinsic.sequence (natural_reflection _)

theorem reflection_moves (a : AtLeastThree (Point B)) (u : Step B) :
    reflect u ≠ Equiv.refl _ := by
  obtain ⟨p,q,n,rfl⟩ := presentation u
  obtain ⟨r,l,k⟩ := a.2 p q
  intro m
  have z := congrArg (fun f : Equiv.Perm (Step B) => f (merge l.symm)) m
  change reflect (merge n) (merge l.symm) = merge l.symm at z
  rw [reflects_corner n l.symm k.symm] at z
  exact corner n l.symm k.symm (by rw [z,merge_ends]; exact .inl rfl)

theorem unique_motion (a : AtLeastThree (Point B)) :
    (∃! f, Intrinsic u f ∧ f ≠ Equiv.refl _) ↔ ¬∃ v, SolePartner u v := by
  constructor
  · rintro ⟨f,_,k⟩ ⟨v,l⟩
    have m := (k _ ⟨natural_reflection _,reflection_moves a u⟩).trans
      (k _ ⟨l.intrinsic,reflection_moves a v⟩).symm
    exact (pair_reflect.mp l.1).1 (reflect_faithful a m)
  intro h
  refine ⟨_,⟨natural_reflection _,reflection_moves a u⟩,fun g k => ?_⟩
  rcases (all_intrinsic a).mp k.1 with l|l|⟨v,b,_⟩
  · exact (k.2 l).elim
  · exact l
  exact (h ⟨v,b⟩).elim

#print axioms Intrinsic.realization
#print axioms Intrinsic.no_exterior
#print axioms Intrinsic.exterior
#print axioms all_intrinsic
#print axioms reflection_moves
#print axioms unique_motion

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
