import GaloisForLFunctions.HTGeometry.Distinctions.Localization
import Mathlib.Data.Finite.Sum

/-!
# One infinite answer class

On the changed set we can still match every finite answer class.
With at most one exception those partial bijections suffice to make
the support locally possible. If the exception is cofinite, even the
prescribed new record can be localized.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f g : X → Y} {c : Y}

abbrev Other (f : X → Y) (c : Y) := {x // f x ≠ c}
def away (f : X → Y) (c : Y) : Other f c → Y := fun x => f x.val

theorem away_mass (p : ∀ y, y ≠ c → Nonempty (Fibre g y ≃ Fibre f y)) :
    ∃ e : Other g c ≃ Other f c, away g c = away f c ∘ e := by
  suffices all : ∀ y, Nonempty (Fibre (away g c) y ≃ Fibre (away f c) y) from
    ⟨Equiv.ofFiberEquiv (fun y => (all y).some),
      funext fun x => (Equiv.ofFiberEquiv_map (fun y => (all y).some) x).symm⟩
  intro y
  by_cases e : y = c
  · subst y
    exact ⟨⟨fun x => (x.val.property x.property).elim,
      fun x => (x.val.property x.property).elim,fun x => (x.val.property x.property).elim,
      fun x => (x.val.property x.property).elim⟩⟩
  let r (j : X → Y) : Fibre (away j c) y ≃ Fibre j y :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun x =>
      ⟨⟨x.val,fun u => e (x.property.symm.trans u)⟩,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨(r g).trans ((p y e).some.trans (r f).symm)⟩

/-- The sole exceptional class can use the other classes as destinations.
Its destination choices need not agree with theirs. -/
theorem room_of_except (p : ∀ y, y ≠ c → Nonempty (Fibre g y ≃ Fibre f y))
    (v : ∀ x, g x ≠ f x) : Room f := by
  obtain ⟨e,w⟩ := away_mass p
  have rule (a : Other g c) : g a.val = f (e a).val := congrFun w a
  have rev (a : Other f c) : g (e.symm a).val = f a.val := by
    have t := rule (e.symm a)
    rwa [e.apply_symm_apply] at t
  have same (x : X) (u : f x = c) : g x ≠ c := fun k => v x (k.trans u.symm)
  let k (x : X) := if u : f x = c then (e ⟨x,same x u⟩).val else (e.symm ⟨x,u⟩).val
  refine ⟨k,fun x => ?_,fun x y a b => ?_⟩
  · by_cases i : f x = c
    · simp only [k,dif_pos i]
      rw [← rule]
      exact v x
    simp only [k,dif_neg i]
    rw [← rev ⟨x,i⟩]
    exact (v _).symm
  by_cases i : f x = c
  · have j := a.symm.trans i
    simp only [k,dif_pos i,dif_pos j] at b
    exact congrArg Subtype.val (e.injective (a₁ := ⟨x,same x i⟩) (a₂ := ⟨y,same y j⟩)
      (Subtype.ext b))
  have j : f y ≠ c := fun t => i (a.trans t)
  simp only [k,dif_neg i,dif_neg j] at b
  exact congrArg Subtype.val (e.symm.injective (a₁ := ⟨x,i⟩) (a₂ := ⟨y,j⟩) (Subtype.ext b))

theorem EqualMass.possible_of_except (h : EqualMass g f) (c : Y)
    (t : ∀ y, y ≠ c → Finite (Fibre f y)) : Possible f (changed f g) := by
  apply possible_iff_room.mpr
  exact room_of_except (g := onSet g (changed f g)) (c := c)
    (fun y n => h.cancel (fun _ p => not_not.mp p) y (t y n)) (fun x => x.property)

theorem finite_changed (h : EqualMass g f) (c : Y) (q : Finite (Other f c)) :
    Finite (changed f g) := by
  obtain ⟨e,rfl⟩ := equalMass_iff.mp h
  let k (x : changed f (f ∘ e)) : Other f c ⊕ Other f c :=
    if t : f x.val = c then Sum.inr ⟨e x.val,fun r => x.property (r.trans t.symm)⟩
    else Sum.inl ⟨x.val,t⟩
  haveI : Finite (Other f c) := q
  apply Finite.of_injective k
  intro x y r
  by_cases a : f x.val = c <;> by_cases b : f y.val = c
  · simp only [k,dif_pos a,dif_pos b] at r
    exact Subtype.ext (e.injective (congrArg (fun z : Other f c => z.val) (Sum.inr.inj r)))
  · simp only [k,dif_pos a,dif_neg b] at r
    cases r
  · simp only [k,dif_neg a,dif_pos b] at r
    cases r
  simp only [k,dif_neg a,dif_neg b] at r
  exact Subtype.ext (congrArg (fun z : Other f c => z.val) (Sum.inl.inj r))

/-- Finite cancellation outside a cofinite class, followed by subtraction
inside the now finite support. -/
theorem EqualMass.local_cofinite (h : EqualMass g f) (c : Y) (q : Finite (Other f c)) :
    Local f g := by
  let s := changed f g
  haveI : Finite s := finite_changed h c q
  have other (y : Y) (n : y ≠ c) :
      Nonempty (Fibre (onSet g s) y ≃ Fibre (onSet f s) y) := by
    apply h.cancel (fun _ p => not_not.mp p)
    let i : Fibre f y → Other f c := fun x => ⟨x.val,fun t => n (x.property.symm.trans t)⟩
    exact Finite.of_injective i
      (fun _ _ e => Subtype.ext (congrArg (fun z : Other f c => z.val) e))
  apply local_iff.mpr
  intro y
  by_cases k : y = c
  · subst y
    have mass (p : X → Y) :
        Nat.card (Fibre (onSet p s) c) + Nat.card (Other (onSet p s) c) = Nat.card s := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun x : s => onSet p s x = c))
    obtain ⟨e,_⟩ := away_mass other
    have eq := (mass g).trans (mass f).symm
    rw [Nat.card_congr e] at eq
    exact Finite.card_eq.mp (Nat.add_right_cancel eq)
  exact other y k

#print axioms away_mass
#print axioms room_of_except
#print axioms EqualMass.possible_of_except
#print axioms finite_changed
#print axioms EqualMass.local_cofinite

end GaloisForLFunctions.HTGeometry.Distinctions
