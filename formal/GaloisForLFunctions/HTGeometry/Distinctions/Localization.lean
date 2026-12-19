import GaloisForLFunctions.HTGeometry.Distinctions.Components
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Set.Card
import Mathlib.Data.Finite.Perm

/-!
# Relabelling and localization

An observation restricted to a proposed region can change everywhere
while keeping all its answer multiplicities exactly when the region
is possible. This description does not posit any permutation. On
the full source, keeping the same multiplicities is weaker than
being able to fix every unchanged point.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y Z : Type*} {f g : X → Y} {s : Set X}

/-- Agreement of the sizes of the answer classes, including infinite sizes. -/
def EqualMass (f g : X → Y) : Prop :=
  ∀ c : Y, Nonempty (Fibre f c ≃ Fibre g c)

theorem equalMass_iff : EqualMass f g ↔ ∃ e : Equiv.Perm X, f = g ∘ e := by
  constructor
  · intro h
    let w : ∀ y, Fibre f y ≃ Fibre g y := fun y => (h y).some
    exact ⟨Equiv.ofFiberEquiv w,funext fun x => (Equiv.ofFiberEquiv_map w x).symm⟩
  rintro ⟨e,rfl⟩ y
  exact ⟨e.subtypeEquiv (fun _ => Iff.rfl)⟩

theorem EqualMass.post (h : EqualMass f g) (u : Y → Z) :
    EqualMass (u ∘ f) (u ∘ g) := by
  obtain ⟨e,rfl⟩ := equalMass_iff.mp h
  exact equalMass_iff.mpr ⟨e,rfl⟩

theorem EqualMass.symm (h : EqualMass f g) : EqualMass g f :=
  fun c => ⟨(h c).some.symm⟩

def onSet (f : X → Y) (s : Set X) := fun x : s => f x.val

/-- Existence of a new answer at every point with each population conserved. -/
theorem possible_mass :
    Possible f s ↔ ∃ g : s → Y, EqualMass g (onSet f s) ∧ ∀ x : s, g x ≠ f x.val := by
  constructor
  · intro p
    obtain ⟨e,h⟩ := (possible_iff_room.mp p).permute
    exact ⟨onSet f s ∘ e,equalMass_iff.mpr ⟨e,rfl⟩,h⟩
  rintro ⟨g,m,h⟩
  obtain ⟨e,rfl⟩ := equalMass_iff.mp m
  exact possible_iff_room.mpr ⟨e,h,fun _ _ _ p => e.injective p⟩

def changed (f g : X → Y) : Set X := {x | g x ≠ f x}

/-- Altering the observation while leaving every previously unchanged point in place. -/
def Local (f g : X → Y) : Prop :=
  ∃ e : Equiv.Perm X, g = f ∘ e ∧ ∀ x, g x = f x → e x = x

theorem Local.possible (h : Local f g) : Possible f (changed f g) := by
  obtain ⟨e,rfl,m⟩ := h
  exact ⟨e,fun _ p => p,fun x p => m x (not_not.mp p)⟩

theorem local_iff :
    Local f g ↔ EqualMass (onSet g (changed f g)) (onSet f (changed f g)) := by
  constructor
  · rintro ⟨e,rfl,m⟩
    let s := changed f (f ∘ e)
    have t : Realizes f s e := ⟨fun _ p => p,fun x p => m x (not_not.mp p)⟩
    have v (x : X) : x ∈ s ↔ e x ∈ s := by
      refine ⟨fun k => t.stays k,fun k => ?_⟩
      have b := t.back.stays k
      rwa [e.symm_apply_apply] at b
    exact equalMass_iff.mpr ⟨e.subtypeEquiv v,rfl⟩
  intro h
  obtain ⟨e,u⟩ := equalMass_iff.mp h
  refine ⟨Equiv.Perm.ofSubtype e,?_,fun x r => Equiv.Perm.ofSubtype_apply_of_not_mem e
    (fun t => t r)⟩
  funext x
  rw [Function.comp_apply]
  by_cases k : x ∈ changed f g
  · rw [Equiv.Perm.ofSubtype_apply_of_mem e k]
    exact congrFun u ⟨x,k⟩
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem e k]
  exact not_not.mp k

/-- A finite answer class can be cancelled across the unchanged positions. -/
theorem EqualMass.cancel (h : EqualMass g f) (u : ∀ x ∉ s, g x = f x) (c : Y)
    (hc : Finite (Fibre f c)) :
    Nonempty (Fibre (onSet g s) c ≃ Fibre (onSet f s) c) := by
  let I (p : X → Y) := {x : Fibre p c // x.val ∈ s}
  let O (p : X → Y) := {x : Fibre p c // x.val ∉ s}
  let inside (p : X → Y) : Fibre (onSet p s) c ≃ I p :=
    ⟨fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,
      fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  let outside : O g ≃ O f :=
    ⟨fun x => ⟨⟨x.val.val,(u _ x.property).symm.trans x.val.property⟩,x.property⟩,
      fun x => ⟨⟨x.val.val,(u _ x.property).trans x.val.property⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  haveI : Finite (Fibre g c) := Finite.of_equiv _ (h c).some.symm
  have count (p : X → Y) [Finite (Fibre p c)] :
      Nat.card (I p) + Nat.card (O p) = Nat.card (Fibre p c) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : Fibre p c => x.val ∈ s))
  have e := count g
  rw [Nat.card_congr outside,Nat.card_congr (h c).some,← count f] at e
  obtain ⟨r⟩ := Finite.card_eq.mp (Nat.add_right_cancel e)
  exact ⟨(inside g).trans (r.trans (inside f).symm)⟩

theorem EqualMass.local_of_finite (h : EqualMass g f) (t : ∀ c, Finite (Fibre f c)) :
    Local f g :=
  local_iff.mpr fun c => h.cancel (fun _ p => not_not.mp p) c (t c)

theorem finite_local [Finite X] :
    Local f g ↔ EqualMass g f :=
  ⟨fun ⟨e,r,_⟩ => equalMass_iff.mpr ⟨e,r⟩,
    fun h => h.local_of_finite fun _ => inferInstance⟩

#print axioms equalMass_iff
#print axioms possible_mass
#print axioms Local.possible
#print axioms local_iff
#print axioms EqualMass.cancel
#print axioms finite_local

end GaloisForLFunctions.HTGeometry.Distinctions
