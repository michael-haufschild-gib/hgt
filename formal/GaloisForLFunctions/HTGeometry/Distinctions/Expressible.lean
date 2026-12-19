import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Atoms

/-!
# Expressibility in a Boolean algebra without points

Take all ways of keeping a language of statements. Each statement
has a strongest expressible consequence and retained statements
can still be negated. The weakest expressible sufficient condition
is forced. No space of states or operations on states is given.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

/-- A map of statements to their strongest retained consequences. -/
def Language {B : Type*} [BooleanAlgebra B] (f : B → B) :=
  (∀ x, x ≤ f x) ∧ Monotone f ∧ (∀ x, f (f x) = f x) ∧
    (∀ x, f x = x → f xᶜ = xᶜ)

abbrev Loss (B : Type*) [BooleanAlgebra B] := {f : B → B // Language f}

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

def may (u : Loss B) (x : B) : B := u.val x

def must (u : Loss B) (x : B) : B := (u.may xᶜ)ᶜ

def Keeps (u : Loss B) (x : B) := u.may x = x

theorem ext (h : ∀ x, u.may x = v.may x) : u = v := Subtype.ext (funext h)

theorem order : u ≤ v ↔ ∀ x, u.may x ≤ v.may x := Iff.rfl

theorem above (u : Loss B) (x : B) : x ≤ u.may x := u.property.1 x

theorem mono (u : Loss B) : Monotone u.may := u.property.2.1

theorem twice (u : Loss B) (x : B) : u.may (u.may x) = u.may x := u.property.2.2.1 x

theorem Keeps.neg (k : u.Keeps x) : u.Keeps xᶜ := u.property.2.2.2 x k

theorem keeps_may (u : Loss B) (x : B) : u.Keeps (u.may x) := u.twice x

theorem keeps_must (u : Loss B) (x : B) : u.Keeps (u.must x) := (u.keeps_may xᶜ).neg

theorem Keeps.eq (k : u.Keeps x) : u.may x = x := k

theorem Keeps.le (k : u.Keeps x) : u.may y ≤ x ↔ y ≤ x :=
  ⟨(u.above y).trans,fun h => (u.mono h).trans k.eq.le⟩

theorem fixed : u.Keeps x ↔ u.may x ≤ x :=
  ⟨fun h => h.eq.le,fun h => le_antisymm h (u.above x)⟩

theorem must_compl (u : Loss B) (x : B) : u.must xᶜ = (u.may x)ᶜ := by
  rw [must,compl_compl]

theorem may_compl (u : Loss B) (x : B) : u.may xᶜ = (u.must x)ᶜ := by
  rw [must,compl_compl]

theorem below (u : Loss B) (x : B) : u.must x ≤ x :=
  (compl_le_compl (u.above xᶜ)).trans (compl_compl _).le

theorem lower_mono (u : Loss B) : Monotone u.must :=
  fun _ _ t => compl_le_compl (u.mono (compl_le_compl t))

theorem Keeps.ge (k : u.Keeps x) : x ≤ u.must y ↔ x ≤ y := by
  refine ⟨fun h => h.trans (u.below y),fun h => ?_⟩
  exact le_compl_iff_le_compl.mpr (k.neg.le.mpr (compl_le_compl h))

theorem Keeps.lower (k : u.Keeps x) : u.must x = x :=
  le_antisymm (u.below x) (k.ge.mpr le_rfl)

theorem fixed_lower : u.Keeps x ↔ u.must x = x :=
  ⟨Keeps.lower,fun h => h ▸ u.keeps_must x⟩

theorem adjoint (u : Loss B) (x y : B) : u.may x ≤ y ↔ x ≤ u.must y :=
  (u.keeps_may x).ge.symm.trans (u.keeps_must y).le

theorem weaker : u ≤ v ↔ ∀ x, v.Keeps x → u.Keeps x := by
  refine ⟨fun h x k => fixed.mpr (((order.mp h) x).trans k.eq.le),fun h => ?_⟩
  exact order.mpr fun x => (h _ (v.keeps_may x)).le.mpr (v.above x)

instance : OrderBot (Loss B) where
  bot := ⟨id,fun _ => le_rfl,monotone_id,fun _ => rfl,fun _ _ => rfl⟩
  bot_le u := order.mpr u.above

theorem exact_may (x : B) : (⊥ : Loss B).may x = x := rfl

theorem exact_iff : u = ⊥ ↔ ∀ x, u.Keeps x :=
  ⟨by rintro rfl x; rfl,fun h => ext fun x => (h x).eq⟩

end Loss

#print axioms Loss.ext
#print axioms Loss.Keeps.le
#print axioms Loss.Keeps.ge
#print axioms Loss.fixed_lower
#print axioms Loss.adjoint
#print axioms Loss.weaker
#print axioms Loss.exact_iff

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
