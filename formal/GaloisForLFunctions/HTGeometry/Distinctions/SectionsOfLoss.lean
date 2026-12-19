import GaloisForLFunctions.HTGeometry.Distinctions.ConsistentRegions

/-!
# Realizing locally specified factors

A part of each uncertainty region must be retained and choices
must agree where two regions overlap. These are all the conditions.
Enlarging each statement by its chosen part gives the unique
language with that uncertainty function.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

def Section (w : Loss B) (f : B → B) :=
  (∀ x, f x ≤ w.doubt x) ∧ (∀ x, w.Keeps (f x)) ∧
    ∀ x y, f x ⊓ w.doubt y ≤ f y

theorem Binary.sectionOf (a : w.Binary) (h : u ≤ w) : w.Section u.doubt :=
  ⟨doubt_mono h,a.retains h,a.overlap h⟩

theorem doubt_injective : Function.Injective (doubt (B := B)) := by
  intro u v h
  exact ext fun x => by rw [range,range v,h]

theorem Section.agree (t : w.Section f) (x y : B) :
    f x ⊓ w.doubt y = f y ⊓ w.doubt x :=
  le_antisymm (le_inf (t.2.2 _ _) (inf_le_of_left_le (t.1 _)))
    (le_inf (t.2.2 _ _) (inf_le_of_left_le (t.1 _)))

theorem Section.stable (t : w.Section f) (h : w.doubt x ≤ w.doubt y) : f x ≤ f y :=
  (inf_eq_left.mpr ((t.1 x).trans h)).ge.trans (t.2.2 _ _)

theorem Section.neg (t : w.Section f) (x : B) : f xᶜ = f x :=
  le_antisymm (t.stable (w.doubt_neg _).le) (t.stable (w.doubt_neg _).ge)

theorem Section.mono (t : w.Section f) : Monotone (fun x => x ⊔ f x) := by
  intro x y l
  apply sup_le (le_sup_of_le_left l)
  have k : f x ≤ y ⊔ w.doubt y := (t.1 _).trans (inf_le_left.trans
    ((w.mono l).trans (w.range y).le))
  exact with_alternative.mpr ((le_inf inf_le_left (with_alternative.mp k)).trans (t.2.2 x y))

theorem Section.nested (t : w.Section f) (x : B) : w.Inside x (x ⊔ f x) :=
  ⟨le_sup_of_le_left (w.below x),sup_le (w.above x) ((t.1 _).trans inf_le_left)⟩

theorem Section.vanish (t : w.Section f) (l : f x ≤ x) : f x = ⊥ := by
  have a : f x ≤ (w.must x)ᶜ := (t.1 x).trans (by rw [doubt_lower]; exact inf_le_right)
  exact le_bot_iff.mp ((le_inf ((t.2.1 x).ge.mpr l) a).trans inf_compl_eq_bot.le)

theorem Section.language (t : w.Section f) : Language (fun x => x ⊔ f x) := by
  refine ⟨fun x => le_sup_left,t.mono,fun x => ?_,fun x h => ?_⟩
  · exact sup_eq_left.mpr (le_sup_of_le_right (t.stable (t.nested x).smaller))
  exact sup_eq_left.mpr ((t.neg _).le.trans ((t.vanish (le_sup_right.trans h.le)).le.trans bot_le))

def Section.induced (t : w.Section f) : Loss B := ⟨_,t.language⟩

theorem Section.definition (t : w.Section f) (x : B) : t.induced.may x = x ⊔ f x := rfl

theorem Section.realized (t : w.Section f) : t.induced.doubt = f := by
  funext x
  rw [doubt,t.definition,t.definition,t.neg,← sup_inf_right,inf_compl_eq_bot,bot_sup_eq]

theorem Section.le (t : w.Section f) : t.induced ≤ w :=
  movement_order.mpr fun x => (congrFun t.realized x).le.trans (t.1 _)

theorem Section.unique (t : w.Section f) : ∃! u : Loss B, u.doubt = f :=
  ⟨_,t.realized,fun _ k => doubt_injective (k.trans t.realized.symm)⟩

theorem Binary.subordinate (a : w.Binary) : u ≤ w ↔ w.Section u.doubt :=
  ⟨a.sectionOf,fun k => movement_order.mpr k.1⟩

end Loss

#print axioms Loss.Binary.sectionOf
#print axioms Loss.doubt_injective
#print axioms Loss.Section.agree
#print axioms Loss.Section.neg
#print axioms Loss.Section.mono
#print axioms Loss.Section.language
#print axioms Loss.Section.realized
#print axioms Loss.Section.le
#print axioms Loss.Section.unique
#print axioms Loss.Binary.subordinate

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
