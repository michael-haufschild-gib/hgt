import GaloisForLFunctions.HTGeometry.Distinctions.UniversalExtension

/-!
# Which tests recover the order of the items?

For each item use only observations which answer yes on it.
Order separation is equivalent to finding a nonzero retained
part inside every nonzero portion of that same item.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Bases

theorem bigger (n : r ≠ ⊥) (l : r < x) : Wide x :=
  ⟨fun e => n (le_bot_iff.mp (l.le.trans e.le)),fun a => n (a.2 _ l)⟩

theorem outside (t : r < i.val) : Wide rᶜ := by
  apply bigger (mt compl_eq_bot.mp i.property.2)
  exact lt_of_le_of_ne (compl_le_compl t.le)
    (fun k => t.ne (by simpa only [compl_compl] using congrArg compl k.symm))

theorem portion (n : ¬ i.val ≤ y) : ∃ r, r ≠ ⊥ ∧ r < i.val ∧ Disjoint r y := by
  by_contra k
  apply n
  apply proper_parts i.property.1
  intro p t
  exact without.mpr (by_contra fun h =>
    k ⟨_,h,lt_of_le_of_lt inf_le_left t,Disjoint.mono inf_le_right le_rfl disjoint_compl_left⟩)

theorem misses : u.must r ≠ ⊥ ↔ u.may rᶜ ≠ ⊤ :=
  not_congr (by rw [must,compl_eq_bot])

def Sees (u : Loss B) (i : Item B) (r : B) :=
  i ∈ yes u ∧ u.must r ≠ ⊥

theorem Sees.above (k : Sees u i r) (a : i ≤ j) (b : r ≤ s) :
    Sees u j s := by
  have g := read.mp (forward (S := ({u} : Set (Loss B))) a) u rfl k.1
  exact ⟨g,fun e => k.2 (le_bot_iff.mp ((u.lower_mono b).trans e.le))⟩

theorem sufficient : Faithful S ↔ ∀ i : Item B, ∀ r ≠ (⊥ : B), r < i.val →
    ∃ u ∈ S, Sees u i r := by
  constructor
  · intro h i r n t
    let j : Item B := ⟨rᶜ,outside t,mt compl_eq_top.mp n⟩
    by_contra k
    have l : i.val ≤ rᶜ := h i j (read.mpr fun u m a => by
      apply yes_iff.mpr
      exact by_contra fun b => k ⟨u,m,a,misses.mpr b⟩)
    exact n (le_bot_iff.mp ((le_inf le_rfl (t.le.trans l)).trans inf_compl_eq_bot.le))
  intro h i j f
  by_contra d
  obtain ⟨r,n,t,a⟩ := portion (i := i) (y := j.val) d
  obtain ⟨u,m,k,g⟩ := h i _ n t
  exact misses.mp g (top_unique ((yes_iff.mp (read.mp f _ m k)).ge.trans
    (u.mono a.le_compl_left)))

theorem enough (h : Faithful S) (n : r ≠ ⊥) (l : r ≤ i.val) : ∃ u ∈ S, Sees u i r := by
  rcases eq_or_lt_of_le l with e|e
  · obtain ⟨s,k,t,_⟩ := portion (i := i) (y := ⊥)
      (fun z => i.property.1.1 (le_bot_iff.mp z))
    obtain ⟨u,m,b⟩ := sufficient.mp h i s k t
    exact ⟨_,m,b.above le_rfl (t.le.trans e.ge)⟩
  exact sufficient.mp h i r n e

theorem more (h : Faithful S) (l : S ⊆ T) : Faithful T :=
  fun i j a => h i j (read.mpr fun u m => read.mp a u (l m))

#print axioms bigger
#print axioms outside
#print axioms portion
#print axioms misses
#print axioms Sees.above
#print axioms sufficient
#print axioms enough
#print axioms more

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
