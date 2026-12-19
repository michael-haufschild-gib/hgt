import GaloisForLFunctions.HTGeometry.Distinctions.PeakOfABlock

/-!
# Recovering implication from an ungrouped family

Treat the unique absent label as zero. Read the arrows from
each member of a block to its peak. With three nonzero disjoint
parts, adding reflexivity and arrows from zero gives precisely
the implication order, without taking any transitive closure.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Blocks

open Answers

variable {X Y : Type*} {H K : Set (Set B)} {D E : Set B} {a p q : B}

def Absent {X : Type*} (H : Set (Set X)) (x : X) := ∀ D ∈ H, x ∉ D

def Implies {X : Type*} (H : Set (Set X)) (x y : X) :=
  x = y ∨ Absent H x ∨ ∃ D ∈ H, x ∈ D ∧ Peak H D y

theorem Between.full (k : Between H) (p : Wide x) : Set.Ioc ⊥ x ∈ H := by
  obtain ⟨r,s,a,b,d,e⟩ := Profiles.divisible.mp p
  have n := fun i : r = s => a (d.eq_bot_of_le i.le)
  exact k.1 (interval (bot_lt_iff_ne_bot.mpr a) (le_sup_left.trans e.le)
    (bot_lt_iff_ne_bot.mpr b) (le_sup_right.trans e.le) n)

theorem absent (h : Wide (⊤ : B)) (k : Between H) : Absent H x ↔ x = ⊥ := by
  refine ⟨fun t => by_contra fun n => t _ (k.full h) ⟨bot_lt_iff_ne_bot.mpr n,le_top⟩,
    fun e _ t l => k.nonzero t l e⟩

theorem implies (h : Ample B) (k : Between H) : Implies H x y ↔ x ≤ y := by
  constructor
  · rintro (e|a|⟨D,t,b,c⟩)
    · exact e.le
    · rw [(absent h.wide_top k).mp a]; exact bot_le
    exact ((peak h k t).mp c).2 b
  intro l
  rcases eq_or_lt_of_le l with e|r
  · exact .inl e
  right
  by_cases n : x = ⊥
  · exact .inl ((absent h.wide_top k).mpr n)
  have t := k.full (bigger n r)
  exact .inr ⟨_,t,⟨bot_lt_iff_ne_bot.mpr n,l⟩,(peak h k t).mpr
    ⟨⟨lt_of_le_of_lt bot_le r,le_rfl⟩,fun _ i => i.2⟩⟩

theorem raw {S : Set (Loss B)} (h : Ample B) (t : Answers.regional S) :
    Implies (ungroup (answers '' S)) x y ↔ x ≤ y :=
  implies h (from_regional t)

theorem threshold (k : Between H) : (∃ x y, Linked H x y) ↔ Ample B := by
  constructor
  · rintro ⟨x,y,t⟩
    rcases (linked k).mp t with ⟨p,l⟩|⟨p,l⟩
    · exact ⟨_,p,(lt_of_lt_of_le l le_top).ne⟩
    exact ⟨_,p,(lt_of_lt_of_le l le_top).ne⟩
  rintro ⟨x,t,n⟩
  exact ⟨_,_,linked_of_lt k t (lt_of_le_of_ne le_top n)⟩

#print axioms Between.full
#print axioms absent
#print axioms implies
#print axioms raw
#print axioms threshold

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
