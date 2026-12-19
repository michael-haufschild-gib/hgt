import GaloisForLFunctions.HTGeometry.Distinctions.LeastBlocks
import GaloisForLFunctions.HTGeometry.Distinctions.ForcedReversal

/-!
# Spans in a family of ungrouped fibres

Keep any family of blocks between the regional classes and
all possible loss classes. For unequal labels their span is
the intersection of all common blocks. Its upper bound is
always the join. With a divisible lower endpoint the span is
the full closed interval.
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

def Between (H : Set (Set B)) := intervals B ⊆ H ∧ H ⊆ ungroup (all B)

theorem from_regional {S : Set (Loss B)} (h : Answers.regional S) :
    Between (ungroup (answers '' S)) := by
  constructor
  · rw [← classes]
    rintro D ⟨n,R,⟨_,⟨r,rfl⟩,rfl⟩,a,k⟩
    exact ⟨n,_,⟨_,h r,rfl⟩,a,k⟩
  rintro D ⟨n,R,⟨u,_,rfl⟩,a,k⟩
  exact ⟨n,_,⟨u,Set.mem_univ _,rfl⟩,a,k⟩

theorem base : Between (intervals B) := by
  rw [← classes]
  exact from_regional regions_only

theorem Between.loss (k : Between H) (t : D ∈ H) (l : x ∈ D) :
    ∃ u : Loss B, D = {y | answers u y x} := by
  obtain ⟨_,_,⟨u,_,rfl⟩,a,e⟩ := k.2 t
  rw [e] at l ⊢
  exact ⟨u,Set.ext fun y => by
    simp only [Set.mem_setOf_eq,collision,collision.mp l]⟩

theorem Between.nonzero (k : Between H) (t : D ∈ H) (l : x ∈ D) : x ≠ ⊥ := by
  obtain ⟨u,e⟩ := k.loss t l
  obtain ⟨y,m,n⟩ := (k.2 t).1.exists_ne x
  rw [e] at m
  intro a
  apply n
  exact le_antisymm ((u.above _).trans ((collision.mp m).le.trans
    (by rw [a,u.keeps_bot.eq]))) (a.symm ▸ bot_le)

theorem Between.convex (k : Between H) (t : D ∈ H) (l : x ∈ D) (m : y ∈ D)
    (p : x ≤ z) (q : z ≤ x ⊔ y) : z ∈ D := by
  obtain ⟨u,e⟩ := k.loss t l
  rw [e] at m ⊢
  exact le_antisymm ((u.mono q).trans (by rw [alternative,collision.mp m,sup_idem])) (u.mono p)

def Span {X : Type*} (H : Set (Set X)) (x y : X) : Set X :=
  {t | ∀ D ∈ H, x ∈ D → y ∈ D → t ∈ D}

theorem exchange {H : Set (Set X)} (x y : X) : Span H x y = Span H y x :=
  Set.ext fun _ => ⟨fun h D t p q => h D t q p,fun h D t p q => h D t q p⟩

theorem Between.inside (k : Between H) (p : x ≤ z) (q : z ≤ x ⊔ y) :
    z ∈ Span H x y :=
  fun _ h l m => k.convex h l m p q

theorem Between.upper (k : Between H) (p : x ≠ ⊥) (q : y ≠ ⊥) (n : x ≠ y)
    (m : z ∈ Span H x y) : ⊥ < z ∧ z ≤ x ⊔ y := by
  have a := bot_lt_iff_ne_bot.mpr p
  have b := bot_lt_iff_ne_bot.mpr q
  exact m _ (k.1 (interval a le_sup_left b le_sup_right n)) ⟨a,le_sup_left⟩ ⟨b,le_sup_right⟩

theorem Between.span (k : Between H) (p : Wide x) (l : x < y) :
    z ∈ Span H x y ↔ x ≤ z ∧ z ≤ y := by
  refine ⟨fun h => ?_,fun t => k.inside t.1 (t.2.trans le_sup_right)⟩
  have a (r) (d : r < x) : r < z ∧ z ≤ y :=
    h _ (k.1 (interval d l.le (d.trans l) le_rfl l.ne)) ⟨d,l.le⟩ ⟨d.trans l,le_rfl⟩
  obtain ⟨r,s,n,m,t,e⟩ := Profiles.divisible.mp p
  have i := a r (lt_of_le_of_ne (le_sup_left.trans e.le)
    (fun f => m (t.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans f.ge)))))
  have j := a s (lt_of_le_of_ne (le_sup_right.trans e.le)
    (fun f => n (t.eq_bot_of_le (le_sup_left.trans (e.le.trans f.ge)))))
  exact ⟨e.ge.trans (sup_le i.1.le j.1.le),i.2⟩

#print axioms from_regional
#print axioms base
#print axioms Between.loss
#print axioms Between.nonzero
#print axioms Between.convex
#print axioms Between.inside
#print axioms Between.upper
#print axioms Between.span

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
