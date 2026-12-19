import GaloisForLFunctions.HTGeometry.Distinctions.VisibleComparisons

/-!
# Finding the direction of implication

A label with a neighbour is divisible. In each block there
is a unique such label comparable with every other divisible
member. This recovers the greatest member, including for
infinite blocks without any atoms.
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

def Active {X : Type*} (H : Set (Set X)) (x : X) := ∃ y, Linked H x y

def Peak {X : Type*} (H : Set (Set X)) (D : Set X) (x : X) :=
  x ∈ D ∧ Active H x ∧ ∀ y ∈ D, Active H y → x = y ∨ Linked H x y

theorem active (h : Ample B) (k : Between H) : Active H x ↔ Wide x := by
  constructor
  · rintro ⟨y,t⟩
    exact ((linked k).mp t).elim And.left fun i => i.1.up i.2.le
  intro p
  by_cases e : x = ⊤
  · subst x
    obtain ⟨y,t,n⟩ := h
    exact ⟨y,(linked_of_lt k t (lt_of_le_of_ne le_top n)).symm⟩
  exact ⟨⊤,linked_of_lt k p (lt_of_le_of_ne le_top e)⟩

theorem bigger (n : x ≠ ⊥) (l : x < y) : Wide y :=
  ⟨(lt_of_le_of_lt bot_le l).ne',fun t => n (t.lt_iff.mp l)⟩

theorem enlarge (p : Wide x) (i : ¬ x ≤ y) (j : ¬ y ≤ x) :
    ∃ z, y ≤ z ∧ z ≤ y ⊔ x ∧ Wide z ∧ ¬ x ≤ z ∧ ¬ z ≤ x := by
  by_cases h : Wide y
  · exact ⟨_,le_rfl,le_sup_left,h,i,j⟩
  have n : y ≠ ⊥ := fun a => j (a.le.trans bot_le)
  have b : IsAtom y := by_contra fun m => h ⟨n,m⟩
  have d : Disjoint x y := le_compl_iff_disjoint_left.mp ((atom_test b x).resolve_left j)
  obtain ⟨r,s,a,c,t,e⟩ := Profiles.divisible.mp p
  have l := le_sup_left.trans e.le
  have u : r ≠ x := fun f => c (t.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans f.ge)))
  have m : y < y ⊔ r := lt_of_le_of_ne le_sup_left
    (fun f => a ((Disjoint.mono l le_rfl d).eq_bot_of_le (le_sup_right.trans f.ge)))
  refine ⟨_,m.le,sup_le le_sup_left (l.trans le_sup_right),bigger n m,?_,
    fun g => j (m.le.trans g)⟩
  intro g
  have k := le_inf le_rfl g
  rw [inf_sup_left,d.eq_bot,bot_sup_eq] at k
  exact u (le_antisymm l (k.trans inf_le_right))

theorem obstruction (p : Wide x) (l : u.may x ≠ x) :
    ∃ z, answers u z x ∧ Wide z ∧ ¬ x ≤ z ∧ ¬ z ≤ x := by
  have i : ¬ x ≤ u.turn x := fun e => l (fixed_lower.mpr
    ((u.turn_meet _).symm.trans (inf_eq_right.mpr e)))
  have j : ¬ u.turn x ≤ x := fun e => l
    ((u.turn_join _).symm.trans (sup_eq_right.mpr e))
  obtain ⟨z,a,b,r⟩ := enlarge p i j
  rw [u.turn_join] at b
  exact ⟨z,collision.mpr (le_antisymm ((u.keeps_may _).le.mpr b)
    ((u.turn_upper _).ge.trans (u.mono a))),r⟩

theorem peak (h : Ample B) (k : Between H) (t : D ∈ H) :
    Peak H D x ↔ IsGreatest D x := by
  constructor
  · rintro ⟨a,m,b⟩
    obtain ⟨u,e⟩ := k.loss t a
    have g : u.may x = x := by
      by_contra l
      obtain ⟨z,n,p,i,j⟩ := obstruction ((active h k).mp m) l
      rcases b z (by rw [e]; exact n) ((active h k).mpr p) with c|c
      · exact i c.le
      exact (c.comparable k).elim i j
    refine ⟨a,fun y l => ?_⟩
    rw [e] at l
    exact (u.above _).trans ((collision.mp l).le.trans g.le)
  rintro ⟨a,b⟩
  obtain ⟨y,i,j⟩ := (k.2 t).1.exists_ne x
  have p := bigger (k.nonzero t i) (lt_of_le_of_ne (b i) j)
  refine ⟨a,(active h k).mpr p,?_⟩
  intro z l m
  exact (eq_or_ne x z).imp_right fun n =>
    (linked_of_lt k ((active h k).mp m) (lt_of_le_of_ne (b l) n.symm)).symm

theorem unique_peak (h : Ample B) (k : Between H) (t : D ∈ H) :
    ∃! x, Peak H D x := by
  obtain ⟨x,a,_⟩ := (k.2 t).1.exists_ne ⊥
  obtain ⟨u,e⟩ := k.loss t a
  have g : IsGreatest D (u.may x) := by
    rw [e]
    exact ⟨u.twice x,fun y i => (u.above _).trans (collision.mp i).le⟩
  refine ⟨_,(peak h k t).mpr g,fun _ b => ?_⟩
  have r := (peak h k t).mp b
  exact le_antisymm (g.2 r.1) (r.2 g.1)

#print axioms active
#print axioms enlarge
#print axioms obstruction
#print axioms peak
#print axioms unique_peak

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
