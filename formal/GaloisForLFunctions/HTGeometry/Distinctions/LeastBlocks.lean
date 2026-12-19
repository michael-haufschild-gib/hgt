import GaloisForLFunctions.HTGeometry.Distinctions.UnlabelledIntervals

/-!
# Recognizing comparisons from missing least blocks

Two different labels belong to some common block. For
incomparable labels their meet and join cut out the least block.
For strictly comparable labels the least block exists exactly
when the smaller label is an atom.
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

def FirstBlock {X : Type*} (H : Set (Set X)) (x y : X) (D : Set X) :=
  D ∈ H ∧ x ∈ D ∧ y ∈ D ∧ ∀ E ∈ H, x ∈ E → y ∈ E → D ⊆ E

def Related {X : Type*} (H : Set (Set X)) (x y : X) :=
  x ≠ y ∧ (∃ D ∈ H, x ∈ D ∧ y ∈ D) ∧ ¬ ∃ D, FirstBlock H x y D

theorem interval (k : a < x) (l : x ≤ b) (t : a < y) (g : y ≤ b) (n : x ≠ y) :
    Set.Ioc a b ∈ intervals B :=
  ⟨⟨x,⟨k,l⟩,y,⟨t,g⟩,n⟩,a,b,rfl⟩

theorem incomparable (h : ¬ x ≤ y) (k : ¬ y ≤ x) :
    FirstBlock (intervals B) x y (Set.Ioc (x ⊓ y) (x ⊔ y)) := by
  have l := inf_lt_left.mpr h
  have t := inf_lt_right.mpr k
  refine ⟨interval l le_sup_left t le_sup_right (fun e => h e.le),
    ⟨l,le_sup_left⟩,⟨t,le_sup_right⟩,?_⟩
  rintro _ ⟨_,a,b,rfl⟩ d e z f
  exact ⟨lt_of_le_of_lt (le_inf d.1.le e.1.le) f.1,
    f.2.trans (sup_le d.2 e.2)⟩

theorem at_atom (h : IsAtom x) (k : x < y) :
    FirstBlock (intervals B) x y (Set.Ioc ⊥ y) := by
  have l := bot_lt_iff_ne_bot.mpr h.1
  refine ⟨interval l k.le (l.trans k) le_rfl k.ne,⟨l,k.le⟩,⟨l.trans k,le_rfl⟩,?_⟩
  rintro _ ⟨_,a,b,rfl⟩ d e z f
  exact ⟨(h.lt_iff.mp d.1).symm ▸ f.1,f.2.trans e.2⟩

theorem forced_lower (h : Wide x) (k : x < y) (l : FirstBlock (intervals B) x y D)
    (m : z ∈ D) : x ≤ z := by
  have t (r) (a : r < x) : r ≤ z :=
    (l.2.2.2 _ (interval a k.le (a.trans k) le_rfl k.ne) ⟨a,k.le⟩ ⟨a.trans k,le_rfl⟩ m).1.le
  obtain ⟨p,q,np,nq,d,e⟩ := Profiles.divisible.mp h
  have a : p < x := lt_of_le_of_ne (le_sup_left.trans e.le)
    (fun b => nq (d.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans b.ge))))
  have b : q < x := lt_of_le_of_ne (le_sup_right.trans e.le)
    (fun c => np (d.eq_bot_of_le (le_sup_left.trans (e.le.trans c.ge))))
  exact e.ge.trans (sup_le (t _ a) (t _ b))

theorem missing (h : Wide x) (k : x < y) : Related (intervals B) x y := by
  have f := bot_lt_iff_ne_bot.mpr h.1
  refine ⟨k.ne,⟨_,interval f k.le (f.trans k) le_rfl k.ne,
    ⟨f,k.le⟩,⟨f.trans k,le_rfl⟩⟩,?_⟩
  rintro ⟨D,l⟩
  obtain ⟨_,a,b,e⟩ := l.1
  subst D
  have p := l.2.1.1
  have g : a < a ⊔ y ⊓ xᶜ := by
    refine lt_of_le_of_ne le_sup_left fun t => k.not_ge (without.mpr ?_)
    exact le_bot_iff.mp ((le_inf (le_sup_right.trans (t.ge.trans p.le))
      inf_le_right).trans inf_compl_eq_bot.le)
  have n := forced_lower h k l
    (show a ⊔ y ⊓ xᶜ ∈ Set.Ioc a b from ⟨g,sup_le (p.le.trans l.2.1.2)
      (inf_le_left.trans l.2.2.1.2)⟩)
  have w := le_inf le_rfl n
  rw [inf_sup_left,← inf_assoc,inf_right_comm,inf_compl_eq_bot,bot_inf_eq,sup_bot_eq] at w
  exact p.not_ge (w.trans inf_le_right)

theorem Related.symm {H : Set (Set X)} {x y : X} (t : Related H x y) : Related H y x := by
  obtain ⟨n,⟨D,h,l,k⟩,p⟩ := t
  refine ⟨n.symm,⟨_,h,k,l⟩,?_⟩
  rintro ⟨E,g,d,a,b⟩
  exact p ⟨E,g,a,d,fun F r i j => b F r j i⟩

theorem Related.divisible (t : Related (intervals B) x y) (k : x < y) : Wide x := by
  obtain ⟨_,⟨_,_,_,rfl⟩,a,_⟩ := t.2.1
  exact ⟨(lt_of_le_of_lt bot_le a.1).ne',fun m => t.2.2 ⟨_,at_atom m k⟩⟩

theorem related : Related (intervals B) x y ↔
    Wide x ∧ x < y ∨ Wide y ∧ y < x := by
  constructor
  · intro t
    by_cases a : x ≤ y
    · have l := lt_of_le_of_ne a t.1
      exact .inl ⟨t.divisible l,l⟩
    have b : y ≤ x := by_contra fun k => t.2.2 ⟨_,incomparable a k⟩
    have l := lt_of_le_of_ne b t.1.symm
    exact .inr ⟨t.symm.divisible l,l⟩
  exact fun h => h.elim (fun e => missing e.1 e.2) fun e => (missing e.1 e.2).symm

#print axioms incomparable
#print axioms at_atom
#print axioms forced_lower
#print axioms missing
#print axioms related

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
