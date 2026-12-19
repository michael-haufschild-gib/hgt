import GaloisForLFunctions.HTGeometry.Distinctions.OppositeInASpan

/-!
# The two obstructions to internal opposition

At incomparable endpoints the join has no opposite. At an
atomic endpoint every point under the other is forced, and the
part outside the atom has no opposite. This proves the
converse for any intermediate family of blocks.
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

theorem Linked.nonzero (k : Between H) (t : Linked H x y) : x ≠ ⊥ := by
  obtain ⟨_,a,l,_⟩ := t.2.1
  exact k.nonzero a l

theorem Linked.comparable (k : Between H) (t : Linked H x y) : x ≤ y ∨ y ≤ x := by
  by_cases n : x ≤ y
  · exact .inl n
  right
  by_contra m
  obtain ⟨z,h,_,_,a,b⟩ := t.2.2 _ (k.inside (z := x ⊔ y) le_sup_left le_rfl)
    (fun i => m (le_sup_right.trans i.le)) (fun i => n (le_sup_left.trans i.le))
  have d := inf_lt_left.mpr n
  have e := inf_lt_right.mpr m
  have p := h _ (k.1 (interval d le_sup_left e le_sup_right t.1)) ⟨d,le_sup_left⟩ ⟨e,le_sup_right⟩
  have c := a _ (k.inside le_sup_left (sup_le le_sup_left (p.2.trans le_sup_right)))
    (k.inside (z := x ⊔ z) le_sup_left le_rfl)
  have g := b _ (k.inside le_sup_left (sup_le le_sup_left (p.2.trans le_sup_right)))
    (k.inside (z := y ⊔ z) le_sup_left le_rfl)
  exact p.1.not_ge (le_inf (le_sup_right.trans c.le) (le_sup_right.trans g.le))

theorem atom_span (k : Between H) (p : IsAtom x) (n : z ≠ ⊥) (l : z ≤ y) :
    z ∈ Span H x y := by
  intro D h i j
  obtain ⟨u,e⟩ := k.loss h i
  rw [e] at j ⊢
  have a := collision.mp j
  have b := l.trans ((u.above y).trans a.le)
  have c : x ≤ u.may z := (atom_test p (u.may z)).resolve_right fun m =>
    n (((u.slide x z).mpr (le_compl_iff_disjoint_right.mp m)).symm.eq_bot_of_le b)
  exact le_antisymm ((u.keeps_may x).le.mpr b) ((u.keeps_may z).le.mpr c)

theorem Linked.wide (k : Between H) (t : Linked H x y) (l : x < y) : Wide x := by
  refine ⟨t.nonzero k,fun p => ?_⟩
  have n : y ⊓ xᶜ ≠ ⊥ := mt without.mpr l.not_ge
  have e : x ⊔ y ⊓ xᶜ = y := by
    rw [sup_inf_left,sup_compl_eq_top,inf_top_eq,sup_eq_right.mpr l.le]
  have g : y ⊓ xᶜ ≠ x :=
    fun i => l.ne (by rw [i,sup_idem] at e; exact e)
  have j : y ⊓ xᶜ ≠ y := fun i => p.1 (le_bot_iff.mp
    ((le_inf le_rfl ((l.le.trans i.ge).trans inf_le_right)).trans inf_compl_eq_bot.le))
  obtain ⟨z,h,d,_,a,_⟩ := t.2.2 _ (atom_span k p n inf_le_left) g j
  have s := k.upper (t.nonzero k) (t.symm.nonzero k) t.1 h
  rw [sup_eq_right.mpr l.le] at s
  have c := a _ (k.inside le_sup_left ((sup_le l.le s.2).trans e.ge))
    (k.inside (z := x ⊔ z) le_sup_left le_rfl)
  exact d ((p.le_iff.mp (le_sup_right.trans c.le)).resolve_left (bot_lt_iff_ne_bot.mp s.1))

theorem linked (k : Between H) : Linked H x y ↔
    Wide x ∧ x < y ∨ Wide y ∧ y < x := by
  refine ⟨fun t => ?_,fun h => h.elim (fun e => linked_of_lt k e.1 e.2)
    fun e => (linked_of_lt k e.1 e.2).symm⟩
  rcases t.comparable k with l|l
  · have i := lt_of_le_of_ne l t.1
    exact .inl ⟨t.wide k i,i⟩
  have i := lt_of_le_of_ne l t.1.symm
  exact .inr ⟨t.symm.wide k i,i⟩

theorem missing_iff : Linked (intervals B) x y ↔ Related (intervals B) x y :=
  (linked base).trans related.symm

#print axioms Linked.comparable
#print axioms atom_span
#print axioms Linked.wide
#print axioms linked
#print axioms missing_iff

end Blocks

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
