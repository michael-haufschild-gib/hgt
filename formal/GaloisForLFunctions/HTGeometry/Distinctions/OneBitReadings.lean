import GaloisForLFunctions.HTGeometry.Distinctions.UngroupedSymmetries

/-!
# One bit per test on just the divisible proper inputs

Report whether an item can be mistaken for truth. Discard
truth, falsehood and every atom from the list of items.
Even this much smaller observation identifies each loss,
including in infinite or atomless algebras.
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

abbrev Item (B : Type*) [BooleanAlgebra B] := {x : B // Wide x ∧ x ≠ ⊤}

def yes (u : Loss B) : Set (Item B) := {x | x.val ∈ full u}

theorem yes_iff {i : Item B} : i ∈ yes u ↔ u.may i.val = ⊤ := Iff.rfl

theorem inhabited : Nonempty (Item B) ↔ Ample B :=
  ⟨fun ⟨x⟩ => ⟨_,x.property⟩,by rintro ⟨x,a,t⟩; exact ⟨⟨_,a,t⟩⟩⟩

theorem regional_reading (n : x ≠ ⊤) : x ∈ full (forget r) ↔ rᶜ < x := by
  rw [Feasible.truth,Set.mem_setOf_eq,Blocks.flat_member (show r ≤ ⊤ from le_top),
    top_inf_eq,and_iff_left le_top]
  exact or_iff_left fun g => n g.2

theorem erasure {i : Item B} : i ∈ yes (forget r) ↔ rᶜ < i.val :=
  regional_reading i.property.2

theorem everything (i : Item B) : i ∈ yes (forget ⊤) := by
  rw [erasure,compl_top]
  exact bot_lt_iff_ne_bot.mpr i.property.1.1

theorem total : yes (forget (⊤ : B)) = Set.univ :=
  Set.ext fun i => iff_of_true (everything i) (Set.mem_univ _)

theorem blank : yes (⊥ : Loss B) = ∅ :=
  Set.ext fun i => iff_of_false i.property.2 (Set.notMem_empty _)

theorem on_atom (h : IsAtom x) : x ∈ full u ↔ u = forget ⊤ := by
  constructor
  · intro t
    refine le_antisymm (forget_top _) (weaker.mpr fun r l => forget_keeps.mpr ?_)
    rcases atom_test h r with a|a
    · exact .inl ((full_iff.mp t).ge.trans (l.le.mpr a))
    exact .inr ((full_iff.mp t).ge.trans (l.neg.le.mpr a))
  rintro rfl
  exact Answers.full_fiber h.1 le_top

theorem all_true (h : Ample B) : yes u = Set.univ ↔ u = forget ⊤ := by
  refine ⟨fun e => le_antisymm (forget_top _) (weaker.mpr ?_),by rintro rfl; exact total⟩
  have j (r) (k : u.Keeps r) (i : Wide r) : r = ⊤ := by
    by_contra n
    have g : (⟨r,i,n⟩ : Item B) ∈ yes u := e.symm ▸ Set.mem_univ _
    exact n (k.eq.symm.trans (yes_iff.mp g))
  intro r l
  apply forget_keeps.mpr
  by_cases q : r = ⊥
  · exact .inr (compl_eq_top.mpr q).ge
  by_cases a : IsAtom r
  · exact .inr (j _ l.neg (h.other a)).ge
  exact .inl (j _ l ⟨q,a⟩).ge

theorem injective (h : Ample B) : Function.Injective (yes (B := B)) := by
  intro u v e
  apply Feasible.faithful
  ext x
  by_cases m : x = ⊤
  · subst x; exact iff_of_true (top u) (top v)
  by_cases n : x = ⊥
  · subst x
    rw [full_iff,full_iff,u.keeps_bot.eq,v.keeps_bot.eq]
  by_cases a : IsAtom x
  · rw [on_atom a,on_atom a,← all_true h,← all_true h,e]
  change (⟨x,⟨n,a⟩,m⟩ : Item B) ∈ yes u ↔ (⟨x,⟨n,a⟩,m⟩ : Item B) ∈ yes v
  rw [e]

theorem all_false (h : Ample B) : yes u = ∅ ↔ u = ⊥ := by
  rw [← blank (B := B),(injective h).eq_iff]

#print axioms regional_reading
#print axioms erasure
#print axioms on_atom
#print axioms all_true
#print axioms injective
#print axioms all_false

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
