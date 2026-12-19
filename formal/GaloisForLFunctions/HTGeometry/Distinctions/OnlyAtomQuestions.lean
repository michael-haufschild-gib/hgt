import GaloisForLFunctions.HTGeometry.Distinctions.EssentialQuestions

/-!
# Uniqueness of an indispensable question

If every statement strictly above a retained atom up to one
fixed item is affirmative, then every retained statement
strictly above that atom is truth. This identifies the loss.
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

theorem only_cut (a : IsAtom r) (g : u.Keeps r) (t : r < x)
    (h : ∀ y, r < y → y ≤ x → u.may y = ⊤) : u = forget rᶜ := by
  have m : u.may x = ⊤ := h x t le_rfl
  apply le_antisymm
  · apply exact_outside.mpr
    rw [compl_compl]
    exact atom_exact a g
  apply weaker.mpr
  intro y b
  apply forget_keeps.mpr
  by_cases l : y ≤ r
  · exact .inr (compl_le_compl l)
  have k : u.may (x ⊓ (r ⊔ y)) = r ⊔ y := by rw [(g.join b).restrict,m,top_inf_eq]
  have p : r < x ⊓ (r ⊔ y) := by
    refine lt_of_le_of_ne (le_inf t.le le_sup_left) fun d => l ?_
    rw [← d,g.eq] at k
    exact le_sup_right.trans k.ge
  have d := (h _ p inf_le_left).ge.trans k.le
  exact .inl ((top_inf_eq _).ge.trans (with_alternative.mp d))

theorem Alone.identifies (k : Alone S u i r) (h : Faithful S) (n : r ≠ ⊥)
    (t : r < i.val) : u = forget rᶜ := by
  have a := k.atom h n t
  apply only_cut a ((marked_atom a).mp (k.smaller h le_rfl le_rfl n t.le).2) t
  intro y d f
  let j : Item B := ⟨y,bigger n d,fun e => i.property.2 (top_unique (e.ge.trans f))⟩
  exact yes_iff.mp (k.smaller h (j := j) f le_rfl n d.le).1

def singles (B : Type*) [BooleanAlgebra B] :=
  {u : Loss B | ∃ a : B, IsAtom a ∧ u = forget aᶜ}

theorem forced_form (h : Faithful S) (n : ¬ Faithful (S \ {u})) : u ∈ singles B := by
  obtain ⟨i,r,e,t,k⟩ := (indispensable h).mp n
  exact ⟨r,k.atom h e t,k.identifies h e t⟩

theorem test_of_atom (a : IsAtom r) : i ∈ yes (forget rᶜ) ↔ r ≤ i.val := by
  rw [erasure,compl_compl]
  exact ⟨fun k => k.le,fun l => lt_of_le_of_ne l
    (fun e => i.property.1.2 (e ▸ a))⟩

theorem atomic_separation [IsAtomic B] : Faithful (singles B) := by
  apply sufficient.mpr
  intro i r n t
  obtain ⟨a,b,c⟩ := find_atom n
  have g : (forget aᶜ).Keeps a := forget_keeps.mpr (.inr le_rfl)
  have d : a ≤ (forget aᶜ).must r := g.ge.mpr c
  exact ⟨_,⟨_,b,rfl⟩,(test_of_atom b).mpr (c.trans t.le),
    fun e => b.1 (le_bot_iff.mp (d.trans e.le))⟩

#print axioms only_cut
#print axioms Alone.identifies
#print axioms forced_form
#print axioms test_of_atom
#print axioms atomic_separation

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
