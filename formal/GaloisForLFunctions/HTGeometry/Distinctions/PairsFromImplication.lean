import GaloisForLFunctions.HTGeometry.Distinctions.IndivisibleLanguage

/-!
# The emergence of pairs

No size bound occurs in the definition of a loss. Minimality
forces exactly two distinct atoms of the original statements
to become indistinguishable, even when the algebra itself is
neither atomic nor complete.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

theorem atom_alternative (a : IsAtom p) : p ≤ x ⊔ y ↔ p ≤ x ∨ p ≤ y := by
  refine ⟨fun h => ?_,fun h => h.elim le_sup_of_le_left le_sup_of_le_right⟩
  rcases atom_test a x with e|e
  · exact .inl e
  exact .inr ((inf_eq_left.mpr e).ge.trans (with_alternative.mp h))

theorem atom_under (a : IsAtom p) (b : IsAtom q) (c : IsAtom r) :
    p ≤ q ⊔ r ↔ p = q ∨ p = r := by
  rw [atom_alternative a,b.le_iff_eq a.ne_bot,c.le_iff_eq a.ne_bot]

theorem parts (a : IsAtom p) (b : IsAtom q) (h : x ≤ p ⊔ q) :
    x = ⊥ ∨ x = p ∨ x = q ∨ x = p ⊔ q := by
  have t := (inf_eq_left.mpr h).symm
  rw [inf_sup_left] at t
  rcases a.le_iff.mp (show x ⊓ p ≤ p from inf_le_right) with i|i <;>
    rcases b.le_iff.mp (show x ⊓ q ≤ q from inf_le_right) with j|j <;>
    rw [i,j] at t
  · exact .inl (t.trans (sup_bot_eq _))
  · exact .inr (.inr (.inl (t.trans (bot_sup_eq _))))
  · exact .inr (.inl (t.trans (sup_bot_eq _)))
  exact .inr (.inr (.inr t))

theorem first_changes (a : IsAtom p) (b : IsAtom q) (n : p ≠ q) :
    ¬ (forget (p ⊔ q)).Keeps p := by
  rw [forget_keeps]
  rintro (t|t)
  · exact n ((a.le_iff_eq b.ne_bot).mp (le_sup_right.trans t)).symm
  exact a.1 (le_bot_iff.mp ((le_inf le_rfl (le_sup_left.trans t)).trans inf_compl_eq_bot.le))

theorem two_small (a : IsAtom p) (b : IsAtom q) (n : p ≠ q) : Small (p ⊔ q) := by
  refine ⟨fun h => first_changes a b n (exact_iff.mp h _),fun x h => forget_trivial.mpr ?_⟩
  rcases parts a b h.le with rfl|rfl|rfl|k
  · exact .inl rfl
  · exact .inr a
  · exact .inr b
  exact (h.ne k).elim

theorem pair_loss (a : IsAtom p) (b : IsAtom q) (n : p ≠ q) : IsAtom (forget (p ⊔ q)) :=
  (two_small a b n).minimal

/-- Exact classification of the first losses of expressibility. -/
theorem minimal :
    IsAtom u ↔ ∃ p q : B, IsAtom p ∧ IsAtom q ∧ p ≠ q ∧ u = forget (p ⊔ q) := by
  constructor
  · intro h
    obtain ⟨r,e,_⟩ := unique_region h
    subst u
    obtain ⟨p,q,a,b,n,rfl⟩ := (minimal_small h).two
    exact ⟨p,q,a,b,n,rfl⟩
  rintro ⟨p,q,a,b,n,rfl⟩
  exact pair_loss a b n

theorem no_atoms (h : ∀ p : B, ¬IsAtom p) (u : Loss B) : ¬IsAtom u := by
  intro a
  obtain ⟨p,_,k,_⟩ := minimal.mp a
  exact h p k

end Loss

#print axioms Loss.atom_alternative
#print axioms Loss.atom_under
#print axioms Loss.parts
#print axioms Loss.first_changes
#print axioms Loss.two_small
#print axioms Loss.pair_loss
#print axioms Loss.minimal
#print axioms Loss.no_atoms

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
