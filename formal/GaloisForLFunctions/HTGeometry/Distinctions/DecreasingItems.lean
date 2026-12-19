import GaloisForLFunctions.HTGeometry.Distinctions.PredicateTranspose

/-!
# Obstruction to decreasing an item

A monotone contraction of the proper divisible items can
lose at most one atom from an item. If it loses one, the
item had no other atom. All other parts of it are fixed.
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

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

def Contracts (σ : Item B → Item B) := ∀ i, σ i ≤ i

theorem Contracts.omission_atom (c : Contracts σ) (m : Monotone σ)
    (d : i.val ⊓ (σ i).valᶜ ≠ ⊥) : IsAtom (i.val ⊓ (σ i).valᶜ) := by
  by_contra a
  let j : Item B := ⟨_,⟨d,a⟩,fun e => i.property.2 (top_unique (e.ge.trans inf_le_left))⟩
  have t : (σ j).val ≤ (σ i).val := m (show j ≤ i from inf_le_left)
  have k : (σ j).val ≤ (σ i).valᶜ := (show (σ j).val ≤ j.val from c _).trans inf_le_right
  exact (σ j).property.1.1 (le_bot_iff.mp ((le_inf t k).trans inf_compl_eq_bot.le))

theorem Contracts.omits (c : Contracts σ) (m : Monotone σ) (e : σ i ≠ i) :
    ∃ x, IsAtom x ∧ x ≤ i.val ∧ ¬ x ≤ (σ i).val := by
  have d : i.val ⊓ (σ i).valᶜ ≠ ⊥ :=
    fun g => e (le_antisymm (c i) (without.mpr g))
  exact ⟨_,c.omission_atom m d,inf_le_left,fun k =>
    d (le_bot_iff.mp ((le_inf k inf_le_right).trans inf_compl_eq_bot.le))⟩

theorem Contracts.both (c : Contracts σ) (m : Monotone σ)
    (p : IsAtom x) (q : IsAtom y) (n : x ≠ y) (a : x ≤ i.val) (b : y ≤ i.val) :
    x ≤ (σ i).val := by
  have l := sup_le a b
  let j : Item B := ⟨x ⊔ y,wide.mp (pair_loss p q n).1,
    fun z => i.property.2 (top_unique (z.ge.trans l))⟩
  have k : (σ j).val ≤ j.val := c j
  have r := eq_or_lt_of_le k
  have e := r.resolve_right fun t => (wide.mpr (σ j).property.1) ((two_small p q n).2 _ t)
  have v : (σ j).val ≤ (σ i).val := m (show j ≤ i from l)
  exact le_sup_left.trans (e.ge.trans v)

theorem Contracts.two_fixed (c : Contracts σ) (m : Monotone σ)
    (p : IsAtom x) (q : IsAtom y) (n : x ≠ y) (a : x ≤ i.val) (b : y ≤ i.val) :
    σ i = i := by
  by_contra e
  obtain ⟨z,t,l,k⟩ := c.omits m e
  by_cases v : z = x
  · subst z
    exact k (c.both m p q n a b)
  exact k (c.both m t p v l a)

theorem Contracts.omitted_elsewhere (c : Contracts σ) (m : Monotone σ)
    (p : IsAtom x) (q : IsAtom y) (n : x ≠ y)
    (a : x ≤ i.val) (b : ¬ x ≤ (σ i).val) : y ≤ (σ i).valᶜ := by
  exact (atom_test q _).resolve_left (fun r => b (c.both m p q n a (r.trans (c i))))

#print axioms Contracts.omission_atom
#print axioms Contracts.omits
#print axioms Contracts.both
#print axioms Contracts.two_fixed
#print axioms Contracts.omitted_elsewhere

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
