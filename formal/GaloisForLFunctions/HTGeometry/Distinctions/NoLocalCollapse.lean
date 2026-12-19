import GaloisForLFunctions.HTGeometry.Distinctions.LocalFunctions

/-!
# A local function cannot identify the two indistinguishable items

Identification would make every pulled predicate constant
on both items. The complement of their region would have to
be divisible. Its fixed predicate then makes one pulled
region equal to truth, which has no predicate in the table.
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

theorem small_mem (h : Ample B) (a : IsAtom u) : yes u ∈ family B :=
  ((first_reading h).mpr ⟨u,a,rfl⟩).1

theorem both (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (m : Local (family B) (yes (forget (x ⊔ y))) σ) :
    (σ (missing h a) = missing h a ∨ σ (missing h a) = missing h b) ∧
    (σ (missing h b) = missing h a ∨ σ (missing h b) = missing h b) := by
  have p := small_mem h (pair_loss a b n)
  rw [reading_pair h a b n] at m p
  exact ⟨m.inside p (.inl rfl),m.inside p (.inr rfl)⟩

theorem Local.outside (a : IsAtom u) (m : Local (family B) (yes u) σ)
    (t : Wide r) (k : u.Keeps r) (l : r ≤ i.val) : r ≤ (pull m.1 i).val := by
  let j : Item B := ⟨r,t,fun e => i.property.2 (top_unique (e.ge.trans l))⟩
  have p := increasing m.1 (show j ≤ i from l)
  rw [m.fixed a (i := j) k] at p
  exact p

theorem collapse_impossible (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (m : Local (family B) (yes (forget (x ⊔ y))) σ)
    (e : σ (missing h a) = missing h a) (k : σ (missing h b) = missing h a) : False := by
  have z (i : Item B) : x ≤ (pull m.1 i).val ↔ x ≤ i.val := by
    rw [← missing_member h a,← inside_pull m.1,e,missing_member]
  have w (i : Item B) : y ≤ (pull m.1 i).val ↔ x ≤ i.val := by
    rw [← missing_member h b,← inside_pull m.1,k,missing_member]
  have p : ¬x ≤ (missing h a).val := mt (missing_member h a).mpr (no_diagonal _)
  have q : x ≤ (missing h b).val := (a.disjoint_of_ne b n).le_compl_right
  have c : (pull m.1 (missing h a)).val ≤ (x ⊔ y)ᶜ := by
    rw [compl_sup]
    exact le_inf (not_not.mp (mt (atom_membership a).mpr (mt (z _).mp p)))
      (not_not.mp (mt (atom_membership b).mpr (mt (w _).mp p)))
  have v := (pull m.1 _).property.1.up c
  have l := m.outside (pair_loss a b n) v
    (forget_keeps.mpr (.inr (compl_compl _).ge))
    (i := missing h b) (compl_le_compl le_sup_right)
  exact (pull m.1 (missing h b)).property.2 (top_unique
    (sup_compl_eq_top.ge.trans (sup_le (sup_le ((z _).mpr q) ((w _).mpr q)) l)))

theorem orientations (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (m : Local (family B) (yes (forget (x ⊔ y))) σ) :
    (σ (missing h a) = missing h a ∧ σ (missing h b) = missing h b) ∨
    (σ (missing h a) = missing h b ∧ σ (missing h b) = missing h a) := by
  obtain ⟨e|e,k|k⟩ := both h a b n m
  · exact (collapse_impossible h a b n m e k).elim
  · exact .inl ⟨e,k⟩
  · exact .inr ⟨e,k⟩
  rw [sup_comm] at m
  exact (collapse_impossible h b a n.symm m k e).elim

#print axioms small_mem
#print axioms both
#print axioms Local.outside
#print axioms collapse_impossible
#print axioms orientations

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
