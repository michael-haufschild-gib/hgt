import GaloisForLFunctions.HTGeometry.Distinctions.NoLocalCollapse

/-!
# One local choice fixes every other answer

A pulled region lies below every unchanged upper bound and
above every unchanged lower bound. Its values on the two
hidden atoms then force even an indivisible outside part.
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

theorem Local.bound (a : IsAtom u) (m : Local (family B) (yes u) σ)
    (k : u.Keeps r) (l : i.val ≤ r) : (pull m.1 i).val ≤ r := by
  by_cases n : r = ⊤
  · exact le_top.trans n.ge
  let j : Item B := ⟨r,i.property.1.up l,n⟩
  have p := increasing m.1 (show i ≤ j from l)
  rw [m.fixed a (i := j) k] at p
  exact p

theorem meet_at_atom (p : IsAtom x) (k : x ≤ z ↔ x ≤ r) :
    z ⊓ x = r ⊓ x := by
  by_cases n : x ≤ z
  · rw [inf_eq_right.mpr n,inf_eq_right.mpr (k.mp n)]
  have a := mt (atomic_hit p).mpr n
  have b := mt (atomic_hit p).mpr (mt k.mpr n)
  exact (not_not.mp a).symm.eq_bot.trans (not_not.mp b).symm.eq_bot.symm

theorem outside_nonzero (a : IsAtom x) (b : IsAtom y)
    (n : ¬ (forget (x ⊔ y)).Keeps z) (w : Wide z) :
    z ⊓ (x ⊔ y)ᶜ ≠ ⊥ := by
  intro e
  rcases parts a b (without.mpr e) with k|k|k|k
  · exact w.1 k
  · exact w.2 (k.symm ▸ a)
  · exact w.2 (k.symm ▸ b)
  exact n (forget_keeps.mpr (.inl k.ge))

theorem fixed_region (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (m : Local (family B) (yes (forget (x ⊔ y))) σ)
    (e : x ≤ (pull m.1 i).val ↔ x ≤ i.val) (k : y ≤ (pull m.1 i).val ↔ y ≤ i.val) :
    pull m.1 i = i := by
  by_cases d : (forget (x ⊔ y)).Keeps i.val
  · exact m.fixed (pair_loss a b n) d
  have t := pair_loss a b n
  let j := pull m.1 i
  have l : j.val ⊓ (x ⊔ y) = i.val ⊓ (x ⊔ y) := by
    rw [inf_sup_left,inf_sup_left,meet_at_atom a e,meet_at_atom b k]
  have z : j.val ≤ (x ⊔ y) ⊔ i.val := m.bound t (forget_keeps.mpr (.inl le_sup_left)) le_sup_right
  have q : j.val ≤ i.val :=
    cases_le (l.le.trans inf_le_left) (with_alternative.mp z)
  apply Subtype.ext
  refine le_antisymm q (cases_le (l.ge.trans inf_le_left) ?_)
  have u := outside_nonzero a b d i.property.1
  by_cases c : IsAtom (i.val ⊓ (x ⊔ y)ᶜ)
  · have p : ¬ (forget (x ⊔ y)).Keeps j.val := by
      rw [pair_keeps a b,e,k]
      exact mt (pair_keeps a b).mpr d
    have f := (c.le_iff_eq (outside_nonzero a b p j.property.1)).mp (inf_le_inf_right _ q)
    exact f.ge.trans inf_le_left
  exact m.outside t ⟨u,c⟩ (forget_keeps.mpr (.inr
    (le_compl_iff_disjoint_right.mpr (Disjoint.mono le_rfl inf_le_right disjoint_compl_right))))
    inf_le_left

theorem fixed_function (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y)
    (m : Local (family B) (yes (forget (x ⊔ y))) σ)
    (e : σ (missing h a) = missing h a) (k : σ (missing h b) = missing h b) : σ = id := by
  apply identity_of_pull m.1
  intro i
  apply fixed_region a b n m
  · rw [← missing_member h a,← inside_pull m.1,e,missing_member]
  rw [← missing_member h b,← inside_pull m.1,k,missing_member]

#print axioms Local.bound
#print axioms meet_at_atom
#print axioms outside_nonzero
#print axioms fixed_region
#print axioms fixed_function

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
