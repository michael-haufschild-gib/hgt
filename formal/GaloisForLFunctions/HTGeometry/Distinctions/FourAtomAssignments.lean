import GaloisForLFunctions.HTGeometry.Distinctions.ClassificationOfDiagonals
import GaloisForLFunctions.HTGeometry.Distinctions.ElementaryCompatibility

/-!
# Construction of the exceptional matchings

In a four-part partition by atoms, exchanging each of two
disjoint pairs gives a symmetric assignment. Three choices
are possible for the partner of the first atom.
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

def Four (a b c d : B) := IsAtom a ∧ IsAtom b ∧ IsAtom c ∧ IsAtom d ∧
    a ≠ b ∧ c ≠ d ∧ (a ⊔ b)ᶜ = c ⊔ d

def Perfect (l : B ≃o B) := Function.Involutive l ∧ Paired l

theorem Four.apart (k : Four a b c d) : Disjoint (a ⊔ b) (c ⊔ d) := by
  rw [← k.2.2.2.2.2.2]
  exact disjoint_compl_right

theorem Four.total (k : Four a b c d) : a ⊔ b ⊔ (c ⊔ d) = ⊤ := by
  rw [← k.2.2.2.2.2.2,sup_compl_eq_top]

theorem Four.ample (k : Four a b c d) : Ample B := by
  have g : c ≠ ⊥ := k.2.2.1.1
  exact ⟨_,wide.mp (pair_loss k.1 k.2.1 k.2.2.2.2.1).ne_bot,
    fun e => g (le_bot_iff.mp ((le_inf (le_top.trans e.ge) le_sup_left).trans k.apart.le_bot))⟩

theorem Four.list (k : Four a b c d) (i : IsAtom p) :
    p = a ∨ p = b ∨ p = c ∨ p = d := by
  have l : p ≤ a ⊔ b ⊔ (c ⊔ d) := le_top.trans k.total.ge
  rw [atom_alternative i,atom_under i k.1 k.2.1,
    atom_under i k.2.2.1 k.2.2.2.1,or_assoc] at l
  exact l

theorem Four.flip (k : Four a b c d) : Four a b d c := by
  obtain ⟨i,j,p,q,n,m,e⟩ := k
  exact ⟨i,j,q,p,n,m.symm,e.trans (sup_comm _ _)⟩

theorem Four.cross (k : Four a b c d) : Four a c b d := by
  have g := k.total
  obtain ⟨ac,ad⟩ := disjoint_sup_right.mp (disjoint_sup_left.mp k.apart).1
  obtain ⟨bc,bd⟩ := disjoint_sup_right.mp (disjoint_sup_left.mp k.apart).2
  obtain ⟨i,j,p,q,n,m,_⟩ := k
  refine ⟨i,p,j,q,fun e => i.1 (ac.eq_bot_of_le e.le),
    fun e => j.1 (bd.eq_bot_of_le e.le),compl_unique ?_ ?_⟩
  · exact (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨i.disjoint_of_ne j n,ad⟩,
      disjoint_sup_right.mpr ⟨bc.symm,p.disjoint_of_ne q m⟩⟩).eq_bot
  rw [sup_sup_sup_comm]
  exact g

theorem Four.realize (k : Four a b c d) : ∃ l : B ≃o B, Perfect l ∧ l a = b := by
  have e := k.cross
  have t := k.apart
  obtain ⟨i,j,p,q,n,m,_⟩ := k
  let u := forget (a ⊔ b)
  let v := forget (c ⊔ d)
  let f := (elementary_binary (pair_loss i j n)).orderIso
  let g := (elementary_binary (pair_loss p q m)).orderIso
  have l : u.Apart v := (disjoint_regions (pair_loss i j n).1 (pair_loss p q m).1).mpr t
  have a₁ : g a = a := stationary.mpr (forget_keeps.mpr (.inr
    (Disjoint.mono le_sup_left le_rfl t).le_compl_left))
  have c₁ : f c = c := stationary.mpr (forget_keeps.mpr (.inr
    (Disjoint.mono le_rfl le_sup_left t).le_compl_right))
  have r : (g.trans f) a = b := by rw [OrderIso.trans_apply,a₁]; exact exchange_acts i j n
  have s : (g.trans f) c = d := (l.commutes c).trans
    ((congrArg g c₁).trans (exchange_acts p q m))
  refine ⟨_,⟨?_,⟨_,_,i,p,e.2.2.2.2.1,?_⟩⟩,r⟩
  · intro x
    change u.turn (v.turn (u.turn (v.turn x))) = x
    rw [← l.commutes (v.turn x),u.reversal,v.reversal]
  rw [OrderIso.map_sup,r,s]
  exact e.2.2.2.2.2.2.symm

#print axioms Four.ample
#print axioms Four.list
#print axioms Four.cross
#print axioms Four.realize

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
