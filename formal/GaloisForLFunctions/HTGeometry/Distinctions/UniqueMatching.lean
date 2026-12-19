import GaloisForLFunctions.HTGeometry.Distinctions.SymmetricAssignments

/-!
# The empty diagonal determines the matching

A displaced region disjoint from its image, with room left
over, gives a diagonal incidence at its complement. In a
nontrivial system every moving automorphism has such a
region. This singles out the matching using incidence alone.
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

theorem shrink (h : Ample B) (n : x ≠ ⊥) (d : Disjoint x (l x)) :
    ∃ p, p ≠ ⊥ ∧ l p < pᶜ := by
  rcases eq_or_lt_of_le d.le_compl_left with e|a
  · have w : Wide x := ⟨n,fun i => (h.other i).2
      (e ▸ (l.isAtom_iff x).mpr i)⟩
    obtain ⟨p,q,b,c,f,j⟩ := Profiles.divisible.mp w
    have k : p < x := lt_of_le_of_ne (le_sup_left.trans j.le)
      (fun m => c (f.symm.eq_bot_of_le (le_sup_right.trans (j.le.trans m.ge))))
    exact ⟨_,b,lt_of_lt_of_le (l.lt_iff_lt.mpr k) (e.le.trans (compl_le_compl k.le))⟩
  exact ⟨x,n,a⟩

theorem admits (p : a ≠ ⊥) (d : l a < aᶜ) : Wide aᶜ :=
  Blocks.bigger (fun e => p (l.injective (e.trans l.map_bot.symm))) d

theorem displaced (h : Ample B) (m : Extends g l) (n : ¬ x ≤ l x) :
    ∃ i, i ∈ row (g i) := by
  have a : x ⊓ (l x)ᶜ ≠ ⊥ := mt without.mpr n
  have d : Disjoint (x ⊓ (l x)ᶜ) (l (x ⊓ (l x)ᶜ)) :=
    Disjoint.mono inf_le_right (l.monotone inf_le_left) disjoint_compl_left
  obtain ⟨r,b,t⟩ := shrink h a d
  let i : Item B := ⟨rᶜ,admits b t,mt compl_eq_top.mp b⟩
  refine ⟨i,member.mpr ?_⟩
  rw [← m]
  change (l rᶜ)ᶜ < rᶜ
  rw [map_not,compl_compl]
  exact t

theorem fix (h : Ample B) (m : Extends g l) (k : ∀ i, i ∉ row (g i)) (x : B) :
    l x = x := by
  have a (y : B) : y ≤ l y := by
    by_contra n
    obtain ⟨i,t⟩ := displaced h m n
    exact k _ t
  have b := a xᶜ
  rw [map_not,compl_le_compl_iff_le] at b
  exact le_antisymm b (a x)

theorem canonical : Symmetric t ∧ Avoids t ↔ t = (matching B).toEquiv := by
  constructor
  · rintro ⟨a,b⟩
    apply Equiv.ext
    intro i
    have h : Ample B := ⟨_,i.property⟩
    obtain ⟨l,m,_⟩ := restore h (preserves a)
    have k : ∀ i, i ∉ row (perm t i) := fun j => by rw [assignment]; exact b j
    have e : perm t i = i := Subtype.ext ((m i).symm.trans (fix h m k _))
    exact Subtype.ext ((assignment t i).symm.trans (congrArg row e))
  rintro rfl
  exact ⟨transpose,no_diagonal⟩

theorem forced (B : Type*) [BooleanAlgebra B] :
    ∃! t : Item B ≃ family B, Symmetric t ∧ Avoids t :=
  ⟨_,canonical.mpr rfl,fun _ => canonical.mp⟩

#print axioms shrink
#print axioms displaced
#print axioms fix
#print axioms canonical
#print axioms forced

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
