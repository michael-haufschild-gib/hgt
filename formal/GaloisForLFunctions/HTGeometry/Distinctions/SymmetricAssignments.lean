import GaloisForLFunctions.HTGeometry.Distinctions.PredicatesOfItems

/-!
# All symmetric assignments are involutions

A bijection of items with unary predicates induces a pairing
of items. Symmetry forces this pairing to preserve implication,
and then to reverse itself. No diagonal condition enters this
classification.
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

def Symmetric {X : Type*} {H : Set (Set X)} (t : X ≃ H) :=
  ∀ i j, i ∈ (t j).val ↔ j ∈ (t i).val

def Avoids {X : Type*} {H : Set (Set X)} (t : X ≃ H) := ∀ i, i ∉ (t i).val

def perm (t : Item B ≃ family B) := t.trans (matching B).symm.toEquiv

theorem assignment (t : Item B ≃ family B) (i : Item B) : row (perm t i) = (t i).val :=
  congrArg Subtype.val ((matching B).apply_symm_apply (t i))

theorem perm_injective : Function.Injective (perm (B := B)) := by
  intro p q t
  apply Equiv.ext
  intro i
  apply Subtype.ext
  rw [← assignment,← assignment q,t]

theorem symmetric_iff : Symmetric t ↔ ∀ i j, i ∈ row (perm t j) ↔ j ∈ row (perm t i) := by
  simp only [Symmetric,assignment]

theorem preserves (k : Symmetric t) (i j : Item B) :
    perm t i ≤ perm t j ↔ i ≤ j := by
  have h := symmetric_iff.mp k
  rw [← row_subset]
  constructor
  · intro a
    rw [← ordered]
    intro x
    obtain ⟨y,rfl⟩ := (perm t).surjective x
    exact fun b => (h j y).mpr (a ((h i y).mp b))
  intro a x b
  exact (h j x).mp ((ordered i j).mpr a _ ((h i x).mpr b))

theorem translate (m : Extends g l) (i j : Item B) :
    g i ∈ row (g j) ↔ i ∈ row j := by
  rw [← row_relabel m,g.injective.mem_set_image]

theorem symmetry (m : Extends (perm t) l) :
    Symmetric t ↔ Function.Involutive (perm t) := by
  rw [symmetric_iff]
  constructor
  · intro h i
    apply unique_row
    ext x
    rw [h,translate m,transpose]
  intro h i j
  rw [← translate m,h,transpose]

theorem involutive (h : Ample B) (m : Extends g l) :
    Function.Involutive g ↔ Function.Involutive l := by
  refine ⟨fun k => ?_,fun a i => Subtype.ext ?_⟩
  · have d : Extends (Equiv.refl (Item B)) (l.trans l) := by
      intro i
      change l (l i.val) = i.val
      rw [m,m,k i]
    have p : l.trans l = OrderIso.refl B := unique h d (fun _ => rfl)
    exact fun x => congrArg (fun f : B ≃o B => f x) p
  rw [← m,← m,a i.val]

theorem classification (h : Ample B) :
    Symmetric t ↔ ∃! l : B ≃o B, Extends (perm t) l ∧ Function.Involutive l := by
  constructor
  · intro k
    obtain ⟨l,m,p⟩ := restore h (preserves k)
    exact ⟨l,⟨m,(involutive h m).mp ((symmetry m).mp k)⟩,fun _ a => p _ a.1⟩
  rintro ⟨l,⟨m,p⟩,_⟩
  exact (symmetry m).mpr ((involutive h m).mpr p)

#print axioms assignment
#print axioms perm_injective
#print axioms preserves
#print axioms translate
#print axioms symmetry
#print axioms involutive
#print axioms classification

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
