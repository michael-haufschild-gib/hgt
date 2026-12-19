import GaloisForLFunctions.HTGeometry.Distinctions.AssignmentAndReversal

/-!
# Reading displacements off the diagonal

The diagonal is a unary property of the items. It records
the complements of nonzero regions disjoint from their images
and leaving a nonempty remainder. Every smaller nonempty
piece of such a region is recorded too.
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

def diagonal {X : Type*} {H : Set (Set X)} (t : X ≃ H) : Set X :=
  {x | x ∈ (t x).val}

def Mark (l : B ≃o B) (x : B) := x ≠ ⊥ ∧ l x < xᶜ

theorem Mark.disjoint (m : Mark l x) : Disjoint x (l x) :=
  le_compl_iff_disjoint_left.mp m.2.le

theorem Mark.down (m : Mark l x) (n : y ≠ ⊥) (a : y ≤ x) : Mark l y :=
  ⟨n,lt_of_le_of_lt (l.monotone a) (lt_of_lt_of_le m.2 (compl_le_compl a))⟩

theorem Mark.different (a : Mark l x) : l x ≠ x :=
  fun k => a.1 (a.disjoint.eq_bot_of_le k.ge)

theorem Mark.image (a : Mark l x) : Mark l (l x) :=
  ⟨fun k => a.1 (l.injective (k.trans l.map_bot.symm)),
    by rw [← map_not]; exact l.lt_iff_lt.mpr a.2⟩

def itemOf (a : Mark l x) : Item B :=
  ⟨xᶜ,admits a.1 a.2,mt compl_eq_top.mp a.1⟩

theorem self_incidence : i ∈ diagonal (assign l) ↔ Mark l (i.valᶜ) := by
  change i ∈ row (rename l i) ↔ _
  rw [member,Mark,compl_compl,map_not,and_iff_right (mt compl_eq_bot.mp i.property.2)]
  rfl

theorem diagonal_mem (a : Mark l x) : itemOf a ∈ diagonal (assign l) := by
  rw [self_incidence]
  change Mark l (xᶜᶜ)
  rwa [compl_compl]

theorem diagonal_le : diagonal (assign f₁) ⊆ diagonal (assign f₂) ↔
    ∀ x, Mark f₁ x → Mark f₂ x := by
  constructor
  · intro h x a
    have k := self_incidence.mp (h (diagonal_mem a))
    change Mark f₂ (xᶜᶜ) at k
    rwa [compl_compl] at k
  exact fun h _ a => self_incidence.mpr (h _ (self_incidence.mp a))

theorem diagonal_eq : diagonal (assign f₁) = diagonal (assign f₂) ↔
    ∀ x, Mark f₁ x ↔ Mark f₂ x :=
  ⟨fun h x => ⟨diagonal_le.mp h.le x,diagonal_le.mp h.ge x⟩,fun h =>
    Set.Subset.antisymm (diagonal_le.mpr fun x => (h x).mp)
      (diagonal_le.mpr fun x => (h x).mpr)⟩

theorem atom_mark (h : Ample B) (a : IsAtom x) : Mark l x ↔ l x ≠ x := by
  refine ⟨Mark.different,fun n => ⟨a.1,?_⟩⟩
  have j := (l.isAtom_iff _).mpr a
  exact lt_of_le_of_ne (j.disjoint_of_ne a n).le_compl_right
    fun k => (h.other a).2 (k ▸ j)

#print axioms Mark.down
#print axioms Mark.image
#print axioms self_incidence
#print axioms diagonal_le
#print axioms diagonal_eq
#print axioms atom_mark

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
