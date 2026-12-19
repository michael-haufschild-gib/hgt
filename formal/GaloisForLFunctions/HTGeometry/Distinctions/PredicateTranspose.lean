import GaloisForLFunctions.HTGeometry.Distinctions.LocalFunctions

/-!
# The transpose of a function between predicate tables

Only the inverse image of each single predicate is tested.
The induced action on tests is another function of items in
the reverse direction. Each composite decreases every item.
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

def Preserves (H : Set (Set X)) (K : Set (Set Y)) (f : X → Y) :=
  ∀ D ∈ K, f ⁻¹' D ∈ H

def Dual (α : Item B → Item C) (β : Item C → Item B) :=
  ∀ i j, α i ∈ row j ↔ i ∈ row (β j)

theorem dual_iff : Preserves (family B) (family C) α ↔ ∃! β, Dual α β := by
  constructor
  · intro m
    have t (j : Item C) : ∃ i : Item B, row i = α ⁻¹' row j := by
      have d := m _ (row_mem j)
      rw [← rows] at d
      exact d
    refine ⟨fun j => (t j).choose,?_,?_⟩
    · intro i j
      rw [(t j).choose_spec]
      rfl
    intro β k
    funext j
    apply unique_row
    rw [(t j).choose_spec]
    exact Set.ext fun i => (k i j).symm
  rintro ⟨β,k,_⟩ D t
  rw [← rows] at t
  obtain ⟨j,rfl⟩ := t
  rw [show α ⁻¹' row j = row (β j) from Set.ext fun i => k i j]
  exact row_mem _

theorem Dual.symm (k : Dual α β) : Dual β α := by
  intro i j
  rw [transpose,← k,transpose]

theorem Dual.monotone (k : Dual α β) : Monotone α := by
  intro i j l
  rw [← ordered]
  exact fun x m => (k _ _).mpr ((ordered i j).mpr l _ ((k _ _).mp m))

theorem Dual.adjoint (k : Dual α β) : Dual (β ∘ α) (β ∘ α) :=
  fun i j => (k.symm (α i) j).trans (k i (α j))

theorem no_larger (a : ∀ j : Item B, i ≤ j → k ∉ row j) : k ≤ i := by
  have p := proper_parts k.property.1 (y := i.val)
  apply p
  intro x l
  by_contra n
  have b : x ⊓ i.valᶜ ≠ ⊥ := mt without.mpr n
  have d : i.val ≤ (x ⊓ i.valᶜ)ᶜ :=
    le_compl_iff_le_compl.mpr inf_le_right
  let j : Item B := ⟨_,i.property.1.up d,mt compl_eq_top.mp b⟩
  apply a j d
  rw [member]
  change (x ⊓ i.valᶜ)ᶜᶜ < k.val
  rw [compl_compl]
  exact lt_of_le_of_lt inf_le_left l

theorem Dual.contracts (t : Dual α β) (i : Item B) : β (α i) ≤ i := by
  apply no_larger
  intro j l m
  have r := (t.symm _ _).mp m
  exact no_diagonal (α j) ((ordered _ _).mpr (t.monotone l) _ r)

#print axioms dual_iff
#print axioms Dual.symm
#print axioms Dual.monotone
#print axioms Dual.adjoint
#print axioms no_larger
#print axioms Dual.contracts

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
