import GaloisForLFunctions.HTGeometry.Distinctions.OmittedCardinals

/-!
# Incompleteness and the effect of duplication

The finite or cofinite subsets of the natural numbers admit
all coherent extensions. With a second copy there are both
unextendible families and extendible families with no least
extension. These examples persist at every infinite threshold.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

namespace Sizes

open Cardinal

variable {X : Type u} {κ : Cardinal.{u}} {A D : Set X}

theorem model_complete (X : Type u) (b : ℵ₀ ≤ κ) :
    CompleteInside (⊤ : model X b) ↔ #X < κ := by
  letI := atomic X b
  rw [size_complete b (model_threshold X b),← mk_congr (labels X b)]

theorem separation (b : ℵ₀ ≤ κ) (a : κ ≤ #X) :
    Joins (model X b) ∧ ¬ CompleteInside (⊤ : model X b) ∧
    BoundedFailure (model X b × model X b) ∧ NoExtension (model X b × model X b) := by
  letI := atomic X b
  have n := mt (model_complete X b).mp a.not_gt
  exact ⟨joins X b,n,both_failures n⟩

abbrev FiniteCofinite (X : Type u) := ↥(model X (le_refl ℵ₀))

theorem finite_or_cofinite (A : Set X) :
    A ∈ model X (le_refl ℵ₀) ↔ A.Finite ∨ Aᶜ.Finite := by
  change Allowed ℵ₀ A ↔ _
  unfold Allowed
  rw [lt_aleph0_iff_finite,lt_aleph0_iff_finite,Set.finite_coe_iff,Set.finite_coe_iff]

theorem natural_numbers :
    Joins (FiniteCofinite ℕ) ∧ ¬ CompleteInside (⊤ : FiniteCofinite ℕ) ∧
    BoundedFailure (FiniteCofinite ℕ × FiniteCofinite ℕ) ∧
    NoExtension (FiniteCofinite ℕ × FiniteCofinite ℕ) :=
  separation le_rfl mk_nat.ge

#print axioms model_complete
#print axioms separation
#print axioms finite_or_cofinite
#print axioms natural_numbers

end Sizes

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
