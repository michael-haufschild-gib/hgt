import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.NumberField.Basic

/-! Adjoining a number field inside the p-adic algebraic closure gives a finite p-adic extension. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.PlaceBridge

variable {l : ℕ} [Fact l.Prime]

variable {E : Type} [Field E] [NumberField E] (c : E →+* PadicAlgCl l)

theorem finiteDimensional_adjoin_range :
    FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) := by
  let b := Module.finBasis ℚ E
  have h : IntermediateField.adjoin ℚ_[l] (Set.range c) =
      IntermediateField.adjoin ℚ_[l] (Set.range fun i => c (b i)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    · apply IntermediateField.adjoin.mono
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  rw [h]
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

end GlobalTheory.PlaceBridge

#print axioms GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range
