import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionQuotientAverage
import Mathlib.Tactic.FieldSimp

/-! A quotient volume divides the relative volume of a compact
subgroup by that of its intersection with the stabilizer.
Weighting the cell average by this volume cancels subdivision. -/

noncomputable section

namespace Representation

variable {G : Type*} [Group G]

/-- Relative volume on a quotient by a closed unimodular subgroup. -/
def quotientRelativeVolume (A K₀ K : Subgroup G) : ℝ :=
  Subgroup.relativeVolume K₀ K / Subgroup.relativeVolume (K₀ ⊓ A) (K ⊓ A)

theorem quotientRelativeVolume_pos (A K₀ K : Subgroup G)
    (h₁ : K₀.relIndex K ≠ 0) (h₂ : K.relIndex K₀ ≠ 0) :
    0 < quotientRelativeVolume A K₀ K :=
  div_pos (Subgroup.relativeVolume_pos h₁ h₂)
    (Subgroup.relativeVolume_pos (intersection_relIndex_ne_zero A K₀ K h₁)
      (intersection_relIndex_ne_zero A K K₀ h₂))

theorem quotientRelativeVolume_cancel_index (A K₀ K H : Subgroup G) (hKH : K ≤ H)
    (h₁ : K₀.relIndex K ≠ 0) (h₂ : K.relIndex K₀ ≠ 0) (h₃ : K.relIndex H ≠ 0) :
    (quotientRelativeVolume A K₀ H : ℂ) *
      ((K.relIndex H : ℂ)⁻¹ * ((K ⊓ A).relIndex (H ⊓ A) : ℂ)) =
    (quotientRelativeVolume A K₀ K : ℂ) := by
  have hi := Subgroup.relativeVolume_eq_relIndex_mul hKH h₂
  have hj := Subgroup.relativeVolume_eq_relIndex_mul (inf_le_inf_right A hKH)
    (intersection_relIndex_ne_zero A K K₀ h₂)
  have hK : (K.relIndex H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h₃
  have hA : ((K ⊓ A).relIndex (H ⊓ A) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (intersection_relIndex_ne_zero A K H h₃)
  have hv : (Subgroup.relativeVolume (K₀ ⊓ A) (K ⊓ A) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Subgroup.relativeVolume_pos
      (intersection_relIndex_ne_zero A K₀ K h₁) (intersection_relIndex_ne_zero A K K₀ h₂)).ne'
  simp only [quotientRelativeVolume, hi, hj, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  field_simp

variable {V E : Type*} [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {P : Subgroup G} (ρ : Representation ℂ P V) (π : V →ₗ[ℂ] E)

theorem weightedCompactAverage_eq_of_le (A K₀ K H : Subgroup G) (hAP : A ≤ P) (hKH : K ≤ H)
    (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (h₁ : K₀.relIndex K ≠ 0) (h₂ : K.relIndex K₀ ≠ 0) (h₃ : K.relIndex H ≠ 0)
    (hπ : ∀ a (ha : a ∈ A) v, π (ρ ⟨a, hAP ha⟩ v) = π v)
    (u : (coind P.subtype ρ).smoothVectors)
    (hsupp : ∀ y ∈ H, π (u.val.val y) ≠ 0 → ∃ a ∈ A, ∃ k ∈ K, y = a * k) :
    (quotientRelativeVolume A K₀ H : ℂ) • projectedCompactAverage ρ π H hH u 1 =
      (quotientRelativeVolume A K₀ K : ℂ) • projectedCompactAverage ρ π K hK u 1 := by
  rw [projectedCompactAverage_larger ρ π A K H hAP hKH hK hH h₃ hπ u
    (projectedCompactAverage_support ρ π A K H hKH hK u hsupp), smul_smul,
    quotientRelativeVolume_cancel_index A K₀ K H hKH h₁ h₂ h₃]

end Representation

#print axioms Representation.weightedCompactAverage_eq_of_le
