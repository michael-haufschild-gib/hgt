import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalDiagonalHaarValue

/-! Units of the valuation ring stabilize its compact open additive
subgroup, so their additive Haar modulus equals one. -/

noncomputable section

open Matrix ValuativeRel MeasureTheory
open scoped ValuativeRel Pointwise ENNReal

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem distribHaarChar_integralUnit (u : 𝒪[K]ˣ) :
    distribHaarChar K (Units.map (algebraMap 𝒪[K] K).toMonoidHom u) = 1 := by
  borelize K
  let x := Units.map (algebraMap 𝒪[K] K).toMonoidHom u
  let S : Set K := 𝒪[K]
  have hs : x • S = S := by
    apply Set.Subset.antisymm
    · rintro z ⟨y, hy, rfl⟩
      exact (u.val * (⟨y, hy⟩ : 𝒪[K])).property
    · intro z hz
      refine ⟨((u⁻¹).val * (⟨z, hz⟩ : 𝒪[K]) : 𝒪[K]), Subtype.property _, ?_⟩
      change (x : K) * (((x⁻¹ : Kˣ) : K) * z) = z
      rw [← mul_assoc, Units.mul_inv, one_mul]
  let μ : Measure K := Measure.addHaar
  have ho : IsOpen S := (valuation K).isOpen_integer
  have hc : IsCompact S := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hz : μ S ≠ 0 := ho.measure_ne_zero μ ⟨0, (0 : 𝒪[K]).property⟩
  have hf : μ S ≠ ∞ := hc.measure_lt_top.ne
  exact distribHaarChar_eq_of_measure_smul_eq_mul hz hf (by rw [hs, ENNReal.coe_one, one_mul])

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.distribHaarChar_integralUnit
