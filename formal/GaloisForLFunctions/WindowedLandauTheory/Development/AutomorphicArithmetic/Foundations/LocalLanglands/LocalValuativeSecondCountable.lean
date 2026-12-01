import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanDecomposition
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Basic

/-! The discrete valuation gives a countable neighbourhood basis, and
inverse uniformizer powers exhaust the field by compact balls. -/

noncomputable section

open Set ValuativeRel
open scoped Topology ValuativeRel WithZero

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem localField_sigmaCompactSpace : SigmaCompactSpace K := by
  let π := localUniformizer K
  let v := valuation K
  let C (j : ℕ) : Set K := {x | v x ≤ (v π)⁻¹ ^ j}
  refine ⟨⟨C, fun j => IsNonarchimedeanLocalField.isCompact_closedBall K _, ?_⟩⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj⟩ := exists_uniformizer_pow_mul_integral K (fun _ : Unit => x)
  have hx : v (π ^ j * x) ≤ 1 := hj ()
  rw [map_mul, map_pow] at hx
  have hπ : 0 < v π := zero_lt_iff.mpr (v.ne_zero_iff.mpr (localUniformizer_ne_zero K))
  exact Set.mem_iUnion.mpr ⟨j, by
    show v x ≤ (v π)⁻¹ ^ j
    rw [inv_pow, ← mul_one ((v π ^ j)⁻¹), le_inv_mul_iff₀ (pow_pos hπ j)]
    exact hx⟩

theorem localField_metrizableSpace : TopologicalSpace.MetrizableSpace K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  letI : Countable ℤᵐ⁰ := inferInstanceAs (Countable (Option ℤ))
  haveI : Countable (ValueGroupWithZero K) := e.injective.countable
  haveI : Countable (ValueGroupWithZero K)ˣ := Units.val_injective.countable
  haveI : (𝓝 (0 : K)).IsCountablyGenerated :=
    (IsValuativeTopology.hasBasis_nhds_zero K).isCountablyGenerated
  haveI : (uniformity K).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero K]
    infer_instance
  exact UniformSpace.metrizableSpace

theorem localField_secondCountableTopology : SecondCountableTopology K := by
  haveI := localField_sigmaCompactSpace K
  haveI := localField_metrizableSpace K
  letI := TopologicalSpace.metrizableSpaceMetric K
  exact EMetric.secondCountable_of_sigmaCompact K

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.localField_secondCountableTopology
