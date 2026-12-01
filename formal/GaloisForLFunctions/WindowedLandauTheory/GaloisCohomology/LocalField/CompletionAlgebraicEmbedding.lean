import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AlgebraicClosureDensity
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global
import GaloisForLFunctions.HTGeometry.ABHN.NumberFieldFiniteLocalField
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! A place of an algebraic closure is realized by an embedding into the algebraic closure of the completion. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual
open scoped NNReal WithZero WithZeroMulInt

namespace GlobalTheory.LocDec

variable {F : Type} [Field F] [NumberField F]

/-- The rank-one norm determined by the normalized completion valuation. -/
abbrev completionNormedField (v : HeightOneSpectrum (𝓞 F)) : NontriviallyNormedField (v.adicCompletion F) :=
  Valued.toNontriviallyNormedField (v.adicCompletion F) ℤᵐ⁰

theorem exists_completion_embedding {Ω : Type} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (hA : IsPlaceOver A v) :
    letI : NontriviallyNormedField (v.adicCompletion F) := completionNormedField v
    letI : NormedField (AlgebraicClosure (v.adicCompletion F)) :=
      spectralNorm.normedField (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
    ∃ ι : Ω →ₐ[F] AlgebraicClosure (v.adicCompletion F), ∀ x, x ∈ A ↔ ‖ι x‖ ≤ 1 := by
  let K := v.adicCompletion F
  letI : NontriviallyNormedField K := completionNormedField v
  let Kb := AlgebraicClosure K
  letI : NormedField Kb := spectralNorm.normedField K Kb
  letI : IsUltrametricDist Kb := ⟨fun x y z => by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
    exact isNonarchimedean_spectralNorm (K := K) (L := Kb) _ _⟩
  let ι₀ : Ω →ₐ[F] Kb := IsAlgClosed.lift
  let w : Valuation Ω ℝ≥0 := (NormedField.valuation (K := Kb)).comap ι₀.toRingHom
  let A₀ := w.valuationSubring
  have hmem (x : Ω) : x ∈ A₀ ↔ ‖ι₀ x‖ ≤ 1 := by
    change ‖ι₀ x‖₊ ≤ 1 ↔ _
    exact NNReal.coe_le_coe.symm
  have hv : A₀.valuation.IsEquiv w := Valuation.isEquiv_of_val_le_one fun x =>
    A₀.valuation_le_one_iff x
  have hplace : IsPlaceOver A₀ v := by
    intro x
    rw [hv.lt_one_iff_lt_one]
    change ‖ι₀ (algebraMap F Ω (x : F))‖₊ < 1 ↔ x ∈ v.asIdeal
    rw [← NNReal.coe_lt_coe]
    change ‖ι₀ (algebraMap F Ω (x : F))‖ < 1 ↔ x ∈ v.asIdeal
    have hn (y : K) : ‖algebraMap K Kb y‖ = ‖y‖ := spectralNorm_extends y
    have hv' : Valued.v (algebraMap F K (x : F)) = v.valuation F (x : F) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [ι₀.commutes, IsScalarTower.algebraMap_apply F K Kb, hn,
      Valued.toNormedField.norm_lt_one_iff, hv']
    exact v.valuation_lt_one_iff_mem x
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isPlaceOver hplace hA
  refine ⟨ι₀.comp (σ.symm : Ω →ₐ[F] Ω), fun x => ?_⟩
  rw [← hσ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hmem]
  rfl

end GlobalTheory.LocDec

end

#print axioms GlobalTheory.LocDec.exists_completion_embedding
