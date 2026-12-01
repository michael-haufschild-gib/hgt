import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionResidueCardinality

/-! The ratio of two generators of the maximal ideal is a unit of the completed valuation ring. -/

noncomputable section

open NumberField IsDedekindDomain
open scoped ValuativeRel WithZero WithZeroMulInt

namespace GlobalTheory.CompanionTheory.LocalField

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valued_uniformizer (a : 𝓞 F) (ha : a ∈ v.asIdeal) (ha' : a ∉ v.asIdeal ^ 2) :
    Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = WithZero.exp (-1 : ℤ) := by
  have ha0 : a ≠ 0 := fun e => ha' (e ▸ Ideal.zero_mem _)
  rw [show algebraMap F (v.adicCompletion F) (a : F) = ((a : F) : v.adicCompletion F) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
  have hle : v.intValuation a ≤ WithZero.exp (-(1 : ℕ) : ℤ) :=
    (HeightOneSpectrum.intValuation_le_pow_iff_mem v a 1).2 (by simpa using ha)
  have hnle : ¬ v.intValuation a ≤ WithZero.exp (-(2 : ℕ) : ℤ) := fun h =>
    ha' ((HeightOneSpectrum.intValuation_le_pow_iff_mem v a 2).1 h)
  have hn := HeightOneSpectrum.intValuation_ne_zero v a ha0
  rw [← WithZero.exp_log hn] at hle hnle ⊢
  rw [WithZero.exp_le_exp] at hle hnle
  congr 1
  omega

/-- The ratio is represented by a unit in the intrinsic completion integer ring. -/
theorem exists_integerUnit_ratio {a b : 𝓞 F} (ha : a ∈ v.asIdeal) (ha' : a ∉ v.asIdeal ^ 2)
    (hb : b ∈ v.asIdeal) (hb' : b ∉ v.asIdeal ^ 2) :
    ∃ u : 𝒪[v.adicCompletion F]ˣ, ((u : 𝒪[v.adicCompletion F]) : v.adicCompletion F) *
        algebraMap F (v.adicCompletion F) (a : F) = algebraMap F (v.adicCompletion F) (b : F) := by
  let K := v.adicCompletion F
  let x := algebraMap F K (a : F)
  let y := algebraMap F K (b : F)
  have hxv : Valued.v x = WithZero.exp (-1 : ℤ) := valued_uniformizer v a ha ha'
  have hyv : Valued.v y = WithZero.exp (-1 : ℤ) := valued_uniformizer v b hb hb'
  have hx : x ≠ 0 := fun ex => by rw [ex, map_zero] at hxv; exact WithZero.exp_ne_zero hxv.symm
  have hval : Valued.v (y / x) = 1 := by rw [map_div₀, hxv, hyv, div_self WithZero.exp_ne_zero]
  have hval' : ValuativeRel.valuation K (y / x) = 1 :=
    (completionValuation_equiv v).eq_one_iff_eq_one.mp hval
  let u : 𝒪[K] := ⟨y / x, hval'.le⟩
  have hu : IsUnit u := ((Valuation.integer.integers (ValuativeRel.valuation K)).isUnit_iff_valuation_eq_one).mpr hval'
  refine ⟨hu.unit, ?_⟩
  change ((hu.unit : 𝒪[K]) : K) * x = y
  rw [IsUnit.unit_spec]
  exact div_mul_cancel₀ _ hx

end GlobalTheory.CompanionTheory.LocalField

end

#print axioms GlobalTheory.CompanionTheory.LocalField.exists_integerUnit_ratio
