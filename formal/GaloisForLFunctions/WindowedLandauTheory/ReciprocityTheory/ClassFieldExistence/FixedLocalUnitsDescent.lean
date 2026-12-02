import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionDecompositionGroup

/-! A local unit fixed by the decomposition group belongs to the base
completion. The same fixed-field argument applies to the infinite places. -/

namespace GlobalTheory.Reciprocity

open NumberField IsDedekindDomain
open scoped Pointwise GlobalTheory.Reciprocity.AdicLiesOver

theorem exists_unit_of_galois_fixed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (u : Eˣ)
    (hu : ∀ σ : Gal(E/F), σ (u : E) = u) :
    ∃ a : Fˣ, Units.map (algebraMap F E) a = u := by
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := E) (u : E)).2 hu
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (ha.symm.trans (map_zero (algebraMap F E)))
  exact ⟨Units.mk0 a ha0, Units.ext ha⟩

theorem exists_localUnit_of_fixed_decomposition {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (u : (w.adicCompletion L)ˣ)
    (hu : ∀ σ : MulAction.stabilizer Gal(L/K) w.asIdeal, decompositionMulEquiv v w σ u = u) :
    ∃ a : (v.adicCompletion K)ˣ,
      Units.map (algebraMap (v.adicCompletion K) (w.adicCompletion L)) a = u := by
  apply exists_unit_of_galois_fixed u
  intro σ
  obtain ⟨τ, rfl⟩ := (decompositionMulEquiv v w).surjective σ
  exact hu τ

end GlobalTheory.Reciprocity

#print axioms GlobalTheory.Reciprocity.exists_localUnit_of_fixed_decomposition
