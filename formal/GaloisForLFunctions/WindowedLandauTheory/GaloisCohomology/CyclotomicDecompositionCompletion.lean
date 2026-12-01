import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicDecompositionFixingEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.FinitePadicAdjoinRange
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalTateDualityK
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbsoluteFixingSubgroupTopology

/-! The local Galois equivalence at a prime over ℓ commutes with
the cyclotomic character at every finite level. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual WindowedLandauTheory.GaloisCohomology
open GlobalTheory.PlaceBridge UpperTheory.V.Two

namespace GlobalTheory.DecLocal

theorem exists_mulEquiv_cyc
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω)
    (hv : ((l : ℕ) : 𝓞 F) ∈ v.asIdeal) (hA : IsPlaceOver A v) :
    ∃ (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (_ : FiniteDimensional ℚ_[l] K)
      (e : Dec (F := F) A ≃* GK l K), Continuous e ∧ Continuous e.symm ∧
        ∀ (r : ℕ) (g : Dec (F := F) A), cycK l K r (e g) = cycMod F Ω l r g.val := by
  obtain ⟨j, hj⟩ := exists_embedding (l := l) F Ω v A hv hA
  let K := IntermediateField.adjoin ℚ_[l] (Set.range (j.comp (algebraMap F Ω)))
  have hK : FiniteDimensional ℚ_[l] K := finiteDimensional_adjoin_range (j.comp (algebraMap F Ω))
  letI := hK
  obtain ⟨e, he, he', hec⟩ := exists_mulEquiv (E := F) hj K rfl
  letI : IsAlgClosure ℚ_[l] (PadicAlgCl l) := ⟨inferInstance, inferInstance⟩
  letI : IsAlgClosure K (PadicAlgCl l) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[l]) K⟩
  let f := IntermediateField.fixingSubgroupEquiv K
  have hf' : Continuous f.symm :=
    (isEmbedding_restrictScalars_absGalois ℚ_[l] K (PadicAlgCl l)).continuous.subtype_mk
      (fun σ => (f.symm σ).property)
  letI : IsGalois K (PadicAlgCl l) := IsAlgClosure.isGalois K (PadicAlgCl l)
  have hf : Continuous f :=
    (Continuous.homeoOfEquivCompactToT2 (f := f.symm.toEquiv) hf').symm.continuous
  refine ⟨K, hK, e.trans f, hf.comp he, he'.comp hf', fun r g => Units.ext ?_⟩
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  letI : CharZero Ω := j.charZero
  letI : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ r)
  have hζ' := hζ.map_of_injective j.injective
  have ha : g.val ζ = ζ ^ (cycMod F Ω l r g.val : ZMod (l ^ r)).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (G F Ω) Ω g.val) ζ hζ.pow_eq_one
  let σ := f (e g)
  have hb : σ (j ζ) = j ζ ^ (cycK l K r σ : ZMod (l ^ r)).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (GK l K) (PadicAlgCl l) σ) _
      hζ'.pow_eq_one
  have hc : σ (j ζ) = j (g.val ζ) := hec g ζ
  rw [hc, ha, map_pow] at hb
  exact (ZMod.val_injective _ (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hb)).symm

end GlobalTheory.DecLocal

#print axioms GlobalTheory.DecLocal.exists_mulEquiv_cyc
