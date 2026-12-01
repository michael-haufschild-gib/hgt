import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.DecompositionFrobeniusDensity
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.CompactGroupPowerDecomposition

/-! Every element of a decomposition group is a Frobenius power times an Nth power and an inertia element. -/

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace GlobalTheory.CompanionTheory.TameDecomp

theorem exists_frob_pow_mul_pow_mul_inertia
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)) (hA : IsPlaceOver A v)
    (φ : Dec (F := F) A) (hφ : IsFrob A (normV v) (φ : G F Ω))
    (N : ℕ) (hN : 0 < N) (g : Dec (F := F) A) :
    ∃ a < N, ∃ t i : Dec (F := F) A, (i : G F Ω) ∈ Ine (F := F) A ∧ g = φ ^ a * t ^ N * i := by
  letI : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  letI : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.1 (isClosed_Dec A).isCompact
  let I := (Ine (F := F) A).subgroupOf (Dec (F := F) A)
  have hIc : IsClosed (I : Set (Dec (F := F) A)) := (isClosed_Ine A).preimage continuous_subtype_val
  have hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤ :=
    GlobalTheory.TameQuot.closure_frob_sup_Ine F Ω A v hA φ hφ
  exact Subgroup.exists_pow_mul_pow_mul_of_closure I hIc φ hgen hN g

end GlobalTheory.CompanionTheory.TameDecomp

#print axioms GlobalTheory.CompanionTheory.TameDecomp.exists_frob_pow_mul_pow_mul_inertia
