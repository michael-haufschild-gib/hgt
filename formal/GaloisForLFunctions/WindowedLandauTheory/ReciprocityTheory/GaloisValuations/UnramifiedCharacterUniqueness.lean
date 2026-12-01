import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.FrobeniusPowerDecomposition
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.UnramifiedFrobeniusCharacters

/-! A character trivial on inertia is determined by its prescribed Frobenius value. -/

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace GlobalTheory.CompanionTheory.KapChi

section Dec

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} {N : ℕ}

theorem chi_unique (hA : IsPlaceOver A v) (hN : 0 < N) {χ χ' : Dec (F := F) A → ZMod N}
    (ha : ∀ g h, χ (g * h) = χ g + χ h)
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0)
    (hF : ∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ g = 1)
    (ha' : ∀ g h, χ' (g * h) = χ' g + χ' h)
    (hI' : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ' g = 0)
    (hF' : ∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ' g = 1) :
    χ = χ' := by
  obtain ⟨φ₁, hφ₁⟩ := exists_isFrob hA
  let φ : Dec (F := F) A := ⟨φ₁, hφ₁.1⟩
  funext g
  obtain ⟨a, -, t, i, hi, rfl⟩ := GlobalTheory.CompanionTheory.TameDecomp.exists_frob_pow_mul_pow_mul_inertia F Ω A v hA φ hφ₁ N hN g
  rw [chi_decomp χ ha φ t i a (hF φ hφ₁) (hI i hi), chi_decomp χ' ha' φ t i a (hF' φ hφ₁) (hI' i hi)]

theorem chi_eq_zero_of_fix (hA : IsPlaceOver A v) (hN : 0 < N) {χ : Dec (F := F) A → ZMod N}
    (ha : ∀ g h, χ (g * h) = χ g + χ h)
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 0)
    (hF : ∀ g : Dec (F := F) A, IsFrob (F := F) A (normV v) (g : G F Ω) → χ g = 1)
    {ξ : Ω} (hξ : IsPrimitiveRoot ξ (normV v ^ N - 1)) (g : Dec (F := F) A)
    (hg : (g : G F Ω) ξ = ξ) : χ g = 0 := by
  obtain ⟨φ₁, hφ₁⟩ := exists_isFrob hA
  let φ : Dec (F := F) A := ⟨φ₁, hφ₁.1⟩
  obtain ⟨a, haN, t, i, hi, rfl⟩ := GlobalTheory.CompanionTheory.TameDecomp.exists_frob_pow_mul_pow_mul_inertia F Ω A v hA φ hφ₁ N hN g
  have h0 := GlobalTheory.CompanionTheory.TameAction.eq_zero_of_fixes_primitiveRoot F Ω A v hA φ hφ₁ N hN ξ hξ a t i haN hi hg
  rw [chi_decomp χ ha φ t i a (hF φ hφ₁) (hI i hi), h0, Nat.cast_zero]

end Dec

end GlobalTheory.CompanionTheory.KapChi

#print axioms GlobalTheory.CompanionTheory.KapChi.chi_unique
#print axioms GlobalTheory.CompanionTheory.KapChi.chi_eq_zero_of_fix
