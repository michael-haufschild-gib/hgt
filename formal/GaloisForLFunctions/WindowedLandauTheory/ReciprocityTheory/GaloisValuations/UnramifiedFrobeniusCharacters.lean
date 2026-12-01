import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PoitouTateModelUnramified

/-! The character of an unramified root field detects the Frobenius exponent modulo its degree. -/

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.Published.PoitouTate

namespace GlobalTheory.CompanionTheory.KapChi

def addHom {D : Type} [Group D] {N : ℕ} (χ : D → ZMod N) (h : ∀ g k, χ (g * k) = χ g + χ k) :
    D →* Multiplicative (ZMod N) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (χ g)) (fun g k => by rw [h]; rfl)

theorem chi_decomp {D : Type} [Group D] {N : ℕ} (χ : D → ZMod N) (h : ∀ g k, χ (g * k) = χ g + χ k)
    (φ t i : D) (a : ℕ) (hφ : χ φ = 1) (hi : χ i = 0) : χ (φ ^ a * t ^ N * i) = a := by
  have hp : ∀ (x : D) (n : ℕ), χ (x ^ n) = n * χ x := fun x n => by
    have := map_pow (addHom χ h) x n
    have e : Multiplicative.toAdd (addHom χ h (x ^ n)) = χ (x ^ n) := rfl
    rw [← e, this, toAdd_pow]
    simp [addHom]
  rw [h, h, hi, hp, hp, hφ]
  simp

end GlobalTheory.CompanionTheory.KapChi

namespace GlobalTheory.CompanionTheory.TameAction

theorem eq_zero_of_fixes_primitiveRoot
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)) (hA : IsPlaceOver A v)
    (φ : Dec (F := F) A) (hφ : IsFrob A (normV v) (φ : G F Ω))
    (N : ℕ) (hN : 0 < N) (ξ : Ω) (hξ : IsPrimitiveRoot ξ (normV v ^ N - 1))
    (a : ℕ) (t i : Dec (F := F) A) (ha : a < N) (hi : (i : G F Ω) ∈ Ine (F := F) A)
    (hfix : ((φ ^ a * t ^ N * i : Dec (F := F) A) : G F Ω) ξ = ξ) : a = 0 := by
  by_cases hN2 : 2 ≤ N
  · letI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨χ, hχ, -, hI, hF, hker⟩ := Model.exists_unramified_of_primitiveRoot hA hN2 hξ
    have hzero := (hker _).1 hfix
    rw [KapChi.chi_decomp χ hχ φ t i a (hF φ hφ) (hI i hi)] at hzero
    have hz := congrArg ZMod.val hzero
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_zero] at hz
  · omega

end GlobalTheory.CompanionTheory.TameAction

#print axioms GlobalTheory.CompanionTheory.TameAction.eq_zero_of_fixes_primitiveRoot
