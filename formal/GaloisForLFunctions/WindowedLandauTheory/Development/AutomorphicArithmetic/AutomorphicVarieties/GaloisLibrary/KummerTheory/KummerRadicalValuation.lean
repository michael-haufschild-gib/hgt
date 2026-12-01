import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePlaceOfAbsoluteValuation
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePrimeHilbertFields
import GaloisForLFunctions.RHTower.Artin.TheHerbrandQuotientOfTheSUnits

/-! If inertia fixes a Kummer radical then its base-field divisor
is divisible by the radical exponent at that place. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions GlobalTheory.Reciprocity
open ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual WithZero

namespace UpperTheory.V.Kum

theorem dvd_ordAt_of_fixed_inertia {K Ω : Type} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (n : ℕ)
    (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 K)) (hA : IsPlaceOver A v)
    {β : Ω} {a : Kˣ} (hβ : β ^ n = algebraMap K Ω (a : K))
    (hI : ∀ g ∈ Ine (F := K) A, g β = β) :
    (n : ℤ) ∣ ordAt K v (Additive.ofMul a) := by
  letI : IsGalois K Ω := IsAlgClosure.isGalois K Ω
  let E := (FiniteGaloisIntermediateField.adjoin K ({β} : Set Ω)).toIntermediateField
  have hβE : β ∈ E := FiniteGaloisIntermediateField.subset_adjoin K _ rfl
  letI : NumberField E := NumberField.of_module_finite K E
  let P := finitePlaceAtAbsoluteValuation (L := E) A hA
  letI : P.asIdeal.LiesOver v.asIdeal := finitePlaceAtAbsoluteValuation_liesOver (L := E) A hA
  let L := IntermediateField.fixedField (P.asIdeal.inertia Gal(E/K))
  letI : NumberField L := NumberField.of_module_finite K L
  let w := P.under (𝓞 L)
  letI : w.asIdeal.LiesOver v.asIdeal := liesOver_under_intermediateField v P L
  have hbL : (⟨β, hβE⟩ : E) ∈ L := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun τ hτ => ?_
    obtain ⟨σ, hσ⟩ := exists_Ine_restrictNormalHom_eq (L := E) A hA τ hτ
    rw [← hσ]
    apply Subtype.ext
    exact (AlgEquiv.restrictNormal_commutes σ.val E ⟨β, hβE⟩).trans (hI σ.val σ.2)
  let b : L := ⟨⟨β, hβE⟩, hbL⟩
  have hb : b ^ n = algebraMap K L (a : K) := Subtype.ext (Subtype.ext hβ)
  have he : w.asIdeal.ramificationIdx (𝓞 K) = 1 := unramified_at_inertia_fixedField v P
  have hval := HeightOneSpectrum.valuation_liesOver L v w (a : K)
  rw [show v.asIdeal.ramificationIdx' w.asIdeal = 1 from
    (Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot).trans he, pow_one,
    ← hb, map_pow] at hval
  rw [valuation_eq_exp_neg_ordAt] at hval
  have hlog := congrArg WithZero.log hval
  rw [log_pow, log_exp, nsmul_eq_mul] at hlog
  exact dvd_neg.mp ⟨_, hlog⟩

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.dvd_ordAt_of_fixed_inertia
