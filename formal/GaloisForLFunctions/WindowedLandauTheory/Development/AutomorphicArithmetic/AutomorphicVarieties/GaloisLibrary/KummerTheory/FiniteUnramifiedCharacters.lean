import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.KummerCocycleRadical
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.KummerRadicalValuation
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.DivisibleDivisorPowerClasses

/-! Characters of fixed finite exponent unramified outside a finite prime
set inject into a finite group of S-unit power classes. -/

noncomputable section

open NumberField IsDedekindDomain GaloisForLFunctions
open GlobalTheory.Kummer ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Kum

theorem finite_characters_unramified_outside (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (n N : ℕ) [NeZero n] [NeZero N]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    {φ : Gal(Ω/K) → ZMod n | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)), (N : 𝓞 K) ∉ v.asIdeal →
        ∀ (A : ValuationSubring Ω), IsPlaceOver A v → ∀ g ∈ Ine (F := K) A, φ g = 0}.Finite := by
  classical
  have h0 : Ideal.span {((N : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast NeZero.ne N
  have hT : {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite :=
    (Ideal.finite_factors h0).subset (fun _ h => Ideal.dvd_span_singleton.mpr h)
  obtain ⟨S, hS, hpr⟩ := exists_finset_principal_outside K hT.toFinset
  let Δ := sUnitRadicalClasses K Gal(K/K) (sUnitPrimeSet K S) n
  letI : HasEnoughRootsOfUnity K n := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K n⟩
  let z := algebraMap K Ω ζ
  have hz : IsPrimitiveRoot z n := hζ.map_of_injective (algebraMap K Ω).injective
  have hη (g : Gal(Ω/K)) : g z = z ^ ((1 : ZMod n).val) := by
    change g (algebraMap K Ω ζ) = z ^ ((1 : ZMod n).val)
    rw [g.commutes, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one]
  let X := {φ : Gal(Ω/K) → ZMod n | IsLocallyConstant φ ∧
    (∀ a b, φ (a * b) = φ a + φ b) ∧ ∀ (v : HeightOneSpectrum (𝓞 K)), (N : 𝓞 K) ∉ v.asIdeal →
      ∀ (A : ValuationSubring Ω), IsPlaceOver A v → ∀ g ∈ Ine (F := K) A, φ g = 0}
  have hroot (φ : X) : ∃ (β : Ω) (a : Kˣ), β ^ n = algebraMap K Ω (a : K) ∧
      (∀ g : Gal(Ω/K), g β = z ^ (φ.val g).val * β) ∧ (a : PowerClasses K n) ∈ Δ := by
    obtain ⟨hlc, hadd, hine⟩ := φ.2
    obtain ⟨β, a, hβ, hg⟩ := radExists K Ω n z (fun _ => 1) φ.val hz hη hlc
      (fun g h => by rw [one_mul, hadd])
    refine ⟨β, a, hβ, hg, mem_sUnitRadicalClasses_of_dvd_ordAt S hpr a ?_⟩
    intro v hv
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω v
    have hvN : (N : 𝓞 K) ∉ v.asIdeal := fun h => hv (hS (hT.mem_toFinset.mpr h))
    exact dvd_ordAt_of_fixed_inertia n A v hA hβ (fun g hg' => by
      rw [hg, hine v hvN A hA g hg', ZMod.val_zero, pow_zero, one_mul])
  choose β a hβ hg ha using hroot
  have hx : Finite X := by
    refine Finite.of_injective (fun φ : X => (⟨(a φ : PowerClasses K n), ha φ⟩ : Δ)) ?_
    intro φ ψ he
    have he' : (a φ : PowerClasses K n) = (a ψ : PowerClasses K n) := congrArg Subtype.val he
    obtain ⟨c, hc⟩ := exists_scalar_mul_of_same_class he' (hβ φ) (hβ ψ)
    have hne := radical_root_ne_zero (hβ φ)
    refine Subtype.ext (funext fun g => ZMod.val_injective n (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_))
    apply mul_right_cancel₀ hne
    rw [← hg φ g]
    conv_lhs => rw [hc]
    rw [map_mul, g.commutes, hg ψ g, hc]
    exact mul_left_comm _ _ _
  exact Set.finite_coe_iff.mp hx

theorem finite_unramified_characters (K Ω : Type) [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (n N : ℕ) [NeZero n] [NeZero N]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    {φ : Gal(Ω/K) → ZMod n | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
      ∀ A : ValuationSubring Ω, ¬ A.valuation (N : Ω) < 1 →
        ∀ g ∈ Ine (F := K) A, φ g = 0}.Finite := by
  refine (finite_characters_unramified_outside K Ω n N hζ).subset ?_
  rintro φ ⟨hl, ha, hi⟩
  refine ⟨hl, ha, fun v hv A hA => hi A ?_⟩
  simpa only [pow_one] using not_valuation_lt_one_of_isPlaceOver hv hA 1

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.finite_unramified_characters
