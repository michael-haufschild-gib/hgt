import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.RationalTameInertiaGenerator
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePlaceOfAbsoluteValuation
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-! Prime-power cyclotomic extensions of the rational field are
totally ramified at their prime. Absolute inertia therefore realizes
every finite reduction of the cyclotomic character at that prime. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Kum

theorem exists_inertia_cycZ_reduction_rat
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1)
    (u : ℤ_[l]ˣ) (n : ℕ) :
    ∃ σ ∈ Ine (F := ℚ) A, PadicInt.toZModPow n (cycZ ℚ Ω l σ : ℤ_[l]) =
      PadicInt.toZModPow n (u : ℤ_[l]) := by
  cases n with
  | zero =>
    haveI : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
  | succ n =>
    let m := l ^ (n + 1)
    have hp : l.Prime := Fact.out
    letI : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
    letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
    let E := IntermediateField.adjoin ℚ {ζ}
    letI : Algebra ℚ ↥E := IntermediateField.algebra' E
    letI hcyc : IsCyclotomicExtension {m} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    letI : Module.Finite ℚ ↥E := IsCyclotomicExtension.finite {m} ℚ ↥E
    letI : NumberField ↥E := NumberField.of_module_finite ℚ ↥E
    letI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {m} ℚ E
    let v := GlobalTheory.TameKummer.rationalPrimePlace l
    have hv := GlobalTheory.TameKummer.isPlaceOver_rationalPrimePlace A l hA
    let w := GlobalTheory.Reciprocity.finitePlaceAtAbsoluteValuation (L := E) A hv
    let P := w.asIdeal
    let I : Ideal ℤ := Ideal.span {(l : ℤ)}
    letI : P.IsPrime := w.isPrime
    letI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime l
    letI : P.LiesOver I := by
      rw [Ideal.liesOver_iff]
      refine Ideal.IsMaximal.eq_of_le (inferInstance : I.IsMaximal) Ideal.IsPrime.ne_top' ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      have hw := GlobalTheory.Reciprocity.finitePlaceAtAbsoluteValuation_isPlaceOver (L := E) A hv
      apply (hw (l : 𝓞 E)).mp
      change A.valuation (algebraMap E Ω (algebraMap (𝓞 E) E (l : 𝓞 E))) < 1
      rw [map_natCast (algebraMap (𝓞 E) E), map_natCast (algebraMap E Ω)]
      exact hA
    have hrat : E.algebra' = (DivisionRing.toRatAlgebra : Algebra ℚ ↥E) := Subsingleton.elim _ _
    have hram : I.ramificationIdxIn (𝓞 E) = l ^ n * (l - 1) := by
      have hcanonical : @IsCyclotomicExtension {l ^ (n + 1)} ℚ ↥E _ _
          DivisionRing.toRatAlgebra := by
        rw [← hrat]
        exact hcyc
      letI : Algebra ℚ ↥E := DivisionRing.toRatAlgebra
      letI : IsCyclotomicExtension {l ^ (n + 1)} ℚ ↥E := hcanonical
      exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow l n E
    letI : IsGaloisGroup Gal(E/ℚ) ℤ (𝓞 E) :=
      IsGaloisGroup.of_isFractionRing Gal(E/ℚ) ℤ (𝓞 E) ℚ E
    have hdeg : Module.finrank ℚ E = Nat.totient m :=
      IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_neZero m))
    have hP : P.inertia Gal(E/ℚ) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Ideal.card_inertia_eq_ramificationIdxIn I P, hram,
        IsGalois.card_aut_eq_finrank, hdeg, Nat.totient_prime_pow_succ hp]
    let U : (ZMod m)ˣ := Units.map (PadicInt.toZModPow (n + 1) :
      ℤ_[l] →+* ZMod (l ^ (n + 1))).toMonoidHom u
    let z := IsCyclotomicExtension.zeta m ℚ E
    have hz : IsPrimitiveRoot z m := IsCyclotomicExtension.zeta_spec m ℚ E
    have hz' := hz.pow_of_coprime (U : ZMod m).val (ZMod.val_coe_unit_coprime U)
    let τ := IsCyclotomicExtension.fromZetaAut hz' (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_neZero m))
    have hτ : τ z = z ^ (U : ZMod m).val :=
      IsCyclotomicExtension.fromZetaAut_spec hz' (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_neZero m))
    obtain ⟨σ, hσ⟩ := GlobalTheory.Reciprocity.exists_Ine_restrictNormalHom_eq (L := E) A hv τ
      (by change τ ∈ P.inertia Gal(E/ℚ); rw [hP]; exact Subgroup.mem_top _)
    refine ⟨σ.val, σ.property, ?_⟩
    have hzΩ := hz.map_of_injective E.val.injective
    have h₁ := cyclotomicCharacter.spec l (n := n + 1)
      (MulSemiringAction.toRingAut (G ℚ Ω) Ω σ.val) (z : Ω) hzΩ.pow_eq_one
    have h₂ : σ.val (z : Ω) = (z : Ω) ^ (U : ZMod m).val := by
      have hR := AlgEquiv.restrictNormal_commutes σ.val E z
      change algebraMap E Ω ((AlgEquiv.restrictNormalHom E σ.val) z) = σ.val (z : Ω) at hR
      rw [← hR, hσ, hτ, map_pow]
      rfl
    apply ZMod.val_injective
    exact hzΩ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h₁.symm.trans h₂)

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.exists_inertia_cycZ_reduction_rat
