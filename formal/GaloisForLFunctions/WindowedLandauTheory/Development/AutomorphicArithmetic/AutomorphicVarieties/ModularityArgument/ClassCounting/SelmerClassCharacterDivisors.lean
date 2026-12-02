import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.CyclotomicClassDivisors
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.PrincipalDivisorValuations
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.CyclotomicClassGroupAction
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdeleDivisor

/-! Evaluation at prime ideals identifies equivariant class group characters with divisor functionals. -/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal Multiplicative
open GaloisForLFunctions.HeckeLFunctions GlobalTheory.Reciprocity
open scoped nonZeroDivisors

namespace UpperTheory.V.ZK

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]

private abbrev primeIdealClass (P : HeightOneSpectrum (𝓞 F)) : ClassGroup (𝓞 F) :=
  ClassGroup.mk F (idealUnit P.ne_bot)

private theorem primeIdealClass_eq_mk0 (P : HeightOneSpectrum (𝓞 F)) :
    primeIdealClass P = ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ := by
  rw [← ClassGroup.mk_mk0 F]
  apply congrArg (ClassGroup.mk F)
  apply Units.ext
  rw [coe_idealUnit, FractionalIdeal.coe_mk0]

omit [NumberField L] in
private theorem classMap_primeIdealClass (γ : F ≃ₐ[L] F) (P : HeightOneSpectrum (𝓞 F)) :
    Kum.clMap γ.toRingEquiv (primeIdealClass P) = primeIdealClass (actP γ P) := by
  simp only [primeIdealClass_eq_mk0, Kum.class_map_mk0]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.map (RingOfIntegers.mapRingEquiv γ.toRingEquiv : 𝓞 F →+* 𝓞 F) P.asIdeal =
    Ideal.comap (RingOfIntegers.mapRingEquiv γ.toRingEquiv).symm P.asIdeal
  exact Ideal.map_comap_of_equiv _

private theorem sum_class_character_count {q : ℕ} (θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod q))
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (∑ᶠ P : HeightOneSpectrum (𝓞 F), (count F P (I : FractionalIdeal (𝓞 F)⁰ F) : ZMod q) *
      toAdd (θ (primeIdealClass P))) = toAdd (θ (ClassGroup.mk F I)) := by
  classical
  let n (P : HeightOneSpectrum (𝓞 F)) := count F P (I : FractionalIdeal (𝓞 F)⁰ F)
  have hfin : (Function.support n).Finite := Filter.eventually_cofinite.1 (finite_factors _)
  let T := hfin.toFinset
  have hprod : (∏ P ∈ T, (idealUnit P.ne_bot : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ^ n P) = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, finprod_primeIdealUnit_zpow_count]
    intro P hP
    simpa [T] using (fun hn : n P = 0 => hP (by simp [hn]) : n P ≠ 0)
  have hsum := congrArg (fun J => toAdd (θ (ClassGroup.mk F J))) hprod
  simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul] at hsum
  rw [finsum_eq_sum_of_support_subset (s := T) _ ?_]
  · exact hsum
  · intro P hP
    simpa [T] using (fun hn : n P = 0 => hP (by simp [n, hn]) : n P ≠ 0)

theorem exists_injective_class_character_to_eqHom (γ : F ≃ₐ[L] F) (a q : ℕ) :
    ∃ f : {θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod q) //
      ∀ x, toAdd (θ (Kum.clMap (γ⁻¹ : F ≃ₐ[L] F).toRingEquiv x)) = (a : ZMod q) * toAdd (θ x)}
        → EqHom γ a q, Function.Injective f := by
  let g (θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod q)) (P : HeightOneSpectrum (𝓞 F)) :=
    toAdd (θ (primeIdealClass P))
  have hprincipal (θ : ClassGroup (𝓞 F) →* Multiplicative (ZMod q)) (x : Fˣ) :
      (∑ᶠ P, (ordP P x : ZMod q) * g θ P) = 0 := by
    let I := toPrincipalIdeal (𝓞 F) F x
    have hI : ClassGroup.mk F I = 1 :=
      ClassGroup.mk_eq_one_iff.2 ((FractionalIdeal.isPrincipal_iff _).2
        ⟨x, coe_toPrincipalIdeal x⟩)
    have hvalue := sum_class_character_count θ I
    rw [hI, map_one, toAdd_one] at hvalue
    simpa only [I, coe_toPrincipalIdeal, Ct.ord_eq_count, g] using hvalue
  refine ⟨fun θ => ⟨g θ.1, hprincipal θ.1, fun P => ?_⟩, ?_⟩
  · change toAdd (θ.1 (primeIdealClass (actP γ⁻¹ P))) = _
    rw [← classMap_primeIdealClass]
    exact θ.2 _
  · intro θ η he
    have hv : g θ.1 = g η.1 := congrArg Subtype.val he
    apply Subtype.ext
    ext c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [← ClassGroup.mk_mk0 F I]
    apply Multiplicative.toAdd.injective
    rw [← sum_class_character_count θ.1, ← sum_class_character_count η.1]
    change (∑ᶠ P, _ * g θ.1 P) = ∑ᶠ P, _ * g η.1 P
    rw [hv]

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.exists_injective_class_character_to_eqHom
