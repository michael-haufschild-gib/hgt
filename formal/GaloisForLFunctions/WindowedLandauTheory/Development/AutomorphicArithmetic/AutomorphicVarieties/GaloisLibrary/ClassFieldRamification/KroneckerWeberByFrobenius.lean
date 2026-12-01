import GaloisForLFunctions.RHTower.Artin.TheArtinMapOfAnAbelianExtensionIsTrivialOnARay
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.ClassFieldRamification.RationalPrimeRayClass
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.DegreeOneFrobenius
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FinitePlaceOfAbsoluteValuation
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

/-! The rational conductor guarantees that an absolute automorphism
fixing the conductor's roots of unity fixes the abelian field. -/

noncomputable section

open NumberField IsDedekindDomain IntermediateField
open GaloisForLFunctions GaloisForLFunctions.HeckeLFunctions
open GlobalTheory.Reciprocity WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

open scoped IsMulCommutative

namespace UpperTheory.V.CF

private theorem norm_modEq_of_frobenius_fixes_root {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {N : ℕ} [NeZero N] {ζ : Ω} (hζ : IsPrimitiveRoot ζ N)
    {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 ℚ)} (hA : IsPlaceOver A v)
    (hN : (N : 𝓞 ℚ) ∉ v.asIdeal) {σ : G ℚ Ω}
    (hσ : IsFrob A (normV v) σ) (hfix : σ ζ = ζ) :
    normV v ≡ 1 [MOD N] := by
  have hn : ¬ A.valuation (N : Ω) < 1 := by
    intro h
    exact hN ((hA (N : 𝓞 ℚ)).mp (by simpa using h))
  have hv := hσ.2 ζ (valuation_eq_one_of_pow_eq_one A (NeZero.ne N) hζ.pow_eq_one).le
  rw [hfix] at hv
  have he : ζ = ζ ^ normV v :=
    eq_of_pow_eq_one A hn hζ.pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hv
  let u := (hζ.isUnit (NeZero.ne N)).unit
  have hu : IsPrimitiveRoot u N := IsPrimitiveRoot.coe_units_iff.mp (by simpa [u] using hζ)
  have hpow : u ^ normV v = u ^ (1 : ℕ) := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, pow_one, u] using he.symm
  rwa [pow_eq_pow_iff_modEq, ← hu.eq_orderOf] at hpow

private theorem restrictNormalHom_eq_artin {F Ω : Type} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω]
    (L : IntermediateField F Ω) [NumberField L] [IsAbelianGalois F L]
    [Fintype (L ≃ₐ[F] L)] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) {σ : G F Ω} (hσ : IsFrob A (normV v) σ)
    (hu : IsUnramifiedPrime F L (L ≃ₐ[F] L) v) :
    AlgEquiv.restrictNormalHom L σ = artinMap F L (L ≃ₐ[F] L) (idealUnit v.ne_bot) := by
  let w := finitePlaceAtAbsoluteValuation (L := L) A hA
  letI : w.asIdeal.IsMaximal := w.isMaximal
  letI : w.asIdeal.LiesOver v.asIdeal := finitePlaceAtAbsoluteValuation_liesOver (L := L) A hA
  have hp := restrictNormalHom_isArithFrobAt (L := L) A hA hσ
  have hh := hp.mul_inv_mem_inertia (IsArithFrobAt.arithFrobAt (𝓞 F) (L ≃ₐ[F] L) w.asIdeal)
  change (AlgEquiv.restrictNormalHom L σ) * (arithFrobAt (𝓞 F) (L ≃ₐ[F] L) w.asIdeal)⁻¹
    ∈ w.asIdeal.inertia (L ≃ₐ[F] L) at hh
  rw [hu w.asIdeal inferInstance inferInstance, Subgroup.mem_bot] at hh
  rw [mul_inv_eq_one.mp hh, arithFrobAt_eq_frobeniusElement hu w.asIdeal,
    artinMap_idealUnit_prime, frobeniusOrOne, if_pos hu]

theorem kw (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (L : IntermediateField ℚ Ω) [hL : FiniteDimensional ℚ L] [hAb : IsAbelianGalois ℚ L] :
    ∃ (N : ℕ) (ζ : Ω), 0 < N ∧ IsPrimitiveRoot ζ N ∧ L ≤ ℚ⟮ζ⟯ := by
  classical
  letI : Algebra ℚ ↥L := IntermediateField.algebra' L
  letI : Module.Finite ℚ ↥L := hL
  letI hAb' : IsAbelianGalois ℚ ↥L := by
    convert hAb using 1 <;> exact Subsingleton.elim _ _
  letI : IsGalois ℚ ↥L := hAb'.toIsGalois
  letI : IsMulCommutative (L ≃ₐ[ℚ] L) := hAb'.toIsMulCommutative
  letI : NumberField ↥L := NumberField.of_module_finite ℚ ↥L
  letI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  letI : CommGroup (L ≃ₐ[ℚ] L) :=
    { (inferInstance : Group (L ≃ₐ[ℚ] L)) with mul_comm := IsMulCommutative.is_comm.comm }
  obtain ⟨N, hN, hur, hker⟩ := exists_rayPrincipal_le_ker_artinMap ℚ L (L ≃ₐ[ℚ] L)
  letI : NeZero N := hN
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  letI : NeZero (N : Ω) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  let C : IntermediateField ℚ Ω := ℚ⟮ζ⟯
  letI : Algebra ℚ ↥C := IntermediateField.algebra' C
  letI : IsCyclotomicExtension {N} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI : IsGalois ℚ C := IsCyclotomicExtension.isGalois (S := {N}) (K := ℚ) (L := C)
  letI : Module.Finite ℚ ↥C := IsCyclotomicExtension.finite {N} ℚ ↥C
  let M := L ⊔ C
  letI : Algebra ℚ ↥M := IntermediateField.algebra' M
  letI : FiniteDimensional ℚ ↥M := IntermediateField.finiteDimensional_sup L C
  letI : IsGalois ℚ ↥M :=
    { to_isSeparable := inferInstance
      to_normal := IntermediateField.normal_sup ℚ Ω L C }
  let T : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)}}
  have hT : T.Finite := Ideal.finite_factors (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact NeZero.ne N)
  refine ⟨N, ζ, NeZero.pos N, hζ, ?_⟩
  have hgal : C.fixingSubgroup ≤ L.fixingSubgroup := by
    intro g hg
    obtain ⟨v, hv, _, A, hA, σ, hσ, hσg⟩ :=
      GlobalTheory.DegreeOneFrobenius.exists_frobenius_in_coset ℚ Ω M g T hT
    have hde : (N : 𝓞 ℚ) ∉ v.asIdeal := fun he => hv (Ideal.dvd_span_singleton.mpr he)
    have hσC : σ ∈ C.fixingSubgroup := by
      have h := C.fixingSubgroup.mul_mem (IntermediateField.fixingSubgroup_antitone le_sup_right hσg) hg
      rwa [inv_mul_cancel_right] at h
    have hζC : ζ ∈ C := IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)
    have hfix : σ ζ = ζ := (C.mem_fixingSubgroup_iff σ).mp hσC ζ hζC
    have hmod := norm_modEq_of_frobenius_fixes_root hζ hA hde hσ hfix
    have hArt : artinMap ℚ L (L ≃ₐ[ℚ] L) (idealUnit v.ne_bot) = 1 :=
      hker (rational_prime_rayPrincipal v N hmod)
    have hres := (restrictNormalHom_eq_artin L hA hσ (hur v hde)).trans hArt
    have hσL : σ ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h := AlgEquiv.restrictNormal_commutes σ L (⟨x, hx⟩ : L)
      change algebraMap L Ω ((AlgEquiv.restrictNormalHom L σ) ⟨x, hx⟩) = σ x at h
      rw [hres, AlgEquiv.one_apply] at h
      exact h.symm
    have h := L.fixingSubgroup.mul_mem
      (L.fixingSubgroup.inv_mem (IntermediateField.fixingSubgroup_antitone le_sup_left hσg)) hσL
    rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at h
  change L ≤ C
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, ← InfiniteGalois.fixedField_fixingSubgroup C]
  exact IntermediateField.fixedField_antitone hgal

theorem kwHom (L : Type) [Field L] [NumberField L] [IsAbelianGalois ℚ L] :
    ∃ N : ℕ, 0 < N ∧ Nonempty (L →ₐ[ℚ] CyclotomicField N ℚ) := by
  letI closure : IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
    @AlgebraicClosure.instIsAlgClosure ℚ inferInstance
  let f : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e := f.equivFieldRange
  letI : IsAbelianGalois ℚ f.fieldRange := IsAbelianGalois.of_algHom e.symm.toAlgHom
  letI : FiniteDimensional ℚ f.fieldRange := e.toLinearEquiv.finiteDimensional
  obtain ⟨N, ζ, hN, hζ, hle⟩ := kw (AlgebraicClosure ℚ) f.fieldRange
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  letI : IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  letI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
    convert CyclotomicField.isCyclotomicExtension N ℚ
    · rfl
    · exact Subsingleton.elim _ _
  let e' := IsCyclotomicExtension.algEquiv {N} ℚ ℚ⟮ζ⟯ (CyclotomicField N ℚ)
  exact ⟨N, hN, ⟨e'.toAlgHom.comp ((IntermediateField.inclusion hle).comp e.toAlgHom)⟩⟩

end UpperTheory.V.CF

#print axioms UpperTheory.V.CF.kwHom
