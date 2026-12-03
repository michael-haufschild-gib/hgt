import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.FiniteExtensionTopology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalizedLocalValuation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenGaloisSubgroupCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedKummerSequence
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.LocalFieldPowerIndex

/-! The first Kummer cohomology of an open subgroup is a quotient of the
multiplicative group of its finite fixed field by powers. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField
open scoped ValuativeRel

private theorem finite_unitPowerQuotient (E : Type) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ} (hn : (n : E) ≠ 0) :
    Finite (Eˣ ⧸ (powMonoidHom n : Eˣ →* Eˣ).range) := by
  let v := normalizedValuation E
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E
  have hv : Function.Surjective v := e.surjective.comp ValuativeRel.valuation_surjective
  letI : v.Compatible := ⟨fun x y =>
    ((ValuativeRel.valuation E).vle_iff_le (x := x) (y := y)).trans normalizedValuation_le_iff.symm⟩
  letI : T2Space E := by
    letI := normedField E
    infer_instance
  have hn0 : n ≠ 0 := fun h => hn (by simp only [h, Nat.cast_zero])
  letI : NeZero n := ⟨hn0⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have hnInt : (n : 𝒪[E]) ≠ 0 := by
    intro h
    apply hn
    exact congrArg (fun x : 𝒪[E] => (x : E)) h
  obtain ⟨d, ε, hnd⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hnInt hπ
  apply Subgroup.index_ne_zero_iff_finite.1
  rw [GlobalTheory.Reciprocity.index_power_localField v hv hn0 hπ hnd]
  exact mul_ne_zero (mul_ne_zero hn0 Nat.card_pos.ne') (pow_ne_zero _ Nat.card_pos.ne')

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Kummer's connecting map on the fixed field factors through its finite power quotient. -/
theorem finite_cohomology_one_rootsOfUnity_open {n : ℕ} (hn : (n : K) ≠ 0)
    (U : OpenSubgroup Gal(Ω/K)) :
    Finite (cohomology (kummerSequenceRes (K := K) n (U : Subgroup Gal(Ω/K))).X₁ 1) := by
  let H : Subgroup Gal(Ω/K) := U
  let E := IntermediateField.fixedField H
  letI : FiniteDimensional K E := finiteDimensional_fixedField_openSubgroup U
  letI : IsSepClosure E Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E Ω⟩
  letI : ValuativeRel E := (finiteExtensionStructure K E).rel
  letI : TopologicalSpace E := (finiteExtensionStructure K E).top
  letI : IsNonarchimedeanLocalField E := finiteExtensionStructure_isNonarchimedeanLocalField K E
  let S := kummerSequenceRes (K := K) n H
  have hS : S.ShortExact := kummerSequenceRes_shortExact n H hn
  have h1 : Subsingleton (cohomology S.X₂ 1) := ModuleCat.isZero_iff_subsingleton.1
    ((isZero_cohomology_one_galUnits (K := E) (L := Ω)).of_iso (openCohomologyIso U 1))
  let e : Additive Eˣ ≃+ cohomology S.X₃ 0 :=
    (invariantsGalUnitsAddEquiv H).symm.trans (H0Iso S.X₃).symm.toLinearEquiv.toAddEquiv
  let d : cohomology S.X₃ 0 →+ cohomology S.X₁ 1 := (δ hS 0 1 rfl).hom.toAddMonoidHom
  let f := d.comp e.toAddMonoidHom
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (cohomology_exact₁ hS 0 1 rfl) x (h1.elim _ _)
    exact ⟨e.symm y, (congrArg d (e.apply_symm_apply y)).trans hy⟩
  have hpow (x : Additive Eˣ) : f (n • x) = 0 := by
    have hmul : (cohomologyMap S.g 0).hom (e x) = n • e x :=
      cohomologyMap_kummerSequenceRes_g_apply n H 0 (e x)
    calc
      f (n • x) = d (n • e x) := congrArg d (map_nsmul e n x)
      _ = d ((cohomologyMap S.g 0).hom (e x)) := congrArg d hmul.symm
      _ = 0 := congrArg (fun φ => φ.hom (e x)) (comp_δ hS 0 1 rfl)
  let fm : Eˣ →* Multiplicative (cohomology S.X₁ 1) := f.toMultiplicativeRight
  have hker : (powMonoidHom n : Eˣ →* Eˣ).range ≤ fm.ker := by
    rintro _ ⟨x, rfl⟩
    change Multiplicative.ofAdd (f (n • Additive.ofMul x)) = 1
    exact congrArg Multiplicative.ofAdd (hpow _)
  have hnE : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap K E)]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).2 hn
  letI := finite_unitPowerQuotient E hnE
  refine Finite.of_surjective (fun x => Multiplicative.toAdd (QuotientGroup.lift _ fm hker x)) ?_
  intro x
  obtain ⟨u, rfl⟩ := hf x
  exact ⟨QuotientGroup.mk u.toMul, rfl⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.finite_cohomology_one_rootsOfUnity_open
