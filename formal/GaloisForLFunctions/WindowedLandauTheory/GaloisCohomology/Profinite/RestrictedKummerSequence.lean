import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerTorsionCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! Restriction preserves the Kummer exact sequence. Its power map induces
multiplication by the exponent on continuous cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (n : ℕ) (V : Subgroup Gal(Ω/K))

noncomputable abbrev kummerSequenceRes : ShortComplex (Rep (ULift.{0} ℤ) V) :=
  (kummerSequence K Ω n).map (Rep.resFunctor V.subtype)

instance isDiscreteRep_res_galRootsOfUnity :
    IsDiscreteRep (Rep.res V.subtype (galRootsOfUnity.{0} K Ω n)) :=
  IsDiscreteRep.res (continuous_subgroup_subtype V) (galRootsOfUnity.{0} K Ω n)

instance isDiscreteRep_kummerSequenceRes_X₁ :
    IsDiscreteRep (kummerSequenceRes (K := K) n V).X₁ :=
  isDiscreteRep_res_galRootsOfUnity n V

instance isDiscreteRep_kummerSequenceRes_X₂ :
    IsDiscreteRep (kummerSequenceRes (K := K) n V).X₂ :=
  IsDiscreteRep.res (continuous_subgroup_subtype V) (galUnits.{0} K Ω)

instance isDiscreteRep_kummerSequenceRes_X₃ :
    IsDiscreteRep (kummerSequenceRes (K := K) n V).X₃ :=
  IsDiscreteRep.res (continuous_subgroup_subtype V) (galUnits.{0} K Ω)

omit [IsGalois K Ω] in
theorem kummerSequenceRes_shortExact [IsSepClosure K Ω] (hn : (n : K) ≠ 0) :
    (kummerSequenceRes (K := K) n V).ShortExact :=
  (Rep.shortExact_res V.subtype).2 (kummerSequence_shortExact (L := Ω) n hn)

theorem cohomologyMap_kummerSequenceRes_g_apply (i : ℕ)
    (y : cohomology (kummerSequenceRes (K := K) n V).X₂ i) :
    (cohomologyMap (kummerSequenceRes (K := K) n V).g i).hom y = n • y := by
  have h : (kummerSequenceRes (K := K) n V).g =
      n • 𝟙 (kummerSequenceRes (K := K) n V).X₂ := by
    ext x
    exact (nsmul_id_hom_apply _ n x).trans (nsmul_id_hom_apply _ n x).symm
  rw [h]
  exact cohomologyMap_nsmul_id_apply _ n i y

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.kummerSequenceRes_shortExact
#print axioms GroundTheory.ProfCoh.cohomologyMap_kummerSequenceRes_g_apply
