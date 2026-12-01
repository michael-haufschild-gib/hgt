import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ContinuousRepresentationEvaluation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicDecompositionImageGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerCharacterRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerRestrictionInjective

/-! At a place above ℓ, local restriction vanishes in cohomology
when the cocycle vanishes on the cyclotomic kernel of the
decomposition group. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Kum

theorem local_resH1_eq_zero_of_vanishes_on_cyclotomicKernel
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {e : ℤ} (he : e ≠ 0)
    (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1)
    (z : Z1 (absoluteQzTwist F Ω l e))
    (hz : ∀ (g : Dec (F := F) A), g.val ∈ (cycZ F Ω l).ker → z.val g.val = 0) :
    resH1 (absoluteQzTwist F Ω l e) (Dec (F := F) A).subtype continuous_subtype_val
      (Submodule.Quotient.mk z) = 0 := by
  let G := Dec (F := F) A
  let φ := (cycZ F Ω l).comp G.subtype
  let ρ := absoluteQzTwist F Ω l e
  let ρG := ρ.comp G.subtype
  letI : CompactSpace G := isCompact_iff_compactSpace.mp (isClosed_Dec (F := F) A).isCompact
  obtain ⟨g, c, hgen, hlevel⟩ := exists_Dec_cycZ_generator l hF A hA
  have hor : ContAction ρG :=
    (contAction_absoluteQzTwist F Ω l e).comp_monoidHom
      (φ := G.subtype) continuous_subtype_val
  have hc : Continuous φ := (continuous_cycZ F Ω l).comp continuous_subtype_val
  have ht (h : G) (hh : h ∈ φ.ker) : ρG h = 1 :=
    absoluteQzTwist_eq_one_on_cyclotomicKernel l e h.val hh
  have hs : Function.Surjective (fun m : QZ l => ρG g m - m) := by
    have hne : ((φ g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => unit_zpow_ne_one_of_isLevel hlevel (neg_ne_zero.mpr he) (Units.ext h)
    intro x
    obtain ⟨m, hm⟩ := (qzBasic l).1 _ hne x
    refine ⟨m, ?_⟩
    change ((φ g ^ (-e) : ℤ_[l]ˣ) : ℤ_[l]) • m - m = x
    simpa only [sub_smul, one_smul] using hm
  have hinj := resH1_injective_of_procyclic_image ρG hor φ hc g hgen ht hs
  rw [resH1, Submodule.mapQ_apply]
  apply hinj
  rw [map_zero, resH1_mk_eq_zero_iff]
  refine ⟨0, fun u => ?_⟩
  rw [map_zero, sub_zero]
  exact hz u.val u.property

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.local_resH1_eq_zero_of_vanishes_on_cyclotomicKernel
