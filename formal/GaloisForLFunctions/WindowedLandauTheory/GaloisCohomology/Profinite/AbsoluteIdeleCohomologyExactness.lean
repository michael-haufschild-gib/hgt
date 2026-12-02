import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.AbsoluteIdeleClassHilbert90
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerTorsionCohomology

/-! The absolute unit–idele–class sequence induces a long exact
cohomology sequence. Vanishing of first cohomology of idele classes
makes the degree-two unit-to-idele map injective. -/

noncomputable section

open CategoryTheory GroundTheory.Global

namespace GroundTheory.ProfCoh

variable (K : FiniteSubfield)

instance : IsDiscreteRep (idelesShortComplexRes K).X₁ :=
  inferInstanceAs (IsDiscreteRep (unitsLimitRep K))

instance : IsDiscreteRep (idelesShortComplexRes K).X₂ :=
  inferInstanceAs (IsDiscreteRep (ideleLimitRep K))

instance : IsDiscreteRep (idelesShortComplexRes K).X₃ :=
  inferInstanceAs (IsDiscreteRep (classLimitRep K))

abbrev unitsToIdeles (n : ℕ) : cohomology (unitsLimitRep K) n ⟶ cohomology (ideleLimitRep K) n :=
  cohomologyMap (idelesShortComplexRes K).f n

abbrev idelesToClasses (n : ℕ) : cohomology (ideleLimitRep K) n ⟶ cohomology (classLimitRep K) n :=
  cohomologyMap (idelesShortComplexRes K).g n

abbrev classesToUnits (n : ℕ) : cohomology (classLimitRep K) n ⟶ cohomology (unitsLimitRep K) (n + 1) :=
  δ (idelesShortComplexRes_shortExact K) n (n + 1) rfl

theorem exists_unitsToIdeles_eq (n : ℕ) (y : cohomology (ideleLimitRep K) n)
    (hy : (idelesToClasses K n).hom y = 0) : ∃ x, (unitsToIdeles K n).hom x = y :=
  exists_cohomologyMap_f_eq (idelesShortComplexRes_shortExact K) n y hy

theorem exists_classesToUnits_eq (n : ℕ) (x : cohomology (unitsLimitRep K) (n + 1))
    (hx : (unitsToIdeles K (n + 1)).hom x = 0) : ∃ c, (classesToUnits K n).hom c = x :=
  (ShortComplex.moduleCat_exact_iff _).mp
    (cohomology_exact₁ (idelesShortComplexRes_shortExact K) n (n + 1) rfl) x hx

theorem injective_cohomologyMap_units_ideles : Function.Injective (unitsToIdeles K 2).hom :=
  cohomologyMap_f_injective_of_subsingleton (idelesShortComplexRes_shortExact K) 1
    (ModuleCat.subsingleton_of_isZero (isZero_cohomology_one_classLimitRep K))

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.injective_cohomologyMap_units_ideles
