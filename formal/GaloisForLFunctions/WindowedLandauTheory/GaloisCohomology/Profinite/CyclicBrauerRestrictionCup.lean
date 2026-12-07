import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerCharacterUnitCup
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.BrauerRestrictionKernel
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicGaloisCarrySurjectivity
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.UnitCohomologyScalarComparison

/-! A Brauer class split by a cyclic extension is the inflated cup of
the cyclic character with a unit of the base field. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory IntermediateField groupCohomology GaloisForLFunctions.HTGeometry.ABHN

section Relative

variable (K E : Type) [Field K] [Field E] [Algebra K E]

private def carryGalUnitsIso : galUnitsZ K E ≅ Rep.ofAlgebraAutOnUnits K E where
  hom := Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext rfl)
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext rfl)

variable [FiniteDimensional K E] [IsGalois K E] [IsCyclic Gal(E/K)]

theorem exists_faithful_relativeCharacterUnitCup_surjective :
    ∃ χ : Additive Gal(E/K) →+ QZ, Function.Injective χ ∧
      Function.Surjective (relativeCharacterUnitCup K E χ) := by
  letI : NeZero (Module.finrank K E) := ⟨Module.finrank_pos.ne'⟩
  let g := cyclicGaloisExponentAddHom K E
  let χ := (QZ.zmodToQZ (Module.finrank K E)).comp g
  refine ⟨χ, (QZ.zmodToQZ_injective _).comp (cyclicGaloisExponent_bijective K E).1, ?_⟩
  intro z
  let F := groupCohomology.functor ℤ Gal(E/K) 2
  let i := (F.mapIso (carryGalUnitsIso K E)).toLinearEquiv
  let e := h2GalUnitsAddEquiv K E
  obtain ⟨a, ha⟩ := cyclicGaloisCarryH2Class_surjective K E (i (e z))
  refine ⟨a, (i.injective.comp e.injective) ?_⟩
  change i (e (relativeCharacterUnitCup K E
    ((QZ.zmodToQZ (Module.finrank K E)).comp g) (Additive.ofMul a.toMul))) = i (e z)
  rw [relativeCharacterUnitCup_zmod, h2GalUnitsAddEquiv_H2_class, ← ha]
  let c := cocycles₂IntRepAddEquiv (galUnitsHom K E) (carryUnitsCocycle g a.toMul)
  change i (H2π _ c) = H2π _ (cyclicGaloisCarryCocycle K E a)
  rw [show i (H2π _ c) = groupCohomology.map (MonoidHom.id Gal(E/K)) (carryGalUnitsIso K E).hom 2
      (H2π _ c) from rfl, H2π_comp_map_apply]
  apply congrArg (fun w : cocycles₂ (Rep.ofAlgebraAutOnUnits K E) => H2π _ w)
  apply Subtype.ext
  rfl

end Relative

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem exists_inflatedCharacterUnitCup_eq_of_cyclic_brauerRes_eq_zero
    (E : FiniteGaloisIntermediateField K Ω) [IsCyclic Gal(E.toIntermediateField/K)]
    (x : galoisBrauerGroup K Ω)
    (hx : (brauerRes K E.toIntermediateField Ω).hom x = 0) :
    ∃ (χ : Additive Gal(E.toIntermediateField/K) →+ QZ) (a : Additive Kˣ),
      inflatedCharacterUnitCup E.toIntermediateField χ a = x := by
  obtain ⟨y, hy⟩ := exists_brauerInflation_of_finite_brauerRes_eq_zero E x hx
  obtain ⟨χ, _, hχ⟩ := exists_faithful_relativeCharacterUnitCup_surjective K E.toIntermediateField
  obtain ⟨a, ha⟩ := hχ y
  exact ⟨χ, a, (congrArg (brauerInflation E.toIntermediateField).hom ha).trans hy⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_inflatedCharacterUnitCup_eq_of_cyclic_brauerRes_eq_zero
