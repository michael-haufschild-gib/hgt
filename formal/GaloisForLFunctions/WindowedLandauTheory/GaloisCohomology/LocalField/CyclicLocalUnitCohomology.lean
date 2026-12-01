import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalCyclicNormIndex
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.UnitCohomologyScalarComparison
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2NormQuotient

/-! The cyclic norm quotient gives the order of relative second cohomology. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField GaloisForLFunctions.HTGeometry.ABHN

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic Gal(L/K)]

private def galUnitsZIso : galUnitsZ K L ≅ Rep.ofAlgebraAutOnUnits K L where
  hom := Rep.ofHom ⟨LinearMap.id, fun σ => by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    rfl⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun σ => by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    rfl⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext rfl)
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext rfl)

private noncomputable def normQuotientEquiv :
    (Additive Kˣ ⧸ cyclicGaloisH2BaseNormImage K L) ≃ (Kˣ ⧸ (normUnits K L).range) :=
  Quotient.congr Additive.toMul (fun x y => by
    rw [QuotientAddGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    rfl)

theorem natCard_groupCohomology_two_galUnitsZ_of_isCyclic :
    Nat.card (groupCohomology (galUnitsZ K L) 2) = Module.finrank K L := by
  let e := (groupCohomology.functor ℤ Gal(L/K) 2).mapIso (galUnitsZIso K L)
  calc
    Nat.card (groupCohomology (galUnitsZ K L) 2) = Nat.card (cyclicGaloisH2 K L) :=
      Nat.card_congr e.toLinearEquiv.toEquiv
    _ = Nat.card (Additive Kˣ ⧸ cyclicGaloisH2BaseNormImage K L) :=
      Nat.card_congr (cyclicGaloisH2BaseNormQuotientEquiv K L).symm.toEquiv
    _ = Nat.card (Kˣ ⧸ (normUnits K L).range) := Nat.card_congr (normQuotientEquiv K L)
    _ = Module.finrank K L := natCard_units_quotient_range_normUnits

theorem natCard_groupCohomology_two_galUnits_of_isCyclic :
    Nat.card (groupCohomology (galUnits K L) 2) = Module.finrank K L :=
  (Nat.card_congr (h2GalUnitsAddEquiv K L).toEquiv).trans
    (natCard_groupCohomology_two_galUnitsZ_of_isCyclic K L)

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_of_isCyclic
