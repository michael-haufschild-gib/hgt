import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedCohomologyChangeOfBase
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUnramifiedLevelTower
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalClosureSubextensionTopology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.GaloisBrauerInflationInjective

/-! Frobenius invariants agree on unramified levels representing the same absolute class. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField ValuativeRel

private instance valuativeExtension_self (F : Type*) [Field F] [ValuativeRel F] :
    ValuativeExtension F F := ⟨fun _ _ => Iff.rfl⟩

section Self

variable (K M : Type) [Field K] [Field M] [Algebra K M]

theorem unitsRes_self (n : ℕ) : unitsRes K K M n = 𝟙 _ := by
  rw [unitsRes, ← groupCohomology.map_id]
  exact groupCohomology.map_congr (by ext; rfl) rfl n

end Self

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

instance isUnramified_unramifiedLevel (n : ℕ+) : IsUnramified F (unramifiedLevel F Ω n) :=
  ⟨IsUnramifiedSubextension.ramificationIndex_eq_one (isUnramifiedSubextension_unramifiedLevel F Ω n)⟩

theorem unramifiedLevel_ramification (n : ℕ+) :
    ramificationIndex F (unramifiedLevel F Ω n) = 1 :=
  IsUnramified.ramificationIndex_eq_one

noncomputable def unramifiedLevelInv (n : ℕ+) :
    groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2 →+ QZ :=
  (unramifiedInv F (unramifiedLevel F Ω n) (unramifiedLevel_ramification F Ω n)).comp
    (h2GalUnitsAddEquiv F (unramifiedLevel F Ω n)).toAddMonoidHom

theorem unramifiedLevelInv_apply (n : ℕ+) (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    unramifiedLevelInv F Ω n y =
      unramifiedInv F (unramifiedLevel F Ω n) (unramifiedLevel_ramification F Ω n) (h2GalUnitsAddEquiv F (unramifiedLevel F Ω n) y) :=
  rfl

theorem unramifiedLevelInv_unitsInflationOfLE {m n : ℕ+} (h : (m : ℕ) ∣ n)
    (y : groupCohomology (galUnits F (unramifiedLevel F Ω m)) 2) :
    unramifiedLevelInv F Ω n ((unitsInflationOfLE (unramifiedLevel_le F Ω h) 2).hom y) =
      unramifiedLevelInv F Ω m y := by
  let _ : Algebra (unramifiedLevel F Ω m) (unramifiedLevel F Ω n) :=
    (IntermediateField.inclusion (unramifiedLevel_le F Ω h)).toRingHom.toAlgebra
  have : IsScalarTower F (unramifiedLevel F Ω m) (unramifiedLevel F Ω n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : ValuativeExtension (unramifiedLevel F Ω m) (unramifiedLevel F Ω n) :=
    IntermediateField.valuativeExtension_inclusion _
  have key : unitsInflationOfLE (unramifiedLevel_le F Ω h) 2 =
      unitsInfl F (unramifiedLevel F Ω m) (unramifiedLevel F Ω n) 2 ≫
        unitsRes F F (unramifiedLevel F Ω n) 2 := by
    rw [unitsRes_self, Category.comp_id]
    rfl
  rw [unramifiedLevelInv_apply, unramifiedLevelInv_apply, key,
    h2GalUnitsAddEquiv_unitsRes_unitsInfl, unramifiedInv_unitsResH2, Module.finrank_self, one_smul]

theorem unramifiedLevelInv_eq_of_brauerInflation_eq {m n : ℕ+}
    {y : groupCohomology (galUnits F (unramifiedLevel F Ω m)) 2}
    {z : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2}
    (h : (brauerInflation (unramifiedLevel F Ω m)).hom y =
      (brauerInflation (unramifiedLevel F Ω n)).hom z) :
    unramifiedLevelInv F Ω m y = unramifiedLevelInv F Ω n z := by
  have hm : ((m : ℕ)) ∣ ((m * n : ℕ+) : ℕ) := ⟨n, by simp⟩
  have hn : ((n : ℕ)) ∣ ((m * n : ℕ+) : ℕ) := ⟨m, by simp [mul_comm]⟩
  have hinj := brauerInflation_injective (L := Ω) (unramifiedLevel F Ω (m * n))
  have heq : (unitsInflationOfLE (unramifiedLevel_le F Ω hm) 2).hom y =
      (unitsInflationOfLE (unramifiedLevel_le F Ω hn) 2).hom z := by
    apply hinj
    have e1 := congrArg (fun φ => φ.hom y)
      (unitsInflationOfLE_comp_unitsInflation (L := Ω) (unramifiedLevel_le F Ω hm) 2)
    have e2 := congrArg (fun φ => φ.hom z)
      (unitsInflationOfLE_comp_unitsInflation (L := Ω) (unramifiedLevel_le F Ω hn) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
    rw [e1, e2]
    exact h
  rw [← unramifiedLevelInv_unitsInflationOfLE F Ω hm y, heq,
    unramifiedLevelInv_unitsInflationOfLE F Ω hn z]

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.unramifiedLevelInv_eq_of_brauerInflation_eq
