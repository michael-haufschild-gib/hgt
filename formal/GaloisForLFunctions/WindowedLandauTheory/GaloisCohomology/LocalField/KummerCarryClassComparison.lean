import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.KummerCyclicCarryIdentity
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteBrauerCocycleInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RelativeUnitCarryCocycles
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.LocallyConstantCochainDifferentialTwo
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyFunctoriality

/-! In unit cohomology a Kummer character cup is the negative of the inflated carry class. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField
open GaloisForLFunctions.HTGeometry.ABHN

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {n : ℕ} [NeZero n] (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E]

theorem brauerInflation_carry_add_kummer_eq_zero
    (χE : Additive Gal(E/K) →+ ZMod n) (a : Kˣ) (ζ y : Ωˣ)
    (hζ : (ζ : Ω) ^ n = 1) (hy : (y : Ω) ^ n = algebraMap K Ω (a : K))
    (κ : Gal(Ω/K) → ZMod n)
    (hκ : ∀ g : Gal(Ω/K), g (y : Ω) = (ζ : Ω) ^ (κ g).val * (y : Ω))
    (x : cocycles (galRootsOfUnity.{0} K Ω n) 2)
    (hx : ∀ s : Fin 2 → Gal(Ω/K),
      (((Additive.toMul (α := rootsOfUnity n Ω) (cochainOf _ (cocycleι _ 2 x) s) :
          rootsOfUnity n Ω) : Ωˣ) : Ω) =
        (ζ : Ω) ^ (κ (s 0) * χE (Additive.ofMul (AlgEquiv.restrictNormalHom E (s 1)))).val) :
    (brauerInflation E).hom ((H2π _).hom (carryUnitsCocycle χE a)) +
      (cohomologyMap (rootsOfUnityToUnits K Ω n) 2).hom (cohomologyπ _ 2 x) = 0 := by
  let A := galUnits.{0} K Ω
  let χ (g : Gal(Ω/K)) := χE (Additive.ofMul (AlgEquiv.restrictNormalHom E g))
  have hχ (g h : Gal(Ω/K)) : χ (g * h) = χ g + χ h := by
    simp only [χ, map_mul, ofMul_mul, map_add]
  obtain ⟨c, hc, hcv⟩ := exists_cocycle_brauerInflation E (carryUnitsCocycle χE a)
  let z := (HomologicalComplex.cyclesMap (cochainsMap (rootsOfUnityToUnits K Ω n)) 2).hom x
  let bFun (v : Fin 1 → Gal(Ω/K)) : A := Additive.ofMul (y ^ (χ (v 0)).val)
  have hb : IsLocallyConstant bFun :=
    (IsLocallyConstant.of_discrete (fun g : Gal(E/K) => Additive.ofMul
      (y ^ (χE (Additive.ofMul g)).val))).comp_continuous
      ((InfiniteGalois.restrictNormalHom_continuous E).comp (continuous_apply 0))
  let b := mkCochain A bFun hb
  have hsum : c + z = (cochainsComplex A).toCycles 1 2 b := by
    apply cocycleι_injective (A := A) (p := 2)
    apply cochainOf_injective (A := A)
    funext s
    rw [map_add, cochainOf_add, cochainOf_cocycleι_toCycles, ← cochainOf_d, cochainOf_d₁₂,
      cochainOf_mkCochain]
    apply (Additive.toMul (α := Ωˣ)).injective
    apply Units.ext
    have hcarry :
        ((Additive.toMul (α := Ωˣ) (cochainOf A (cocycleι A 2 c) s) : Ωˣ) : Ω) =
          (algebraMap K Ω (a : K)) ^ cyclicCarry n (χ (s 0)) (χ (s 1)) := by
      rw [hcv, unitsRestrictHom_hom_apply]
      change algebraMap E Ω ((Additive.toMul (α := Eˣ) (carryUnitsCocycle χE a _) : Eˣ) : E) = _
      rw [carryUnitsCocycle_apply, map_pow, ← IsScalarTower.algebraMap_apply]
    have hcup : ((Additive.toMul (α := Ωˣ) (cochainOf A (cocycleι A 2 z) s) : Ωˣ) : Ω) =
        (ζ : Ω) ^ (κ (s 0) * χ (s 1)).val := by
      dsimp only [z]
      rw [cochainOf_cocycleι_cyclesMap]
      exact hx s
    rw [Pi.add_apply]
    let u : Additive Ωˣ := cochainOf A (cocycleι A 2 c) s
    let v : Additive Ωˣ := cochainOf A (cocycleι A 2 z) s
    let yg : Ωˣ := galUnitsHom K Ω (s 0) (y ^ (χ (s 1)).val)
    let yh : Ωˣ := y ^ (χ (s 0 * s 1)).val
    let yz : Ωˣ := y ^ (χ (s 0)).val
    change ((u + v).toMul : Ω) =
      ((Additive.ofMul yg - Additive.ofMul yh + Additive.ofMul yz).toMul : Ω)
    rw [toMul_add, toMul_add, toMul_sub]
    simp only [toMul_ofMul, Units.val_mul, Units.val_div_eq_div_val]
    dsimp only [u, v, yg, yh, yz]
    rw [hcarry, hcup]
    simp only [coe_galUnitsHom_apply, Units.val_pow_eq_pow_val]
    rw [div_mul_eq_mul_div, eq_comm, div_eq_iff (pow_ne_zero _ y.ne_zero)]
    exact (kummer_cyclic_carry_identity hζ hy κ χ hκ hχ (s 0) (s 1)).trans
      (congrArg (fun w : Ω => w * (y : Ω) ^ (χ (s 0 * s 1)).val)
        (mul_comm ((ζ : Ω) ^ (κ (s 0) * χ (s 1)).val)
          ((algebraMap K Ω (a : K)) ^ cyclicCarry n (χ (s 0)) (χ (s 1)))))
  rw [hc, cohomologyMap_cohomologyπ, ← map_add, hsum]
  exact cohomologyπ_toCycles A 1 2 b

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInflation_carry_add_kummer_eq_zero
