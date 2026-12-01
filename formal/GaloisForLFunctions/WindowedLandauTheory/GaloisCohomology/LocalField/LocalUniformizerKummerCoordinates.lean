import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.KummerCarryClassComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalKummerCohomologyCoordinates
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedUniformizerCarryInvariant

/-! In Kummer coordinates the uniformizer cup has the negative of the Frobenius character value. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology IntermediateField GroundTheory.LocalField

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension K Ω] {n : ℕ} [NeZero n]
  (hn : (n : K) ≠ 0) (m : ℕ+)

theorem localKummerH2AddEquiv_uniformizer_cup
    (χ : Additive Gal(unramifiedLevel K Ω m/K) →+ ZMod n)
    (a : Kˣ) (ha : ord (a : K) = 1) (ζ y : Ωˣ)
    (hζ : (ζ : Ω) ^ n = 1) (hy : (y : Ω) ^ n = algebraMap K Ω (a : K))
    (κ : Gal(Ω/K) → ZMod n)
    (hκ : ∀ g : Gal(Ω/K), g (y : Ω) = (ζ : Ω) ^ (κ g).val * (y : Ω))
    (x : cocycles (galRootsOfUnity.{0} K Ω n) 2)
    (hx : ∀ s : Fin 2 → Gal(Ω/K),
      (((Additive.toMul (α := rootsOfUnity n Ω) (cochainOf _ (cocycleι _ 2 x) s) :
          rootsOfUnity n Ω) : Ωˣ) : Ω) =
        (ζ : Ω) ^ (κ (s 0) * χ (Additive.ofMul (AlgEquiv.restrictNormalHom (unramifiedLevel K Ω m) (s 1)))).val) :
    localKummerH2AddEquiv K Ω n hn (cohomologyπ _ 2 x) =
      -χ (Additive.ofMul (frobenius K (unramifiedLevel K Ω m) (unramifiedLevel_ramification K Ω m))) := by
  let E := unramifiedLevel K Ω m
  have h := congrArg (brauerInv K Ω)
    (brauerInflation_carry_add_kummer_eq_zero E χ a ζ y hζ hy κ hκ x hx)
  rw [map_add, map_zero, brauerInv_brauerInflation, unramifiedLevelInv_apply,
    unramifiedInv_uniformizer_carry K E _ χ a ha, ← zmodToQZ_localKummerH2AddEquiv K Ω n hn] at h
  apply QZ.zmodToQZ_injective n
  rw [map_neg]
  apply add_left_cancel (a := QZ.zmodToQZ n
    (χ (Additive.ofMul (frobenius K E (unramifiedLevel_ramification K Ω m)))))
  exact h.trans (add_neg_cancel _).symm

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.localKummerH2AddEquiv_uniformizer_cup
