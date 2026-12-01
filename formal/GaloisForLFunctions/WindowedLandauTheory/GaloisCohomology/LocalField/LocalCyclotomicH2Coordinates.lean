import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.PrimitiveRootCoefficientEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalUniformizerKummerCoordinates
import Mathlib.Algebra.Module.ZMod

/-! Cyclotomic cohomology has Kummer coordinates, and a surjective unramified character gives a generator by cupping with a uniformizer. -/

namespace GlobalTheory.CompanionTheory.KummerCup

open CategoryTheory GroundTheory.ProfCoh GroundTheory.LocalField Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [hvt : IsValuativeTopology Ω] [hve : ValuativeExtension K Ω] (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
  (c : Gal(Ω/K) →* (ZMod n)ˣ) (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ n)
  (hc : ∀ g : Gal(Ω/K), g (ζ : Ω) = (ζ : Ω) ^ ((c g : (ZMod n)ˣ) : ZMod n).val)

include hc in
theorem exists_localCyclotomicH2Coordinates :
    ∃ T : H2 (charRep c) ≃ₗ[ZMod n] ZMod n,
      (∀ z : Z2 (charRep c), ∃ x : cocycles (galRootsOfUnity.{0} K Ω n) 2,
        ∀ s : Fin 2 → Gal(Ω/K), cochainOf _ (cocycleι _ 2 x) s = muEquiv ζ hζ (z.1 (s 0, s 1))) ∧
      ∀ z : Z2 (charRep c), ∀ x : cocycles (galRootsOfUnity.{0} K Ω n) 2,
        (∀ s : Fin 2 → Gal(Ω/K), cochainOf _ (cocycleι _ 2 x) s = muEquiv ζ hζ (z.1 (s 0, s 1))) →
        T (Submodule.Quotient.mk z) = localKummerH2AddEquiv K Ω n hn (cohomologyπ _ 2 x) := by
  obtain ⟨e, hex, he⟩ := _root_.CompanionTheory.LocalTateOrthogonality.Gcoh.gc2
    Gal(Ω/K) (ZMod n) (ZMod n) (charRep c) (galRootsOfUnity.{0} K Ω n)
    (muEquiv ζ hζ) (mu_equivariant K Ω n c ζ hζ hc)
  let e' := e.trans (localKummerH2AddEquiv K Ω n hn)
  refine ⟨LinearEquiv.ofBijective (e'.toAddMonoidHom.toZModLinearMap n) e'.bijective, hex, ?_⟩
  intro z x hx
  change localKummerH2AddEquiv K Ω n hn (e (Submodule.Quotient.mk z)) = _
  rw [he z x hx]

include hvt hve hn hζ hc in
theorem localCyclotomicH2_uniformizer_spans (m : ℕ+)
    (χ : Additive Gal(unramifiedLevel K Ω m/K) →+ ZMod n) (hχ : Function.Surjective χ)
    (a : Kˣ) (ha : ord (a : K) = 1) (y : Ωˣ) (hy : (y : Ω) ^ n = algebraMap K Ω (a : K))
    (κ : Gal(Ω/K) → ZMod n)
    (hκ : ∀ g : Gal(Ω/K), g (y : Ω) = (ζ : Ω) ^ (κ g).val * (y : Ω))
    (z : Z2 (charRep c))
    (hz : ∀ g h, z.1 (g, h) = κ g *
      χ (Additive.ofMul (AlgEquiv.restrictNormalHom (unramifiedLevel K Ω m) h))) :
    Submodule.span (ZMod n) {(Submodule.Quotient.mk z : H2 (charRep c))} = ⊤ := by
  obtain ⟨T, hex, hT⟩ := exists_localCyclotomicH2Coordinates K Ω n hn c ζ hζ hc
  obtain ⟨x, hx⟩ := hex z
  let E := unramifiedLevel K Ω m
  let σ := frobenius K E (unramifiedLevel_ramification K Ω m)
  have hζn : (ζ : Ω) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]
  have he : T (Submodule.Quotient.mk z) = -χ (Additive.ofMul σ) := by
    rw [hT z x hx]
    refine localKummerH2AddEquiv_uniformizer_cup K Ω hn m χ a ha ζ y hζn hy κ hκ x fun s => ?_
    rw [hx, muEquiv_apply, hz, Units.val_pow_eq_pow_val]
  obtain ⟨g, hg⟩ := hχ 1
  have hgσ : g.toMul ∈ Subgroup.zpowers σ := by
    change g.toMul ∈ Subgroup.zpowers (frobenius K E (unramifiedLevel_ramification K Ω m))
    rw [zpowers_frobenius]
    trivial
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 hgσ
  have hgb : g = b • Additive.ofMul σ := by rw [← ofMul_zpow, hb, ofMul_toMul]
  rw [hgb, map_zsmul, zsmul_eq_mul] at hg
  have hnorm : -(b : ZMod n) * T (Submodule.Quotient.mk z) = 1 := by
    rw [he, neg_mul_neg]
    exact hg
  rw [Submodule.eq_top_iff']
  intro w
  have hw : w = (T w * -(b : ZMod n)) • (Submodule.Quotient.mk z : H2 (charRep c)) := by
    apply T.injective
    rw [map_smul, smul_eq_mul, mul_assoc, hnorm, mul_one]
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end GlobalTheory.CompanionTheory.KummerCup

#print axioms GlobalTheory.CompanionTheory.KummerCup.localCyclotomicH2_uniformizer_spans
