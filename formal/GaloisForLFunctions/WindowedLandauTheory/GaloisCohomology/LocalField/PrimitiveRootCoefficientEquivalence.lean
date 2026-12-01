import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteGaloisModules
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! A primitive root identifies cyclotomic residue coefficients with roots of unity, equivariantly. -/

noncomputable section

namespace GlobalTheory.CompanionTheory.KummerCup

open CategoryTheory GroundTheory.ProfCoh Representation ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

def muEquiv {Ω : Type} [Field Ω] {n : ℕ} [NeZero n] (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃+ Additive (rootsOfUnity n Ω) :=
  hζ.zmodEquivZPowers.trans (MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive

theorem muEquiv_apply {Ω : Type} [Field Ω] {n : ℕ} [NeZero n] (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ n) (m : ZMod n) :
    ((Additive.toMul (muEquiv ζ hζ m) : rootsOfUnity n Ω) : Ωˣ) = ζ ^ m.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val m]
  rw [muEquiv, AddEquiv.trans_apply, hζ.zmodEquivZPowers_apply_coe_nat]
  rfl

theorem mu_equivariant (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (n : ℕ) [NeZero n]
    (c : Gal(Ω/K) →* (ZMod n)ˣ) (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ n)
    (hc : ∀ g : Gal(Ω/K), g (ζ : Ω) = (ζ : Ω) ^ ((c g : (ZMod n)ˣ) : ZMod n).val)
    (g : Gal(Ω/K)) (m : ZMod n) : muEquiv ζ hζ (charRep c g m) =
      (galRootsOfUnity.{0} K Ω n).ρ g (muEquiv ζ hζ m) := by
  rw [galRootsOfUnity_ρ_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change (((Additive.toMul (muEquiv ζ hζ (charRep c g m)) : rootsOfUnity n Ω) : Ωˣ) : Ω) =
    g (((Additive.toMul (muEquiv ζ hζ m) : rootsOfUnity n Ω) : Ωˣ) : Ω)
  rw [muEquiv_apply, muEquiv_apply, charRep_apply, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    map_pow, hc, ← pow_mul, ZMod.val_mul]
  have h1 : (ζ : Ω) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]
  rw [← pow_eq_pow_mod _ h1]

theorem cyc_apply (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero Ω] (l : ℕ)
    [Fact l.Prime] (r : ℕ) (ζ : Ω) (hζ : ζ ^ (l ^ r) = 1) (σ : G F Ω) :
    σ ζ = ζ ^ ((cycMod F Ω l r σ : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)).val := by
  haveI : ∀ i, NeZero (l ^ i) := fun i => ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  haveI : ∀ i, HasEnoughRootsOfUnity Ω (l ^ i) := fun i => inferInstance
  exact cyclotomicCharacter.spec (L := Ω) l (σ : Ω ≃+* Ω) ζ hζ

end GlobalTheory.CompanionTheory.KummerCup

end

#print axioms GlobalTheory.CompanionTheory.KummerCup.mu_equivariant
