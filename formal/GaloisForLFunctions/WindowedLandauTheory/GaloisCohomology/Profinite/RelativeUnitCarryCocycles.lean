import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryCocycle
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.UnitCohomologyScalarComparison

/-! A base unit times a cyclic carry defines a degree-two relative unit cocycle. -/

namespace GroundTheory.ProfCoh

open CategoryTheory groupCohomology GaloisForLFunctions.HTGeometry.ABHN

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]

def carryUnitsCocycle (χ : Additive Gal(L/K) →+ ZMod n) (a : Kˣ) :
    cocycles₂ (galUnits.{0} K L) := by
  let u := Additive.ofMul (Units.map (algebraMap K L : K →* L) a)
  refine ⟨fun p => cyclicCarry n (χ (Additive.ofMul p.1)) (χ (Additive.ofMul p.2)) • u, ?_⟩
  rw [mem_cocycles₂_iff]
  intro g h j
  have hfix : (galUnits.{0} K L).ρ g u = u := by
    apply Additive.toMul.injective
    apply Units.ext
    exact g.commutes (a : K)
  simp only [map_nsmul, hfix, ← add_nsmul, ofMul_mul, map_add]
  exact congrArg (· • u) (cyclicCarry_cocycle n (χ (Additive.ofMul g))
    (χ (Additive.ofMul h)) (χ (Additive.ofMul j))).symm

theorem carryUnitsCocycle_apply (χ : Additive Gal(L/K) →+ ZMod n) (a : Kˣ) (g h : Gal(L/K)) :
    ((Additive.toMul (carryUnitsCocycle χ a (g, h)) : Lˣ) : L) =
      (algebraMap K L (a : K)) ^ cyclicCarry n (χ (Additive.ofMul g)) (χ (Additive.ofMul h)) :=
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.carryUnitsCocycle
