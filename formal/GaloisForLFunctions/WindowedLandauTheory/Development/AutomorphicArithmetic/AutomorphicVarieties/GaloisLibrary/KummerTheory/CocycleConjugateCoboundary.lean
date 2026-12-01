import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.SeparatedDvrSecondCohomologyMem
import Mathlib.Tactic.Abel

/-! A cocycle which is a coboundary on a subgroup remains a
coboundary on its conjugate, with the conjugated coefficient
corrected by the cocycle value at the conjugating element. -/

namespace ReciprocityTheory.Gal

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

theorem cocycle_conj_eq_coboundary (ρ : Representation R G M)
    (f : G → M) (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (g x : G) (m : M) (hx : f x = ρ x m - m) :
    f (g * x * g⁻¹) = ρ (g * x * g⁻¹) (ρ g m - f g) - (ρ g m - f g) := by
  let y := g * x * g⁻¹
  have hxy : y * g = g * x := by simp [y, mul_assoc]
  have hy := hf y g
  rw [hxy] at hy
  have hmul : ρ y (ρ g m) = ρ (g * x) m := by
    rw [← Module.End.mul_apply, ← map_mul, hxy]
  calc
    f y = f (g * x) - ρ y (f g) := eq_sub_of_add_eq hy.symm
    _ = ρ y (ρ g m - f g) - (ρ g m - f g) := by
      rw [hf g x, hx, map_sub, map_sub, hmul, ← Module.End.mul_apply, ← map_mul]
      abel

end ReciprocityTheory.Gal

#print axioms ReciprocityTheory.Gal.cocycle_conj_eq_coboundary
