import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryCocycle

/-! The power cochain of a Kummer root differs from its character cup by the cyclic carry. -/

namespace GroundTheory.ProfCoh

open GaloisForLFunctions.HTGeometry.ABHN

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {n : ℕ} [NeZero n] {ζ y : Ω} {a : K}

theorem kummer_cyclic_carry_identity
    (hζ : ζ ^ n = 1) (hy : y ^ n = algebraMap K Ω a)
    (κ χ : Gal(Ω/K) → ZMod n)
    (hκ : ∀ g : Gal(Ω/K), g y = ζ ^ (κ g).val * y)
    (hχ : ∀ g h : Gal(Ω/K), χ (g * h) = χ g + χ h)
    (g h : Gal(Ω/K)) :
    g (y ^ (χ h).val) * y ^ (χ g).val =
      ζ ^ (κ g * χ h).val * (algebraMap K Ω a) ^ cyclicCarry n (χ g) (χ h) * y ^ (χ (g * h)).val := by
  have hcarry : (χ h).val + (χ g).val =
      (χ (g * h)).val + n * cyclicCarry n (χ g) (χ h) := by
    rw [hχ, add_comm (χ h).val, add_comm (χ g + χ h).val]
    exact zmod_val_add_split (χ g) (χ h)
  calc
    g (y ^ (χ h).val) * y ^ (χ g).val =
        ζ ^ ((κ g).val * (χ h).val) * y ^ ((χ h).val + (χ g).val) := by
      rw [map_pow, hκ, mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    _ = ζ ^ (κ g * χ h).val * y ^ ((χ h).val + (χ g).val) := by
      rw [ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
    _ = _ := by
      rw [hcarry, pow_add y, pow_mul y, hy]
      ac_rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.kummer_cyclic_carry_identity
