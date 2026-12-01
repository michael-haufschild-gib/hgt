import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedPrimeCharacters
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Abel

/-! Locally constant additive characters with trivial inertia and
prescribed decomposition conditions form a module. At modulus one,
prime-exponent characters are exactly the open-kernel multiplicative
characters with trivial inertia. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

def XDual (N : ℕ) (H : Subgroup (G F Ω)) (R W : Type)
    [CommRing R] [AddCommGroup W] [Module R W] : Submodule R (H → W) where
  carrier := {φ | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    (∀ (A : ValuationSubring Ω) (u : H), u.val ∈ Ine (F := F) A → φ u = 0) ∧
    ∀ A : ValuationSubring Ω, A.valuation (N : Ω) < 1 → ∀ u : H, u.val ∈ Dec (F := F) A → φ u = 0}
  zero_mem' := ⟨IsLocallyConstant.const _, by simp, by simp, by simp⟩
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun x y => by simp only [Pi.add_apply, ha.2.1, hb.2.1]; abel,
    fun A u h => by simp only [Pi.add_apply, ha.2.2.1 A u h, hb.2.2.1 A u h, add_zero],
    fun A hA u h => by simp only [Pi.add_apply, ha.2.2.2 A hA u h, hb.2.2.2 A hA u h, add_zero]⟩
  smul_mem' c a ha := ⟨ha.1.comp (c • ·), fun x y => by simp [ha.2.1], fun A u h => by simp [ha.2.2.1 A u h],
    fun A hA u h => by simp [ha.2.2.2 A hA u h]⟩

def xDualOneEquivUnramifiedPrimeCharacters (l : ℕ) (H : Subgroup (G F Ω)) :
    XDual 1 H (ZMod l) (ZMod l) ≃ UnramifiedPrimeCharacters l H where
  toFun φ := by
    let χ : H →* Multiplicative (ZMod l) :=
      { toFun := fun x => Multiplicative.ofAdd (φ.val x)
        map_one' := by
          have h₁ := φ.2.2.1 (1 : H) 1
          rw [mul_one] at h₁
          have h₀ : φ.val 1 = (0 : ZMod l) := add_left_cancel (h₁.symm.trans (add_zero _).symm)
          exact congrArg (fun t : ZMod l => Multiplicative.ofAdd t) h₀
        map_mul' x y := congrArg Multiplicative.ofAdd (φ.2.2.1 x y) }
    exact ⟨χ, φ.2.1.isOpen_fiber 0, fun A u hu => congrArg Multiplicative.ofAdd (φ.2.2.2.1 A u hu)⟩
  invFun χ := by
    let φ (x : H) := Multiplicative.toAdd (χ.val x)
    have hLc : IsLocallyConstant φ := by
      rw [IsLocallyConstant.iff_isOpen_fiber_apply]
      intro a
      have he : φ ⁻¹' {φ a} = (fun x => a⁻¹ * x) ⁻¹' (χ.val.ker : Set H) := by
        ext x
        change (φ x = φ a) ↔ χ.val (a⁻¹ * x) = 1
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact Multiplicative.toAdd.injective.eq_iff.trans eq_comm
      rw [he]
      exact χ.2.1.preimage (continuous_const.mul continuous_id)
    refine ⟨φ, hLc, ?_, ?_, ?_⟩
    · intro x y
      exact congrArg Multiplicative.toAdd (map_mul χ.val x y)
    · intro A u hu
      exact congrArg Multiplicative.toAdd (χ.2.2 A u hu)
    · intro A hA
      simp only [Nat.cast_one, map_one, lt_irrefl] at hA
  left_inv _ := rfl
  right_inv _ := rfl

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.xDualOneEquivUnramifiedPrimeCharacters
