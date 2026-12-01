import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.Global

/-! The subgroup of a Galois group fixing the image of a chosen
embedded field. -/

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

variable (k E Ω : Type) [Field k] [Field E] [Field Ω] [Algebra k Ω] [Algebra E Ω]

def galOf : Subgroup (G k Ω) where
  carrier := {σ | ∀ x : E, σ (algebraMap E Ω x) = algebraMap E Ω x}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := by rw [AlgEquiv.mul_apply, hb, ha]
  inv_mem' {a} ha x := a.symm_apply_eq.2 (ha x).symm

theorem mem_galOf {σ : G k Ω} : σ ∈ galOf k E Ω ↔ ∀ x : E, σ (algebraMap E Ω x) = algebraMap E Ω x := Iff.rfl

end UpperTheory.V.Two
