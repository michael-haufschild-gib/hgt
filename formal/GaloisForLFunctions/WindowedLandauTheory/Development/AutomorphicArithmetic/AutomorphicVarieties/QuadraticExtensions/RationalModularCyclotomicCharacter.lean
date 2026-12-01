import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicFields
import GaloisForLFunctions.WindowedLandauTheory.ConjugateSelfDual.Statement
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The cyclotomic character modulo a conductor describes the
absolute subgroup corresponding to an abelian fixed field. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]

theorem card_roots (m : ℕ) [NeZero m] : Nat.card (rootsOfUnity m Ω) = m := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap ℚ Ω).injective).mp inferInstance
  haveI : NeZero (m : Ω) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  exact hζ.card_rootsOfUnity

def galChar (m : ℕ) [NeZero m] : G ℚ Ω →* (ZMod m)ˣ where
  toFun g := modularCyclotomicCharacter Ω (card_roots Ω m) g.toRingEquiv
  map_one' := map_one (modularCyclotomicCharacter Ω (card_roots Ω m))
  map_mul' g h := map_mul (modularCyclotomicCharacter Ω (card_roots Ω m)) g.toRingEquiv h.toRingEquiv

variable {Ω} in
theorem galChar_spec (m : ℕ) [NeZero m] (g : G ℚ Ω) (ζ : Ω) (hζ : ζ ^ m = 1) : g ζ = ζ ^ (galChar Ω m g : ZMod m).val := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hζ
    exact zero_ne_one hζ
  have hmem : Units.mk0 ζ hζ0 ∈ rootsOfUnity m Ω := by
    rw [mem_rootsOfUnity]
    ext
    simpa using hζ
  exact modularCyclotomicCharacter.spec Ω (card_roots Ω m) g.toRingEquiv hmem

theorem galChar_eq_of_primitiveRoot (m : ℕ) [NeZero m]
    (g : G ℚ Ω) (ζ : Ω) (hζ : IsPrimitiveRoot ζ m) (a : ℕ) (ha : g ζ = ζ ^ a) :
    (galChar Ω m g : ZMod m) = a := by
  have e := galChar_spec m g ζ hζ.pow_eq_one
  rw [ha, (hζ.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at e
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  rw [ZMod.natCast_zmod_val] at hcast
  exact hcast.symm

def abU (A : AbF) : Subgroup (G ℚ Ω) :=
  letI : NeZero A.m := ⟨A.pos.ne'⟩
  A.H.comap (galChar Ω A.m)

instance (A : AbF) : (abU Ω A).Normal := by unfold abU; infer_instance

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.galChar_spec
