import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.FerreroWashingtonIndex.InvolutionTorsionIndex
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-! The number of prime-exponent characters equals the index of the
power subgroup. -/

open UpperTheory.V.FW

private theorem card_dual (K A : Type) [Field K] [AddCommGroup A] [Module K A] [Finite A] :
    Nat.card (Module.Dual K A) = Nat.card A := by
  exact Nat.card_congr (LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq).toEquiv

private theorem card_addHom_mod (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A] [Finite A]
    [Module (ZMod l) A] : Nat.card (A →+ ZMod l) = Nat.card A := by
  rw [← card_dual (ZMod l) A]
  exact Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv l).toEquiv

private theorem card_addHom_zmod (l : ℕ) [Fact l.Prime] (A : Type) [AddCommGroup A] [Finite A]
    (h : ∀ x : A, l • x = 0) : Nat.card (A →+ ZMod l) = Nat.card A :=
  @card_addHom_mod l _ A _ _ (AddCommGroup.zmodModule h)

theorem UpperTheory.V.FW.card_prime_dual_eq_powerIndex
    (C : Type) [CommGroup C] [Finite C] (l : ℕ) [Fact l.Prime] :
    Nat.card (C →* Multiplicative (ZMod l)) = (powR C l).index := by
  set N := powR C l
  have hle : ∀ f : C →* Multiplicative (ZMod l), N ≤ f.ker := by
    rintro f _ ⟨c, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  have e : (C ⧸ N →* Multiplicative (ZMod l)) ≃ (C →* Multiplicative (ZMod l)) :=
    { toFun := fun g => g.comp (QuotientGroup.mk' N)
      invFun := fun f => QuotientGroup.lift N f (hle f)
      left_inv := fun g => by
        apply QuotientGroup.monoidHom_ext
        ext
        rfl
      right_inv := fun f => by
        ext
        rfl }
  rw [← Nat.card_congr e, Nat.card_congr MonoidHom.toAdditiveLeft]
  have ht : ∀ x : Additive (C ⧸ N), l • x = 0 := by
    intro x
    obtain ⟨c, hc⟩ := QuotientGroup.mk'_surjective N (Additive.toMul x)
    apply Additive.toMul.injective
    rw [toMul_nsmul, ← hc, toMul_zero, QuotientGroup.mk'_apply, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]
    exact ⟨c, rfl⟩
  rw [card_addHom_zmod l (Additive (C ⧸ N)) ht]
  rfl

#print axioms UpperTheory.V.FW.card_prime_dual_eq_powerIndex
