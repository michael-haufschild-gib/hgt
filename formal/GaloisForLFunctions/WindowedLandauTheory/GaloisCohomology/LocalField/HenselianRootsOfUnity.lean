import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic

/-! Hensel lifting of prime-to-characteristic roots of unity in a finite residue field. -/

open Polynomial

namespace GlobalTheory.CompanionTheory.LocalField

section ResidueRoots

variable (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]

/-- A residue root of unity of invertible order lifts to a root of the same equation. -/
theorem exists_pow_eq_one_residue_eq {m : ℕ} (hm : (m : IsLocalRing.ResidueField R) ≠ 0)
    {a : IsLocalRing.ResidueField R} (ha : a ^ m = 1) :
    ∃ x : R, x ^ m = 1 ∧ IsLocalRing.residue R x = a := by
  obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective a
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmon : (X ^ m - C (1 : R)).Monic := monic_X_pow_sub_C 1 hm0
  have hev : (X ^ m - C (1 : R)).eval a₀ ∈ IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [ha]
  have hder : IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)
      ((X ^ m - C (1 : R)).derivative.eval a₀)) := by
    have ha0 : IsLocalRing.residue R a₀ ≠ 0 := by
      rintro h
      rw [h, zero_pow hm0] at ha
      exact zero_ne_one ha
    change IsUnit (IsLocalRing.residue R _)
    rw [isUnit_iff_ne_zero]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_pow,
      eval_X, eval_natCast, map_mul, map_pow, map_natCast]
    exact mul_ne_zero hm (pow_ne_zero _ ha0)
  obtain ⟨x, hx, hxa⟩ := HenselianRing.is_henselian _ hmon a₀ hev hder
  refine ⟨x, ?_, ?_⟩
  · simpa [sub_eq_zero] using hx
  · rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact hxa

/-- The generator of the residue field's unit group lifts to a primitive root in the ring. -/
theorem exists_primitiveRoot_of_finite_residue [Finite (IsLocalRing.ResidueField R)] :
    ∃ ζ : R, IsPrimitiveRoot ζ (Nat.card (IsLocalRing.ResidueField R) - 1) := by
  let k := IsLocalRing.ResidueField R
  letI : Fintype k := Fintype.ofFinite k
  have hq : 1 ≤ Nat.card k := (Finite.one_lt_card (α := k)).le
  have hz : (Nat.card k : k) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero k
  have hne : ((Nat.card k - 1 : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_sub hq, hz, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hpg : IsPrimitiveRoot (g : k) (Nat.card k - 1) := by
    rw [← Nat.card_units, ← orderOf_eq_card_of_forall_mem_zpowers hg, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨x, hx, hxg⟩ := exists_pow_eq_one_residue_eq R hne hpg.pow_eq_one
  refine ⟨x, hx, fun l hl => hpg.dvd_of_pow_eq_one l ?_⟩
  rw [← hxg, ← map_pow, hl, map_one]

end ResidueRoots

end GlobalTheory.CompanionTheory.LocalField

#print axioms GlobalTheory.CompanionTheory.LocalField.exists_primitiveRoot_of_finite_residue
