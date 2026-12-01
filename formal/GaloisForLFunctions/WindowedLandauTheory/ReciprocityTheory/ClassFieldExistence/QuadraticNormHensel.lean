import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.FiniteCompletionTraceReduction
import GaloisForLFunctions.HTGeometry.ABHN.NumberFieldFiniteLocalField
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A quadratic norm equation on principal units is a Hensel equation
when the chosen direction has unit trace and unit norm. -/

noncomputable section

open Polynomial

namespace GlobalTheory.Reciprocity

theorem exists_quadratic_hensel_root {R : Type*} [CommRing R] [HenselianLocalRing R]
    (a b : Rˣ) (u : R) (hu : 1 - u ∈ IsLocalRing.maximalIdeal R) :
    ∃ t ∈ IsLocalRing.maximalIdeal R, 1 + (b : R) * t + (a : R) * t ^ 2 = u := by
  let q : R[X] := C ((a⁻¹ * b : Rˣ) : R) * X + C ((↑a⁻¹ : R) * (1 - u))
  let p : R[X] := X ^ 2 + q
  have hp : p.Monic := by
    refine monic_X_pow_add ?_
    have hq : q.degree ≤ 1 := by
      dsimp only [q]
      refine (degree_add_le _ _).trans ?_
      apply max_le
      · apply (degree_mul_le _ _).trans
        rw [degree_X]
        have hC : (C ((a⁻¹ * b : Rˣ) : R)).degree ≤ 0 := degree_C_le
        simpa only [zero_add, add_comm] using add_le_add_right hC (1 : WithBot ℕ)
      · exact degree_C_le.trans (by norm_num)
    exact hq.trans_lt (by norm_num)
  have h0 : p.eval 0 ∈ IsLocalRing.maximalIdeal R := by
    simpa [p, q] using Ideal.mul_mem_left (IsLocalRing.maximalIdeal R) (↑a⁻¹ : R) hu
  have hder : IsUnit (p.derivative.eval 0) := by
    simpa [p, q, derivative_pow] using (a⁻¹ * b).isUnit
  obtain ⟨t, ht, ht0⟩ := HenselianLocalRing.is_henselian p hp 0 h0 hder
  refine ⟨t, by simpa using ht0, ?_⟩
  have he : t ^ 2 + (↑a⁻¹ : R) * (b : R) * t + (↑a⁻¹ : R) * (1 - u) = 0 := by
    simpa [IsRoot, p, q, add_assoc] using ht
  have he' := congrArg ((a : R) * ·) he
  rw [mul_zero, mul_add, mul_add, ← mul_assoc (a : R) (↑a⁻¹ : R) (1 - u),
    Units.mul_inv, one_mul, ← mul_assoc (a : R) ((↑a⁻¹ : R) * (b : R)) t,
    ← mul_assoc (a : R) (↑a⁻¹ : R) (b : R), Units.mul_inv, one_mul] at he'
  linear_combination he'

theorem norm_one_add_algebraMap_mul_quadratic
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (h : Module.finrank K L = 2) (a : K) (b : L) :
    Algebra.norm K (1 + algebraMap K L a * b) =
      1 + Algebra.trace K L b * a + Algebra.norm K b * a ^ 2 := by
  classical
  letI : Fintype Gal(L/K) := Fintype.ofFinite _
  have hcard : Fintype.card Gal(L/K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h]
  obtain ⟨σ, hσ, -⟩ := (Nat.card_eq_two_iff' (1 : Gal(L/K))).mp
    (by rw [Nat.card_eq_fintype_card, hcard])
  have huniv (T : Fintype Gal(L/K)) : @Finset.univ _ T = {1, σ} := by
    letI := T
    apply (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_pair hσ.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h]
  have hprod (T : Fintype Gal(L/K)) (f : Gal(L/K) → L) :
      (∏ g ∈ @Finset.univ _ T, f g) = f 1 * f σ := by rw [huniv, Finset.prod_pair hσ.symm]
  have hsum (T : Fintype Gal(L/K)) (f : Gal(L/K) → L) :
      (∑ g ∈ @Finset.univ _ T, f g) = f 1 + f σ := by rw [huniv, Finset.sum_pair hσ.symm]
  apply (algebraMap K L).injective
  rw [Algebra.norm_eq_prod_automorphisms, map_add, map_add, map_one, map_mul, map_mul, map_pow,
    trace_eq_sum_automorphisms, Algebra.norm_eq_prod_automorphisms]
  simp only [hprod, hsum, AlgEquiv.one_apply, map_add, map_one, map_mul, AlgEquiv.commutes]
  ring

end GlobalTheory.Reciprocity
