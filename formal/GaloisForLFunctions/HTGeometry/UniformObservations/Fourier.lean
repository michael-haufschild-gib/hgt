import GaloisForLFunctions.HTGeometry.UniformObservations.SymmetricOperators
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Fourier duality of the observation algebra

The transform reads the normalized trace on the sector of the least
identification of two points. It exchanges intermediate-point summation
with pointwise multiplication. Its square is the cardinality times the
identity on invariant kernels. No cyclic coordinate or character is chosen.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X]

/-- Normalized sector traces as a kernel on the original point pairs. -/
def transform (T : Table X) (M : Matrix X X ℂ) : Matrix X X ℂ :=
  Matrix.of fun x y =>
    let P := sector T (loss T x y)
    (M * P).trace / P.trace

theorem transform_smul (T : Table X) (c : ℂ) (M : Matrix X X ℂ) :
    transform T (c • M) = c • transform T M := by
  ext x y
  simp only [transform, Matrix.of_apply, Matrix.smul_mul, trace_smul, Matrix.smul_apply,
    smul_eq_mul, mul_div_assoc]

theorem transform_sum {I : Type*} (T : Table X) (s : Finset I) (f : I → Matrix X X ℂ) :
    transform T (∑ i ∈ s, f i) = ∑ i ∈ s, transform T (f i) := by
  ext x y
  simp only [transform, Matrix.of_apply, Matrix.sum_apply, trace_sum, div_eq_mul_inv,
    Finset.sum_mul]

variable [Nonempty X] {T : Table X} {i : ℕ} {M N : Matrix X X ℂ}

private theorem trace_ne (T : Table X) (hi : i ∣ Fintype.card X) :
    (sector T i).trace ≠ 0 := by
  rw [sector_trace T hi]
  exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr
    (Nat.pos_of_dvd_of_pos hi Fintype.card_pos)).ne'

theorem Optimal.transform_spectral (h : Optimal T) (w : ℕ → ℂ) (x y : X) :
    transform T (spectral T w) x y = w (loss T x y) := by
  have hd := h.loss_dvd x y
  simp only [transform, Matrix.of_apply, h.spectral_sector w hd, trace_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ (trace_ne T hd)]

theorem Optimal.transform_invariant (h : Optimal T) (M : Matrix X X ℂ) :
    Invariant (readings T) (transform T M) := by
  intro e he x y
  simp only [transform, Matrix.of_apply, h.preserve_loss he]

/-- Entrywise image of a projection onto a visible space. -/
theorem Optimal.transform_visible (h : Optimal T) (hi : i ∣ Fintype.card X) :
    transform T (visible T i) = incidence T i := by
  ext x y
  have hd := h.loss_dvd x y
  simp only [transform, Matrix.of_apply, h.visible_sector hi hd, incidence, h.rel_iff hi]
  by_cases p : loss T x y ∣ i
  · rw [if_pos p, if_pos p, div_self (trace_ne T hd)]
  · rw [if_neg p, if_neg p, trace_zero, zero_div]

theorem Optimal.transform_incidence (h : Optimal T) (hi : i ∣ Fintype.card X) :
    transform T (incidence T i) = (Fintype.card X : ℂ) • visible T i := by
  let n := Fintype.card X
  have hi0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (h.uniform hi).pos.ne'
  have d := Nat.div_dvd_of_dvd hi
  have hd0 : ((n/i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (h.uniform d).pos.ne'
  have eq : incidence T i = (i : ℂ) • visible T (n / i) := by
    rw [visible, Nat.div_div_self hi Fintype.card_ne_zero, average, smul_smul,
      mul_inv_cancel₀ hi0, one_smul]
  rw [eq, transform_smul, h.transform_visible d, visible, average, smul_smul]
  have coef : (n : ℂ) * ((n / i : ℕ) : ℂ)⁻¹ = i := by
    rw [mul_inv_eq_iff_eq_mul₀ hd0, ← Nat.cast_mul, Nat.mul_div_cancel' hi]
  exact (congrArg (· • incidence T (n / i)) coef).symm

theorem Optimal.transform_twice (h : Optimal T) (m : Invariant (readings T) M) :
    transform T (transform T M) = (Fintype.card X : ℂ) • M := by
  obtain ⟨b, rfl⟩ := h.averages_span m
  rw [transform_sum, transform_sum, Finset.smul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he := (Nat.mem_divisors.mp hd).1
  rw [transform_smul, h.transform_visible he, transform_smul, h.transform_incidence he,
    smul_comm]

theorem Optimal.transform_mul (h : Optimal T)
    (m : Invariant (readings T) M) (n : Invariant (readings T) N) :
    transform T (M * N) = (transform T M) ⊙ (transform T N) := by
  obtain ⟨w, rfl⟩ := (h.invariant_iff_spectral _).mp m
  obtain ⟨v, rfl⟩ := (h.invariant_iff_spectral _).mp n
  rw [h.spectral_mul]
  ext x y
  rw [hadamard_apply, h.transform_spectral, h.transform_spectral, h.transform_spectral]

theorem Optimal.transform_hadamard (h : Optimal T)
    (m : Invariant (readings T) M) (n : Invariant (readings T) N) :
    (Fintype.card X : ℂ) • transform T (M ⊙ N) = transform T M * transform T N := by
  have a := h.transform_invariant M
  have b := h.transform_invariant N
  have prod : Invariant (readings T) (transform T M * transform T N) := by
    obtain ⟨v, hv⟩ := (h.invariant_iff_spectral _).mp a
    obtain ⟨w, hw⟩ := (h.invariant_iff_spectral _).mp b
    rw [hv, hw, h.spectral_mul]
    exact h.invariant_spectral _
  have law := h.transform_twice prod
  rw [h.transform_mul a b, h.transform_twice m, h.transform_twice n, smul_hadamard,
    hadamard_smul, transform_smul, transform_smul] at law
  exact smul_right_injective (Matrix X X ℂ) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) law

/-- The two products on the basic comparison matrices. -/
theorem Optimal.two_products (h : Optimal T) {j : ℕ} (hi : i ∣ Fintype.card X)
    (hj : j ∣ Fintype.card X) :
    (incidence T i) ⊙ (incidence T j) = incidence T (i.gcd j) ∧
    incidence T i * incidence T j = ((i.gcd j : ℕ) : ℂ) • incidence T (i.lcm j) := by
  refine ⟨?_, h.incidence_mul hi hj⟩
  ext x y
  have hg := dvd_trans (Nat.gcd_dvd_left i j) hi
  simp only [hadamard_apply, incidence, Matrix.of_apply, h.rel_iff hi, h.rel_iff hj,
    h.rel_iff hg, Nat.dvd_gcd_iff, ite_mul, one_mul, zero_mul, ite_and]

#print axioms Optimal.two_products
#print axioms Optimal.transform_twice
#print axioms Optimal.transform_mul
#print axioms Optimal.transform_hadamard

end GaloisForLFunctions.HTGeometry.UniformObservations
