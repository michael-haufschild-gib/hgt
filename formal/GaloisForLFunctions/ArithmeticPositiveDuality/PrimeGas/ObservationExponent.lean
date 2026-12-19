import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationSpectrum
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationReassociation
import GaloisForLFunctions.HTGeometry.UniformObservations.Recurrence

/-!
# Temporal rank from the distinct normalized branch probabilities

At a fixed source, multiply each branch probability by its number of
visible outcomes. The number of distinct values is two to the power of
the projective temporal rank. Thus a finite experiment gives the exponent
of the completed return fraction without observing the flow.
-/

open Finset Filter
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry
open UniformObservations

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Normalize a branch of a single source by the number of visible outcomes. -/
def density (q : Shape X) : ℝ :=
  (q.outcomes : ℝ) * frequency (total X) (hidden q) (outcomes q)

theorem density_eq (q : Shape X) : density q = (q.mass : ℝ) / q.width := by
  have h : (q.outcomes : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (outcomes q).ne_zero
  rw [density, shape_frequency, ← q.size, Nat.cast_mul, ← mul_div_assoc,
    mul_comm (q.outcomes : ℝ) (q.mass : ℝ), mul_div_mul_right _ _ h]

/-- The same number is a ratio of the two bracketings with two unit inputs. -/
theorem density_ratio (q : Shape X) : density q = ratio (hidden q) 1 1 := by
  have unit : coefficient 1 1 = 1 := by
    rw [coefficient, compose_eq, one_mul, amplitude, (endpoint_frequencies _).2,
      PNat.one_coe, Nat.totient_one, Nat.cast_one, div_one, Real.sqrt_one]
  rw [ratio, leftPath, rightPath, compose_eq, compose_eq, mul_one, mul_one, unit, one_mul,
    mul_div_cancel_right₀ _ (coefficient_pos _ _).ne', coefficient_sq, PNat.one_coe,
    Nat.cast_one, mul_one, density_eq, q.mass_eq]
  rfl

theorem density_eq_iff (q r : Shape X) :
    density q = density r ↔ q.width.primeFactors = r.width.primeFactors := by
  rw [density_ratio, density_ratio, ratio_eq_iff]
  simp only [supportChange, PNat.one_coe, Nat.primeFactors_one, sdiff_empty, hidden]
  rfl

def densities (X : Type*) [Fintype X] [Nonempty X] : Finset ℝ :=
  (univ : Finset (Shape X)).image density

/-- Every subset of the prime support occurs, and distinct subsets give distinct readings. -/
theorem densities_card (X : Type*) [Fintype X] [Nonempty X] :
    (densities X).card = 2 ^ (Fintype.card X).primeFactors.card := by
  let n := Fintype.card X
  have each (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
      ∃ q : Shape X, q.width.primeFactors = s := by
    have sub := mem_powerset.mp hs
    have dvd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) sub)
      (Nat.prod_primeFactors_dvd n)
    obtain ⟨q, hq⟩ := Shape.width_exists (X := X) dvd
    exact ⟨q, by rw [hq, Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors
      (sub hp))]⟩
  choose f hf using each
  have eq : n.primeFactors.powerset.card = (densities X).card := by
    refine card_bij (fun s hs => density (f s hs))
      (fun _ _ => mem_image_of_mem _ (mem_univ _)) ?_ ?_
    · intro a ha b hb e
      exact (hf a ha).symm.trans (((density_eq_iff _ _).mp e).trans (hf b hb))
    · intro y hy
      obtain ⟨q, _, rfl⟩ := mem_image.mp hy
      have sub : q.width.primeFactors ⊆ n.primeFactors :=
        Nat.primeFactors_mono q.uniform.dvd_card Fintype.card_ne_zero
      exact ⟨_, mem_powerset.mpr sub, (density_eq_iff _ _).mpr (hf _ _)⟩
  rw [← eq, card_powerset]

def observedExponent (X : Type*) [Fintype X] [Nonempty X] : ℝ :=
  Real.log ((densities X).card : ℝ) / Real.log 2

theorem observedExponent_eq (X : Type*) [Fintype X] [Nonempty X] :
    observedExponent X = (Fintype.card (MinimalLoss X) : ℝ) := by
  rw [observedExponent, densities_card, atom_count, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Existence of a realization at every size and the return laws for every realization. -/
theorem recurrence_from_probabilities (d : ℕ) :
    (∃ S : Table (Fin (d+1)), Optimal S) ∧
    ∀ S : Table (Fin (d+1)), Optimal S →
      (densities (Fin (d+1))).card = 2 ^ projectiveTemporalRank (packet S 0) ∧
      ((∃ t : ℝ, 0 < t ∧ flow S t = 1) ↔ (densities (Fin (d+1))).card ≤ 2) ∧
      Tendsto (fun ε => Real.log (projectiveCompletedReturnFraction (packet S 0) ε) /
        Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (observedExponent (Fin (d+1)))) := by
  refine ⟨optimal_exists _, fun S h => ?_⟩
  rw [observedExponent_eq, densities_card, ← atom_count, h.temporal_rank, h.positive_return]
  refine ⟨rfl, ?_, h.recurrence_exponent⟩
  exact (by simpa only [pow_one] using
    (Nat.pow_le_pow_iff_right (a := 2) (n := Fintype.card (MinimalLoss (Fin (d+1))))
      (m := 1) (by decide)).symm)

#print axioms density_eq
#print axioms density_ratio
#print axioms density_eq_iff
#print axioms densities_card
#print axioms observedExponent_eq
#print axioms recurrence_from_probabilities

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
