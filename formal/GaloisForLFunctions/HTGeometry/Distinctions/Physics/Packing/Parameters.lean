import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.TableCount
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.GateScale
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

/-!
# Finite parameters for the separated bipartite tables

The modulus is a prime in an explicit factor-two interval. A choice
of side length works on every register of at least 128 wires.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset

variable {n d : ℕ}

theorem side_pos (h : 2 ≤ d) : 0 < side d := by
  unfold side
  positivity

/-- The size parameter determined by an arbitrary register width. -/
def size (n : ℕ) := Nat.sqrt (n/32)

theorem sizes (h : 128 ≤ n) :
    2 ≤ size n ∧ 2*side (size n) ≤ n ∧ n < 8*side (size n) := by
  have hn : 2 ≤ size n := Nat.le_sqrt.mpr (by omega)
  have l := Nat.sqrt_le (n/32)
  have r := Nat.lt_succ_sqrt (n/32)
  have b := Nat.mul_self_le_mul_self (show (size n).succ ≤ 2*size n by omega)
  have t : 2*size n*(2*size n) = 4*(size n*size n) := by ring
  rw [t] at b
  unfold size at hn b ⊢
  unfold side
  rw [sq]
  omega

theorem budget_sizes (h : 128 ≤ n) :
    n^2/262144 ≤ side (size n)*side (size n)/4096 ∧
    n^2/256 ≤ quarter (size n) ∧ side (size n)*side (size n) ≤ n^2 := by
  obtain ⟨_,l,r⟩ := sizes h
  let N := side (size n)
  have b := Nat.mul_self_le_mul_self r.le
  rw [show 8*N*(8*N) = 64*(N*N) by ring] at b
  have a := Nat.mul_self_le_mul_self (show N ≤ n by unfold N; omega)
  unfold N at b a
  rw [sq]
  have q := side_sq (size n)
  omega

/-- Existence includes the modulus and the actual coefficient table.
The shifts here are natural numbers, with no primality input. -/
theorem sized_table (h : 2 ≤ d) :
    ∃ p : ℕ, p.Prime ∧ d^(2*quarter d) < p ∧ p ≤ 2*d^(2*quarter d) ∧
      ∃ v : Edge (side d) → ZMod p, ∀ k : ℕ, 0 < k → k < p →
        ∃ i, ∃ S : Finset (Fin (side d)), Middle (∑ j ∈ S, (k : ZMod p) * v (i,j)) := by
  let m := 2*quarter d
  have a : 2 < side d := by
    unfold side
    have := Nat.one_le_pow 2 d (by omega)
    omega
  have b : side d ≤ m := by
    have t : d^2 ≤ d^4 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold m side quarter
    omega
  have c : m < d^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h _)
  obtain ⟨p,g,l,r⟩ := Nat.exists_prime_lt_and_le_two_mul (d^m) (by omega)
  haveI : Fact p.Prime := ⟨g⟩
  have factor : side d * side d = 2*m := by rw [side_sq]; unfold m; omega
  have u : p < d^(2*m) := by
    rw [show 2*m = m+m by omega,pow_add]
    exact r.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  obtain ⟨v,w⟩ := exists_table (side_pos h) factor rfl (by omega : side d ≤ p) u
  refine ⟨p,g,l,r,v,fun k kl ku => w k ?_⟩
  exact fun z => Nat.not_dvd_of_pos_of_lt kl ku ((ZMod.natCast_eq_zero_iff _ _).mp z)

#print axioms sizes
#print axioms budget_sizes
#print axioms sized_table

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
