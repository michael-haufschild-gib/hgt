import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.CalibratedGraph

/-!
# The calibrated clock in grid units

The first return divided by one full turn is an integer. Multiplying
the Hamiltonian by this integer gives nonnegative integral energies.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset Real

variable {N n p : ℕ}

/-- Number of steps in the unit energy interval. -/
def clockOrder (N p : ℕ) := 2*(N*N+1)*p

theorem clockOrder_pos (N : ℕ) (hp : 0 < p) : 0 < clockOrder N p := by
  unfold clockOrder
  positivity

theorem clockOrder_eq (N p : ℕ) :
    (clockOrder N p : ℝ) = denominator N*p := by
  simp only [clockOrder,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,denominator]

theorem clock_period (N p : ℕ) :
    p*step N = 2*π*clockOrder N p := by
  rw [clockOrder_eq,step]
  ring

private def price (v : Edge N → ZMod p) : Option (Edge N) → ℕ
  | none => p
  | some e => p+(v e).val

private theorem integral (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p)
    (v : Edge N → ZMod p) (x : Fin n → Bool) :
    ∃ j : ℕ, (clockOrder N p : ℝ)*calibrated a b v x = j := by
  have d := denominator_pos N
  refine ⟨∑ e, if graph a b e ⊆ active x then price v e else 0,?_⟩
  rw [clockOrder_eq,calibrated,pairEnergy,mul_sum,Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  split
  · cases e with
    | none =>
      rw [liftedWeight,price]
      field_simp
    | some e =>
      rw [liftedWeight,price,Nat.cast_add]
      field_simp
  simp

theorem clock_grid (a : 2 ≤ N) (b : 2*N ≤ n) (hp : 0 < p) (v : Edge N → ZMod p) :
    let L := clockOrder N p
    ∃ u : (Fin n → Bool) → Fin (L+1),
      calibrated a b v = fun x => 0 + (1/(L:ℝ))*(u x).val := by
  let L := clockOrder N p
  have pos : (0:ℝ) < L := Nat.cast_pos.mpr (clockOrder_pos _ hp)
  choose j h using integral a b hp v
  have l (x) : j x ≤ L := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← h]
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (calibrated_bound a b hp v x)) pos.le).trans_eq (mul_one _)
  refine ⟨fun x => ⟨j x,Nat.lt_succ_of_le (l x)⟩,?_⟩
  funext x
  change calibrated a b v x = 0 + 1/(clockOrder N p:ℝ)*j x
  rw [zero_add,← h]
  unfold L at pos
  field_simp

#print axioms clockOrder_pos
#print axioms clock_period
#print axioms clock_grid

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
