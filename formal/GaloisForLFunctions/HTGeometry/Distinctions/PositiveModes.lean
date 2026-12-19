import GaloisForLFunctions.HTGeometry.Distinctions.ModeResolution
import GaloisForLFunctions.HTGeometry.AveragedCentralizerProjectionFloor

/-!
# Rank and positivity of the forced modes

The trace of each projection gives its rank. The local operator
is a sum of positive Gram matrices with nonnegative coefficients.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

open scoped ComplexOrder

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

theorem modes_rank (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    (modes X k i).rank = multiplicity (Fintype.card X) i := by
  have t := trace_eq_rank_of_isHermitian_idem (P := modes X k i)
    (modes_star X k i) (idempotent m l)
  exact Nat.cast_injective (R := ℂ) (t.symm.trans (modes_trace m l))

theorem modes_positive (m : 2*k ≤ Fintype.card X) (l : i ≤ k) :
    (modes X k i).PosSemidef := by
  have p := Matrix.posSemidef_conjTranspose_mul_self (modes X k i)
  rwa [modes_star,idempotent m l] at p

theorem lap_positive (m : 2*k ≤ Fintype.card X) : (lap X k).PosSemidef := by
  rw [decompose m]
  apply Matrix.posSemidef_sum
  intro j h
  have p := modes_positive m (Nat.le_of_lt_succ (mem_range.mp h))
  exact p.smul (show 0 ≤ energy X j from Nat.cast_nonneg _)

#print axioms modes_rank
#print axioms modes_positive
#print axioms lap_positive

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
