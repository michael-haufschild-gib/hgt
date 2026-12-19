import GaloisForLFunctions.HTGeometry.UniformObservations.Inventory
import GaloisForLFunctions.HTGeometry.UniformObservations.Clock
import GaloisForLFunctions.HTGeometry.AveragedCentralizerProjectionFloor

/-!
# One measure on observations, point pairs and spectral sectors

The intrinsic mass is simultaneously an orbit size, a projection rank and
the local diagonal weight multiplied by the source size. Hence the whole
return amplitude can be calculated on the unlabelled observations alone.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

theorem Optimal.sector_rank (h : Optimal T) (q : Shape X) :
    (sector T q.width).rank = q.mass := by
  have d := q.uniform.dvd_card
  apply Nat.cast_injective (R := ℂ)
  rw [← trace_eq_rank_of_isHermitian_idem (sector_hermitian T d) (h.sector_idempotent d),
    sector_trace T d, q.mass_eq]

theorem Optimal.sector_mass (h : Optimal T) (q : Shape X) (x : X) :
    (Fintype.card X : ℂ) * sector T q.width x x = (q.mass : ℂ) := by
  have d := q.uniform.dvd_card
  rw [h.diagonal_trace (h.invariant_sector d), sector_trace T d, q.mass_eq]

/-- Three readings of the same number, at every point of every realization. -/
theorem Optimal.mass_identity (h : Optimal T) (q : Shape X) (x : X) :
    q.mass = shell T x q.width ∧
    q.mass = (sector T q.width).rank ∧
    q.mass = multiplicity (readings T) x q.width q.outcomes := by
  rw [h.shell_eq x q.uniform.dvd_card, h.sector_rank q, h.complete.multiplicity,
    if_pos q.size, q.mass_eq]
  exact ⟨rfl, rfl, rfl⟩

theorem trace_on_shapes (T : Table X) (w : ℕ → ℂ) :
    (spectral T w).trace = ∑ q : Shape X, w q.width * q.mass := by
  rw [spectral_trace]
  symm
  refine sum_bij (fun q _ => q.width) ?_ ?_ ?_ ?_
  · exact fun q _ => Nat.mem_divisors.mpr ⟨q.uniform.dvd_card, Fintype.card_ne_zero⟩
  · exact fun _ _ _ _ e => Shape.width_injective e
  · intro i hi
    obtain ⟨q, eq⟩ := Shape.width_exists (Nat.mem_divisors.mp hi).1
    exact ⟨q, mem_univ _, eq⟩
  · exact fun q _ => by rw [q.mass_eq]

theorem Optimal.return_on_shapes (h : Optimal T) (x : X) (t : ℝ) :
    (Fintype.card X : ℂ) * flow T t x x =
      ∑ q : Shape X, oscillation t (Real.log q.width) * q.mass :=
  (h.diagonal_trace (h.flow_invariant t) x).trans (trace_on_shapes T _)

#print axioms Optimal.sector_rank
#print axioms Optimal.sector_mass
#print axioms Optimal.mass_identity
#print axioms Optimal.return_on_shapes

end GaloisForLFunctions.HTGeometry.UniformObservations
