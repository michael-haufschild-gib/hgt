import GaloisForLFunctions.HTGeometry.UniformObservations.Fourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Clocks on the recovered space

The trace of any invariant kernel is a row sum of its transform.
Consequently the return amplitude for the logarithmic clock is the
empirical characteristic function of the least identification sizes.
-/

open Finset Matrix
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

/-- Counting the alternatives gives the whole spectral trace measure. -/
theorem Optimal.transform_row (h : Optimal T) {M : Matrix X X ℂ}
    (m : Invariant (readings T) M) (x : X) :
    ∑ y, transform T M x y = M.trace := by
  obtain ⟨w, rfl⟩ := (h.invariant_iff_spectral _).mp m
  have maps : ∀ y ∈ (univ : Finset X), loss T x y ∈ (Fintype.card X).divisors :=
    fun y _ => Nat.mem_divisors.mpr ⟨h.loss_dvd _ _, Fintype.card_ne_zero⟩
  simp only [h.transform_spectral]
  rw [← sum_fiberwise_of_maps_to maps (fun y => w (loss T x y)), spectral_trace]
  refine sum_congr rfl fun i hi => ?_
  have eq : ∑ y ∈ univ with loss T x y = i, w (loss T x y) =
      ∑ _y ∈ univ with loss T x _y = i, w i :=
    sum_congr rfl fun _ hy => congrArg w (mem_filter.mp hy).2
  rw [eq, sum_const, nsmul_eq_mul, mul_comm, ← h.shell_eq x (Nat.mem_divisors.mp hi).1]
  rfl

theorem Optimal.diagonal_trace (h : Optimal T) {M : Matrix X X ℂ}
    (m : Invariant (readings T) M) (x : X) :
    (Fintype.card X : ℂ) * M x x = M.trace := by
  have eq (y : X) : M y y = M x x := by
    obtain ⟨w, hw⟩ := (h.invariant_iff_loss _).mp m
    rw [hw, hw, (h.loss_one_iff _ _).mpr rfl, (h.loss_one_iff _ _).mpr rfl]
  change _ = ∑ y, M y y
  simp only [eq, sum_const, card_univ, nsmul_eq_mul]

/-- Phase associated to a real reading. -/
def oscillation (t s : ℝ) : ℂ := Complex.exp (↑(t * s) * Complex.I)

theorem oscillation_add (t u s : ℝ) :
    oscillation (t+u) s = oscillation t s * oscillation u s := by
  rw [oscillation, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem oscillation_neg (t s : ℝ) : oscillation (-t) s = star (oscillation t s) := by
  rw [oscillation, oscillation, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.ofReal_neg, neg_mul, mul_neg]

def flow (T : Table X) (t : ℝ) : Matrix X X ℂ :=
  spectral T fun i => oscillation t (Real.log i)

theorem Optimal.flow_invariant (h : Optimal T) (t : ℝ) :
    Invariant (readings T) (flow T t) := h.invariant_spectral _

theorem Optimal.flow_add (h : Optimal T) (t u : ℝ) :
    flow T (t+u) = flow T t * flow T u := by
  simp only [flow, h.spectral_mul, oscillation_add]

theorem Optimal.flow_zero (h : Optimal T) [DecidableEq X] : flow T 0 = 1 := by
  simp only [flow, oscillation, zero_mul, Complex.ofReal_zero, Complex.exp_zero, h.spectral_one]

theorem flow_adjoint (T : Table X) (t : ℝ) : (flow T t)ᴴ = flow T (-t) := by
  simp only [flow, spectral_adjoint, oscillation_neg]

theorem Optimal.flow_unitary (h : Optimal T) [DecidableEq X] (t : ℝ) :
    (flow T t)ᴴ * flow T t = 1 ∧ flow T t * (flow T t)ᴴ = 1 := by
  rw [flow_adjoint, ← h.flow_add, ← h.flow_add, neg_add_cancel, add_neg_cancel, h.flow_zero]
  exact ⟨rfl, rfl⟩

theorem Optimal.transform_flow (h : Optimal T) (t : ℝ) (x y : X) :
    transform T (flow T t) x y = oscillation t (Real.log (loss T x y)) :=
  h.transform_spectral _ _ _

/-- At every point the return amplitude equals the average phase of the reports. -/
theorem Optimal.return_amplitude (h : Optimal T) (t : ℝ) (x : X) :
    (Fintype.card X : ℂ) * flow T t x x =
      ∑ y, oscillation t (Real.log (loss T x y)) := by
  rw [h.diagonal_trace (h.flow_invariant t), ← h.transform_row (h.flow_invariant t) x]
  exact sum_congr rfl fun y _ => h.transform_flow t x y

#print axioms Optimal.transform_row
#print axioms Optimal.flow_add
#print axioms Optimal.flow_unitary
#print axioms Optimal.return_amplitude

end GaloisForLFunctions.HTGeometry.UniformObservations
