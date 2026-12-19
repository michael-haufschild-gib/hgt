import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
import GaloisForLFunctions.HTGeometry.UniformObservations.SectorMass

/-!
# The splitter law is the local spectral measure of the observation clock

Use only the intrinsic order of unlabelled tests to define the kernel.
On every simultaneous realization the squared splitter coefficient is the
diagonal of the matching spectral projection, at every point. Its Fourier
sum, with rates measured at the vacuum, is the full return amplitude.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry.UniformObservations

/-- Disjoint counts from the unlabelled order reproduce the point histogram. -/
theorem histogram_intrinsic (n : ℕ+) :
    histogram n = Shape.distribution (Fin n.val) := by
  obtain ⟨C, c⟩ := complete_exists (Fin n.val)
  rw [← histogram_on n c ⟨0, n.pos⟩]
  exact Shape.realized ((simultaneous_iff C).mpr c) _

/-- No choice of a cyclic coordinate, representative table, or basepoint. -/
def intrinsicWave (f : ℕ+ → ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  ∑' n : ℕ+, (Real.sqrt ((Shape.distribution (Fin n.val) p.1.val p.2.val : ℝ) /
    (n.val : ℝ)) : ℂ) * f n

theorem intrinsicWave_eq (f : ℕ+ → ℂ) (p : ℕ+ × ℕ+) :
    intrinsicWave f p = split (1/2) f p := by
  rw [← wave_eq]
  simp only [wave, amplitude, frequency, histogram_intrinsic, intrinsicWave]

theorem intrinsic_isometry :
    ∃! V : Gas →ₗᵢ[ℂ] PairGas, ∀ f p, V f p = intrinsicWave f p := by
  simp only [intrinsicWave_eq]
  simpa only [wave_eq] using unique_isometry

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

def total (X : Type*) [Fintype X] [Nonempty X] : ℕ+ :=
  ⟨Fintype.card X, Fintype.card_pos⟩

def hidden (q : Shape X) : ℕ+ := ⟨q.width, q.uniform.pos⟩

def outcomes (q : Shape X) : ℕ+ :=
  ⟨q.outcomes, Nat.pos_of_mul_pos_left (q.size.symm ▸ Fintype.card_pos)⟩

theorem shape_frequency (q : Shape X) :
    frequency (total X) (hidden q) (outcomes q) = (q.mass : ℝ) / (Fintype.card X : ℝ) := by
  have eq : total X = hidden q * outcomes q := PNat.coe_injective q.size.symm
  rw [frequency, histogram_eq, if_pos eq, q.mass_eq]
  rfl

/-- The branch probability equals a local spectral weight on any realization. -/
theorem branch_projection (h : Optimal T) (x : X) (q : Shape X) :
    ((amplitude (total X) (hidden q) (outcomes q) ^ 2 : ℝ) : ℂ) =
      sector T q.width x x := by
  rw [amplitude_sq, shape_frequency, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_div_cancel₀ _ hn, h.sector_mass q x]

/-- Return as the characteristic function of the output law, for every time. -/
theorem return_from_splitter (h : Optimal T) (t : ℝ) (x : X) :
    flow T t x x = ∑ q : Shape X,
      oscillation t (measuredEnergy (hidden q)) *
        ((amplitude (total X) (hidden q) (outcomes q) ^ 2 : ℝ) : ℂ) := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hn
  rw [h.return_on_shapes x t, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [branch_projection h x q, mul_left_comm, h.sector_mass, measuredEnergy_eq, energy]
  rfl

#print axioms histogram_intrinsic
#print axioms intrinsicWave_eq
#print axioms intrinsic_isometry
#print axioms branch_projection
#print axioms return_from_splitter

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
