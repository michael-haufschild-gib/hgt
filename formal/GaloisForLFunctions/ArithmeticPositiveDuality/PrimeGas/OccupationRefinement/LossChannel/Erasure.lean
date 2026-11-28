import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Grouping

/-! # The survivor matrix after an unobserved cut in emission time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open ModeCapacities CoassociativeSplitting
open scoped ComplexConjugate

abbrev MatrixData := ℕ+ → ℕ+ → ℂ

def pulse (s : ℂ) (t : ℝ) := kernel s (emit t) (survive t)

def pool (s : ℂ) (t r : ℝ) := kernel s (emit t) (survive t * emit r)

/-- Amplitude and conjugate amplitude share exactly the same discarded label. -/
def coefficient (K : Kernel) (a c d : ℕ+) : ℂ := K a c * conj (K a d)

def contribution (s : ℂ) (t : ℝ) (R : MatrixData) (c d a : ℕ+) :=
  coefficient (pulse s t) a c d * R (a*c) (a*d)

def evolve (s : ℂ) (t : ℝ) (R : MatrixData) : MatrixData :=
  fun c d => ∑' a, contribution s t R c d a

theorem pool_on_line (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (line : s.re=1/2) (a : ℕ+) :
    mass (pool s t r) a = 1 :=
  mass_on_line s (emit_pos ht) (fun p => mul_pos (survive_pos t p) (emit_pos hr p)) line a

private theorem refine_coefficient (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (a b c d : ℕ+) :
    coefficient (pulse s r) b c d * coefficient (pulse s t) a (b*c) (b*d) =
      ((‖pool s t r a b‖^2 : ℝ):ℂ) * coefficient (pulse s (t+r)) (a*b) c d := by
  have ref (k : ℕ+) : pulse s (t+r) (a*b) k * pool s t r a b =
      pulse s t a (b*k) * pulse s r b k := time_refinement s ht hr a b k
  calc
    _ = (pulse s t a (b*c)*pulse s r b c) * conj (pulse s t a (b*d)*pulse s r b d) := by
      rw [map_mul]
      unfold coefficient
      ring
    _ = _ := by
      rw [← ref c, ← ref d, map_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold coefficient
      ring

/-- Each possible pooled loss multiplies its one-step matrix entry by a
real conditional mass. Absolute convergence is exactly what permits erasing the cut. -/
theorem erase (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (R : MatrixData) (c d : ℕ+)
    (sum : Summable (fun n => mass (pool s t r) n * ‖contribution s (t+r) R c d n‖)) :
    evolve s r (evolve s t R) c d = ∑' n, (mass (pool s t r) n:ℂ)*contribution s (t+r) R c d n := by
  rw [← sum_histories _ _ sum]
  apply tsum_congr
  intro b
  change coefficient (pulse s r) b c d * (∑' a, contribution s t R (b*c) (b*d) a) = _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro a
  change _ * (coefficient (pulse s t) a (b*c) (b*d) * R (a*(b*c)) (a*(b*d))) =
    _ * (coefficient (pulse s (t+r)) (a*b) c d * R ((a*b)*c) ((a*b)*d))
  rw [← mul_assoc, refine_coefficient s ht hr, mul_assoc, mul_assoc a b c, mul_assoc a b d]

theorem time_law (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) (line : s.re=1/2) (R : MatrixData) (c d : ℕ+)
    (sum : Summable (fun n => ‖contribution s (t+r) R c d n‖)) :
    evolve s r (evolve s t R) c d = evolve s (t+r) R c d := by
  have absSum : Summable (fun n => mass (pool s t r) n * ‖contribution s (t+r) R c d n‖) := by
    simpa only [pool_on_line s ht hr line,one_mul] using sum
  rw [erase s ht hr R c d absSum, evolve]
  simp only [pool_on_line s ht hr line,Complex.ofReal_one,one_mul]

#print axioms refine_coefficient
#print axioms erase
#print axioms time_law

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
