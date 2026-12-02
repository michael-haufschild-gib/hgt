import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Limits
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality.Operator

/-! # Boundedness of both composition partners characterizes the critical line -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality

open Finset Filter ModeCapacities CoherentRay SquareTest LossChannel CoassociativeSplitting
open scoped ComplexConjugate Topology

def bounded (s : ℂ) (u v : ℕ → ℝ) := ∃ T : Gas →L[ℂ] PairGas, represents (kernel s u v) T

/-- Even an unspecified positive finite band, visited at arbitrarily high occupations
of a single species, suffices to detect the critical line. -/
theorem recurrent_band_iff (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    (∃ a b : ℝ, 0 < a ∧ ∃ᶠ k in atTop, a ≤ mass (kernel s u v) (rayState p k) ∧
      mass (kernel s u v) (rayState p k) ≤ b) ↔ s.re=1/2 := by
  constructor
  · rintro ⟨a,b,positive,visits⟩
    rcases lt_trichotomy s.re (1/2) with left|line|right
    · obtain ⟨k,band,above⟩ := (visits.and_eventually
        ((tendsto_atTop.mp (growth s hu hv p left)) (b+1))).exists
      linarith only [band.2,above]
    · exact line
    · obtain ⟨k,band,below⟩ := (visits.and_eventually
        ((decay s hu hv p right).eventually_lt_const positive)).exists
      exact False.elim (below.not_ge band.1)
  · intro line
    refine ⟨1,1,zero_lt_one,(Filter.Eventually.of_forall fun k => ?_).frequently⟩
    rw [mass_on_line s hu hv line]
    exact ⟨le_rfl,le_rfl⟩

/-- One prime-power ray excludes every bounded extension below the critical line. -/
theorem bounded_iff (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    bounded s u v ↔ 1/2 ≤ s.re := by
  constructor
  · rintro ⟨T,rep⟩
    by_contra! left
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨k,large⟩ := ((tendsto_atTop.mp (growth s hu hv p left)) (‖T‖^2+1)).exists
    let n := rayState p k
    have le := T.le_opNorm (lp.single 2 n (1:ℂ))
    rw [basis_norm s u v rep,lp.norm_single (by norm_num),norm_one,mul_one] at le
    have sq := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg T)).mpr le
    rw [Real.sq_sqrt (NormalizedTime.mass_pos s u v n).le] at sq
    change ‖T‖^2+1 ≤ mass (kernel s u v) n at large
    linarith only [large,sq]
  · intro right
    obtain ⟨T,rep,_⟩ := contraction s hu hv right
    exact ⟨T,rep⟩

/-- The shell pairing is defined at every exponent, even before either
splitter has been extended to a bounded Hilbert-space map. -/
def pairing (w s : ℂ) (u v : ℕ → ℝ) (n : ℕ+) : ℂ :=
  ∑ i : n.val.divisorsAntidiagonal,
    let x := divisorsAntidiagonalFactors n i
    conj (kernel w u v x.1 x.2)*kernel s u v x.1 x.2

theorem complementary_pairing (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (n : ℕ+) :
    pairing (1-conj s) s u v n=1 := by
  calc
    _ = ∑ i, (atom u v n i:ℂ) := by
      unfold pairing
      apply sum_congr rfl
      intro i _
      change conj (power (1-conj s) (atom u v n i))*power s (atom u v n i)=_
      rw [paired_power,map_sub,map_one,Complex.conj_conj,sub_add_cancel,power_at_one (atom_pos hu hv n i)]
    _ = 1 := by rw [←Complex.ofReal_sum,atom_sum hu hv n,Complex.ofReal_one]

theorem bounded_pair_iff (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    bounded s u v ∧ bounded (1-conj s) u v ↔ s.re=1/2 := by
  rw [bounded_iff s hu hv,bounded_iff (1-conj s) hu hv,Complex.sub_re,Complex.one_re,Complex.conj_re]
  constructor
  · rintro ⟨lo,hi⟩
    linarith only [lo,hi]
  · intro eqn
    constructor <;> linarith only [eqn]

#print axioms recurrent_band_iff
#print axioms bounded_iff
#print axioms complementary_pairing
#print axioms bounded_pair_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.BoundedDuality
