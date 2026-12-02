import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Schedule
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Smooth scalar observations fixing a prime-gas instrument -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open Set ModeCapacities PacketCalibration

/-- Include constant calibrations as well as every branch and one-particle log odds. -/
abbrev ReadingIndex (D : Set Probability) := Nat.Primes ⊕ ((ℕ+ × ℕ+) ⊕ (Nat.Primes ⊕ D))

def readout (D : Set Probability) : ReadingIndex D → ℝ → ℝ
  | .inl p, _ => Real.log (p.val : ℝ)
  | .inr (.inl (a,b)), t => Real.log (branch (emit t) (survive t) a.val b.val)
  | .inr (.inr (.inl p)), t => Real.log (NormalizedTime.odds p t)
  | .inr (.inr (.inr r)), _ => target r.val

private theorem smooth_survive (p : ℕ) : ContDiff ℝ 1 (fun t => survive t p) := by
  unfold survive
  fun_prop

private theorem smooth_emit (p : ℕ) : ContDiff ℝ 1 (fun t => emit t p) := by
  change ContDiff ℝ 1 (fun t => (1 : ℝ) - survive t p)
  exact contDiff_const.sub (smooth_survive _)

private theorem smooth_profile (u : ℝ → ℕ → ℝ) (hu : ∀ p, ContDiff ℝ 1 (fun t => u t p))
    (a : ℕ+) : ContDiff ℝ 1 (fun t => profile (u t) a.val) := by
  change ContDiff ℝ 1 (fun t => if a.val = 0 then 0 else
    ∏ p ∈ a.val.primeFactors, divided (u t p) (a.val.factorization p))
  simp only [if_neg a.ne_zero, divided]
  fun_prop (disch := assumption)

/-- The denominator of a time branch is constant, since the two capacities add to one. -/
private theorem smooth_branch (a b : ℕ+) : ContDiff ℝ 1 (fun t => branch (emit t) (survive t) a.val b.val) := by
  simp only [branch, capacities_sum]
  exact ((smooth_profile emit smooth_emit a).mul (smooth_profile survive smooth_survive b)).div_const _

theorem readout_smooth (D : Set Probability) (i : ReadingIndex D) :
    ContDiffOn ℝ 1 (readout D i) (Icc 3 4) := by
  rcases i with p | ⟨a,b⟩ | p | r
  · exact contDiffOn_const
  · apply (smooth_branch a b).contDiffOn.log
    intro t ht
    exact (branch_pos (emit_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) ht.1)) (survive_pos _) a b).ne'
  · apply ContDiffOn.log
    · exact (smooth_emit p.val).contDiffOn.div (smooth_survive p.val).contDiffOn
        (fun t _ => (survive_pos t p).ne')
    · intro t ht
      exact (NormalizedTime.odds_pos p ⟨t,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) ht.1⟩).ne'
  · exact contDiffOn_const

#print axioms readout_smooth

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
