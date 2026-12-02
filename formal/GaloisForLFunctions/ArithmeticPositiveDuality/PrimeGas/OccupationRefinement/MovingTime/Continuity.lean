import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.FirstPrime

/-! # Time continuity of the prepared trace for every complex power -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime

open Set ModeCapacities PacketReadout PacketCalibration NormalizedTrace ScheduledOdds
open scoped Topology

private theorem branch_continuous (a b : ℕ+) :
    Continuous (fun t : Duration => branch (emit t.val) (survive t.val) a.val b.val) := by
  have odds (p : ℕ) : Continuous (fun t : Duration => emit t.val p / survive t.val p) := by
    have stay : Continuous (fun t : Duration => survive t.val p) := by unfold survive; fun_prop
    exact (continuous_const.sub stay).div stay (fun _ => Real.exp_ne_zero _)
  have factors : Continuous (fun t : Duration => oddsProduct t.val a b) := by
    unfold oddsProduct
    exact continuous_finsetProd _ (fun p _ => continuous_const.mul ((odds p).pow _))
  have eqn (t : Duration) := relative_branch t.property a b
  rw [funext eqn]
  exact ((continuous_subtype_val.neg.mul continuous_const).rexp).mul factors

private theorem weighted_continuous (s : ℂ) (a b : ℕ+) :
    Continuous (fun t : Duration => W (homogeneous s) (branch (emit t.val) (survive t.val) a.val b.val)) := by
  have pos (t : Duration) := branch_pos (emit_pos t.property) (survive_pos t.val) a b
  simp_rw [weight_from_action _ (pos _), power_action]
  exact (continuous_const.mul ((branch_continuous a b).log (fun t => (pos t).ne'))).rexp

/-- Each input has finitely many output branches. Their positive normalizing mass
ensures that the normalized probability varies continuously with observation time. -/
theorem population_continuous (s : ℂ) (n : ℕ+) :
    Continuous (fun t : Duration => PacketCalibration.population (homogeneous s) t n) := by
  let A := homogeneous s
  let mass (t : Duration) := LossChannel.mass (UniversalResponse.routing A.val (emit t.val) (survive t.val)) n
  have mass_eq (t : Duration) : mass t = ∑ i : n.val.divisorsAntidiagonal,
      W A (branch (emit t.val) (survive t.val) (divisorsAntidiagonalFactors n i).1.val
        (divisorsAntidiagonalFactors n i).2.val) :=
    Finset.sum_congr rfl (fun i _ => raw_weight A (emit_pos t.property) (survive_pos t.val) _ _)
  have cont : Continuous mass := by
    rw [funext mass_eq]
    exact continuous_finsetSum _ (fun _ _ => weighted_continuous s _ _)
  have form (t : Duration) : PacketCalibration.population A t n =
      W A (branch (emit t.val) (survive t.val) (1 : ℕ+).val n.val) / mass t := by
    simpa only [PacketCalibration.population, stay, mass, one_mul] using device_probability A (emit_pos t.property) (survive_pos t.val) 1 n
  change Continuous (fun t : Duration => PacketCalibration.population A t n)
  rw [funext form]
  exact (weighted_continuous s 1 n).div cont (fun t => (positive_mass A (emit_pos t.property) (survive_pos t.val) n).ne')

theorem ordinary_le_one (t : Duration) (n : ℕ+) : boltzmann t.val n ≤ 1 := by
  have h := boltzmann_antitone n (show 0 ≤ t.val from t.property.le)
  simpa only [boltzmann, neg_zero, zero_mul, Real.exp_zero] using h

/-- Positive Gibbs weights dominate both traces uniformly on the entire time axis. -/
theorem discrepancy_continuous (s : ℂ) (b : TraceTemperature) :
    Continuous (fun t : Duration => discrepancy (homogeneous s) t b) := by
  let A := homogeneous s
  have sum := (summable_boltzmann_iff b.val).mpr b.property
  have bound (n : ℕ+) (x : ℝ) (hx : 0 ≤ x) (top : x ≤ 1) :
      ‖boltzmann b.val n * x‖ ≤ boltzmann b.val n := by
    rw [Real.norm_of_nonneg (mul_nonneg (boltzmann_pos _ _).le hx)]
    exact mul_le_of_le_one_right (boltzmann_pos _ _).le top
  rw [funext (fun t : Duration => (discrepancy_series (homogeneous s) t b).2)]
  apply Continuous.sub
  · exact continuous_tsum (fun n => continuous_const.mul (population_continuous s n)) sum
      (fun n t => bound n _ (sq_nonneg _) (ScheduledOdds.population_le_one A t n))
  · apply continuous_tsum _ sum (fun n t => bound n _ (boltzmann_pos t.val n).le (ordinary_le_one t n))
    intro n
    unfold boltzmann
    fun_prop

theorem reading_iff_zero (A : Response) (t : Duration) (b : TraceTemperature) :
    ScheduledOdds.thermalReading A t b ↔ discrepancy A t b = 0 := by
  have cls := (discrepancy_series A t b).1
  have later := b.property.trans (lt_add_of_pos_right _ (show 0 < t.val from t.property))
  constructor
  · intro h
    exact sub_eq_zero.mpr (congrArg Complex.re h.2)
  · intro h
    refine ⟨cls, Complex.ext (sub_eq_zero.mp h) ?_⟩
    rw [trace_sum _ _ _ cls, ← tsum_boltzmann later, Complex.ofReal_im, Complex.ofReal_im]

#print axioms population_continuous
#print axioms discrepancy_continuous
#print axioms reading_iff_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.MovingTime
