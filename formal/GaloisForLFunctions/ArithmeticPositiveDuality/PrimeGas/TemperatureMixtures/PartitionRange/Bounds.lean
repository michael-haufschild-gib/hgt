import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange.Laws

/-! # Bounds on the Gibbs trace at one real inverse temperature -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange

open OccupationRefinement.NormalizedTrace

abbrev Temperature := {b : ℝ // 1 < b}

/-- Real Gibbs partition of a temperature law. -/
def partition (b : Temperature) (μ : Law) : ℝ := ∑' n : ℕ+, boltzmann b.val n * weight μ n

theorem summable_weights (b : Temperature) (μ : Law) :
    Summable fun n : ℕ+ => boltzmann b.val n * weight μ n := by
  apply ((summable_boltzmann_iff _).mpr b.property).of_nonneg_of_le
  · exact fun n => mul_nonneg (boltzmann_pos _ _).le (weight_mem _ _).1
  · exact fun n => mul_le_of_le_one_right (boltzmann_pos _ _).le (weight_mem μ n).2

theorem trace_eq (b : Temperature) (μ : Law) :
    ContinuousLinearMap.opTrace (gibbs μ (b.val : ℂ) (base_domain _ _ b.property)) =
      (partition b μ : ℂ) := by
  rw [gibbs, diagonal_trace, partition, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [dampedHeat, boltzmann, heat, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  exact mul_comm _ _

theorem partition_blend (b : Temperature) (t : Level) (μ ν : Law) :
    partition b (blend t μ ν) = t.val * partition b μ + (1-t.val) * partition b ν := by
  unfold partition
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_weights b μ).mul_left t.val).tsum_add ((summable_weights b ν).mul_left (1-t.val))]
  apply tsum_congr
  intro n
  rw [weight_blend]
  ring

theorem pure_partition (b : Temperature) (m : Level) (hm : 0 < m.val) :
    (partition b (single m) : ℂ) = riemannZeta ((b.val : ℂ) + (temperature m : ℂ)) := by
  rw [← trace_eq]
  exact shifted_partition m hm _ _

theorem clear_partition (b : Temperature) :
    partition b (single 1) = (riemannZeta (b.val : ℂ)).re := by
  have h := congrArg Complex.re (pure_partition b 1 (by exact zero_lt_one))
  simpa [temperature] using h

theorem vacuum_value (b : Temperature) : partition b (single vacuum) = 1 := by
  have h := (trace_eq b (single vacuum)).symm.trans (vacuum_partition (b.val : ℂ)).2
  exact congrArg Complex.re h

theorem endpoints_value (b : Temperature) (m : Level) :
    partition b (endpoints m) = 1+m.val*((riemannZeta (b.val : ℂ)).re-1) := by
  rw [endpoints, partition_blend, clear_partition, vacuum_value]; ring

/-- One shell gives a lower bound on the total gap between ordered partition traces. -/
theorem shell_gap (b : Temperature) {μ ν : Law} (order : ∀ n, weight μ n ≤ weight ν n) (k : ℕ+) :
    boltzmann b.val k * (weight ν k-weight μ k) ≤ partition b ν-partition b μ := by
  have h := ((summable_weights b ν).sub (summable_weights b μ)).le_tsum k
    (fun n _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (order n) (boltzmann_pos _ _).le))
  rw [(summable_weights b ν).tsum_sub (summable_weights b μ)] at h
  simpa only [partition, mul_sub] using h

/-- The fourth state's contribution bounds both gaps, and detects both equality cases. -/
theorem fourth_gaps (b : Temperature) (μ : Law) :
    boltzmann b.val 4 * defect μ ≤ partition b μ-partition b (single (center μ)) ∧
    boltzmann b.val 4 * (average μ-weight μ 4) ≤ partition b (endpoints (center μ))-partition b μ := by
  constructor
  · have h := shell_gap b (fun n => (weight_bounds μ n).1) 4
    have hs : weight (single (center μ)) 4 = average μ ^ 2 := by
      rw [weight, single_moment, exponent_four, Real.rpow_two]; rfl
    rwa [hs, ← weight_two, ← defect] at h
  · have h := shell_gap b (fun n => (weight_bounds μ n).2) 4
    rwa [weight_endpoints _ _ (by decide)] at h

theorem partition_bounds (b : Temperature) (μ : Law) :
    partition b (single (center μ)) ≤ partition b μ ∧ partition b μ ≤ partition b (endpoints (center μ)) :=
  ⟨(summable_weights b _).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (weight_bounds μ n).1
      (boltzmann_pos _ _).le) (summable_weights b _),
    (summable_weights b _).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (weight_bounds μ n).2
      (boltzmann_pos _ _).le) (summable_weights b _)⟩

theorem equality_cases (b : Temperature) (μ : Law) :
    (partition b μ = partition b (single (center μ)) ↔ μ = single (center μ)) ∧
    (partition b μ = partition b (endpoints (center μ)) ↔ μ = endpoints (center μ)) := by
  obtain ⟨lower, upper⟩ := fourth_gaps b μ
  have pos := boltzmann_pos b.val (4 : ℕ+)
  constructor
  · constructor
    · intro eqn
      rw [eqn, sub_self] at lower
      exact (defect_zero_iff μ).mp (le_antisymm (nonpos_of_mul_nonpos_right lower pos) (defect_nonneg μ))
    · exact congrArg (partition b)
  · constructor
    · intro eqn
      rw [eqn, sub_self] at upper
      have h := nonpos_of_mul_nonpos_right upper pos
      exact (upper_four_eq μ).mp (le_antisymm ((weight_antitone μ (show (2:ℕ+) ≤ 4 by decide)).trans_eq
        (weight_two μ)) (sub_nonpos.mp h))
    · exact congrArg (partition b)

#print axioms trace_eq
#print axioms endpoints_value
#print axioms fourth_gaps
#print axioms equality_cases

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange
