import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.Classification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.PreparedReadout
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.ZetaInterval

/-! # Exact schedules for identifying the critical modulus from thermal partition measurements -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open Set ModeCapacities PacketReadout PacketCalibration PerfectTimes NormalizedTrace Filter

/-- A single sampled time also tests grouping through all composite populations.
An empty schedule supplies no such constraint. -/
def observed (S : Set Duration) : Submodule ℚ ℝ := by
  classical
  exact if S.Nonempty then energies S else ⊥

private theorem populations_iff (A : Response) (S : Set Duration) :
    (∀ t ∈ S, ∀ n, population A t n = boltzmann t.val n) ↔
      ∀ e ∈ observed S, logAction A e = e := by
  classical
  by_cases inh : S.Nonempty
  · simp only [observed, if_pos inh]
    constructor
    · intro pop
      obtain ⟨t₀, h₀⟩ := inh
      apply (readings_iff A S).mp
      refine ⟨(grouped_iff A).mpr (grouping_of_populations A t₀ (pop t₀ h₀)), ?_⟩
      intro t ht p
      exact (pop t ht (SquareTest.rayState p 1)).trans (prime_weight p t.val)
    · intro fixed t ht n
      have law := (fixes_span_iff A).mpr (fun e he => fixed e (prime_subspace S he))
      have odds (p : Nat.Primes) : W A (NormalizedTime.odds p t.val) = NormalizedTime.odds p t.val := by
        have pos := NormalizedTime.odds_pos p t
        rw [weight_from_action A pos, show logAction A (Real.log (NormalizedTime.odds p t.val)) = Real.log (NormalizedTime.odds p t.val)
          from fixed _ (odds_mem ht p), Real.exp_log pos]
      exact (branch_of_odds A law (emit_pos t.property) (survive_pos t.val) odds 1 n).trans (vacuum_probability t.val n)
  · rw [not_nonempty_iff_eq_empty.mp inh]
    simp [observed]

/-- The discrete thermal data see exactly the restriction of the rational-linear energy
response to the observed subspace. No prior particle-grouping tests are needed. -/
theorem thermal_iff_fixed (A : Response) (S : Set Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) :
    (∀ t ∈ S, ∀ j, thermalReading A t (b j)) ↔ ∀ e ∈ observed S, logAction A e = e := by
  rw [← populations_iff]
  exact ⟨fun reads t ht => (cold_readings_iff A t b cold).mp (reads t ht),
    fun pop t ht => (cold_readings_iff A t b cold).mpr (pop t ht)⟩

/-- The thermal traces force the Born modulus exactly when all real energies are
observed. A missing direction allows an actual positive-real splitting amplitude. -/
theorem thermal_determining_iff (S : Set Duration) (b : ℕ → TraceTemperature)
    (cold : Tendsto (fun j => (b j).val) atTop atTop) :
    (∀ A : Response, (∀ t ∈ S, ∀ j, thermalReading A t (b j)) → UniversalResponse.born A.val) ↔
      observed S = ⊤ := by
  constructor
  · intro forces
    by_contra proper
    obtain ⟨e, out⟩ := SetLike.exists_not_mem_of_ne_top (observed S) proper rfl
    obtain ⟨T, fix, hit⟩ := prescribe LinearMap.id (observed S) out (e+1)
    have reads := (thermal_iff_fixed (fromAction T) S b cold).mpr
      (fun z hz => (action_from_linear T z).trans (fix z hz))
    have h := (born_iff_fixed_action _).mp (forces _ reads) e
    rw [action_from_linear, hit] at h
    linarith only [h]
  · intro full A reads
    have fixed := (thermal_iff_fixed A S b cold).mp reads
    exact (born_iff_fixed_action A).mpr (fun e => fixed e (full ▸ Submodule.mem_top))

/-- Integer inverse temperatures starting at two suffice. -/
def integerPrep (j : ℕ) : TraceTemperature :=
  ⟨(j : ℝ)+2, by
    linarith only [Nat.cast_nonneg (α := ℝ) j]⟩

private theorem integer_cold : Tendsto (fun j => (integerPrep j).val) atTop atTop :=
  tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

theorem integer_trace_criterion (S : Set Duration) :
    (∀ A : Response, (∀ t ∈ S, ∀ j, thermalReading A t (integerPrep j)) → UniversalResponse.born A.val) ↔
      observed S = ⊤ := thermal_determining_iff S integerPrep integer_cold

/-- One observation time, however short, identifies the critical line within the
complex-power family. Its first rational share already fixes the real exponent. -/
theorem one_time_critical_line_iff (s : ℂ) (t : Duration) :
    (∀ j, thermalReading (homogeneous s) t (integerPrep j)) ↔ s.re = 1 / 2 := by
  rw [cold_readings_iff _ _ _ integer_cold]
  constructor
  · intro pop
    have law := grouping_of_populations _ t pop
    have e := law (1 : ℕ+) (2 : ℕ+) (show (1 : ℕ) ≤ 2 by norm_num)
    have half : ((1 : ℕ+).val : ℝ) / ((2 : ℕ+).val : ℝ) = 1/2 := by norm_num
    rw [half] at e
    change ‖Complex.exp (s * (Real.log (1/2 : ℝ) : ℂ))‖^2 = (1/2 : ℝ) at e
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, sq, ← Real.exp_add] at e
    have positive : (0 : ℝ) < 1/2 := by norm_num
    have scaled := Real.exp_injective (e.trans (Real.exp_log positive).symm)
    have nz := (Real.log_neg positive (by norm_num)).ne
    have twice : s.re + s.re = 1 := mul_right_cancel₀ nz (by simpa only [add_mul,one_mul] using scaled)
    linarith only [twice]
  · intro line
    exact born_population _ ((homogeneous_born_iff s).mpr line) t

#print axioms thermal_iff_fixed
#print axioms thermal_determining_iff
#print axioms integer_trace_criterion
#print axioms one_time_critical_line_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
