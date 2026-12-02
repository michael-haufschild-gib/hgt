import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations.Readings

/-! # Critical-line certification by two cold preparations at one adjustable time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations

open Set Filter ModeCapacities PacketReadout PacketCalibration NormalizedTrace MovingTime ScheduledOdds
open scoped Topology

private def gap (s : ℂ) (t : Duration) :=
  |error (homogeneous s) t 2| + |error (homogeneous s) t 3|

private theorem gap_continuous (s : ℂ) : Continuous (gap s) := by
  have single (n : ℕ+) : Continuous (fun t : Duration => error (homogeneous s) t n) := by
    have ordinary : Continuous (fun t : Duration => boltzmann t.val n) := by unfold boltzmann; fun_prop
    exact (population_continuous s n).sub ordinary
  exact (single 2).abs.add (single 3).abs

private theorem gap_positive (s : ℂ) (off : s.re≠1/2) (t : Duration) : 0 < gap s t := by
  let A := homogeneous s
  let p := firstPrime t
  have nonzero : error A t (SquareTest.rayState p 1) ≠ 0 := by
    intro zero
    have eqn := sub_eq_zero.mp zero
    rw [prime_weight] at eqn
    exact ((prime_matches_iff s p t).mp eqn).elim off (first_unbalanced t)
  by_cases one : t.val=1
  · have id : SquareTest.rayState p 1 = 3 := by rw [show p=firstPrime t from rfl,firstPrime,if_pos one]; rfl
    rw [id] at nonzero
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr nonzero)
  · have id : SquareTest.rayState p 1 = 2 := by rw [show p=firstPrime t from rfl,firstPrime,if_neg one]; rfl
    rw [id] at nonzero
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr nonzero) (abs_nonneg _)

private theorem recovered (x y : ℝ) : |y| ≤ |x|+|x-y| := by
  have h := abs_add_le x (y-x)
  rwa [add_sub_cancel,abs_sub_comm y x] at h

/-- An off-critical exponent has a positive simultaneous discrepancy on a compact
clock set, uniformly in every positive spacing between the two cold preparations. -/
theorem uniform_separation (s : ℂ) (off : s.re≠1/2) (K : Set Duration) (compact : IsCompact K)
    (inh : K.Nonempty) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b : TraceTemperature in atTop,
      ∀ t ∈ K, ∀ h : Duration, δ ≤ |normalized (homogeneous s) t b| + |contrast (homogeneous s) t b h| := by
  obtain ⟨u,inK,minimal⟩ := compact.exists_isMinOn inh (gap_continuous s).continuousOn
  let δ := gap s u/2
  have pos : 0 < δ := half_pos (gap_positive s off u)
  refine ⟨δ,pos,?_⟩
  have vanish : Tendsto (fun b => clockRatio b.val*(1+envelope b)+envelope b) atTop (𝓝 0) := by
    have r : Tendsto (fun b : TraceTemperature => clockRatio b.val) atTop (𝓝 0) := by
      simpa only [←scale_clock] using scale_vanishes
    simpa only [zero_mul,add_zero] using (r.mul ((tendsto_const_nhds (x := (1:ℝ))).add envelope_vanishes)).add envelope_vanishes
  filter_upwards [vanish.eventually_lt_const pos,cold.eventually_ge_atTop (3:ℝ)] with b small hb
  intro t ht h
  obtain ⟨bound₁,bound₂⟩ := measurement_bounds (homogeneous s) t b h hb
  have h₁ := recovered (normalized (homogeneous s) t b) (error (homogeneous s) t 2)
  have h₂ := recovered (contrast (homogeneous s) t b h) (error (homogeneous s) t 3)
  have low := isMinOn_iff.mp minimal t ht
  change gap s u ≤ |error (homogeneous s) t 2| + |error (homogeneous s) t 3| at low
  dsimp only [δ] at small ⊢
  linarith only [small,bound₁,bound₂,h₁,h₂,low]

/-- For all sufficiently cold preparations there is at most one exact inverse
temperature at each clock setting in the compact set. -/
theorem no_pair (s : ℂ) (off : s.re≠1/2) (K : Set Duration) (compact : IsCompact K) (inh : K.Nonempty) :
    ∀ᶠ b : TraceTemperature in atTop, ∀ γ : TraceTemperature, b < γ → ∀ t ∈ K,
      ¬ (ScheduledOdds.thermalReading (homogeneous s) t b ∧ ScheduledOdds.thermalReading (homogeneous s) t γ) := by
  obtain ⟨δ,pos,separate⟩ := uniform_separation s off K compact inh
  filter_upwards [separate] with b hb
  intro γ lt t ht hits
  let h : Duration := ⟨γ.val-b.val,show 0 < γ.val-b.val from sub_pos.mpr lt⟩
  have id : later b h = γ := Subtype.ext (by change b.val+(γ.val-b.val)=γ.val; ring)
  have first := (reading_iff_zero _ _ _).mp hits.1
  have second := (reading_iff_zero _ _ _).mp hits.2
  have lower := hb t ht h
  rw [contrast,id,normalized,normalized,first,second,zero_div,zero_div,sub_self,zero_div,abs_zero,zero_add] at lower
  exact pos.not_ge lower

private theorem critical_reads (s : ℂ) (line : s.re=1/2) (t : Duration) (b : TraceTemperature) :
    ScheduledOdds.thermalReading (homogeneous s) t b := by
  have pop := born_population _ ((homogeneous_born_iff s).mpr line) t
  have law := trace_of_population _ t pop (ScheduledOdds.prep b)
  have laterTime := b.property.trans (lt_add_of_pos_right _ t.property)
  exact ⟨law.1.mpr laterTime,law.2 laterTime⟩

/-- Arbitrarily cold pairs of exact readings with a shared adjustable clock exist
precisely on the critical line. No lower bound on the temperature gap is required. -/
theorem paired_criterion (s : ℂ) (K : Set Duration) (compact : IsCompact K) (inh : K.Nonempty) :
    (∃ᶠ b : TraceTemperature in atTop, ∃ γ : TraceTemperature, b < γ ∧ ∃ t ∈ K,
      ScheduledOdds.thermalReading (homogeneous s) t b ∧ ScheduledOdds.thermalReading (homogeneous s) t γ) ↔
        s.re = 1/2 := by
  constructor
  · intro frequent
    by_contra off
    obtain ⟨b,⟨γ,lt,t,ht,reads⟩,bad⟩ := (frequent.and_eventually (no_pair s off K compact inh)).exists
    exact bad γ lt t ht reads
  · intro line
    obtain ⟨t,ht⟩ := inh
    apply Eventually.frequently
    apply Eventually.of_forall
    intro b
    let h : Duration := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
    have grows : b < later b h := show b.val < b.val+h.val from lt_add_of_pos_right _ h.property
    exact ⟨later b h,grows,t,ht,critical_reads s line t b,critical_reads s line t _⟩

/-- One exact reading per preparation can always be obtained by moving the clock
inside the window. Requiring two distinct preparations at that clock distinguishes the line. -/
theorem adjustable_clock (s : ℂ) (a : Ioo (0:ℝ) 1) :
    let lo : Duration := ⟨a.val,a.property.1⟩
    let hi : Duration := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
    (∀ᶠ b : TraceTemperature in atTop, ∃ t ∈ Icc lo hi, ScheduledOdds.thermalReading (homogeneous s) t b) ∧
    ((∃ᶠ b : TraceTemperature in atTop, ∃ γ : TraceTemperature, b < γ ∧ ∃ t ∈ Icc lo hi,
      ScheduledOdds.thermalReading (homogeneous s) t b ∧ ScheduledOdds.thermalReading (homogeneous s) t γ) ↔
      s.re=1/2) := by
  dsimp only
  refine ⟨(movable_time_all_powers s a).mono (fun b ⟨t,left,right,hit⟩ => ⟨t,⟨left.le,right.le⟩,hit⟩),?_⟩
  apply paired_criterion
  · apply Subtype.isCompact_iff.mpr
    convert (isCompact_Icc : IsCompact (Icc a.val (1:ℝ))) using 1
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hx
      exact ⟨⟨x,show 0 < x from a.property.1.trans_le hx.1⟩,hx,rfl⟩
  · exact nonempty_Icc.mpr a.property.2.le

#print axioms uniform_separation
#print axioms no_pair
#print axioms paired_criterion
#print axioms adjustable_clock

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TwoPreparations
