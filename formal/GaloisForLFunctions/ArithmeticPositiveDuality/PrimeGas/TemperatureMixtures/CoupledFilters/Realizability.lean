import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Crossing
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FairGate

/-! # Sharp half-plane of parameters attainable by exchange-symmetric correlations -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
open MeasureTheory Set SpectralEdge TransmissionTails

private def draw (a : Level) (n : ℕ) : Level × Level :=
  (⟨FairGate.transmit a n,FairGate.transmit_mem a n⟩,⟨FairGate.gate n,FairGate.gate_mem n⟩)

private def source (a : Level) : Joint :=
  ProbabilityMeasure.map (⟨FairGate.clock,inferInstance⟩ : ProbabilityMeasure ℕ)
    (Measurable.of_discrete (f:=draw a)).aemeasurable

private theorem first_source (a : Level) (k : ℕ) : moment (first (source a)) (k:ℝ) =
    ∫ n, (FairGate.transmit a n)^k ∂FairGate.clock := by
  rw [first_nat]
  exact integral_map (Measurable.of_discrete (f:=draw a)).aemeasurable
    ((measurable_subtype_coe.comp measurable_fst).pow_const k).aestronglyMeasurable

private theorem second_source (a : Level) (k : ℕ) : moment (second (source a)) (k:ℝ) =
    ∫ n, (FairGate.gate n)^k ∂FairGate.clock := by
  rw [second_nat]
  exact integral_map (Measurable.of_discrete (f:=draw a)).aemeasurable
    ((measurable_subtype_coe.comp measurable_snd).pow_const k).aestronglyMeasurable

private theorem source_shift (a : Level) (k : ℕ) :
    moment (combined (source a)) (k:ℝ)=a.val^k * moment (combined (separate (source a))) (k:ℝ) := by
  rw [combined_nat,separate_combined,compose_moment _ _ (Nat.cast_nonneg k),first_source,second_source]
  have calcIntegral : (∫ w : Level × Level, w.1.val^k*w.2.val^k ∂(source a : Measure _)) =
      ∫ n, (FairGate.transmit a n)^k * (FairGate.gate n)^k ∂FairGate.clock :=
    integral_map (Measurable.of_discrete (f:=draw a)).aemeasurable
      (((measurable_subtype_coe.comp measurable_fst).pow_const k).mul
        ((measurable_subtype_coe.comp measurable_snd).pow_const k)).aestronglyMeasurable
  rw [calcIntegral,FairGate.gate_shift]

/-- Exchange symmetry and equal marginals impose no further restriction on the possible
rightward shift. The signal on prime two is strictly positive in every witness. -/
theorem attainable_iff (s : ℂ) :
    (∃ J : Joint, (J : Measure (Level × Level)).map Prod.swap = (J : Measure _) ∧
      first J=second J ∧ 0<weight (combined J) 2 ∧ factorizes J s) ↔ 1/2 ≤ s.re := by
  constructor
  · rintro ⟨J,_,_,pass,h⟩
    exact right_of_isometry pass h
  · intro right
    let a : Level := ⟨Real.sqrt (dilation s),Real.sqrt_nonneg _,
      Real.sqrt_le_one.mpr ((dilation_le_one s).mpr right)⟩
    have sqr : a.val^2=dilation s := Real.sq_sqrt (dilation_pos s).le
    have apos : 0<a.val := Real.sqrt_pos.mpr (dilation_pos s)
    let J := source a
    refine ⟨cross J,cross_swap J,cross_marginals J,?_,?_⟩
    · rw [weight,exponent_two]
      have crossOne := (cross_moments J 1).2.2
      have pairOne := source_shift a 1
      rw [separate_combined,compose_moment _ _ (Nat.cast_nonneg 1),first_source,second_source] at pairOne
      simp only [Nat.cast_one,pow_one] at crossOne pairOne
      rw [crossOne]
      change 0 < moment (combined (source a)) 1 ^ 2
      rw [pairOne,FairGate.gate_mean_one]
      exact pow_pos (mul_pos apos (mul_pos (FairGate.first_mean_pos a) (by norm_num))) _
    · apply (factorizes_iff_nat _ _).mpr
      intro k
      obtain ⟨l,r,product⟩ := cross_moments J k
      rw [product,separate_combined,compose_moment _ _ (Nat.cast_nonneg k),l,r]
      change (moment (combined (source a)) (k:ℝ))^2 = _
      rw [source_shift,mul_pow,← pow_mul,← sqr,Nat.mul_comm k 2,pow_mul]
      ring

/-- When the joint upper transmission equals the independent one, the matched real part
is exactly one half. This includes independent nonblocking filters. -/
theorem isometry_iff_upper_product {J : Joint} {s : ℂ} (pass : 0<weight (combined J) 2)
    (h : factorizes J s) :
    s.re=1/2 ↔ edge (combined J)=edge (first J)*edge (second J) := by
  have pos : 0 < edge (combined J) := by
    have le := upper_moment (combined J) (exponent_nonneg 2)
    change weight (combined J) 2 ≤ edge (combined J)^exponent 2 at le
    rw [exponent_two,Real.rpow_one] at le
    exact pass.trans_le le
  rw [edge_displacement h]
  have nz := (pos.trans_le (combined_edge_le J)).ne'
  constructor
  · intro line
    simp only [dilation,scale,line,sub_self,zero_mul,Real.exp_zero,one_mul]
  · intro matchEdge
    have d : dilation s=1 := mul_right_cancel₀ nz (matchEdge.trans (one_mul _).symm)
    rw [dilation,scale,Real.exp_eq_one_iff,mul_eq_zero] at d
    exact (sub_eq_zero.mp (d.resolve_right log_two_pos.ne')).symm

#print axioms attainable_iff
#print axioms isometry_iff_upper_product
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters
