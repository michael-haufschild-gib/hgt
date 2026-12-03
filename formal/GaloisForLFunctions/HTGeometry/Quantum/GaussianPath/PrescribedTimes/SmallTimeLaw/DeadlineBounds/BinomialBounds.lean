import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Enclosing an event probability from positive moments -/

open MeasureTheory Set Filter Topology
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
noncomputable section

/-- The binomial sum for the integral of (1-(1-v)^r), using moments
of orders one through (r). The zeroth moment is the unknown mass. -/
def binomialSum (r : ℕ) (mom : ℕ → ℝ) : ℝ :=
  -(∑ j ∈ Finset.range r, ((-1:ℝ)^(j+1) * (r.choose (j+1):ℝ)) * mom j)

private theorem binomial_kernel (r : ℕ) (v : ℝ) :
    1-(1-v)^r=binomialSum r (fun j => v^(j+1)) := by
  have h := add_pow (-v) 1 r
  rw [Finset.sum_range_succ'] at h
  have he (j : ℕ) : (-v)^(j+1)*(r.choose (j+1):ℝ) =
      ((-1:ℝ)^(j+1)*(r.choose (j+1):ℝ))*v^(j+1) := by
    rw [neg_pow v,mul_right_comm]
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,he] at h
  rw [sub_eq_add_neg 1 v,add_comm 1 (-v),h,binomialSum]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem bounded_power {f : X → ℝ} (hf : Measurable f) (h : ∀ x, f x∈Icc 0 1) (r : ℕ) :
    Integrable (fun x => f x^r) μ := by
  apply (integrable_const (1:ℝ)).mono' (hf.pow_const r).aestronglyMeasurable
  exact Eventually.of_forall fun x => (Real.norm_of_nonneg (pow_nonneg (h x).1 _)).trans_le
    (pow_le_one₀ (h x).1 (h x).2)

private theorem residual (v : X → ℝ) (hv : Measurable v) (h : ∀ x, v x∈Icc 0 1) (r : ℕ) :
    μ.real univ - binomialSum r (fun j => ∫ x, v x^(j+1) ∂μ) = ∫ x, (1-v x)^r ∂μ := by
  let c (j : ℕ) := (-1:ℝ)^(j+1)*(r.choose (j+1):ℝ)
  have hp : ∫ x, 1-(1-v x)^r ∂μ = binomialSum r (fun j => ∫ x, v x^(j+1) ∂μ) := by
    simp only [binomial_kernel,binomialSum,integral_neg]
    congr 1
    rw [integral_finsetSum _ (fun j _ => (bounded_power hv h (j+1)).const_mul (c j))]
    simp only [integral_const_mul,c]
  have hi : Integrable (fun x => (1-v x)^r) μ := bounded_power (measurable_const.sub hv)
    (fun x => ⟨sub_nonneg.mpr (h x).2,sub_le_self _ (h x).1⟩) r
  rw [integral_sub (integrable_const (1:ℝ)) hi,integral_const,
    smul_eq_mul,mul_one] at hp
  linarith only [hp]

/-- Binomial sums of restricted positive moments recover the event mass.
The residual for the full probability space bounds the error for every
event at once and tends to zero. -/
theorem moment_bounds [IsProbabilityMeasure μ] (A : Set X) (v : X → ℝ)
    (hv : Measurable v) (h : ∀ x, v x∈Ioc 0 1) :
    let a (j : ℕ) := ∫ x in A, v x^(j+1) ∂μ
    let b (j : ℕ) := ∫ x, v x^(j+1) ∂μ
    (∀ r, μ.real A-binomialSum r a∈Icc 0 (1-binomialSum r b)) ∧
      Tendsto (fun r => 1-binomialSum r b) atTop (𝓝 0) := by
  intro a b
  have hv' (x) : v x∈Icc 0 1 := ⟨(h x).1.le,(h x).2⟩
  let f (x : X) := 1-v x
  have hf : Measurable f := measurable_const.sub hv
  have hf' (x) : f x∈Icc 0 1 := ⟨sub_nonneg.mpr (h x).2,sub_le_self _ (h x).1.le⟩
  have full (r) : 1-binomialSum r b=∫ x, (f x)^r ∂μ := by
    simpa only [probReal_univ] using residual (μ:=μ) v hv hv' r
  constructor
  · intro r
    have part : μ.real A-binomialSum r a=∫ x in A, (f x)^r ∂μ := by
      simpa only [measureReal_restrict_apply MeasurableSet.univ,univ_inter] using
        residual (μ:=μ.restrict A) v hv hv' r
    rw [part,full]
    exact ⟨integral_nonneg (fun x => pow_nonneg (hf' x).1 _),
      setIntegral_le_integral (bounded_power hf hf' r) (Eventually.of_forall fun x => pow_nonneg (hf' x).1 _)⟩
  · simp only [full]
    have hh := tendsto_integral_of_dominated_convergence (μ:=μ) (f:=fun _ : X => (0:ℝ))
      (fun _ => (1:ℝ)) (fun r => (hf.pow_const r).aestronglyMeasurable) (integrable_const _)
      (fun r => Eventually.of_forall fun x =>
        (Real.norm_of_nonneg (pow_nonneg (hf' x).1 r)).trans_le (pow_le_one₀ (hf' x).1 (hf' x).2))
      (Eventually.of_forall fun x => tendsto_pow_atTop_nhds_zero_of_lt_one (hf' x).1
        (sub_lt_self 1 (h x).1))
    simpa only [integral_zero] using hh

end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
