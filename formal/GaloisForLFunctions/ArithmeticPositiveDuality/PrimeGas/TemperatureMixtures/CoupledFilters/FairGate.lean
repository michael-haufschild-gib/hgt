import Mathlib.Probability.Distributions.Geometric

/-! # A geometric attenuation paired with a gate that rejects the first level -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FairGate
open MeasureTheory ProbabilityTheory Set

private def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
private theorem half_ne : half ≠ 0 := by
  intro h
  have eqn := congrArg Subtype.val h
  norm_num [half] at eqn

def clock := geometricMeasure half

instance : IsProbabilityMeasure clock := inferInstanceAs (IsProbabilityMeasure (geometricMeasure half))

/-- After the first geometric level, the remaining law is a fresh copy. -/
private theorem step (f : ℕ → ℝ) (hf : ∀ n, f n ∈ Icc (0:ℝ) 1) :
    (∫ n, f n ∂clock) = (1/2)*f 0 + (1/2)*∫ n, f (n+1) ∂clock := by
  have hi : Integrable f clock := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (.of_forall fun n => by rw [Real.norm_of_nonneg (hf n).1]; exact (hf n).2)
  have H := hasSum_integral_geometricMeasure half_ne hi
  have formula (g : ℕ → ℝ) : (∫ n, g n ∂clock) = ∑' n : ℕ, (1/2:ℝ)^n*(1/2)*g n := by
    simpa only [half,show (1:ℝ)-1/2=1/2 by norm_num,smul_eq_mul,clock] using integral_geometricMeasure half_ne g
  have sum : Summable (fun n : ℕ => (1/2:ℝ)^n*(1/2)*f n) := by
    simpa only [half,show (1:ℝ)-1/2=1/2 by norm_num,smul_eq_mul] using H.summable
  rw [formula,formula,sum.tsum_eq_zero_add,pow_zero,one_mul,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

def gate (n : ℕ) : ℝ := if n=0 then 0 else 1

theorem gate_mem (n : ℕ) : gate n ∈ Icc (0:ℝ) 1 := by
  by_cases h : n=0 <;> simp [gate,h]

def transmit (a : unitInterval) (n : ℕ) : ℝ := a.val^n

theorem transmit_mem (a : unitInterval) (n : ℕ) : transmit a n ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg a.property.1 _,pow_le_one₀ a.property.1 a.property.2⟩

private theorem gate_mean {k : ℕ} (hk : k≠0) : (∫ n, gate n^k ∂clock) = 1/2 := by
  rw [step (fun n => gate n^k) (fun n => ⟨pow_nonneg (gate_mem n).1 _,
    pow_le_one₀ (gate_mem n).1 (gate_mem n).2⟩)]
  simp [gate,hk]

/-- Correlation multiplies the kth joint moment by aᵏ relative to the independent product. -/
theorem gate_shift (a : unitInterval) (k : ℕ) :
    (∫ n, (transmit a n)^k * gate n^k ∂clock) =
      a.val^k * ((∫ n, (transmit a n)^k ∂clock)*(∫ n, gate n^k ∂clock)) := by
  by_cases hk : k=0
  · simp [hk]
  let f := fun n => (transmit a n)^k * gate n^k
  have hf (n : ℕ) : f n ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (pow_nonneg (transmit_mem a _).1 _) (pow_nonneg (gate_mem _).1 _),
      mul_le_one₀ (pow_le_one₀ (transmit_mem a _).1 (transmit_mem a _).2) (pow_nonneg (gate_mem _).1 _)
        (pow_le_one₀ (gate_mem _).1 (gate_mem _).2)⟩
  have zero : f 0=0 := by simp [f,gate,hk]
  have succ (n : ℕ) : f (n+1)=a.val^k * (transmit a n)^k := by
    simp only [f,transmit,gate,Nat.succ_ne_zero,if_false,one_pow,mul_one,pow_succ _ n,mul_pow]
    exact mul_comm _ _
  change (∫ n, f n ∂clock) = _
  rw [step f hf,zero,mul_zero,zero_add,gate_mean hk]
  simp_rw [succ]
  rw [integral_const_mul]
  ring

theorem first_mean_pos (a : unitInterval) : 0 < ∫ n, transmit a n ∂clock := by
  rw [step _ (transmit_mem a)]
  have h : 0 ≤ ∫ n, transmit a (n+1) ∂clock := integral_nonneg (fun n => (transmit_mem a (n+1)).1)
  change 0 < (1/2:ℝ)*a.val^0 + _
  rw [pow_zero,mul_one]
  linarith only [h]

theorem gate_mean_one : (∫ n, gate n ∂clock)=1/2 := by
  simpa only [pow_one] using gate_mean (one_ne_zero : (1:ℕ)≠0)

#print axioms gate_shift
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FairGate
