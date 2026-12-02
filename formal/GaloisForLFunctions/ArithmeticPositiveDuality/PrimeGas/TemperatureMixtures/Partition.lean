import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Amplitudes

/-! # Partition operators for shared-temperature prime gases -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures

open MeasureTheory OccupationRefinement.NormalizedTrace

theorem weight_mem (μ : Law) (n : ℕ+) : weight μ n ∈ Set.Icc (0:ℝ) 1 := by
  have h := exponent_nonneg n
  refine ⟨integral_nonneg fun r => Real.rpow_nonneg r.property.1 _,?_⟩
  have le := integral_mono (integrable_cont μ (continuous_power h))
    (integrable_const (μ := (μ : Measure Level)) (1:ℝ))
    (fun r => Real.rpow_le_one r.property.1 r.property.2 h)
  simpa only [weight,moment,integral_const,probReal_univ,one_smul] using le

theorem weight_antitone (μ : Law) : Antitone (weight μ) := by
  intro i j h
  apply integral_mono (integrable_cont μ (continuous_power (exponent_nonneg j)))
    (integrable_cont μ (continuous_power (exponent_nonneg i)))
  exact fun r => Real.rpow_le_rpow_of_exponent_ge' r.property.1 r.property.2 (exponent_nonneg i)
    (exponent_mono.monotone h)

section Diagonal

variable {ι : Type*}

private def root (u : ι → ℂ) (n : ι) := u n ^ (2⁻¹ : ℂ)

private theorem root_sq (u : ι → ℂ) (n : ι) : root u n ^ 2 = u n := by
  rw [root,←Complex.cpow_mul_ofNat]; norm_num

private theorem square_summable (u : ι → ℂ) (h : Summable fun n => ‖u n‖) :
    Summable fun n => ‖root u n‖^2 := h.congr fun n => by rw [←norm_pow,root_sq]

variable [DecidableEq ι]

/-- An absolutely summable complex diagonal, factored into two Hilbert–Schmidt operators. -/
def diagonal (u : ι → ℂ) (h : Summable fun n => ‖u n‖) :=
  let B := HilbertSchmidt.diagOp (root u) (square_summable u h)
  B ∘L B

theorem diagonal_apply (u : ι → ℂ) (h : Summable fun n => ‖u n‖) (f : lp (fun _ : ι => ℂ) 2) (n : ι) :
    diagonal u h f n = u n*f n := by
  rw [diagonal,ContinuousLinearMap.comp_apply,HilbertSchmidt.diagOp_apply,HilbertSchmidt.diagOp_apply,
    ←mul_assoc,←sq,root_sq]

theorem diagonal_trace (u : ι → ℂ) (h : Summable fun n => ‖u n‖) :
    ContinuousLinearMap.opTrace (diagonal u h) = ∑' n, u n := by
  rw [diagonal,HilbertSchmidt.opTrace_diagOp_comp]
  exact tsum_congr fun n => by rw [←sq,root_sq]

end Diagonal

def traceDomain (μ : Law) (s : ℂ) := Summable fun n => ‖dampedHeat μ s n‖

def gibbs (μ : Law) (s : ℂ) (hs : traceDomain μ s) : Gas →L[ℂ] Gas := diagonal _ hs

theorem gibbs_apply (μ : Law) (s : ℂ) (hs : traceDomain μ s) (f : Gas) (n : ℕ+) :
    gibbs μ s hs f n = dampedHeat μ s n*f n := diagonal_apply _ _ _ _

/-- Every temperature law has an ordinary partition operator on Re(s)>1. -/
theorem base_domain (μ : Law) (s : ℂ) (hs : 1 < s.re) : traceDomain μ s := by
  apply ((summable_boltzmann_iff _).mpr hs).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [dampedHeat,norm_mul,Complex.norm_real,Real.norm_of_nonneg (weight_mem μ n).1,norm_heat]
  exact mul_le_of_le_one_left (boltzmann_pos s.re n).le (weight_mem μ n).2

theorem shifted_domain (r : Level) (hr : 0 < r.val) (s : ℂ) :
    traceDomain (single r) s ↔ 1 < (s+(temperature r:ℂ)).re := by
  simp only [traceDomain,single_heat r hr,norm_heat]
  exact summable_boltzmann_iff _

/-- The partition trace and its full half-plane of convergence translate together. -/
theorem shifted_partition (r : Level) (hr : 0 < r.val) (s : ℂ) (h : traceDomain (single r) s) :
    ContinuousLinearMap.opTrace (gibbs (single r) s h) = riemannZeta (s+(temperature r:ℂ)) := by
  let z : {z : ℂ // 1 < z.re} := ⟨s+(temperature r:ℂ),(shifted_domain r hr s).mp h⟩
  have same : gibbs (single r) s h = gibbsOperator z := by
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext n
    rw [gibbs_apply,gibbsOperator_apply,single_heat r hr]
  rw [same,partition_eq_zeta]

theorem vacuum_domain (s : ℂ) : traceDomain (single vacuum) s := by
  have h : Summable (fun n : ℕ+ => if n=1 then (1:ℂ) else 0) := (hasSum_ite_eq _ _).summable
  exact h.norm.congr fun n => congrArg norm (vacuum_heat s n).symm

/-- The zero-temperature endpoint is the vacuum projection and has partition trace one everywhere. -/
theorem vacuum_partition (s : ℂ) :
    (∀ (f : Gas) n, gibbs (single vacuum) s (vacuum_domain s) f n = if n=1 then f n else 0) ∧
    ContinuousLinearMap.opTrace (gibbs (single vacuum) s (vacuum_domain s)) = 1 := by
  constructor
  · intro f n
    rw [gibbs_apply,vacuum_heat]
    split <;> simp
  · rw [gibbs,diagonal_trace]
    simp only [vacuum_heat]
    exact (hasSum_ite_eq (1:ℕ+) (1:ℂ)).tsum_eq

#print axioms base_domain
#print axioms shifted_domain
#print axioms shifted_partition
#print axioms vacuum_partition

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures
