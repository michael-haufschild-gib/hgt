import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter.Resolution
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CompositionRigidity

/-! # Recovering the prime-gas parameter and its split norm from adjacent interference -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter

open Set Filter
open scoped Topology

private def radius (j : ℕ) : Ioi (0:ℝ) :=
  ⟨1 / ((j:ℝ)+1),show 0 < 1 / ((j:ℝ)+1) by positivity⟩

/-- One sequence, chosen independently of the unknown parameter, resolves a fixed pair
at every positive real part, including at every zeta zero in the strip. -/
theorem resolving_sequence (p : ℕ+) : ∃ Q : ℕ → Polynomial ℝ,
    (∀ j, (Q j).eval (energy p) = 1) ∧ ∀ s : Positive,
      Tendsto (fun j => trace ((Q j)^2) s) atTop (𝓝 (pair s.val p)) := by
  choose Q hQ approx using fun j => approximate_pair (radius j) (radius j) p
  refine ⟨Q,hQ,fun s => ?_⟩
  have small : Tendsto (fun j => (radius j).val) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have err : Tendsto (fun j => (radius j).val*‖s.val‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using small.mul_const ‖s.val‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [small.eventually_lt_const s.property,err.eventually_lt_const hε] with j hj he
  rw [dist_eq_norm]
  exact (approx j s hj.le).trans_lt he

/-- The first two contrasts recover the heat amplitudes at two and three. -/
theorem two_pairs_injective : Function.Injective fun s : ℂ => (pair s 1,pair s 2) := by
  intro s w h
  have h₁ : pair s 1 = pair w 1 := congrArg Prod.fst h
  have h₂ : pair s 2 = pair w 2 := congrArg Prod.snd h
  rw [pair_one,pair_one] at h₁
  have same : heat s 2 = heat w 2 := by linear_combination -h₁
  rw [pair_two,pair_two,same] at h₂
  exact two_prime_heat_injective (Prod.ext same (by linear_combination h₂))

/-- The full sequence of square-polynomial operator traces identifies the complex parameter
even if its unfiltered trace vanishes. -/
theorem trace_family_injective : Function.Injective (fun s : Positive => fun Q : Polynomial ℝ => trace (Q^2) s) := by
  intro s w same
  have equal (p : ℕ+) : pair s.val p = pair w.val p := by
    obtain ⟨Q,_,limit⟩ := resolving_sequence p
    have h : (fun j => trace ((Q j)^2) s) = fun j => trace ((Q j)^2) w :=
      funext fun j => congrFun same (Q j)
    have hs := limit s
    rw [h] at hs
    exact tendsto_nhds_unique hs (limit w)
  exact Subtype.ext (two_pairs_injective (Prod.ext (equal 1) (equal 2)))

private theorem mass_two (s : ℂ) : 2*‖1-pair s 1‖^2 = shellMass s 2 := by
  rw [pair_one,sub_sub_cancel,shellMass_eq]
  rfl

private theorem mass_two_iff (s : ℂ) : shellMass s 2 = 1 ↔ s.re = 1/2 := by
  have he : energy 2 ≠ 0 := (Real.log_pos (by norm_num) : 0 < energy 2).ne'
  rw [shellMass,Real.exp_eq_one_iff,mul_eq_zero,or_iff_left he]
  constructor <;> intro h <;> linarith only [h]

/-- The limit of one sequence of measurements of the original interference operator
gives the split's prime-two probability multiplier and detects isometry on every shell. -/
theorem split_from_traces : ∃ Q : ℕ → Polynomial ℝ, (∀ j, (Q j).eval 0 = 1) ∧ ∀ s : Positive,
    Tendsto (fun j => 2*‖1-trace ((Q j)^2) s‖^2) atTop (𝓝 (shellMass s.val 2)) ∧
    (Tendsto (fun j => 2*‖1-trace ((Q j)^2) s‖^2) atTop (𝓝 1) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = split s.val f x) := by
  obtain ⟨Q,unit,limit⟩ := resolving_sequence 1
  refine ⟨Q,fun j => by simpa [energy] using unit j,fun s => ?_⟩
  have h := (((tendsto_const_nhds (x := (1:ℂ))).sub (limit s)).norm.pow 2).const_mul (2:ℝ)
  rw [mass_two] at h
  refine ⟨h,?_⟩
  rw [split_isometric_iff,←mass_two_iff]
  exact ⟨fun h' => tendsto_nhds_unique h h',fun eqn => eqn ▸ h⟩

/-- Both terms in this RH criterion are measured by the same adjacent-pair apparatus:
the constant filter detects zeros and universal square filters read split normalization. -/
theorem rh_criterion : ∃ Q : ℕ → Polynomial ℝ, (∀ j, (Q j).eval 0 = 1) ∧
    (RiemannHypothesis ↔ ∀ s : OpenStrip, trace 1 ⟨s.val,s.property.1⟩ = 0 →
      Tendsto (fun j => 2*‖1-trace ((Q j)^2) ⟨s.val,s.property.1⟩‖^2) atTop (𝓝 1)) := by
  obtain ⟨Q,unit,criterion⟩ := split_from_traces
  refine ⟨Q,unit,?_⟩
  rw [rh_iff_trace_zero_forces_isometry]
  apply forall_congr'
  intro s
  rw [trace,operator_one,(criterion ⟨s.val,s.property.1⟩).2]

#print axioms rh_criterion
#print axioms resolving_sequence
#print axioms trace_family_injective
#print axioms split_from_traces

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter
