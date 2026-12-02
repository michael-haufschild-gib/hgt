import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Weights
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniqueness of surviving occupations from logarithmic energy moments -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography

open Filter Set NormalizedTrace
open scoped Topology

/-- One survival probability per positive integer, with the product topology. -/
abbrev Population := ℕ+ → Icc (0 : ℝ) 1

def full : Population := fun _ => ⟨1,zero_le_one,le_rfl⟩

def weight (b : TraceTemperature) (k : ℕ) (n : ℕ+) := energy n ^ k * boltzmann b.val n

theorem weight_nonneg (b : TraceTemperature) (k : ℕ) (n : ℕ+) : 0 ≤ weight b k n :=
  mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast n.property)) _) (boltzmann_pos _ _).le

def moment (b : TraceTemperature) (u : Population) (k : ℕ) := ∑' n, weight b k n * (u n).val

private def coeff (u : Population) (n : ℕ) : ℂ :=
  if hn : 0 < n then ((u ⟨n,hn⟩).val : ℂ) else 0

private theorem coeff_at (u : Population) (n : ℕ+) : coeff u n.val = ((u n).val : ℂ) := by
  simp only [coeff,dif_pos n.pos]
  rfl

private theorem abscissa (u : Population) : LSeries.abscissaOfAbsConv (coeff u) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_one_of_isBigO_one
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  simp only [norm_one,mul_one,coeff]
  split_ifs with pos
  · rw [Complex.norm_real,Real.norm_of_nonneg (u ⟨n,pos⟩).property.1]
    exact (u ⟨n,pos⟩).property.2
  · simp

private theorem inside (u : Population) {z : ℂ} (hz : 1 < z.re) :
    LSeries.abscissaOfAbsConv (coeff u) < (z.re : EReal) :=
  (abscissa u).trans_lt (by exact_mod_cast hz)

private theorem log_coeff (u : Population) (n : ℕ+) (k : ℕ) :
    (LSeries.logMul^[k] (coeff u)) n.val = (energy n : ℂ)^k * (u n).val := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using coeff_at u n
  | succ k ih =>
    rw [Function.iterate_succ_apply',LSeries.logMul,ih,←Complex.natCast_log,pow_succ']
    change (energy n : ℂ) * (_ * _) = _ * _
    rw [mul_assoc]

private theorem log_term (u : Population) (n : ℕ+) (k : ℕ) (b : TraceTemperature) :
    LSeries.term (LSeries.logMul^[k] (coeff u)) (b.val : ℂ) n.val =
      ((weight b k n * (u n).val : ℝ) : ℂ) := by
  have ht : (boltzmann b.val n : ℂ) = heat (b.val : ℂ) n := by
    simp only [boltzmann,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [LSeries.term_of_ne_zero n.ne_zero,log_coeff,weight,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,ht,heat_eq_cpow,Complex.cpow_neg,div_eq_mul_inv]
  ring

theorem moment_summable (b : TraceTemperature) (u : Population) (k : ℕ) :
    Summable (fun n => weight b k n * (u n).val) := by
  have sum : Summable (LSeries.term (LSeries.logMul^[k] (coeff u)) (b.val : ℂ)) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact inside u b.property
  have hs := sum.comp_injective PNat.coe_injective
  exact (Complex.hasSum_re hs.hasSum).summable.congr fun n => congrArg Complex.re (log_term u n k b)

theorem weight_summable (b : TraceTemperature) (k : ℕ) : Summable (weight b k) := by
  simpa only [full,mul_one] using moment_summable b full k

private theorem derivatives (b : TraceTemperature) (u : Population) (k : ℕ) :
    iteratedDeriv k (LSeries (coeff u)) (b.val : ℂ) = (-1 : ℂ)^k * (moment b u k : ℂ) := by
  rw [LSeries_iteratedDeriv k (inside u (z := (b.val : ℂ)) b.property),LSeries,moment,
    ←tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _),Complex.ofReal_tsum]
  exact congrArg ((-1:ℂ)^k * ·) (tsum_congr fun n => log_term u n k b)

/-- The ordinary energy moments are the signed derivatives of zeta. -/
theorem ordinary_derivatives (b : TraceTemperature) (k : ℕ) :
    iteratedDeriv k riemannZeta (b.val : ℂ) = (-1 : ℂ)^k * (moment b full k : ℂ) := by
  have eqn : riemannZeta =ᶠ[𝓝 (b.val : ℂ)] LSeries (coeff full) := by
    filter_upwards [Complex.continuous_re.continuousAt.tendsto.eventually_const_lt
      (show (1:ℝ) < (b.val : ℂ).re from b.property)] with z hz
    rw [←LSeries_one_eq_riemannZeta hz]
    apply LSeries_congr
    intro n hn
    simp only [coeff,full,dif_pos (Nat.pos_of_ne_zero hn),Pi.one_apply,Complex.ofReal_one]
  exact (eqn.iteratedDeriv_eq k).trans (derivatives b full k)

/-- At one fixed finite temperature, equal energy moments force each individual population to agree. -/
theorem moment_injective (b : TraceTemperature) : Function.Injective (moment b) := by
  intro u v same
  let U := {z : ℂ | 1 < z.re}
  have hol (w : Population) : AnalyticOnNhd ℂ (LSeries (coeff w)) U :=
    fun z hz => LSeries_analyticOnNhd _ z (inside w hz)
  have hb : (b.val : ℂ) ∈ U := b.property
  have du (k : ℕ) : iteratedDeriv k (LSeries (coeff u)) (b.val : ℂ) =
      iteratedDeriv k (LSeries (coeff v)) (b.val : ℂ) := by rw [derivatives,derivatives,same]
  have germ : LSeries (coeff u) =ᶠ[𝓝 (b.val : ℂ)] LSeries (coeff v) := by
    have hu := ((hol u) _ hb).hasFPowerSeriesAt.eventually_hasSum_sub
    have hv := ((hol v) _ hb).hasFPowerSeriesAt.eventually_hasSum_sub
    simp_rw [du] at hu
    filter_upwards [hu,hv] with _ h₁ h₂
    exact h₁.unique h₂
  have agree := (hol u).eqOn_of_preconnected_of_eventuallyEq (hol v)
    (convex_halfSpace_re_gt 1).isPreconnected hb germ
  have tail : (fun x : ℝ => LSeries (coeff u) (x : ℂ)) =ᶠ[atTop] fun x => LSeries (coeff v) (x : ℂ) :=
    (eventually_gt_atTop (1:ℝ)).mono fun x hx => agree (show (x:ℂ) ∈ U from hx)
  funext n
  apply Subtype.ext
  apply Complex.ofReal_injective
  rw [←coeff_at,←coeff_at]
  exact LSeries.eq_of_LSeries_eventually_eq ((abscissa _).trans_lt (EReal.coe_lt_top 1))
    ((abscissa _).trans_lt (EReal.coe_lt_top 1)) tail n.ne_zero

#print axioms moment_summable
#print axioms ordinary_derivatives
#print axioms moment_injective

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography
