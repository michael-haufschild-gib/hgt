import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # A normalized branching law for strictly positive transmissions -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
open MeasureTheory Finset
open scoped ENNReal

/-- Probability of n internal nodes in the critical binary branching law. -/
def mass (n : ℕ) : ℝ := (catalan n:ℝ)/(2*4^n)

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity

private def central (n : ℕ) := (n.centralBinom:ℝ)/(4:ℝ)^n

private theorem mass_difference (n : ℕ) : mass n = central n-central (n+1) := by
  have c : ((n:ℝ)+1)*(catalan n:ℝ) = (n.centralBinom:ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have b : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have cancel : ((n:ℝ)+1)*(((n+1).centralBinom:ℝ)-(4*(n.centralBinom:ℝ)-2*(catalan n:ℝ)))=0 := by
    linarith only [b,c]
  have next := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left (by positivity))
  rw [mass,central,central,pow_succ,next]
  field_simp
  ring

theorem mass_summable : Summable mass := by
  apply summable_of_sum_range_le (c:=1) mass_nonneg
  have cancel (n : ℕ) : ∑ j ∈ range n, mass j = 1-central n := by
    induction n with
    | zero => norm_num [central]
    | succ n ih => rw [sum_range_succ,ih,mass_difference]; ring
  intro n
  rw [cancel]
  exact sub_le_self _ (by unfold central; positivity)

/-- The two descendants have independent indices; the new internal node costs one unit. -/
theorem mass_succ (n : ℕ) :
    mass (n+1) = (1/2)*∑ ij ∈ antidiagonal n, mass ij.1*mass ij.2 := by
  rw [mass,catalan_succ',Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro ij hij
  have powers : (4:ℝ)^n = 4^ij.1 * 4^ij.2 := by rw [← pow_add,mem_antidiagonal.mp hij]
  rw [Nat.cast_mul,pow_succ,powers,mass,mass]
  field_simp
  ring

def generating (x : ℝ) := ∑' n, mass n*x^n

theorem generating_eq {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    generating x = (1+x*(generating x)^2)/2 := by
  let f := fun n : ℕ => mass n*x^n
  have nn (n : ℕ) : 0≤f n := mul_nonneg (mass_nonneg _) (pow_nonneg hx.1 _)
  have h : Summable f := mass_summable.of_nonneg_of_le nn
    (fun n => mul_le_of_le_one_right (mass_nonneg n) (pow_le_one₀ hx.1 hx.2))
  have hn : Summable fun n => ‖f n‖ := by simpa only [Real.norm_of_nonneg (nn _)] using h
  have conv := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn
  have step (n : ℕ) : f (n+1) = (x/2)*∑ ij ∈ antidiagonal n, f ij.1*f ij.2 := by
    change mass (n+1)*x^(n+1) = _
    rw [mass_succ,pow_succ,mul_assoc,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro ij hij
    dsimp only [f]
    rw [← mem_antidiagonal.mp hij,pow_add]
    ring
  have zero : f 0=1/2 := by norm_num [f,mass]
  have identity := h.tsum_eq_zero_add
  simp_rw [step] at identity
  rw [zero,tsum_mul_left,← conv] at identity
  change (∑' n, f n) = (1+x*(∑' n, f n)^2)/2
  linarith only [identity]

theorem mass_total : ∑' n, mass n=1 := by
  have h := generating_eq (x:=1) ⟨zero_le_one,le_rfl⟩
  have z : (generating 1-1)^2=0 := by linarith only [h]
  have eqn := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp z)
  simpa only [generating,one_pow,mul_one] using eqn

private def indices : PMF ℕ := ⟨fun n => ENNReal.ofReal (mass n),by
  have norm : (∑' n, ENNReal.ofReal (mass n))=1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg mass_nonneg mass_summable,mass_total,ENNReal.ofReal_one]
  exact norm ▸ (ENNReal.summable (f:=fun n => ENNReal.ofReal (mass n))).hasSum⟩

def indexLaw : Measure ℕ := indices.toMeasure
instance : IsProbabilityMeasure indexLaw := inferInstanceAs (IsProbabilityMeasure indices.toMeasure)

theorem generating_integral {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∫ n : ℕ, x^n ∂indexLaw) = generating x := by
  have hi : Integrable (fun n : ℕ => x^n) indexLaw :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun n => by
      rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2)
  rw [integral_countable hi,generating]
  apply tsum_congr
  intro n
  change (indices.toMeasure {n}).toReal * x^n = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact congrArg (· * x^n) (ENNReal.toReal_ofReal (mass_nonneg n))

#print axioms generating_eq
#print axioms mass_total
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
