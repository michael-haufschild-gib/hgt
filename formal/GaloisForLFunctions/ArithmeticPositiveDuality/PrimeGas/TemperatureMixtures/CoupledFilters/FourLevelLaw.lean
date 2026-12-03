import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Joint
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FourLevels
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Correlated filters with exactly the independent split readings -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FourLevels
open MeasureTheory Set TransmissionTails
open scoped ENNReal

abbrev Parameter := Set.Icc (-1:ℝ) (1/2)

/-- Transmissions lie at equal intervals in log energy. -/
def level (i : Index) : Level :=
  ⟨(1/2:ℝ)^i.val,pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

private def atom (w : Index × Index) : Level × Level := (level w.1,level w.2)

private def pmf (t : Parameter) : PMF (Index × Index) :=
  PMF.ofFintype (fun w => ENNReal.ofReal (entry t.val w.1 w.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => (nonnegative_iff t.val).mpr t.property w.1 w.2),
      total,ENNReal.ofReal_one])

def joint (t : Parameter) : Joint :=
  ProbabilityMeasure.map (⟨(pmf t).toMeasure,inferInstance⟩ : ProbabilityMeasure (Index × Index))
    (Measurable.of_discrete (f:=atom)).aemeasurable

private theorem integrate (t : Parameter) (f : Level × Level → ℝ) (hf : Measurable f) :
    (∫ w, f w ∂(joint t : Measure _)) = ∑ i, ∑ j, entry t.val i j*f (level i,level j) := by
  change (∫ w, f w ∂(pmf t).toMeasure.map atom) = _
  rw [integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable]
  have hi : Integrable (fun w => f (atom w)) (pmf t).toMeasure :=
    (continuous_of_discreteTopology : Continuous (fun w => f (atom w))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_fintype hi,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (entry t.val i j)).toReal * f _ = _
  rw [ENNReal.toReal_ofReal ((nonnegative_iff t.val).mpr t.property i j)]
  rfl

/-- Each actual joint measure is invariant under exchange of the two filters. -/
theorem swap_law (t : Parameter) :
    (joint t : Measure (Level × Level)).map Prod.swap = (joint t : Measure _) := by
  apply Measure.ext
  intro A hA
  apply (measureReal_eq_measureReal_iff).mp
  let f := A.indicator (1 : Level × Level → ℝ)
  have hf : Measurable f := measurable_one.indicator hA
  rw [← integral_indicator_one hA,← integral_indicator_one hA]
  change (∫ w, f w ∂(joint t : Measure (Level × Level)).map Prod.swap) = ∫ w, f w ∂(joint t : Measure _)
  rw [integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable,
    integrate t (fun w => f w.swap) (hf.comp measurable_swap),integrate t f hf,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (· * f (level i,level j)) (symmetric t.val j i)

private theorem kernel (t : Parameter) (a b : ℕ) :
    (∫ w : Level × Level, w.1.val^a*w.2.val^b ∂(joint t : Measure _)) =
      response (entry t.val) ((1/2:ℝ)^a) ((1/2:ℝ)^b) := by
  rw [integrate _ _ (by fun_prop)]
  unfold response
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change entry _ _ _ * (((1/2:ℝ)^i.val)^a * ((1/2:ℝ)^j.val)^b) =
    entry _ _ _ * (((1/2:ℝ)^a)^i.val) * (((1/2:ℝ)^b)^j.val)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm i.val a,Nat.mul_comm j.val b,mul_assoc]

private theorem marginal_powers (t : Parameter) (k : ℕ) :
    (∫ r : Level, r.val^k ∂(first (joint t) : Measure _)) = uniformMean ((1/2:ℝ)^k) ∧
    (∫ r : Level, r.val^k ∂(second (joint t) : Measure _)) = uniformMean ((1/2:ℝ)^k) := by
  constructor
  · change (∫ r : Level, r.val^k ∂(joint t : Measure (Level × Level)).map Prod.fst) = _
    rw [integral_map measurable_fst.aemeasurable (measurable_subtype_coe.pow_const k).aestronglyMeasurable]
    simpa only [pow_zero,mul_one] using (kernel t k 0).trans (by
      simpa only [pow_zero] using (marginals t.val ((1/2:ℝ)^k)).1)
  · change (∫ r : Level, r.val^k ∂(joint t : Measure (Level × Level)).map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable (measurable_subtype_coe.pow_const k).aestronglyMeasurable]
    simpa only [pow_zero,one_mul] using (kernel t 0 k).trans (by
      simpa only [pow_zero] using (marginals t.val ((1/2:ℝ)^k)).2)

theorem same_marginals (t u : Parameter) :
    first (joint t)=first (joint u) ∧ second (joint t)=first (joint u) := by
  constructor
  · exact GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq _ _ fun k =>
      (marginal_powers t k).1.trans (marginal_powers u k).1.symm
  · exact GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq _ _ fun k =>
      (marginal_powers t k).2.trans (marginal_powers u k).1.symm

/-- Every member of the family has exactly the independent product transmission law. -/
theorem independent_product (t : Parameter) :
    combined (joint t)=compose (first (joint t)) (second (joint t)) := by
  apply GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq
  intro k
  have left := combined_moment (joint t) (a:=(k:ℝ)) (Nat.cast_nonneg _)
  have right := compose_moment (first (joint t)) (second (joint t)) (a:=(k:ℝ)) (Nat.cast_nonneg _)
  simp only [moment,Real.rpow_natCast] at left right
  rw [left,right,kernel,diagonal,(marginal_powers t k).1,(marginal_powers t k).2,sq]

/-- A mixed measurement, reusing the second transmission twice, determines the parameter. -/
theorem reused_injective :
    Function.Injective (fun t : Parameter =>
      ∫ w : Level × Level, w.1.val*w.2.val^2 ∂(joint t : Measure _)) := by
  intro t u h
  have read (b : Parameter) := kernel b 1 2
  simp only [pow_one] at read
  dsimp only at h
  rw [read t,read u] at h
  exact Subtype.ext (asymmetric_injective (by norm_num : (1/2:ℝ)≠1)
    (by norm_num : (1/2:ℝ)^2≠1) (by norm_num : (1/2:ℝ)≠(1/2:ℝ)^2) h)

theorem correlated {t : Parameter} (ht : t.val≠0) : joint t ≠ separate (joint t) := by
  intro h
  have mixed := congrArg (fun L : Joint => ∫ w : Level × Level, w.1.val*w.2.val^2 ∂(L : Measure _)) h
  change _ = ∫ w : Level × Level, w.1.val*w.2.val^2 ∂
    (first (joint t) : Measure Level).prod (second (joint t) : Measure Level) at mixed
  rw [integral_prod_mul (fun r : Level => r.val) (fun r : Level => r.val^2)] at mixed
  have left := kernel t 1 2
  have m := (marginal_powers t 1).1
  simp only [pow_one] at m left
  change (∫ w : Level × Level, w.1.val*w.2.val^2 ∂(joint t : Measure _)) = _ at mixed
  rw [left,m,(marginal_powers t 2).2,response_eq] at mixed
  apply ht
  linarith only [mixed]

/-- Exchange symmetry and independent factorization on every shell coexist with genuine
correlation. A single asymmetric measurement separates the examples. -/
theorem correlated_factorization :
    ∃ J : Joint, (J : Measure (Level × Level)).map Prod.swap = (J : Measure _) ∧ J≠separate J ∧
      ∀ (s : ℂ), s.re=1/2 → ∀ n, outputMass (combined J) s n=
        outputMass (first J) s n*outputMass (second J) s n := by
  let t : Parameter := ⟨1/2,by constructor <;> norm_num⟩
  exact ⟨joint t,swap_law t,correlated (t:=t) (by norm_num [t]),fun s hs =>
    (critical_factorization _ s hs).mpr (independent_product t)⟩

#print axioms independent_product
#print axioms reused_injective
#print axioms correlated_factorization
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.FourLevels
