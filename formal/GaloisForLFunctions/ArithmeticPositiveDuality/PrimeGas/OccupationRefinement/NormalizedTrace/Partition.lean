import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Operator
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # One full-gas measurement identifies the real splitting exponent -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open ContinuousLinearMap

private def total (β a : ℝ) (t : TraceTime) := ∑' n, contribution β a t n

private theorem decreasing (β : ℝ) {a b : ℝ} (t : TraceTime) (lt : a<b)
    (ha : Summable (contribution β a t)) (hb : Summable (contribution β b t)) : total β b t < total β a t := by
  have weak (n : ℕ+) : contribution β b t n ≤ contribution β a t n :=
    mul_le_mul_of_nonneg_left (population_antitone t n lt.le) (boltzmann_pos _ n).le
  have strict : contribution β b t 2 < contribution β a t 2 :=
    mul_lt_mul_of_pos_left (population_strict t 2 Nat.one_lt_two lt) (boltzmann_pos _ _)
  exact Summable.tsum_lt_tsum weak strict hb ha

private theorem unit_total (β : Preparation) (t : TraceTime) :
    (total β.val 1 t : ℂ) = riemannZeta ((β.val+t.val : ℝ):ℂ) := by
  have term (n : ℕ+) : contribution β.val 1 t n = boltzmann (β.val+t.val) n := by
    exact (congrArg (fun x : ℝ => boltzmann β.val n * x) (population_one t n)).trans
      (boltzmann_add β.val t.val n).symm
  rw [total,tsum_congr term]
  exact tsum_boltzmann (lt_of_lt_of_le (show (1:ℝ)<t.val from t.property) (le_add_of_nonneg_left β.property))

/-- On their common trace domain, different real splitting exponents give strictly ordered readings. -/
theorem trace_strict (β : Preparation) (t : TraceTime) {s w : ℂ} (lt : s.re<w.re)
    (hs : (measured β s t).IsTraceClass) (hw : (measured β w t).IsTraceClass) :
    (opTrace (measured β w t)).re < (opTrace (measured β s t)).re := by
  rw [measured_trace _ _ _ hs,measured_trace _ _ _ hw]
  exact decreasing β.val t (mul_lt_mul_of_pos_left lt (by norm_num))
    ((summable_iff β.property _ t).mpr ((trace_domain _ _ _).mp hs))
    ((summable_iff β.property _ t).mpr ((trace_domain _ _ _).mp hw))

private theorem on_line (β : Preparation) (t : TraceTime) (s : ℂ) (line : s.re=1/2) :
    (measured β s t).IsTraceClass ∧ opTrace (measured β s t)=riemannZeta ((β.val+t.val:ℝ):ℂ) := by
  have one : 2*s.re=1 := by rw [line]; norm_num
  have cls : (measured β s t).IsTraceClass := by
    apply (trace_domain _ _ _).mpr
    rw [one,max_eq_left zero_le_one,mul_one]
    exact lt_of_lt_of_le (show (1:ℝ)<t.val from t.property) (le_add_of_nonneg_left β.property)
  exact ⟨cls, (measured_trace β s t cls).trans (by rw [one]; exact unit_total β t)⟩

/-- The positive no-emission operator of the full normalized gas gives precisely
its ordinary zeta partition if and only if the split lies on the critical line. -/
theorem zeta_iff (β : Preparation) (t : TraceTime) (s : ℂ) :
    ((measured β s t).IsTraceClass ∧ opTrace (measured β s t)=riemannZeta ((β.val+t.val:ℝ):ℂ))
      ↔ s.re=1/2 := by
  refine ⟨?_,on_line β t s⟩
  rintro ⟨cls,same⟩
  let z : ℂ := ((1/2:ℝ):ℂ)
  have hz : z.re=1/2 := rfl
  obtain ⟨finite,center⟩ := on_line β t z hz
  have equal := congrArg Complex.re (same.trans center.symm)
  obtain lt|eqn|gt := lt_trichotomy s.re z.re
  · exact False.elim ((trace_strict β t lt cls finite).ne equal.symm)
  · exact eqn.trans hz
  · exact False.elim ((trace_strict β t gt finite cls).ne equal)

def unprepared : Preparation := ⟨0,show (0:ℝ) ≤ 0 from le_rfl⟩

/-- The unweighted sum over every prime occupation is finite and equals zeta
at the observation duration precisely on the critical line. -/
theorem unprepared_zeta_iff (t : TraceTime) (s : ℂ) :
    ((measured unprepared s t).IsTraceClass ∧
      opTrace (measured unprepared s t)=riemannZeta (t.val:ℂ)) ↔ s.re=1/2 := by
  simpa only [unprepared,zero_add] using zeta_iff unprepared t s

def twoUnits : TraceTime := ⟨2,show (1:ℝ)<2 from one_lt_two⟩

/-- After two units of time, the unprepared measurement has a finite trace
exactly to the right of one quarter. -/
theorem two_unit_domain (s : ℂ) :
    (measured unprepared s twoUnits).IsTraceClass ↔ 1/4<s.re := by
  rw [trace_domain]
  change (1:ℝ)<0+2*max (2*s.re) 0 ↔ 1/4<s.re
  by_cases h : 0 ≤ 2*s.re
  · rw [max_eq_left h,zero_add]
    constructor <;> intro lt <;> linarith only [lt]
  · rw [max_eq_right (le_of_not_ge h),mul_zero,zero_add]
    constructor <;> intro lt <;> linarith only [h,lt]

/-- One fixed measurement detects the critical line by the value of the Basel sum. -/
theorem two_unit_basel_iff (s : ℂ) :
    ((measured unprepared s twoUnits).IsTraceClass ∧
      opTrace (measured unprepared s twoUnits)=(Real.pi:ℂ)^2/6) ↔ s.re=1/2 := by
  have reading := unprepared_zeta_iff twoUnits s
  rw [show (twoUnits.val:ℂ)=2 from Complex.ofReal_ofNat 2,riemannZeta_two] at reading
  exact reading

#print axioms trace_strict
#print axioms zeta_iff
#print axioms unprepared_zeta_iff
#print axioms two_unit_domain
#print axioms two_unit_basel_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
