import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Domain
import GaloisForLFunctions.HTGeometry.LpDiagonalMultiplier

/-! # Total no-emission measurement after Gibbs preparation -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace

open NormalizedTime ContinuousLinearMap

abbrev Preparation := Set.Ici (0:ℝ)

private def halfWeight (β : Preparation) (n : ℕ+) : ℂ := (boltzmann (β.val/2) n : ℝ)

private theorem halfWeight_bound (β : Preparation) (n : ℕ+) : ‖halfWeight β n‖ ≤ 1 := by
  rw [halfWeight,Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ n).le]
  have h := boltzmann_antitone n (show 0 ≤ β.val/2 from div_nonneg β.property (by norm_num))
  simpa only [boltzmann,neg_zero,zero_mul,Real.exp_zero] using h

/-- The input is weighted by the square root of its Gibbs weight before emission is measured. -/
def prepared (β : Preparation) (s : ℂ) (t : TraceTime) : Gas →L[ℂ] Gas :=
  vacuum s (duration t) ∘L lpDiagonalCLM (halfWeight β) zero_le_one (halfWeight_bound β)

/-- The trace of this positive operator sums complete-survival probabilities over all occupations. -/
def measured (β : Preparation) (s : ℂ) (t : TraceTime) : Gas →L[ℂ] Gas :=
  (prepared β s t).adjoint ∘L prepared β s t

private theorem on_basis (β : Preparation) (s : ℂ) (t : TraceTime) (n : ℕ+) :
    prepared β s t (HilbertSchmidt.lpBasis ℕ+ n) =
      lp.single 2 n (calibrated s (duration t) 1 n * halfWeight β n) := by
  rw [prepared,HilbertSchmidt.lpBasis_apply,comp_apply,lpDiagonalCLM_single]
  apply lp.ext
  funext j
  rw [vacuum_apply]
  simp only [lp.single_apply,Pi.single_apply]
  split_ifs with h
  · subst j
    rfl
  · rw [mul_zero]

private theorem basis_norm (β : Preparation) (s : ℂ) (t : TraceTime) (n : ℕ+) :
    ‖prepared β s t (HilbertSchmidt.lpBasis ℕ+ n)‖^2 = contribution β.val (2*s.re) t n := by
  rw [on_basis,lp.norm_single (by norm_num),norm_mul,mul_pow,calibrated_population,halfWeight,
    Complex.norm_real,Real.norm_of_nonneg (boltzmann_pos _ n).le,contribution,
    sq,←boltzmann_add,add_halves,mul_comm]

private theorem diagonal (β : Preparation) (s : ℂ) (t : TraceTime) (n : ℕ+) :
    inner ℂ (HilbertSchmidt.lpBasis ℕ+ n) (measured β s t (HilbertSchmidt.lpBasis ℕ+ n)) =
      (contribution β.val (2*s.re) t n : ℂ) := by
  rw [measured,comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,←Complex.ofReal_pow,basis_norm]

private theorem criterion (β : Preparation) (s : ℂ) (t : TraceTime) :
    (measured β s t).IsTraceClass ↔ Summable (contribution β.val (2*s.re) t) := by
  let b := HilbertSchmidt.lpBasis ℕ+
  constructor
  · rintro ⟨A,B,hA,hB,eqn⟩
    have sum := (Complex.hasSum_re (summable_inner_diag_comp hA hB b).hasSum).summable
    refine sum.congr fun n => ?_
    change (inner ℂ (b n) ((A ∘L B) (b n))).re = contribution β.val (2*s.re) t n
    rw [←eqn]
    exact congrArg Complex.re (diagonal β s t n)
  · intro sum
    have hs : (prepared β s t).IsHilbertSchmidt :=
      (isHilbertSchmidt_iff_summable b).mpr (sum.congr fun n => (basis_norm β s t n).symm)
    exact hs.adjoint.comp_isTraceClass hs

/-- Trace class holds on exactly the scalar convergence domain. -/
theorem trace_domain (β : Preparation) (s : ℂ) (t : TraceTime) :
    (measured β s t).IsTraceClass ↔ 1<β.val+t.val*max (2*s.re) 0 :=
  (criterion β s t).trans (summable_iff β.property _ t)

theorem measured_trace (β : Preparation) (s : ℂ) (t : TraceTime) (h : (measured β s t).IsTraceClass) :
    opTrace (measured β s t) = ((∑' n, contribution β.val (2*s.re) t n : ℝ):ℂ) := by
  obtain ⟨A,B,hA,hB,eqn⟩ := h
  rw [eqn,opTrace_comp_eq_tsum_basis hA hB (HilbertSchmidt.lpBasis ℕ+),Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [←eqn,diagonal]

#print axioms trace_domain
#print axioms measured_trace

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace
