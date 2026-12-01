import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Erasure
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.UniversalResponse.Isometry
import GaloisForLFunctions.RHTower.SoninTimeBandHilbertSchmidt

/-! # Reduced composition on trace-class inputs and the preserved partition sum -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open CoassociativeSplitting ModeCapacities
open scoped ComplexConjugate

def operatorEntries (T : Gas →L[ℂ] Gas) : MatrixData := fun i j =>
  inner ℂ (HilbertSchmidt.lpBasis ℕ+ i) (T (HilbertSchmidt.lpBasis ℕ+ j))

private theorem trace_diagonal {T : Gas →L[ℂ] Gas} (h : T.IsTraceClass) (c d : ℕ+) :
    Summable (fun a : ℕ+ => ‖operatorEntries T (a*c) (a*d)‖) := by
  obtain ⟨S,U,hS,hU,rfl⟩ := h
  let b := HilbertSchmidt.lpBasis ℕ+
  have inj (k : ℕ+) : Function.Injective (fun a : ℕ+ => a*k) := fun _ _ h => mul_right_cancel h
  have left := (hS.adjoint.summable b).comp_injective (inj c)
  have right := (hU.summable b).comp_injective (inj d)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((left.add right).div_const 2)
  intro a
  change ‖inner ℂ (b (a*c)) (S (U (b (a*d))))‖ ≤
    (‖S.adjoint (b (a*c))‖^2+‖U (b (a*d))‖^2)/2
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have bound := norm_inner_le_norm (𝕜 := ℂ) (S.adjoint (b (a*c))) (U (b (a*d)))
  nlinarith only [bound,sq_nonneg (‖S.adjoint (b (a*c))‖-‖U (b (a*d))‖)]

private theorem pulse_bound (s : Conserving) (t : Duration) (a c : ℕ+) : ‖pulse s.val t.val a c‖ ≤ 1 := by
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp
  rw [pulse,kernel_norm s.val (emit_pos t.property) (survive_pos t.val),s.property,
    show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one]
  exact (UniversalResponse.branch_mem (emit_pos t.property) (survive_pos t.val) a c).2

/-- Equality of every survivor matrix entry after one or two time steps
extends to every trace-class input by Hilbert–Schmidt factorization. -/
theorem traceClass_time_law (s : Conserving) (t r : Duration) {T : Gas →L[ℂ] Gas} (h : T.IsTraceClass) :
    evolve s.val r.val (evolve s.val t.val (operatorEntries T)) =
      evolve s.val (t.val+r.val) (operatorEntries T) := by
  funext c d
  apply time_law _ t.property r.property s.property
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (trace_diagonal h c d)
  intro a
  let u : Duration := ⟨t.val+r.val,show 0<t.val+r.val from add_pos t.property r.property⟩
  rw [contribution,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  change ‖pulse s.val u.val a c * conj (pulse s.val u.val a d)‖ ≤ 1
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pulse_bound s u a d)).trans (pulse_bound s u a c)

theorem preserved_trace (s : Conserving) (t : Duration) {T : Gas →L[ℂ] Gas} (h : T.IsTraceClass) :
    (∑' c, evolve s.val t.val (operatorEntries T) c c) = T.opTrace := by
  let C := fun n => operatorEntries T n n
  have normSum : Summable (fun n => ‖C n‖) := by simpa only [mul_one,C] using trace_diagonal h 1 1
  have M (n : ℕ+) : mass (pulse s.val t.val) n=1 :=
    mass_on_line s.val (emit_pos t.property) (survive_pos t.val) s.property n
  have total := sum_histories (pulse s.val t.val) C (by simpa only [M,one_mul] using normSum)
  simp only [M,Complex.ofReal_one,one_mul] at total
  calc
    _ = ∑' c, ∑' a, splitTerm (pulse s.val t.val) C (c,a) := by
      apply tsum_congr
      intro c
      apply tsum_congr
      intro a
      simp only [contribution,coefficient,Complex.mul_conj,Complex.normSq_eq_norm_sq,splitTerm,C]
    _ = ∑' n, C n := total
    _ = T.opTrace := by
      obtain ⟨S,U,hS,hU,eqn⟩ := h
      change (∑' n, inner ℂ _ (T (HilbertSchmidt.lpBasis ℕ+ n))) = _
      rw [eqn,ContinuousLinearMap.opTrace_comp_eq_tsum_basis hS hU (HilbertSchmidt.lpBasis ℕ+)]

/-- The sum of all surviving diagonal entries retains the original
partition function throughout its full trace half-plane. -/
theorem preserved_zeta (s : Conserving) (t : Duration) (z : TracePoint) :
    (∑' c, evolve s.val t.val (operatorEntries (gibbsOperator z)) c c) = riemannZeta z.val := by
  apply (preserved_trace s t ?_).trans (partition_eq_zeta z)
  unfold gibbsOperator
  exact (HilbertSchmidt.isHilbertSchmidt_diagOp _ _).comp_isTraceClass
    (HilbertSchmidt.isHilbertSchmidt_diagOp _ _)

#print axioms traceClass_time_law
#print axioms preserved_trace
#print axioms preserved_zeta

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
