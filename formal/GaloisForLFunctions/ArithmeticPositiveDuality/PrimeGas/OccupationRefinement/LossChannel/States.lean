import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.Detector

/-! # Reduced time evolution of finite density matrices and Hilbert-space waves -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel

open ModeCapacities CoassociativeSplitting
open scoped ComplexConjugate

private theorem finite_terms (s : ℂ) (t : ℝ) (R : FiniteMatrix) (c d : ℕ+) :
    Summable (fun a => ‖contribution s t (entries R) c d a‖) := by
  let pair (a : ℕ+) := (a*c,a*d)
  have inj : Function.Injective pair := fun a b h =>
    mul_right_cancel (show a*c=b*c from congrArg Prod.fst h)
  have relevant := R.hasFiniteSupport.preimage inj.injOn
  apply summable_of_ne_finset_zero (s := relevant.toFinset)
  intro a ha
  have absent : R (pair a) = 0 := by
    by_contra h
    exact ha (relevant.mem_toFinset.mpr h)
  change ‖coefficient (pulse s t) a c d * R (pair a)‖ = 0
  rw [absent,mul_zero,norm_zero]

/-- Equality of the two reduced maps on all finite occupation matrices
at fixed positive durations is equivalent to the critical line. -/
theorem finite_time_iff (s : ℂ) {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    (∀ R : FiniteMatrix, evolve s r (evolve s t (entries R)) = evolve s (t+r) (entries R)) ↔ s.re=1/2 := by
  constructor
  · intro h
    apply line_of_cut s ht hr (n := 2) (by norm_num)
    exact congrArg (fun F : MatrixData => F 1 1) (h (occupied 2))
  · intro line R
    funext c d
    exact time_law s ht hr line _ c d (finite_terms s (t+r) R c d)

/-- Environment wave at one fixed value of the surviving integer. -/
def column (s : Conserving) (t : Duration) (c : ℕ+) : Gas →L[ℂ] Gas :=
  _root_.RHTower.lpCoordinatePullback (fun a : ℕ+ => (a,c)) (fun _ _ h => congrArg Prod.fst h) ∘L
    (instrument s t).toContinuousLinearMap

theorem column_apply (s : Conserving) (t : Duration) (c : ℕ+) (f : Gas) (a : ℕ+) :
    column s t c f a = pulse s.val t.val a c * f (a*c) := by
  change instrument s t f (a,c) = _
  rw [instrument_apply,wave,pulse]

def rankOne (f g : Gas) : MatrixData := fun c d => f c * conj (g d)

/-- Taking the inner product over the emitted environment gives the actual
partial trace on an arbitrary rank-one input, including its off-diagonal entries. -/
theorem reduced_sum (s : Conserving) (t : Duration) (f g : Gas) (c d : ℕ+) :
    HasSum (contribution s.val t.val (rankOne f g) c d)
      (inner ℂ (column s t d g) (column s t c f)) := by
  apply (lp.hasSum_inner (𝕜 := ℂ) (column s t d g) (column s t c f)).congr_fun
  intro a
  rw [RCLike.inner_apply, column_apply, column_apply, map_mul]
  unfold contribution coefficient rankOne
  ring

theorem partial_trace (s : Conserving) (t : Duration) (f g : Gas) (c d : ℕ+) :
    evolve s.val t.val (rankOne f g) c d = inner ℂ (column s t d g) (column s t c f) :=
  (reduced_sum s t f g c d).tsum_eq

theorem wave_time_law (s : Conserving) (t r : Duration) (f g : Gas) :
    evolve s.val r.val (evolve s.val t.val (rankOne f g)) = evolve s.val (t.val+r.val) (rankOne f g) := by
  funext c d
  exact time_law s.val t.property r.property s.property _ c d
    (reduced_sum s ⟨t.val+r.val,show 0<t.val+r.val from add_pos t.property r.property⟩ f g c d).summable.norm

#print axioms finite_time_iff
#print axioms partial_trace
#print axioms wave_time_law

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel
