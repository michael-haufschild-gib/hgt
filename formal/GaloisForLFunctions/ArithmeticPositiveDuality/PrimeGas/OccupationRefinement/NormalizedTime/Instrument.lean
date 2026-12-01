import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Comparison
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.LossChannel.TraceClass

/-! # Isometric instruments singled out by composition of their vacuum outputs -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime

open ModeCapacities CoassociativeSplitting

def calibrated (s : ℂ) (t : Duration) := gained (gain (raw s t.val)) (raw s t.val)

theorem calibrated_isometric (s : ℂ) (t : Duration) : isometric (calibrated s t) :=
  all_isometric s _ _

def apparatus (s : ℂ) (t : Duration) : Gas →ₗᵢ[ℂ] PairGas := Classical.choose (calibrated_isometric s t)

def vacuum (s : ℂ) (t : Duration) : Gas →L[ℂ] Gas :=
  vacuumSlice ∘L (apparatus s t).toContinuousLinearMap

theorem vacuum_apply (s : ℂ) (t : Duration) (f : Gas) (n : ℕ+) :
    vacuum s t f n = calibrated s t 1 n * f n := by
  change apparatus s t f (1,n)=_
  rw [show apparatus s t f (1,n)=wave (calibrated s t) f (1,n) from
    Classical.choose_spec (calibrated_isometric s t) f (1,n),wave,one_mul]

private theorem on_line (s : Conserving) (t : Duration) : calibrated s.val t = raw s.val t.val :=
  gain_on_line s.val (emit_pos t.property) (survive_pos t.val) s.property

private theorem vacuum_on_line (s : Conserving) (t : Duration) : vacuum s.val t = noEmission s t := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext n
  rw [vacuum_apply,on_line,noEmission_apply]
  exact congrArg (fun w : ℂ => w*f n) (vacuum_heat s.val t.val n)

/-- All these operations arise from isometries. Two consecutive vacuum
projections compose on every wave exactly on the critical line. -/
theorem vacuum_time_iff (s : ℂ) (t r : Duration) :
    vacuum s r ∘L vacuum s t = vacuum s (joined t r) ↔ s.re=1/2 := by
  constructor
  · intro H
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    let n := singlePrime p
    have eqn := congrArg (fun V : Gas →L[ℂ] Gas => V (lp.single 2 n (1:ℂ)) n) H
    have unit : (lp.single 2 n (1:ℂ) : Gas) n=1 := by simp [lp.single_apply]
    simp only [ContinuousLinearMap.comp_apply,vacuum_apply,unit,mul_one] at eqn
    have mass := congrArg (fun z : ℂ => ‖z‖^2) eqn
    simp only [norm_mul,mul_pow] at mass
    apply (calibrated_time s p t r (calibrated_isometric s t) (calibrated_isometric s r)
      (calibrated_isometric s (joined t r))).2.1.mp
    exact (mul_comm _ _).trans mass
  · intro line
    let z : Conserving := ⟨s,line⟩
    change vacuum z.val r ∘L vacuum z.val t = vacuum z.val (joined t r)
    rw [vacuum_on_line,vacuum_on_line,vacuum_on_line]
    have h := noEmission_add z r t
    have swap : (⟨r.val+t.val,show 0<r.val+t.val from add_pos r.property t.property⟩ : Duration)=joined t r :=
      Subtype.ext (add_comm _ _)
    rw [swap] at h
    exact h.symm

def reduced (s : ℂ) (t : Duration) (R : LossChannel.MatrixData) : LossChannel.MatrixData := fun c d =>
  ∑' a, LossChannel.coefficient (calibrated s t) a c d * R (a*c) (a*d)

private theorem reduced_on_line (s : Conserving) (t : Duration) (R : LossChannel.MatrixData) :
    reduced s.val t R=LossChannel.evolve s.val t.val R := by
  unfold reduced
  rw [on_line]
  rfl

/-- The same isometric normalization gives composable survivor matrices
on every trace-class input, and preserves the full Gibbs partition sum. -/
theorem reduced_on_critical_line (s : Conserving) (t r : Duration) :
    (∀ T : {V : Gas →L[ℂ] Gas // V.IsTraceClass},
      reduced s.val r (reduced s.val t (LossChannel.operatorEntries T.val)) =
        reduced s.val (joined t r) (LossChannel.operatorEntries T.val)) ∧
    ∀ z : TracePoint, (∑' n, reduced s.val t (LossChannel.operatorEntries (gibbsOperator z)) n n)=riemannZeta z.val := by
  simp only [reduced_on_line]
  exact ⟨fun T => LossChannel.traceClass_time_law s t r T.property,LossChannel.preserved_zeta s t⟩

#print axioms calibrated_isometric
#print axioms vacuum_time_iff
#print axioms reduced_on_critical_line

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime
