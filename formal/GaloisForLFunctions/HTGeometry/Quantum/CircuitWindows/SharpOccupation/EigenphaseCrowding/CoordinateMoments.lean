import GaloisForLFunctions.HTGeometry.DiscreteWeylCriterion
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Matrix.Basic

/-! # Spectral averaging over one diagonal phase -/

open AddCircle MeasureTheory Matrix Polynomial
namespace GaloisForLFunctions.HTGeometry.SharpOccupation.EigenphaseCrowding
noncomputable section

private theorem mean_eval (p : ℂ[X]) :
    (∫ t : UnitAddCircle, p.eval (fourier 1 t) ∂haarAddCircle)=p.eval 0 := by
  have hint (q : ℂ[X]) : Integrable (fun t : UnitAddCircle => q.eval (fourier 1 t)) haarAddCircle :=
    (q.continuous.comp (fourier 1).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow (n : ℕ) (t : UnitAddCircle) : fourier 1 t^n=fourier (n:ℤ) t := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add,integral_add (hint p) (hint q),hp,hq]
  | monomial n a =>
    simp only [eval_monomial,hpow,integral_const_mul,DiscreteWeyl.integral_fourier]
    cases n with
    | zero => simp
    | succ n =>
      have hn : ((n+1:ℕ):ℤ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
      simp only [if_neg hn,zero_pow (Nat.succ_ne_zero _),mul_zero]

/-- Averaging just the phase on column j kills every positive spectral
moment measured at that coordinate, with the target and all other phases fixed.
The rightmost factor of the power makes its j-th column vanish at phase zero. -/
theorem coordinate_moment {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (z : I → ℂ) (j : I) (n : ℕ) :
    (∫ t : UnitAddCircle, ((A*diagonal (Function.update z j (fourier 1 t)))^(n+1)) j j ∂haarAddCircle)=0 := by
  let B : Matrix I I ℂ[X] := fun i k => C (A i k)*(if k=j then X else C (z k))
  have hB (w : ℂ) : B.map (evalRingHom w)=A*diagonal (Function.update z j w) := by
    ext i k
    by_cases hk : k=j
    · subst k
      simp [B,mul_diagonal]
    · simp [B,mul_diagonal,hk,Function.update_of_ne]
  let p := (B^(n+1)) j j
  have hp (w : ℂ) : p.eval w=((A*diagonal (Function.update z j w))^(n+1)) j j := by
    exact congrArg (fun M : Matrix I I ℂ => M j j) ((B.map_pow (evalRingHom w) (n+1)).trans (by rw [hB]))
  simp_rw [←hp]
  rw [mean_eval,hp,pow_succ,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by rw [mul_diagonal,Function.update_self,mul_zero,mul_zero]

#print axioms coordinate_moment
end
end GaloisForLFunctions.HTGeometry.SharpOccupation.EigenphaseCrowding
