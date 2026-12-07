import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.RelativeRemainder
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.RangeLocality
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Taylor expansion of a conjugated observable

For a skew-adjoint generator a of a C*-algebra the observable x evolves to
x(t) = e^{-ta} x e^{ta}, and x(t)' = (B x)(t) with B x = x a - a x. Since the
flow is isometric, the Taylor remainder is bounded by the next nested bracket
with no loss:

  ‖x(t) - ∑_{k<m} t^k/k! · B^k x‖ ≤ t^m/m! · ‖B^m x‖,   t ≥ 0.

The nested brackets depend Lipschitz-continuously on the generator: for
‖a‖, ‖b‖ ≤ M with 1 ≤ 2M,

  ‖B_a^k x - B_b^k x‖ ≤ k (2M)^k · 2‖a - b‖ · ‖x‖.
-/

open NormedSpace Finset
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open LocalPatches SpanningDensity.BondTransfer
open private transport_deriv transported_norm from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.BondTransfer.RelativeRemainder
open private iter_norm from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.LocalPatches.RangeLocality
noncomputable section
variable {A : Type*} [CStarAlgebra A]
local instance : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A

/-- Taylor polynomial of the conjugated observable, with m terms. -/
def bracketTaylor (a x : A) (m : ℕ) (s : ℝ) : A :=
  ∑ k ∈ range m, (s^k/(k.factorial:ℝ)) • (bracketStep a)^[k] x

private theorem monomial_deriv (k : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r^(k+1)/((k+1).factorial:ℝ)) (s^k/(k.factorial:ℝ)) s := by
  have h := (hasDerivAt_pow (k+1) s).div_const ((k+1).factorial:ℝ)
  have e : ((k+1:ℕ):ℝ)*s^(k+1-1)/((k+1).factorial:ℝ)=s^k/(k.factorial:ℝ) := by
    rw [Nat.add_sub_cancel,Nat.factorial_succ]
    have hk : ((k:ℝ)+1) ≠ 0 := by positivity
    have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [e] at h
  exact h

/-- The Taylor polynomial of x differentiates to that of B x. -/
theorem bracketTaylor_deriv (a x : A) (m : ℕ) (s : ℝ) :
    HasDerivAt (bracketTaylor a x (m+1)) (bracketTaylor a (bracketStep a x) m s) s := by
  have hsum : HasDerivAt
      (fun r : ℝ => ∑ k ∈ range m, (r^(k+1)/((k+1).factorial:ℝ)) • (bracketStep a)^[k+1] x)
      (∑ k ∈ range m, (s^k/(k.factorial:ℝ)) • (bracketStep a)^[k+1] x) s :=
    HasDerivAt.fun_sum fun k _ => (monomial_deriv k s).smul_const _
  have h0 : HasDerivAt (fun r : ℝ => (r^0/((0:ℕ).factorial:ℝ)) • (bracketStep a)^[0] x) 0 s := by
    simp only [pow_zero]
    exact hasDerivAt_const s _
  have h := hsum.add h0
  rw [add_zero] at h
  have e : bracketTaylor a x (m+1)=fun r : ℝ =>
      (∑ k ∈ range m, (r^(k+1)/((k+1).factorial:ℝ)) • (bracketStep a)^[k+1] x)+
        (r^0/((0:ℕ).factorial:ℝ)) • (bracketStep a)^[0] x := by
    funext r
    rw [bracketTaylor,sum_range_succ']
  rw [e]
  exact h

private theorem bracket_norm_le (a y : A) : ‖bracketStep a y‖ ≤ 2*‖a‖*‖y‖ :=
  ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq (by ring)

/-- **Taylor remainder of conjugation.** -/
theorem conj_taylor_remainder (a : A) (ha : a ∈ skewAdjoint A) (m : ℕ) (x : A) (t : ℝ)
    (ht : 0 ≤ t) :
    ‖transported a t x-bracketTaylor a x m t‖ ≤
      t^m/(m.factorial:ℝ)*‖(bracketStep a)^[m] x‖ := by
  induction m generalizing x t with
  | zero =>
    simp only [bracketTaylor,range_zero,sum_empty,sub_zero,pow_zero,Nat.factorial_zero,
      Nat.cast_one,div_one,one_mul,Function.iterate_zero,id_eq]
    exact (transported_norm a ha t x).le
  | succ m ih =>
    obtain ⟨c,hc⟩ : ∃ c : ℝ, c=‖(bracketStep a)^[m+1] x‖ := ⟨_,rfl⟩
    rw [←hc]
    have hd (s : ℝ) : HasDerivAt (fun r => transported a r x-bracketTaylor a x (m+1) r)
        (transported a s (bracketStep a x)-bracketTaylor a (bracketStep a x) m s) s :=
      (transport_deriv a x s).sub (bracketTaylor_deriv a x m s)
    have hB (s : ℝ) : HasDerivAt (fun r : ℝ => r^(m+1)/((m+1).factorial:ℝ)*c)
        (s^m/(m.factorial:ℝ)*c) s := (monomial_deriv m s).mul_const c
    have h0 : transported a 0 x-bracketTaylor a x (m+1) 0=0 := by
      rw [bracketTaylor,sum_range_succ']
      simp [transported]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun r => transported a r x-bracketTaylor a x (m+1) r)
      (f' := fun s => transported a s (bracketStep a x)-bracketTaylor a (bracketStep a x) m s)
      (a := 0) (b := t) (B := fun r => r^(m+1)/((m+1).factorial:ℝ)*c)
      (B' := fun s => s^m/(m.factorial:ℝ)*c)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) ?_
      (fun s _ => (hB s).continuousAt.continuousWithinAt)
      (fun s _ => (hB s).hasDerivWithinAt) ?_ (Set.right_mem_Icc.mpr ht)
    · change ‖transported a 0 x-bracketTaylor a x (m+1) 0‖ ≤ (0:ℝ)^(m+1)/((m+1).factorial:ℝ)*c
      rw [h0,norm_zero,zero_pow (Nat.succ_ne_zero m),zero_div,zero_mul]
    · intro s hs
      have h := ih (bracketStep a x) s hs.1
      rwa [←Function.iterate_succ_apply,←hc] at h

/-- **Nested brackets are Lipschitz in the generator.** -/
theorem iter_bracket_sub_le (a b x : A) {M ε : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hM : 1 ≤ 2*M)
    (hab : ‖a-b‖ ≤ ε) (k : ℕ) :
    ‖(bracketStep a)^[k] x-(bracketStep b)^[k] x‖ ≤ k*(2*M)^k*(2*ε)*‖x‖ := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨y,hy⟩ : ∃ y : A, y=(bracketStep a)^[k] x := ⟨_,rfl⟩
    obtain ⟨y',hy'⟩ : ∃ y' : A, y'=(bracketStep b)^[k] x := ⟨_,rfl⟩
    rw [←hy,←hy'] at ih ⊢
    have e : bracketStep a y-bracketStep b y'=bracketStep a (y-y')+bracketStep (a-b) y' := by
      simp only [bracketStep]
      noncomm_ring
    have h1 := bracket_norm_le a (y-y')
    have h2 := bracket_norm_le (a-b) y'
    have h3 : ‖y'‖ ≤ (2*M)^k*‖x‖ := by
      rw [hy']
      exact (iter_norm b x k).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) k) (norm_nonneg _))
    have h4 := norm_add_le (bracketStep a (y-y')) (bracketStep (a-b) y')
    have h5 : 2*‖a‖*‖y-y'‖ ≤ 2*M*(k*(2*M)^k*(2*ε)*‖x‖) :=
      mul_le_mul (by linarith only [ha]) ih (norm_nonneg _) (by positivity)
    have h6 : 2*‖a-b‖*‖y'‖ ≤ 2*ε*((2*M)^k*‖x‖) :=
      mul_le_mul (by linarith only [hab]) h3 (norm_nonneg _) (by positivity)
    have hP : 0 ≤ (2*M)^k*(2*ε)*‖x‖ := by positivity
    have h7 : 2*M*(k*(2*M)^k*(2*ε)*‖x‖)+2*ε*((2*M)^k*‖x‖) ≤
        ((k:ℝ)+1)*(2*M)^(k+1)*(2*ε)*‖x‖ := by
      rw [pow_succ]
      nlinarith only [mul_nonneg hP (by linarith only [hM] : (0:ℝ) ≤ 2*M-1)]
    rw [e]
    push_cast
    linarith only [h1,h2,h4,h5,h6,h7]

#print axioms conj_taylor_remainder
#print axioms iter_bracket_sub_le
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
