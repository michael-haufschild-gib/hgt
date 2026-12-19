import GaloisForLFunctions.HilbertMetric.Kernels.MetricSamples

/-!
# Constant values of a law lift without correction

Partition the labels by the constant values of a feasible vector.
Lagrange interpolation gives each indicator to order zero. Two powers
turn it into the exact indicator in the algebra of jets. Hence every
constant value of a law is itself an admissible constant signal.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

open HTGeometry.ConstraintRelativity.Detector.Jets

theorem cut_power {x : ℝ[X]} (hx : eval 0 x = 0) (N : ℕ) :
    (AdjoinRoot.mk (X^N) x : Jet ℝ N)^N = 0 := by
  rw [← map_pow,AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hx)) N

theorem cut_project {x : ℝ[X]} (N : ℕ) (hx : eval 0 x = 1) :
    1 - (1 - (AdjoinRoot.mk (X^N) x : Jet ℝ N)^N)^N = 1 := by
  have hp : eval 0 (1-x^N) = 0 := by rw [eval_sub,eval_one,eval_pow,hx,one_pow,sub_self]
  have he := cut_power hp N
  rw [map_sub,map_one,map_pow] at he
  rw [he,sub_zero]

variable [Fintype ι]

def leadingIndicator (x : VectorPolys ι) (a : ℝ) : VectorPolys ι :=
  ∏ j, if readAt 0 x j = a then 1 else
    (a - readAt 0 x j)⁻¹ • (x - C ∘ (fun _ => readAt 0 x j))

theorem indicator_value (x : VectorPolys ι) (a : ℝ) (i : ι) :
    eval 0 (leadingIndicator x a i) = if readAt 0 x i = a then 1 else 0 := by
  rw [leadingIndicator,Finset.prod_apply,eval_prod]
  split
  · rename_i he
    apply Finset.prod_eq_one
    intro j _
    split
    · exact eval_one
    · rename_i hn
      change eval 0 ((a - readAt 0 x j)⁻¹ • (x i - C (readAt 0 x j))) = 1
      rw [Polynomial.smul_eq_C_mul,eval_mul,eval_C,eval_sub,eval_C,
        show eval 0 (x i) = a from he,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hn))]
  · rename_i he
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg he]
    change eval 0 ((a - readAt 0 x i)⁻¹ • (x i - C (readAt 0 x i))) = 0
    rw [Polynomial.smul_eq_C_mul,eval_mul,eval_C,eval_sub,eval_C,
      show eval 0 (x i) = readAt 0 x i from rfl,sub_self,mul_zero]

theorem indicator_in (N : ℕ) (A : Subalgebra ℝ (Orders ι N)) {x : VectorPolys ι}
    (hx : x ∈ liftLaw A) (a : ℝ) : leadingIndicator x a ∈ liftLaw A := by
  let B := A.comap (cut N)
  apply B.prod_mem
  intro i _
  split
  · exact B.one_mem
  · apply B.smul_mem
    apply B.sub_mem hx
    have he (c : ℝ) : C ∘ (fun _ : ι => c) = algebraMap ℝ (VectorPolys ι) c := rfl
    rw [he]
    exact B.algebraMap_mem _

def indicator (v : ι → ℝ) (a : ℝ) : VectorPolys ι :=
  fun i => if v i = a then 1 else 0

theorem exact_indicator (N : ℕ) (A : Subalgebra ℝ (Orders ι N)) {x : VectorPolys ι}
    (hx : x ∈ liftLaw A) (a : ℝ) : indicator (readAt 0 x) a ∈ liftLaw A := by
  have hi := (lifted _ _).mp (indicator_in N A hx a)
  have he : cut N (indicator (readAt 0 x) a) =
      1 - (1 - cut N (leadingIndicator x a)^N)^N := by
    funext i
    change AdjoinRoot.mk (X^N) (if readAt 0 x i = a then 1 else 0) =
      1 - (1 - (AdjoinRoot.mk (X^N) (leadingIndicator x a i) : Jet ℝ N)^N)^N
    have hv := indicator_value x a i
    split
    · rename_i h
      rw [if_pos h] at hv
      rw [cut_project N hv,map_one]
    · rename_i h
      rw [if_neg h] at hv
      rw [cut_power hv,sub_zero,one_pow,sub_self,map_zero]
  rw [lifted,he]
  exact A.sub_mem A.one_mem (A.pow_mem (A.sub_mem A.one_mem (A.pow_mem hi N)) N)

theorem law_constants (A : Subalgebra ℝ (Orders ι N)) : HasConstants (liftLaw A) := by
  rintro _ ⟨x,hx,rfl⟩
  let v := readAt 0 x
  have he : C ∘ v = ∑ a ∈ Finset.univ.image v, a • indicator v a := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single (v i)]
    · simp [indicator,Polynomial.smul_eq_C_mul]
    · intro b _ hb
      rw [Pi.smul_apply,indicator,if_neg hb.symm,smul_zero]
    · exact fun hn => False.elim (hn (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [he]
  exact Submodule.sum_mem _ fun a _ => (liftLaw A).smul_mem _ (exact_indicator N A hx a)

end
end HilbertMetric.PolynomialFrame
