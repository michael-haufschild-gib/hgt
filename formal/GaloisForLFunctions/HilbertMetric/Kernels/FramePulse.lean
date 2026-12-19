import GaloisForLFunctions.HilbertMetric.Kernels.ReversibleState
import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalMetric

/-!
# The measured transfer is the normalized frame

A geometric sequence of samples defines a state fixed by one update
with feedback t. The output of that update gives the transpose of
the normalized polynomial frame, for every real t.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

/-- Samples in reverse chronological order are a, ta, t²a, ... -/
def pulse : ℕ → ℝ → (ι → ℝ) → VectorPolys ι
  | 0,_,_ => 0
  | n+1,t,a => enter (t • pulse n t a) a

theorem last_sample (n : ℕ) (t : ℝ) (a : ι → ℝ) :
    pulse (n+1) t a - pulse n t a = (X:ℝ[X])^n • (t^n • letter a) := by
  induction n with
  | zero => simp only [pulse,enter,smul_zero,zero_add,sub_zero,pow_zero,one_smul]
  | succ n ih =>
    have he (v w : VectorPolys ι) :
        enter (t • v) a - enter (t • w) a = (X:ℝ[X]) • (t • (v-w)) := by
      rw [enter,enter,add_sub_add_right_eq_sub,smul_sub,smul_sub]
    change enter _ a - enter _ a = _
    rw [he,ih,smul_comm t (X^n:ℝ[X]),← mul_smul,← mul_smul,pow_succ',pow_succ']

def response (_h : Depth N L) (t : ℝ) (a : ι → ℝ) : State L := L.mkQ (pulse N t a)

theorem fixed_response (h : Depth N L) (t : ℝ) (a : ι → ℝ) :
    pulse N t a - enter (t • pulse N t a) a ∈ L := by
  change pulse N t a - pulse (N+1) t a ∈ L
  rw [← neg_sub,last_sample]
  exact L.neg_mem (h.2 _)

variable [Fintype ι] [DecidableEq ι]

theorem measured {v : VectorPolys ι} {a : ι → ℝ} {t : ℝ}
    (h : Depth N L) (e : v - enter (t • v) a ∈ L) :
    output N L (t • v) a = (atScale t (frame N L))ᵀ *ᵥ a := by
  induction N generalizing L v a with
  | zero => rw [frame,scale_one,transpose_one,one_mulVec];rfl
  | succ n ih =>
    obtain ⟨hs,hr⟩ := (store_reduce _ _).mp e
    rw [map_sub,store_enter,sub_eq_zero] at hs
    rw [map_sub,reduce_enter,map_smul] at hr
    have he : pass (value L) (t • v) a = (atScale t (step (value L)))ᵀ *ᵥ a := by
      rw [pass,map_smul,hs,step_scale,transpose_add,transpose_smul,transpose_sub,transpose_one,
        symmetric,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,normal_eq,add_comm]
    rw [output,map_smul,ih h.peel_depth hr,he,frame,scale_mul,transpose_mul,mulVec_mulVec]

/-- The feedback equation expresses the frame as a measured output. -/
theorem transfer (h : Depth N L) (t : ℝ) (a : ι → ℝ) :
    tick h (t • response h t a,a) = (response h t a,(atScale t (frame N L))ᵀ *ᵥ a) := by
  have hz : L.mkQ (pulse N t a) = L.mkQ (enter (t • pulse N t a) a) :=
    (Submodule.Quotient.eq L).mpr (fixed_response h _ _)
  rw [response,← map_smul,tick_mk,measured h (fixed_response h t a)]
  exact congrArg (fun x => (x,(atScale t (frame N L))ᵀ *ᵥ a)) hz.symm

end Memory

end
end HilbertMetric.PolynomialFrame
