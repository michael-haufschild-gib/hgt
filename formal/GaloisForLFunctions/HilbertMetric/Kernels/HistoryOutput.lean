import GaloisForLFunctions.HilbertMetric.Kernels.HistoryGeometry

/-!
# The output of a stack of layers

The same stack of layers transports signals and evolves
the memory. Scalar products are conserved across one time step.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

/-- Observe after every layer has taken the part that must be delayed. -/
def output : ℕ → Family ι → VectorPolys ι → (ι → ℝ) → (ι → ℝ)
  | 0,_,_,a => a
  | n+1,L,v,a => output n (peel L) (reduce (value L) v) (pass (value L) v a)

theorem output_add (n : ℕ) (L : Family ι) (v w : VectorPolys ι) (a b : ι → ℝ) :
    output n L (v+w) (a+b) = output n L v a + output n L w b := by
  induction n generalizing L v w a b with
  | zero => rfl
  | succ n ih => rw [output,output,output,map_add,pass_add,ih]

theorem output_smul (n : ℕ) (L : Family ι) (r : ℝ) (v : VectorPolys ι) (a : ι → ℝ) :
    output n L (r • v) (r • a) = r • output n L v a := by
  induction n generalizing L v a with
  | zero => rfl
  | succ n ih => rw [output,output,map_smul,pass_smul,ih]

theorem output_vanish (h : Depth N L) {v : VectorPolys ι} (hv : v ∈ L) :
    output N L v 0 = 0 := by
  induction N generalizing L v with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hs,hr⟩ := (store_reduce _ _).mp hv
    rw [output,pass,hs,mulVec_zero,zero_add]
    exact ih h.peel_depth hr

theorem balance (n : ℕ) (L : Family ι) (v w : VectorPolys ι) (a b : ι → ℝ) :
    overlap n L (enter v a) (enter w b) + output n L v a ⬝ᵥ output n L w b =
      overlap n L v w + a ⬝ᵥ b := by
  induction n generalizing L v w a b with
  | zero => rfl
  | succ n ih =>
    rw [overlap,overlap,store_enter,store_enter,reduce_enter,reduce_enter,output,output,
      add_assoc,ih,split_pass,← split_dot (value L) a b]
    abel

omit [Fintype ι] [DecidableEq ι] in
theorem enter_add (v w : VectorPolys ι) (a b : ι → ℝ) :
    enter (v+w) (a+b) = enter v a + enter w b := by
  rw [enter,smul_add,map_add,enter,enter,add_add_add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem enter_smul (r : ℝ) (v : VectorPolys ι) (a : ι → ℝ) :
    enter (r • v) (r • a) = r • enter v a := by
  rw [enter,map_smul,enter,smul_add,smul_comm (X:ℝ[X])]

end Memory

end
end HilbertMetric.PolynomialFrame
