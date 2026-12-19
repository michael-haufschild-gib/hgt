import GaloisForLFunctions.HilbertMetric.Kernels.LayerHistory

/-!
# A reversible exchange at one layer

At each tick the new normal part is stored. The previous normal part
and the visible part of the input go to the next layer. Their sum is
orthogonal and preserves the total scalar product.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def pass (W : Direction ι) (v : VectorPolys ι) (a : ι → ℝ) :=
  storeAt W v + projector W *ᵥ a

theorem pass_add (W : Direction ι) (v w : VectorPolys ι) (a b : ι → ℝ) :
    pass W (v+w) (a+b) = pass W v a + pass W w b := by
  rw [pass,map_add,mulVec_add,pass,pass,add_add_add_comm]

theorem pass_smul (W : Direction ι) (r : ℝ) (v : VectorPolys ι) (a : ι → ℝ) :
    pass W (r • v) (r • a) = r • pass W v a := by
  rw [pass,map_smul,mulVec_smul,pass,smul_add]

theorem pass_proj (W : Direction ι) (v : VectorPolys ι) (a : ι → ℝ) :
    projector W *ᵥ pass W v a = projector W *ᵥ a := by
  rw [pass,mulVec_add,stored,normal_proj,zero_add,proj_eq W (proj_in W a)]

theorem fixed_letter (W : Direction ι) (a : ι → ℝ) :
    fixed W *ᵥ letter a = letter (projector W *ᵥ a) := by
  funext i
  exact (C.map_mulVec (projector W) a i).symm

theorem step_pass (W : Direction ι) (v : VectorPolys ι) (a : ι → ℝ) :
    step W *ᵥ letter (pass W v a) =
      letter (projector W *ᵥ a) + (X:ℝ[X]) • letter (storeAt W v) := by
  rw [step,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,fixed_letter,pass_proj,
    pass,map_add,add_sub_cancel_right]

theorem store_enter (W : Direction ι) (v : VectorPolys ι) (a : ι → ℝ) :
    storeAt W (enter v a) = normal W a := by
  rw [stored,read_enter]

theorem reduce_enter (W : Direction ι) (v : VectorPolys ι) (a : ι → ℝ) :
    reduce W (enter v a) = enter (reduce W v) (pass W v a) := by
  apply step_injective W
  rw [step_reduce,rest_eq,store_enter,normal_eq,map_sub,enter,enter,
    mulVec_add,mulVec_smul,step_reduce,rest_eq,smul_sub,step_pass]
  abel

theorem split_dot (W : Direction ι) (a b : ι → ℝ) :
    normal W a ⬝ᵥ normal W b + (projector W *ᵥ a) ⬝ᵥ (projector W *ᵥ b) = a ⬝ᵥ b := by
  rw [normal_eq,sub_dotProduct,← proj_dot,normal_proj,dotProduct_zero,sub_zero,
    ← proj_dot,proj_eq W (proj_in W b),← dotProduct_add,normal_eq,sub_add_cancel]

theorem split_pass (W : Direction ι) (v w : VectorPolys ι) (a b : ι → ℝ) :
    pass W v a ⬝ᵥ pass W w b =
      storeAt W v ⬝ᵥ storeAt W w + (projector W *ᵥ a) ⬝ᵥ (projector W *ᵥ b) := by
  rw [pass,pass,add_dotProduct,dotProduct_add,dotProduct_add,stored,stored,
    proj_dot W (normal _ _),normal_proj,zero_dotProduct,add_zero,
    ← proj_dot W a (normal _ _),normal_proj,dotProduct_zero,zero_add]

end Memory

end
end HilbertMetric.PolynomialFrame
