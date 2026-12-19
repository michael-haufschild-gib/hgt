import GaloisForLFunctions.HilbertMetric.Kernels.InputAction
import GaloisForLFunctions.HilbertMetric.Kernels.StateDimension
import GaloisForLFunctions.HilbertMetric.Kernels.SingleReading

/-!
# The state subspaces supplied by individual sites

The action of a polynomial in the advance is multiplication of
histories by that polynomial. Hence the entire class of a history
is a sum of displacements along cyclic subspaces in the state space.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

theorem act_history (h : Depth N L) (p : ℝ[X]) (x : VectorPolys ι) :
    (aeval (advance h) p) (L.mkQ x) = L.mkQ (p • x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,hp,hq,add_smul,map_add]
  | monomial j a =>
    have he (v : VectorPolys ι) : C a • v = a • v :=
      funext fun _ => (Polynomial.smul_eq_C_mul _).symm
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,Module.End.mul_apply,
      Module.algebraMap_end_apply,advance_pow,mul_smul,he,map_smul L.mkQ a]

variable [DecidableEq ι]

/-- The constant signal supported at just one input. -/
def mark (i : ι) : VectorPolys ι := letter (axis i)

theorem mark_at (i j : ι) : mark i j = if i = j then 1 else 0 := by
  by_cases e : i = j <;> simp [mark,letter,axis,e]

def plane (L : Family ι) (i : ι) := LinearMap.range (stringMap L (mark i))

theorem plane_size (h : Depth N L) (i : ι) :
    finrank ℝ (plane L i) = lateness L (mark i) :=
  string_size h _

theorem in_plane (h : Depth N L) (i : ι) (x : State L) :
    x ∈ plane L i ↔ ∃ p : ℝ[X], (aeval (advance h) p) (input L (axis i)) = x := by
  simp only [input_mk,act_history]
  rfl

theorem isolate (b : VectorPolys ι) (i : ι) : b * mark i = b i • mark i := by
  funext j
  by_cases e : i = j <;> simp [Pi.mul_apply,mark_at,e]

theorem isolate_multiple (b : VectorPolys ι) (i : ι) (p : ℝ[X]) :
    b * (p • mark i) = p • (b i • mark i) := by
  rw [← isolate]
  funext j
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm (b j) p]

variable [Fintype ι]

theorem split_sites (b : VectorPolys ι) : ∑ i, b i • mark i = b := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,mark_at,smul_eq_mul,mul_ite,mul_one,mul_zero]
  exact Fintype.sum_ite_eq' j b

theorem marked_sum (h : Depth N L) (b : VectorPolys ι) :
    (∑ i, (aeval (advance h) (b i)) (input L (axis i))) = L.mkQ b := by
  simp only [input_mk,act_history]
  change ∑ i, L.mkQ (b i • mark i) = _
  rw [← map_sum,split_sites]

theorem marked_member (h : Depth N L) (b : VectorPolys ι) :
    b ∈ L ↔ ∑ i, (aeval (advance h) (b i)) (input L (axis i)) = 0 := by
  rw [marked_sum,← LinearMap.mem_ker,Submodule.ker_mkQ]

end Memory

end
end HilbertMetric.PolynomialFrame
