import GaloisForLFunctions.HilbertMetric.Kernels.SharpRecognition
import GaloisForLFunctions.HilbertMetric.Kernels.MeasuredRanks
import GaloisForLFunctions.HilbertMetric.Kernels.FreedomOfCompletion

/-!
# The canonical state space of a finite measurement

Use the span of the measured responses, with its inherited bilinear
form. Both its input and output ports embed isometrically in the full
experiment. Their common Gram data make sense without any further
choice of basis or completion.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

def portForm {M : Type*} [AddCommGroup M] [Module ℝ M]
    (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ (M × (ι → ℝ)) where
  toFun p :=
    { toFun q := total d p q
      map_add' x y := by
        simp only [total,Prod.fst_add,Prod.snd_add,map_add,dotProduct_add]
        exact add_add_add_comm _ _ _ _
      map_smul' r x := by
        simp only [total,Prod.smul_fst,Prod.smul_snd,map_smul,dotProduct_smul,
          RingHom.id_apply,smul_add] }
  map_add' x y := by
    apply LinearMap.ext
    intro p
    change total d (x+y) p = total d x p + total d y p
    simp only [total,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,add_dotProduct]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    apply LinearMap.ext
    intro p
    change total d (r • x) p = r • total d x p
    simp only [total,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
      smul_dotProduct,smul_add]

def storedForm (h : Depth N L) (S : Finset ℝ) : LinearMap.BilinForm ℝ (seen h S) :=
  LinearMap.BilinForm.restrict (scalar h) _

def finiteForm (h : Depth N L) (S : Finset ℝ) :
    LinearMap.BilinForm ℝ (seen h S × (ι → ℝ)) := portForm (storedForm h S)

def includePorts (h : Depth N L) (S : Finset ℝ) :
    (seen h S × (ι → ℝ)) →ₗ[ℝ] (State L × (ι → ℝ)) :=
  (seen h S).subtype.prodMap LinearMap.id

omit [Fintype ι] [DecidableEq ι] in
theorem include_injective (h : Depth N L) (S : Finset ℝ) :
    Function.Injective (includePorts h S) := by
  intro p q e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext hx) hy

theorem stored_definite (h : Depth N L) (S : Finset ℝ) (x : seen h S) :
    storedForm h S x x = 0 → x = 0 :=
  fun he => Subtype.ext ((scalar_definite h x.val).mp he)

theorem port_value (h : Depth N L) (S : Finset ℝ) (x y : seen h S × (ι → ℝ)) :
    finiteForm h S x y = combined h (includePorts h S x) (includePorts h S y) := rfl

theorem port_symm (h : Depth N L) (S : Finset ℝ) (x y : seen h S × (ι → ℝ)) :
    finiteForm h S x y = finiteForm h S y x := by
  rw [port_value,port_value,combined,combined,scalar_symm,dotProduct_comm]

theorem port_nonnegative (h : Depth N L) (S : Finset ℝ) (x : seen h S × (ι → ℝ)) :
    0 ≤ finiteForm h S x x :=
  add_nonneg (scalar_nonnegative _ _) (real_nonneg _)

theorem port_definite (h : Depth N L) (S : Finset ℝ) (x : seen h S × (ι → ℝ)) :
    finiteForm h S x x = 0 → x = 0 := by
  rw [port_value,zero_test]
  exact fun he => include_injective h S (by rw [he,map_zero])

end Memory

end
end HilbertMetric.PolynomialFrame
