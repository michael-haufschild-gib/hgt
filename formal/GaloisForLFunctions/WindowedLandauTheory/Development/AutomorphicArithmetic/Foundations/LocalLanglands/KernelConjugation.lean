import Mathlib.Algebra.Group.End
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Conjugation in a topological group induces a continuous
automorphism of the kernel of any group homomorphism. -/

noncomputable section

namespace Representation

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G]
    (f : G →* M)

private theorem conjugation_mem_ker (g : G) (n : f.ker) :
    g * n.val * g⁻¹ ∈ f.ker :=
  (MonoidHom.normal_ker f).conj_mem n.val n.2 g

private theorem inverse_conjugation_mem_ker (g : G) (n : f.ker) :
    g⁻¹ * n.val * g ∈ f.ker :=
  (MonoidHom.normal_ker f).conj_mem' n.val n.2 g

def kernelConjugation [IsTopologicalGroup G] (g : G) : f.ker ≃ₜ* f.ker where
  toFun n := ⟨g * n.val * g⁻¹, conjugation_mem_ker f g n⟩
  invFun n := ⟨g⁻¹ * n.val * g, inverse_conjugation_mem_ker f g n⟩
  left_inv n := by
    apply Subtype.ext
    change g⁻¹ * (g * n.val * g⁻¹) * g = n.val
    simpa only [MulAut.conj_apply, MulAut.conj_symm_apply] using
      (MulAut.conj g).symm_apply_apply n.val
  right_inv n := by
    apply Subtype.ext
    change g * (g⁻¹ * n.val * g) * g⁻¹ = n.val
    simpa only [MulAut.conj_apply, MulAut.conj_symm_apply] using
      (MulAut.conj g).apply_symm_apply n.val
  map_mul' x y := by
    apply Subtype.ext
    change g * (x.val * y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
    simpa only [MulAut.conj_apply] using map_mul (MulAut.conj g) x.val y.val
  continuous_toFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

end Representation

#print axioms Representation.kernelConjugation
