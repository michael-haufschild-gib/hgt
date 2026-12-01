import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionTransport
import Mathlib.Tactic.Group
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactAveragingCoinvariantKernel

/-! Ambient translation carries an average over a subgroup of the
kernel to the average over its conjugate subgroup. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (f : G →* M)
    (ρ : Representation ℂ G V) (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})

def conjugateKernelCompactOpen (g : G) (K : CompactOpenSubgroup f.ker) : CompactOpenSubgroup f.ker :=
  let a := kernelConjugation f g
  ⟨⟨K.val.toSubgroup.map a.toMonoidHom, a.toHomeomorph.isOpenMap _ K.val.isOpen'⟩,
    K.2.image a.continuous⟩

theorem kernelConjugation_apply_val (g : G) (x : f.ker) :
    (kernelConjugation f g x).val = g * x.val * g⁻¹ :=
  rfl

theorem kernelConjugation_symm_apply_val (g : G) (x : f.ker) :
    ((kernelConjugation f g).symm x).val = g⁻¹ * x.val * g :=
  rfl

def kernelConjugationHom : G →* MulAut f.ker where
  toFun g := (kernelConjugation f g).toMulEquiv
  map_one' := by
    ext n
    change (1 : G) * n.val * 1⁻¹ = n.val
    rw [one_mul, inv_one, mul_one]
  map_mul' x y := by
    ext n
    change (x * y) * n.val * (x * y)⁻¹ = x * (y * n.val * y⁻¹) * x⁻¹
    group

def kernelRestrictionRepresentation : Representation ℂ f.ker V := ρ.comp f.ker.subtype

include hρ in
theorem smooth_kernelRestrictionRepresentation (v : V) :
    IsOpen {k : f.ker | kernelRestrictionRepresentation f ρ k v = v} :=
  (hρ v).preimage continuous_subtype_val

theorem compactFixedProjection_translateKernel (g : G) (K : CompactOpenSubgroup f.ker) (v : V) :
    let L := conjugateKernelCompactOpen f g K
    let τ := kernelRestrictionRepresentation f ρ
    let hτ := smooth_kernelRestrictionRepresentation f ρ hρ
    ρ g (compactFixedProjection τ hτ K.val.toSubgroup K.2 v) =
      compactFixedProjection τ hτ L.val.toSubgroup L.2 (ρ g v) := by
  intro L τ hτ
  let a := kernelConjugation f g
  let j : K.val.toSubgroup →* L.val.toSubgroup :=
    (a.toMonoidHom.comp K.val.toSubgroup.subtype).codRestrict _ fun k => ⟨k.val, k.2, rfl⟩
  have hj : Function.Surjective j := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  apply compactFixedProjection_transport τ τ hτ hτ K.val.toSubgroup L.val.toSubgroup K.2 L.2 j hj
  intro k u
  change ρ g (ρ k.val.val u) = ρ (g * k.val.val * g⁻¹) (ρ g u)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

end Representation

#print axioms Representation.compactFixedProjection_translateKernel
