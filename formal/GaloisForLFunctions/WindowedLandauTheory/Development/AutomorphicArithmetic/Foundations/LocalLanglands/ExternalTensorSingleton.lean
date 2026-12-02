import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.ExternalTensorRepresentation

/-! The external tensor representation over one index is the
representation at that index, pulled back along evaluation. -/

noncomputable section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Subsingleton ι] {G V : ι → Type*}
  [∀ i, Group (G i)] [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]

def externalTensorSingletonEquiv (ρ : ∀ i, Representation ℂ (G i) (V i)) (i : ι) :
    (externalTensor ρ).Equiv ((ρ i).comp (Pi.evalMonoidHom G i)) := by
  let e : (⨂[ℂ] j, V j) ≃ₗ[ℂ] V i := PiTensorProduct.subsingletonEquiv i
  refine Equiv.mk e fun g => ?_
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change e (externalTensor ρ g (PiTensorProduct.tprod ℂ x)) =
    ρ i (g i) (e (PiTensorProduct.tprod ℂ x))
  simp only [externalTensor_apply_tprod, e, PiTensorProduct.subsingletonEquiv_apply_tprod]

end Representation

#print axioms Representation.externalTensorSingletonEquiv
