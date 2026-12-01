import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveraging
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothSubrepresentation

/-! A section of a group homomorphism acts on the kernel coinvariants
through its translations on the original representation. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (f : G →* M) (s : M →* G) (ρ : Representation ℂ G V)

local notation "τ" => kernelRestrictionRepresentation f ρ
local notation "Q" => Coinvariants.mk τ

include s in
private def kernelSectionLinearAction (m : M) : Coinvariants τ →ₗ[ℂ] Coinvariants τ :=
  Coinvariants.lift τ (LinearMap.comp Q (ρ (s m))) (fun n => LinearMap.ext fun v => by
    change Q (ρ (s m) (ρ n.val v)) = Q (ρ (s m) v)
    let n' := kernelConjugation f (s m) n
    have he : s m * n.val = n'.val * s m := by
      change s m * n.val = s m * n.val * (s m)⁻¹ * s m
      rw [inv_mul_cancel_right]
    calc
      _ = Q (ρ (s m * n.val) v) := by rw [map_mul, Module.End.mul_apply]
      _ = Q (τ n' (ρ (s m) v)) := by
        rw [he, map_mul, Module.End.mul_apply]
        rfl
      _ = _ := Coinvariants.mk_self_apply τ n' _)

@[simp]
private theorem kernelSectionLinearAction_mk (m : M) (v : V) :
    kernelSectionLinearAction f s ρ m (Q v) = Q (ρ (s m) v) :=
  rfl

include s in
def kernelCoinvariantLeviAction : Representation ℂ M (Coinvariants τ) where
  toFun := kernelSectionLinearAction f s ρ
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ z
    simp only [kernelSectionLinearAction_mk, map_one, Module.End.one_apply]
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ z
    simp only [kernelSectionLinearAction_mk, map_mul, Module.End.mul_apply]

@[simp]
theorem kernelCoinvariantLeviAction_mk (m : M) (v : V) :
    kernelCoinvariantLeviAction f s ρ m (Q v) = Q (ρ (s m) v) :=
  rfl

theorem kernelCoinvariantLeviAction_smooth [TopologicalSpace M] [IsTopologicalGroup M]
    (hsec : Continuous s) (hρ : ∀ v : V, IsOpen {g : G | ρ g v = v})
    (z : Coinvariants τ) :
    IsOpen {m : M | kernelCoinvariantLeviAction f s ρ m z = z} := by
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective τ z
  apply (kernelCoinvariantLeviAction f s ρ).isOpen_vectorStabilizer_of_open_subgroup
    (H := (ρ.vectorStabilizer v).comap s) ((hρ v).preimage hsec)
  intro m hm
  rw [kernelCoinvariantLeviAction_mk, show ρ (s m) v = v from hm]

end Representation

#print axioms Representation.kernelCoinvariantLeviAction_smooth
