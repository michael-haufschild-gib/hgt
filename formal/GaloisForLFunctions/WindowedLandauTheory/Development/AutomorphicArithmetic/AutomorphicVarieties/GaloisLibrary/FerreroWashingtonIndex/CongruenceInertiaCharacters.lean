import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi

/-! Locally constant prime-exponent characters that annihilate a prescribed
set of inertia elements form a module. -/

noncomputable section

namespace UpperTheory.V.FW

variable {G : Type} [Group G] [TopologicalSpace G]

def CharOff (U : Subgroup G) (S : Set G) (l : ℕ) : Submodule (ZMod l) (U → ZMod l) where
  carrier := {φ | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧
    ∀ u : U, u.val ∈ S → φ u = 0}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp⟩
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1,
    fun a b => by simp only [Pi.add_apply, hφ.2.1, hψ.2.1]; ac_rfl,
    fun u hu => by simp only [Pi.add_apply, hφ.2.2 u hu, hψ.2.2 u hu, add_zero]⟩
  smul_mem' c φ hφ := ⟨hφ.1.comp (c • ·),
    fun a b => by simp [hφ.2.1, mul_add], fun u hu => by simp [hφ.2.2 u hu]⟩

end UpperTheory.V.FW
