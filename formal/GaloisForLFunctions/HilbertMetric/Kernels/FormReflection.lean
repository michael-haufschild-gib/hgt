import GaloisForLFunctions.HilbertMetric.Kernels.PairedObservations
import Mathlib.Tactic.FieldSimp

/-!
# Reflections of a space carrying a symmetric form

A reflection sends vectors with the same quadratic value to each other
and fixes the common orthogonal hyperplane. The construction works
directly with the measured form, without choosing Euclidean coordinates.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {P : Set (V × V)}

def Keeps (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : End ℝ V) :=
  ∀ x y, b (f x) (f y) = b x y

def reflectIn (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) : End ℝ V :=
  LinearMap.id - ((2/b v v) • b v).smulRight v

theorem reflect_value (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v x : V) :
    reflectIn b v x = x - (2/b v v*b v x) • v := rfl

theorem reflect_fix {v x : V} (he : b v x = 0) : reflectIn b v x = x := by
  rw [reflect_value,he,mul_zero,zero_smul,sub_zero]

theorem reflect_keeps (hs : ∀ x y, b x y = b y x) {v : V} (hv : b v v ≠ 0) :
    Keeps b (reflectIn b v) := by
  intro x y
  simp only [reflect_value,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,hs x v]
  field_simp
  ring

theorem reflect_match (hs : ∀ x y, b x y = b y x)
    (hd : ∀ x, b x x = 0 → x = 0) {x y : V} (hne : x ≠ y) (he : b x x = b y y) :
    reflectIn b (x-y) x = y := by
  have hn : b (x-y) (x-y) ≠ 0 := fun h => hne (sub_eq_zero.mp (hd _ h))
  have h₁ : 2*b (x-y) x = b (x-y) (x-y) := by
    simp only [map_sub,LinearMap.sub_apply,hs y x,he]
    ring
  have h₂ : 2/b (x-y) (x-y)*b (x-y) x = 1 := by
    rw [div_mul_eq_mul_div,h₁,div_self hn]
  rw [reflect_value,h₂,one_smul,sub_sub_cancel]

theorem reflect_moves {v : V} (hv : b v v ≠ 0) : reflectIn b v v ≠ v := by
  intro e
  rw [reflect_value,div_mul_cancel₀ _ hv] at e
  have he := congrArg (b v) e
  rw [map_sub,map_smul,smul_eq_mul] at he
  exact hv (by linarith only [he])

end Memory

end
end HilbertMetric.PolynomialFrame
