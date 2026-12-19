import GaloisForLFunctions.HilbertMetric.Kernels.IsometricCompletion
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Freedom after fixing a subspace

Two isometries with the same restriction to a fixed part differ by
an isometry fixing it pointwise. The remaining choices act on its
orthogonal complement. The dimension lost is exactly the dimension of
the fixed subspace.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

open LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}

def Motion (b : LinearMap.BilinForm ℝ V) := {f : End ℝ V // Keeps b f}

def Fixing (b : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) :=
  {f : End ℝ V // Keeps b f ∧ ∀ x ∈ W, f x = x}

def Extensions (b : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) (f : End ℝ V) :=
  {g : End ℝ V // Keeps b g ∧ ∀ x ∈ W, g x = f x}

variable [FiniteDimensional ℝ V]

theorem nondegenerate (hd : ∀ x, b x x = 0 → x = 0) : b.Nondegenerate := by
  rw [nondegenerate_iff_ker_eq_bot,Submodule.eq_bot_iff]
  intro x hx
  exact hd x (congrArg (fun f : V →ₗ[ℝ] ℝ => f x) (show b x = 0 from hx))

theorem freedom (hd : ∀ x, b x x = 0 → x = 0) (W : Submodule ℝ V) :
    finrank ℝ (b.orthogonal W) = finrank ℝ V - finrank ℝ W :=
  finrank_orthogonal (nondegenerate hd) W

theorem parts (hs : ∀ x y, b x y = b y x) (hd : ∀ x, b x x = 0 → x = 0)
    (W : Submodule ℝ V) (x : V) :
    ∃ w ∈ W, ∃ v ∈ b.orthogonal W, w+v = x := by
  have he : IsCompl W (b.orthogonal W) :=
    isCompl_orthogonal_of_restrict_nondegenerate (IsSymm.isRefl ⟨hs⟩)
      (nondegenerate (b := b.restrict W) fun y hy => Subtype.ext (hd y.val hy))
  exact Submodule.mem_sup.mp (show x ∈ W ⊔ b.orthogonal W by rw [he.sup_eq_top];exact Submodule.mem_top)

theorem Keeps.bijective {f : End ℝ V} (hf : Keeps b f)
    (hd : ∀ x, b x x = 0 → x = 0) : Function.Bijective f := by
  have hi : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply hd
    rw [← hf,map_sub,he,sub_self,map_zero]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def translate (W : Submodule ℝ V) {f : End ℝ V}
    (hf : Keeps b f) (hd : ∀ x, b x x = 0 → x = 0) : Fixing b W ≃ Extensions b W f := by
  let e := LinearEquiv.ofBijective f (hf.bijective hd)
  let g : Fixing b W → Extensions b W f := fun u =>
    ⟨f.comp u.val,fun x y => (hf _ _).trans (u.property.1 _ _),
      fun x hx => congrArg f (u.property.2 x hx)⟩
  apply Equiv.ofBijective g
  constructor
  · intro u v he
    exact Subtype.ext (LinearMap.ext fun x =>
      (hf.bijective hd).1 (LinearMap.congr_fun (congrArg Subtype.val he) x))
  intro u
  let v := e.symm.toLinearMap.comp u.val
  have he (x : V) : f (v x) = u.val x := e.apply_symm_apply _
  have hv : Keeps b v := by
    intro x y
    rw [← hf,he,he,u.property.1]
  have hfix (x : V) (hx : x ∈ W) : v x = x :=
    (hf.bijective hd).1 ((he x).trans (u.property.2 x hx))
  exact ⟨⟨v,hv,hfix⟩,Subtype.ext (LinearMap.ext he)⟩

end Memory

end
end HilbertMetric.PolynomialFrame
