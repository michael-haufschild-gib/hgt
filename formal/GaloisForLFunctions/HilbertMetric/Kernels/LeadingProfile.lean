import GaloisForLFunctions.HilbertMetric.Kernels.CoupledOrders

/-!
# The first planes of a coupled law

Up to the first independent order the visible directions are constant
across the labels. Removing those shifts exposes the plane spanned
by the constants and the leading profile.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

variable {d : ℕ} {v w : ι → ℝ}

theorem early (d : ℕ) (v w : ι → ℝ) (u : ι → ℝ) :
    u ∈ value (family (d+1) v w) ↔ ∃ a : ℝ, u = a • (1:ι → ℝ) := by
  constructor
  · rintro ⟨x,⟨f,g,y,h⟩,rfl⟩
    refine ⟨eval 0 f,funext fun i => ?_⟩
    change eval 0 (x i) = eval 0 f * 1
    simp [h]
  · rintro ⟨a,rfl⟩
    exact ⟨_,base (C a),funext fun i => by change eval 0 (C a) = a*1;rw [eval_C,mul_one]⟩

theorem supported (d : ℕ) (v w : ι → ℝ) : HasConstants (family (d+1) v w) := by
  intro u hu
  obtain ⟨a,rfl⟩ := (early _ _ _ _).mp hu
  rw [show a • (1:ι → ℝ) = fun _ => a from funext fun _ => mul_one _]
  exact base _

theorem on_plane (v w : ι → ℝ) (u : ι → ℝ) :
    u ∈ value (family 0 v w) ↔ ∃ a b : ℝ, u = a • (1:ι → ℝ) + b • v := by
  constructor
  · rintro ⟨x,⟨f,g,y,h⟩,rfl⟩
    refine ⟨eval 0 f,eval 0 g,funext fun i => ?_⟩
    change eval 0 (x i) = eval 0 f * 1 + eval 0 g * v i
    simp [h]
  · rintro ⟨a,b,rfl⟩
    apply Submodule.add_mem
    · exact ⟨_,base (C a),funext fun i => by change eval 0 (C a) = a*1;rw [eval_C,mul_one]⟩
    · apply Submodule.smul_mem
      exact ⟨_,wave,funext fun i => by
        change eval 0 (X^0 * (C (v i) + X*C (w i))) = v i
        simp⟩

theorem shift [Nonempty ι] (d : ℕ) (v w : ι → ℝ) (x : VectorPolys ι) :
    (X:ℝ[X]) • x ∈ family (d+1) v w ↔ x ∈ family d v w := by
  constructor
  · rintro ⟨f,g,y,h⟩
    have hd : X ∣ f := by
      let i : ι := Classical.arbitrary _
      apply X_dvd_iff.mpr
      rw [coeff_zero_eq_eval_zero]
      have he := congrArg (eval 0) (h i)
      simpa [Pi.smul_apply,smul_eq_mul] using he.symm
    obtain ⟨p,rfl⟩ := hd
    refine ⟨p,g,y,fun i => mul_left_cancel₀ X_ne_zero ?_⟩
    have he : X*x i = _ := h i
    rw [he,show d+1+2 = d+2+1 by omega,pow_succ,pow_succ]
    ring
  · rintro ⟨p,g,y,h⟩
    refine ⟨X*p,g,y,fun i => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,h,show d+1+2 = d+2+1 by omega,pow_succ,pow_succ]
    ring

variable [Fintype ι] [DecidableEq ι]

theorem peel_family [Nonempty ι] (d : ℕ) (v w : ι → ℝ) :
    peel (family (d+1) v w) = family d v w :=
  Submodule.ext fun x => (pure_shift (depth _ _ _) (supported _ _ _) _).trans (shift d v w x)

theorem projected_zero (W : Direction ι) (x : ι → ℝ)
    (h : ∀ y ∈ W, y ⬝ᵥ x = 0) : projector W *ᵥ x = 0 := by
  apply dotProduct_self_eq_zero.mp
  rw [proj_dot,proj_eq W (proj_in _ _)]
  exact h _ (proj_in _ _)

theorem centered_image {x : ι → ℝ} (hx : (1:ι → ℝ) ⬝ᵥ x = 0)
    (d : ℕ) (v w : ι → ℝ) (t : ℝ) :
    atScale t (step (value (family (d+1) v w))) *ᵥ x = t • x := by
  have he : projector (value (family (d+1) v w)) *ᵥ x = 0 := by
    apply projected_zero
    intro y hy
    obtain ⟨a,rfl⟩ := (early _ _ _ _).mp hy
    rw [smul_dotProduct,hx,smul_zero]
  rw [step_scale,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,he,sub_zero,zero_add]

end Bend

end
end HilbertMetric.PolynomialFrame
