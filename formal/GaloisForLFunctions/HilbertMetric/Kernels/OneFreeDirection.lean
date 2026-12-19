import GaloisForLFunctions.HilbertMetric.Kernels.FreedomOfCompletion

/-!
# Counting one-dimensional completions

In one free dimension there are exactly two orthogonal choices. In
dimension at least two varying a reflecting line gives distinct choices
for every real parameter.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

open LinearMap.BilinForm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {b : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}

theorem line_motion [FiniteDimensional ℝ V] (hd : ∀ x, b x x = 0 → x = 0)
    (hn : finrank ℝ V = 1) : Nat.card (Motion b) = 2 := by
  haveI := finrank_pos_iff.mp (show 0 < finrank ℝ V by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have hw := (finrank_eq_one_iff_of_nonzero' x hx).mp hn
  have hne : b x x ≠ 0 := fun e => hx (hd x e)
  let pos : Motion b := ⟨LinearMap.id,fun _ _ => rfl⟩
  let neg : Motion b := ⟨-LinearMap.id,by
    intro u v
    simp only [LinearMap.neg_apply,LinearMap.id_apply,map_neg,neg_neg]⟩
  refine Nat.card_eq_two_iff.mpr ⟨pos,neg,?_,?_⟩
  · intro he
    have e : b x x = b x (-x) := congrArg (fun f : Motion b => b x (f.val x)) he
    rw [map_neg] at e
    exact hne (by linarith only [e])
  apply Set.eq_univ_of_forall
  intro f
  obtain ⟨c,hc⟩ := hw (f.val x)
  have he := f.property x x
  rw [← hc,map_smul b,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq] at he
  have e : c^2 = (1:ℝ)^2 := mul_right_cancel₀ hne (by rw [he,one_pow,one_mul])
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with rfl|rfl
  · left
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    obtain ⟨k,rfl⟩ := hw y
    rw [map_smul,← hc,one_smul]
    rfl
  · right
    apply Set.mem_singleton_iff.mpr
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    obtain ⟨k,rfl⟩ := hw y
    change f.val (k • x) = -(k • x)
    rw [map_smul,← hc,neg_one_smul,smul_neg]

theorem reflect_line {v w : V} (hv : b v v ≠ 0)
    (he : reflectIn b v = reflectIn b w) : ∃ k : ℝ, k • w = v := by
  have e := LinearMap.congr_fun he v
  rw [reflect_value,reflect_value,div_mul_cancel₀ _ hv] at e
  have h : (2/b w w*b w v) • w = (2:ℝ) • v := by
    rw [← sub_sub_cancel v ((2/b w w*b w v) • w),← e,sub_sub_cancel]
  refine ⟨(2:ℝ)⁻¹*(2/b w w*b w v),?_⟩
  rw [mul_smul,h,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

end Memory

end
end HilbertMetric.PolynomialFrame
