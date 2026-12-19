import GaloisForLFunctions.HilbertMetric.Kernels.TriangleMeasurement

/-!
# Dimension by successive planes

The sum of the dimensions of the extracted planes counts the jets,
including couplings. A nonconstant leading profile and a normal
correction give the dimensions 1,1,2,2. The resulting algebra has
dimension six for any number of labels.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]

theorem layer_size {L : Family ι} (h : Depth (N+1) L) :
    finrank ℝ (jets (N+1) L) = finrank ℝ (value L) + finrank ℝ (jets N (peel L)) := by
  have a := h.size
  have b := h.peel_depth.size
  have e := h.loss_peel
  have d := Submodule.finrank_quotient_add_finrank (value L)
  rw [finrank_pi] at d
  rw [Nat.mul_succ] at a
  omega

theorem all_layers {L : Family ι} (h : Depth N L) :
    finrank ℝ (jets N L) = ∑ j ∈ Finset.range N, finrank ℝ (planes L j) := by
  induction N generalizing L with
  | zero =>
    have he := h.size
    rw [mul_zero] at he
    rw [Finset.range_zero,Finset.sum_empty]
    omega
  | succ n ih =>
    rw [layer_size h,ih h.peel_depth,Finset.sum_range_succ',add_comm]
    rfl

namespace Bend
variable [Nonempty ι] {v w : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem early_size (d : ℕ) (v w : ι → ℝ) :
    finrank ℝ (value (family (d+1) v w)) = 1 := by
  let f : ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun a => fun _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun _ _ h => congrFun h (Classical.arbitrary ι)
  have he : value (family (d+1) v w) = LinearMap.range f := by
    ext x
    rw [early]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,funext fun _ => (mul_one a).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,funext fun _ => (mul_one a).symm⟩
  rw [he,LinearMap.finrank_range_of_inj hf,finrank_self]

omit [DecidableEq ι] in
theorem plane_size {W : Direction ι} {z : ι → ℝ} (hv : (1:ι → ℝ) ⬝ᵥ v = 0)
    (hz : z ⬝ᵥ v ≠ 0) (he : ∀ x, x ∈ W ↔ ∃ a b : ℝ, x = a • (1:ι → ℝ) + b • z) :
    finrank ℝ W = 2 := by
  let f : ℝ × ℝ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p => p.1 • (1:ι → ℝ) + p.2 • z
      map_add' := by intro x y;simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,smul_add,mul_smul] }
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change a • (1:ι → ℝ) + b • z = c • (1:ι → ℝ) + d • z at h
    have hk := congrArg (· ⬝ᵥ v) h
    simp only [add_dotProduct,smul_dotProduct,hv,mul_zero,zero_add,smul_eq_mul] at hk
    have e := mul_right_cancel₀ hz hk
    subst d
    have hx := congrFun (add_right_cancel h) (Classical.arbitrary ι)
    simp only [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at hx
    exact Prod.ext hx rfl
  have hr : W = LinearMap.range f := by
    ext x
    rw [he]
    exact ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h.symm⟩,fun ⟨p,h⟩ => ⟨p.1,p.2,h.symm⟩⟩
  rw [hr,LinearMap.finrank_range_of_inj hf,finrank_prod,finrank_self]

theorem six (h : Normal v w) (hv : v ≠ 0) : finrank ℝ (law v w) = 6 := by
  have hf : finrank ℝ (value (family 0 v w)) = 2 :=
    plane_size h.1 (positive_self hv).ne' (on_plane _ _)
  have hz : (v+w) ⬝ᵥ v ≠ 0 := by
    rw [add_dotProduct,dotProduct_comm w v,h.2.2,add_zero]
    exact (positive_self hv).ne'
  have hl : finrank ℝ (value (peel (family 0 v w))) = 2 :=
    plane_size h.1 hz (last_plane h)
  have k : Depth 1 (peel (family 0 v w)) := (depth 0 v w).peel_depth
  have h0 := k.peel_depth.size
  rw [mul_zero] at h0
  change finrank ℝ (jets 4 (family 2 v w)) = 6
  rw [layer_size (depth 2 v w),early_size,peel_family,layer_size (depth 1 v w),early_size,
    peel_family,layer_size (depth 0 v w),hf,layer_size k,hl]
  omega

end Bend

end
end HilbertMetric.PolynomialFrame
