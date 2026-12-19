import GaloisForLFunctions.HilbertMetric.Kernels.LocalSums

/-!
# Exact energy of a channel

The least squared comparison constant for one signal is its inverse
Gram energy. The statement applies pointwise, so the signals and the
testing directions may vary with the parameter.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace LocalGram

open Filter Topology

variable [Fintype ι] [DecidableEq ι] {G H : Path ι}

theorem positive_at {A : Matrix ι ι ℝ} (s : Aᵀ = A) (h : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (ha : A.det ≠ 0) (x : ι → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) :=
  positive_centre (G := fun _ => A) (fun _ _ => analyticAt_const)
    (Eventually.of_forall fun _ => ⟨s,h⟩) ha x hx

theorem regular_of_positive {A : Matrix ι ι ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y he
  by_contra hn
  have hx := h (x-y) (sub_ne_zero.mpr hn)
  rw [mulVec_sub,he,sub_self,dotProduct_zero] at hx
  exact lt_irrefl _ hx

theorem regular_sum (g : Nonnegative G) (h : Nonnegative H)
    (u : ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t).det ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ((G+H) t).det ≠ 0 := by
  filter_upwards [g,h,u] with t a b hu
  apply regular_of_positive
  intro x hx
  rw [Pi.add_apply,add_mulVec,dotProduct_add]
  exact add_pos_of_pos_of_nonneg (positive_at a.1 a.2 hu x hx) (b.2 x)

def energy (A : Matrix ι ι ℝ) (b : ι → ℝ) := b ⬝ᵥ (A⁻¹ *ᵥ b)

theorem least_energy {A : Matrix ι ι ℝ} (s : Aᵀ = A) (h : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x))
    (ha : A.det ≠ 0) (b : ι → ℝ) (c : ℝ) :
    energy A b ≤ c^2 ↔ ∀ x : ι → ℝ, (x ⬝ᵥ b)^2 ≤ c^2 * (x ⬝ᵥ (A *ᵥ x)) := by
  let v := A⁻¹ *ᵥ b
  have e : A *ᵥ v = b := by
    dsimp only [v]
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),one_mulVec]
  rw [energy,dotProduct_comm]
  change v ⬝ᵥ b ≤ c^2 ↔ _
  by_cases hv : v = 0
  · rw [hv,mulVec_zero] at e
    rw [← e,dotProduct_zero]
    simp only [dotProduct_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact iff_of_true (sq_nonneg _) fun _ => mul_nonneg (sq_nonneg _) (h _)
  have hp := positive_at s h ha v hv
  rw [e] at hp
  constructor
  · intro hc x
    have he : v ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ b := by
      rw [dotProduct_mulVec,← mulVec_transpose,s,e,dotProduct_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (h x))
    have hu := h ((v ⬝ᵥ b) • x - (x ⬝ᵥ b) • v)
    simp only [mulVec_sub,mulVec_smul,e,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,he] at hu
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hu]
  · intro hc
    have hu := hc v
    rw [e,sq] at hu
    exact (mul_le_mul_iff_left₀ hp).mp hu

theorem channel_energy (g : Nonnegative G)
    (u : ∀ᶠ t in 𝓝[≠] (0:ℝ), (G t).det ≠ 0) (b : VectorPolys ι) :
    Dominated (channel b) G ↔
      ∃ c : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ), energy (G t) (readAt t b) ≤ c^2 := by
  simp only [Dominated,channel_form]
  apply exists_congr
  intro c
  constructor
  · intro h
    filter_upwards [h,g,u] with t ht a hu
    exact (least_energy a.1 a.2 hu _ _).mpr ht
  · intro h
    filter_upwards [h,g,u] with t ht a hu
    exact (least_energy a.1 a.2 hu _ _).mp ht

end LocalGram

end
end HilbertMetric.PolynomialFrame
