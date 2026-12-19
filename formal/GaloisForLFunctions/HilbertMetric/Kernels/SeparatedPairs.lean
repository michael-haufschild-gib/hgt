import GaloisForLFunctions.HilbertMetric.Kernels.SingleScaleProfile
import Mathlib.Tactic.LinearCombination

/-!
# Every separated pair forgets the correction

When the leading values at two labels are distinct, their joint
image consists of all pairs agreeing through order one. The rest
of the leading profile and the entire next profile drop out.
The result holds for any number of labels.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

variable {v w : ι → ℝ} {i j : ι}

theorem two_conditions {x : VectorPolys ι} (hx : x ∈ family 2 v w) (i j : ι) :
    (X:ℝ[X])^2 ∣ x j - x i := by
  obtain ⟨f,y,h⟩ := decomposition le_rfl hx
  exact ⟨y j - y i,by rw [h,h];ring⟩

/-- Invert the difference of the profiles to first order. -/
theorem first_inverse (a b : ℝ) (ha : a ≠ 0) :
    (C a + X*C b) * (C (a⁻¹) - X*C (b/a^2)) + X^2 * C ((b/a)^2) = 1 := by
  have h1 : C a * C a⁻¹ = (1:ℝ[X]) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have h2 : C b * C a⁻¹ = C a * C (b/a^2) := by
    rw [← map_mul,← map_mul]
    exact congrArg C (by field_simp)
  have h3 : C b * C (b/a^2) = C ((b/a)^2) := by
    rw [← map_mul,div_pow]
    exact congrArg C (by ring)
  linear_combination h1 + X*h2 - X^2*h3

theorem pair_iff [DecidableEq ι] (hv : v i ≠ v j) (w : ι → ℝ) (a b : ℝ[X]) :
    (∃ x ∈ family 2 v w, x i = a ∧ x j = b) ↔ X^2 ∣ b-a := by
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact two_conditions hx i j
  · rintro ⟨p,hp⟩
    have hij : j ≠ i := fun h => hv (congrArg v h.symm)
    let c := v j - v i
    let d := w j - w i
    let q := C c⁻¹ - X * C (d/c^2)
    let g := p*q
    let f := a - X^2*g*(C (v i)+X*C (w i))
    let y : VectorPolys ι := fun k => if k = j then p*C ((d/c)^2) else 0
    refine ⟨(fun k => f + X^2*g*(C (v k)+X*C (w k)) + X^4*y k),
      ⟨f,g,y,fun _ => rfl⟩,?_,?_⟩
    · simp only [f,y,if_neg hij.symm,mul_zero,add_zero,sub_add_cancel]
    · have he : (C (v j) - C (v i) + X * (C (w j) - C (w i))) * q +
          X^2*C ((d/c)^2) = 1 := by
        rw [← map_sub,← map_sub]
        exact first_inverse c d (sub_ne_zero.mpr hv.symm)
      simp only [f,y,if_true,g]
      linear_combination X^2*p*he - hp

theorem pair_transfer [DecidableEq ι] (hv : v i ≠ v j) (w z : ι → ℝ) :
    onSites (family 2 v w) {i,j} ≤ onSites (family 2 v z) {i,j} := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hi,hj⟩ := (pair_iff hv z _ _).mpr (two_conditions hx i j)
  refine ⟨y,hy,?_⟩
  funext k
  change y k.val = x k.val
  rcases Finset.mem_insert.mp k.property with h|h
  · rw [h,hi]
  · rw [Finset.mem_singleton.mp h,hj]

theorem same_pair [DecidableEq ι] (hv : v i ≠ v j) (w z : ι → ℝ) :
    onSites (family 2 v w) {i,j} = onSites (family 2 v z) {i,j} :=
  le_antisymm (pair_transfer hv _ _) (pair_transfer hv _ _)

end Bend

end
end HilbertMetric.PolynomialFrame
