import GaloisForLFunctions.HilbertMetric.Kernels.TriangleVolumes

/-!
# Algebraic meaning of the slope of a triangle

A mixed quadratic and cubic signal is admissible precisely at the
measured slope. It also acts with bounded gain there. Dilation by s
sends the slope r to s r. Multiplication by X erases this distinction.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
namespace Triangle
open Bend

def test (c : ℝ) : VectorPolys Label := ![0,X^2,2*X^2+C c*X^3]

theorem discrepancy (r c : ℝ) : error r (test c) = C (c-r)*X^3 := by
  simp [error,test]
  ring

theorem admissible (r c : ℝ) : cut 4 (test c) ∈ system r ↔ c = r := by
  rw [member_iff,discrepancy]
  refine ⟨fun h => ?_,fun he => ?_⟩
  · have ht := X_pow_dvd_iff.mp h.2 3 (by decide)
    rw [coeff_C_mul_X_pow,if_pos rfl] at ht
    exact sub_eq_zero.mp ht
  · simp [test,he]

theorem test_signal (r c : ℝ) :
    (∃ C : ℝ, ∀ t : ℝ, |t| ≤ 1 → ∀ x,
      (x ⬝ᵥ readAt t (test c))^2 ≤ C^2 * form (shape r) t x) ↔ c = r :=
  (signal (A := system r) (diagonal_in _ _) (test c)).symm.trans (admissible _ _)

theorem test_gain (r c : ℝ) :
    (∃ C : ℝ, Below (diagonal (test c) * shape r * (diagonal (test c))ᵀ) (shape r) C) ↔ c = r :=
  (gain (A := system r) (diagonal_in _ _) (test c)).symm.trans (admissible _ _)

theorem inclusion_iff (r c : ℝ) : system c ≤ system r ↔ c = r :=
  ⟨fun h => (admissible _ _).mp (h ((admissible _ _).mpr rfl)),fun h => h ▸ le_rfl⟩

theorem scale_change (r s : ℝ) (x : VectorPolys Label) (hx : x ∈ liftLaw (system r)) :
    dilate s x ∈ liftLaw (system (s*r)) := by
  rw [lifted,member_iff] at hx ⊢
  obtain ⟨u,hu⟩ := hx.1
  obtain ⟨v,hv⟩ := hx.2
  constructor
  · refine ⟨C s^2 * u.comp (C s*X),?_⟩
    unfold dilate
    rw [← sub_comp,hu,mul_comp,pow_comp,X_comp]
    ring
  · have he : error (s*r) (dilate s x) = (error r x).comp (C s*X) := by
      simp only [error,dilate,sub_comp,mul_comp,add_comp,C_comp,X_comp,map_mul,ofNat_comp]
      ring
    refine ⟨C s^4 * v.comp (C s*X),?_⟩
    rw [he,hv,mul_comp,pow_comp,X_comp]
    ring

theorem scale_exact (r : ℝ) : ScaleLaw (shape r) ↔ r = 0 := by
  refine ⟨fun h => Classical.byContradiction fun hr => coupling r hr h,?_⟩
  rintro rfl
  have h := lift_depth (system 0) (diagonal_in _ _)
  apply (scale_law_iff h).mpr
  apply (stable_iff_split h (show 0 < (2:ℝ) by norm_num) (by norm_num)).mp
  exact fun x hx => by simpa only [mul_zero] using scale_change 0 2 x hx

theorem lag_one (r c : ℝ) (x : VectorPolys Label) (hx : x ∈ liftLaw (system c)) :
    (X:ℝ[X]) • x ∈ liftLaw (system r) := by
  rw [lifted,member_iff] at hx ⊢
  obtain ⟨u,hu⟩ := hx.1
  obtain ⟨v,hv⟩ := hx.2
  constructor
  · refine ⟨X*u,?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,hu]
    ring
  · have he : error r ((X:ℝ[X]) • x) =
        X * error c x + X^2 * (C c-C r) * (x 1-x 0) := by
      simp only [error,Pi.smul_apply,smul_eq_mul]
      ring
    refine ⟨X*v+(C c-C r)*u,?_⟩
    rw [he,hv,hu]
    ring

end Triangle

end
end HilbertMetric.PolynomialFrame
