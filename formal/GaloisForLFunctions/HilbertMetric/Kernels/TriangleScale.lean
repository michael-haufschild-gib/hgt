import GaloisForLFunctions.HilbertMetric.Kernels.PlaneDimensions

/-!
# The area gives the scale of a triangle

The three squared distances yield both the separation parameter and
the coupling coefficient, without a separate reading of time. The
area depends only on the parameter. Shape supplies the missing number.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Bend

theorem dimension (r : ℝ) : finrank ℝ (system r) = 6 := six (orthogonal r) lead_ne

theorem volume_loss (r : ℝ) : loss (liftLaw (system r)) = 6 := by
  have he := lift_loss (system r) (diagonal_in _ _)
  rw [dimension,show Fintype.card Label = 3 by decide] at he
  omega

theorem determinant (r t : ℝ) : (atScale t (shape r)).det = t^12 := by
  rw [shape,curve,metric,gram_scale,det_mul,det_transpose,
    frame_det_at (lift_depth (system r) (diagonal_in _ _)),volume_loss,← pow_add]

/-- Heron's expression in squared lengths, divided by 12. -/
def areaReading (D : Label → Label → ℝ) : ℝ :=
  let a := D 0 1
  let b := D 1 2
  let c := D 0 2
  (4*a*b - (a+b-c)^2)/12

theorem area_det (M : Matrix Label Label ℝ) (hs : ∀ i j, M j i = M i j)
    (hc : M *ᵥ 1 = 1) :
    areaReading (fun i j => M i i + M j j - 2*M i j) = M.det := by
  have hv (i : Label) : M i 0 + M i 1 + M i 2 = 1 := by
    simpa only [mulVec,dotProduct,Pi.one_apply,mul_one,Fin.sum_univ_three] using congrFun hc i
  have h0 : M 0 0 = 1 - M 0 1 - M 0 2 := by linarith only [hv 0]
  have h1 : M 1 1 = 1 - M 0 1 - M 1 2 := by linarith only [hv 1,hs 0 1]
  have h2 : M 2 2 = 1 - M 0 2 - M 1 2 := by linarith only [hv 2,hs 0 2,hs 1 2]
  simp only [areaReading,det_fin_three,h0,h1,h2,hs 0 1,hs 0 2,hs 1 2]
  ring

theorem area (r t : ℝ) : areaReading (distanceSq (shape r) t) = t^12 := by
  have he : distanceSq (shape r) t = fun i j =>
      atScale t (shape r) i i + atScale t (shape r) j j - 2*atScale t (shape r) i j :=
    funext fun i => funext fun j => distance_entries (sym_gram _) t i j
  rw [he,area_det _ (shape_symm r t) (center (diagonal_in _ _) t),determinant]

def scaleReading (D : Label → Label → ℝ) :=
  (areaReading D)^((↑(12:ℕ):ℝ)⁻¹)

theorem scale (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    scaleReading (distanceSq (shape r) t) = t := by
  rw [scaleReading,area,Real.pow_rpow_inv_natCast ht (by decide : (12:ℕ) ≠ 0)]

def decode (D : Label → Label → ℝ) := (scaleReading D,slope (scaleReading D) D)

/-- Joint inverse for scale and slope. -/
theorem identify (r : ℝ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    decode (distanceSq (shape r) t) = (t,r) := by
  rw [decode,scale _ ht.le,measured _ ht hu]

end Triangle

end
end HilbertMetric.PolynomialFrame
