import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Forward

/-! # A single interval of positive signal inside a forward recording window -/

open Set Filter MeasureTheory
open scoped Interval
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
noncomputable section
variable {J : Type*} [Fintype J]

/-- A packet vanishing at the origin can rise on a fit interval only if
its signed contrast pays for that interval's full contribution. -/
theorem contrast_of_interval (c : J → ℂ) (E : J → ℝ) {w v δ b : ℝ}
    (hw : 0<w) (hv : 0≤v) (hδ : 0≤δ) (hvw : v+δ≤w)
    (hz : packet c E 0=0) (hh : ∀ h∈Icc v (v+δ), b≤‖packet c E h‖^2) :
    δ/w*b≤forwardContrast c E w := by
  let l := v/w
  let u := (v+δ)/w
  have hl : 0≤l := div_nonneg hv hw.le
  have hlu : l≤u := div_le_div_of_nonneg_right (le_add_of_nonneg_right hδ) hw.le
  have hu : u≤1 := (div_le_one hw).mpr hvw
  have hwidth : u-l=δ/w := by dsimp only [u,l]; rw [←sub_div]; ring
  let f (x : ℝ) := ‖packet c E (w*x)‖^2
  have hf : Continuous f := by dsimp only [f,packet,wave]; fun_prop
  have hsub := intervalIntegral.integral_mono_interval hl hlu hu
    (.of_forall fun x => sq_nonneg ‖packet c E (w*x)‖)
    (hf.intervalIntegrable (μ:=volume) 0 1)
  have hfit (x : ℝ) (hx : x∈Icc l u) : b≤f x := by
    have hx₁ := (div_le_iff₀ hw).mp hx.1
    have hx₂ := (le_div_iff₀ hw).mp hx.2
    apply hh
    constructor <;> linarith only [hx₁,hx₂,mul_comm x w]
  have hobs := intervalIntegral.integral_mono_on hlu (intervalIntegrable_const (μ:=volume) (c:=b))
    (hf.intervalIntegrable (μ:=volume) l u) hfit
  rw [intervalIntegral.integral_const,smul_eq_mul,hwidth] at hobs
  have hzero : (∑ i, c i)=0 := by simpa [packet,wave] using hz
  have hmean := forward_mean c E w
  rw [hzero,norm_zero,zero_pow (by norm_num : 2≠0),sub_zero] at hmean
  exact (hobs.trans hsub).trans_eq hmean

#print axioms contrast_of_interval
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
