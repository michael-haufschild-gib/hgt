import GaloisForLFunctions.HTGeometry.SeparatedPointsInverseSquarePacking

/-! # Error margins for a square-root-width physical seam -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open Real

/-- Gaussian cube width in units of the inverse carrier spacing and number
of physical coefficients. -/
def seamFraction : ℝ := 1/(1000000*(1+sqrt packConstant))

theorem seamFraction_pos : 0 < seamFraction := by
  dsimp only [seamFraction]
  positivity

theorem seamFraction_scale : (1+sqrt packConstant)*seamFraction=1/1000000 := by
  unfold seamFraction
  field_simp [ne_of_gt (by positivity : 0<1+sqrt packConstant)]

theorem seamFraction_small : seamFraction ≤ 1/1000000 := by
  have h := seamFraction_scale
  rw [add_mul,one_mul] at h
  linarith only [h,mul_nonneg (sqrt_nonneg packConstant) seamFraction_pos.le]

theorem child_frame_radius {A M ρ : ℝ} (hA : 0<A) (hρ : ρ≤M*ρ)
    (he : M*ρ=seamFraction*A) :
    4*sqrt packConstant/(2*A)*(M*ρ+ρ) ≤ 4*sqrt packConstant*seamFraction := by
  rw [show 4*sqrt packConstant/(2*A)*(M*ρ+ρ)=(2*sqrt packConstant*(M*ρ+ρ))/A by ring,
    div_le_iff₀ hA]
  have h := mul_le_mul_of_nonneg_left hρ (sqrt_nonneg packConstant)
  rw [he] at h ⊢
  linarith only [h]

/-- The linear generator error uses the square-root clock only once; the
quadratic Duhamel term absorbs the entire clock. -/
theorem window_error {A r w v s u p : ℝ} (hA : 0<A) (hA₁ : A≤1) (hr : 0≤r)
    (hrA : r≤seamFraction*A) (hw : w≤8*sqrt packConstant*seamFraction)
    (hv : 0≤v) (hs : 1≤s) (hvs : v*s≤9*r) (hu : 0≤u) (huT : u≤s^2)
    (hp : 0<p) (huP : u≤p) :
    2*w+4*(1+u*v)*(sqrt packConstant/A)*v+9*(4/p*(u*(r/s))) ≤ 1/100 := by
  let c := sqrt packConstant
  have hc : 0≤c := sqrt_nonneg _
  have hβ := seamFraction_pos.le
  have hβ₁ : seamFraction≤1 := seamFraction_small.trans (by norm_num)
  have hrβ : r≤seamFraction := hrA.trans (mul_le_of_le_one_right hβ hA₁)
  have hr₁ : r≤1 := hrβ.trans hβ₁
  have hv₀ : v≤9*r := (le_mul_of_one_le_right hv hs).trans hvs
  have hvs₂ : (v*s)^2≤(9*r)^2 := pow_le_pow_left₀ (mul_nonneg hv (by linarith only [hs])) hvs 2
  have hu₂ := mul_le_mul_of_nonneg_right huT (sq_nonneg v)
  have hrr := mul_le_mul_of_nonneg_left hr₁ hr
  have hq : (1+u*v)*v≤90*(seamFraction*A) := by
    nlinarith only [hv₀,hvs₂,hu₂,hrr,hrA]
  have hform : 4*(1+u*v)*(c/A)*v ≤360*c*seamFraction := by
    rw [show 4*(1+u*v)*(c/A)*v=(4*c*((1+u*v)*v))/A by ring,div_le_iff₀ hA]
    calc 4*c*((1+u*v)*v) ≤ 4*c*(90*(seamFraction*A)) :=
           mul_le_mul_of_nonneg_left hq (by positivity)
         _ = _ := by ring
  have hr' : r/s≤r := div_le_self hr hs
  have hshift : 4/p*(u*(r/s))≤4*seamFraction := by
    rw [show 4/p*(u*(r/s))=4*(u/p)*(r/s) by ring]
    have hratio : u/p≤1 := (div_le_one hp).2 huP
    calc 4*(u/p)*(r/s) ≤ 4*(u/p)*seamFraction :=
           mul_le_mul_of_nonneg_left (hr'.trans hrβ) (mul_nonneg (by norm_num) (div_nonneg hu hp.le))
         _ ≤ 4*seamFraction := mul_le_mul_of_nonneg_right
           (mul_le_of_le_one_right (by norm_num) hratio) hβ
  have hprice := seamFraction_scale
  change (1+c)*seamFraction=_ at hprice
  change 2*w+4*(1+u*v)*(c/A)*v+_≤_
  change w≤8*c*seamFraction at hw
  nlinarith only [hw,hform,hshift,hprice,hβ,mul_nonneg hc hβ]

#print axioms window_error
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
