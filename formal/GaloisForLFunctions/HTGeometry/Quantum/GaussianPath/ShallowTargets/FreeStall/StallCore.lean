import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The stall at spread four: a cancellation between three distances

On a path of seven sites let x⁰, x¹ (rows 0 and 1, upper band 4) and y⁵, y⁶
(rows 5 and 6, lower band 4) be real vectors with

  x⁰_5 = x⁰_6 = x¹_6 = 0,   y⁵_0 = y⁶_0 = y⁶_1 = 0,

each within η of the Taylor coefficients of order < 4 of the free wave at the
date s (the vectors tay_j below), and with the four pairings
S_jk = ∑_l x^j_l y^k_l, (j,k) ∈ {(0,5),(1,5),(1,6),(0,6)}, at most ε. Then

  Φ = 2 S₀₆ - s S₁₆ - s² S₁₅ + s S₀₅
    = s⁶/36 - s⁸/6 + s³ L₃ + s⁴ L₄ + s⁵ L₅ + (quadratic in the deviations),

with L₃, L₄, L₅ linear in the deviations. The unknowns at distance 4 (the
corners x⁰_4, x¹_5, y⁵_1, y⁶_2, which a band-4 matrix may choose freely) enter
only with weight s⁴: the relations at distances 4, 5, 6 cancel them, and the
s⁶ term survives. Hence for s² ≤ 1/12

  s⁶ ≤ 72 (5ε + 6ηs³ + 19η²):

no band-4 pair of frames fits the wave to accuracy o(s³).
-/

open Finset
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
noncomputable section

/-- Taylor coefficients of order < 4 of the wave started at the site 0. -/
def tay0 (s : ℝ) : ℕ → ℝ
  | 0 => 1-s^2/2
  | 1 => s-s^3/3
  | 2 => s^2/2
  | 3 => s^3/6
  | _ => 0

/-- Taylor coefficients of order < 4 of the wave started at the site 1. -/
def tay1 (s : ℝ) : ℕ → ℝ
  | 0 => -s+s^3/3
  | 1 => 1-s^2
  | 2 => s-s^3/2
  | 3 => s^2/2
  | 4 => s^3/6
  | _ => 0

/-- Taylor coefficients of order < 4 of the wave started at the site 5 of a
path of seven sites. -/
def tay5 (s : ℝ) : ℕ → ℝ
  | 2 => -s^3/6
  | 3 => s^2/2
  | 4 => -s+s^3/2
  | 5 => 1-s^2
  | 6 => s-s^3/3
  | _ => 0

/-- Taylor coefficients of order < 4 of the wave started at the far end 6. -/
def tay6 (s : ℝ) : ℕ → ℝ
  | 3 => -s^3/6
  | 4 => s^2/2
  | 5 => -s+s^3/3
  | 6 => 1-s^2/2
  | _ => 0

private theorem dev {x τ η : ℝ} (h : |x-τ| ≤ η) : ∃ a, x=τ+a ∧ |a| ≤ η :=
  ⟨x-τ,by ring,h⟩

private theorem prod_le {a b η : ℝ} (ha : |a| ≤ η) (hb : |b| ≤ η) : |a*b| ≤ η*η := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The combination of the four pairings in terms of the deviations. -/
private theorem stall_identity (s a1 a2 a3 a4 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 d2 d3 d4 d5 : ℝ) :
    2*((s^2/2+a2)*(0+d2)+(s^3/6+a3)*(-s^3/6+d3)+(0+a4)*(s^2/2+d4))-
      s*((s-s^3/2+b2)*(0+d2)+(s^2/2+b3)*(-s^3/6+d3)+(s^3/6+b4)*(s^2/2+d4)+
        (0+b5)*(-s+s^3/3+d5))-
      s^2*((1-s^2+b1)*(0+c1)+(s-s^3/2+b2)*(-s^3/6+c2)+(s^2/2+b3)*(s^2/2+c3)+
        (s^3/6+b4)*(-s+s^3/2+c4)+(0+b5)*(1-s^2+c5))+
      s*((s-s^3/3+a1)*(0+c1)+(s^2/2+a2)*(-s^3/6+c2)+(s^3/6+a3)*(s^2/2+c3)+
        (0+a4)*(-s+s^3/2+c4))=
    s^6/36-s^8/6+s^3*(a3/6+b4/2-c2/2-d3/6)+
      s^4*(-a2/6+a4/2-b3/3+2*b5/3+2*c1/3-c3/3+d2/2-d4/6)+s^5*(b2/6-b4/2+c2/2-c4/6)+
      (2*(a2*d2+a3*d3+a4*d4)-s*(b2*d2+b3*d3+b4*d4+b5*d5)-
        s^2*(b1*c1+b2*c2+b3*c3+b4*c4+b5*c5)+s*(a1*c1+a2*c2+a3*c3+a4*c4)) := by
  ring

/-- Assembling the bounds on the pieces of the combination. -/
private theorem stall_assembly {s η ε S05 S15 S16 S06 L3 L4 L5 Q1 Q2 Q3 Q4 : ℝ} (hs : 0 ≤ s)
    (hs2 : s^2 ≤ 1/12) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hid : 2*S06-s*S16-s^2*S15+s*S05=
      s^6/36-s^8/6+s^3*L3+s^4*L4+s^5*L5+(2*Q1-s*Q2-s^2*Q3+s*Q4))
    (e05 : |S05| ≤ ε) (e15 : |S15| ≤ ε) (e16 : |S16| ≤ ε) (e06 : |S06| ≤ ε)
    (kL3 : |L3| ≤ 4/3*η) (kL4 : |L4| ≤ 10/3*η) (kL5 : |L5| ≤ 4/3*η) (kQ1 : |Q1| ≤ 3*(η*η))
    (kQ2 : |Q2| ≤ 4*(η*η)) (kQ3 : |Q3| ≤ 5*(η*η)) (kQ4 : |Q4| ≤ 4*(η*η)) :
    s^6 ≤ 72*(5*ε+6*η*s^3+19*η^2) := by
  have hs1 : s ≤ 1 := by nlinarith only [hs,hs2]
  have hs3 : 0 ≤ s^3 := by positivity
  have hs4 : s^4 ≤ s^3 := by
    have := pow_le_pow_of_le_one hs hs1 (show 3 ≤ 4 by norm_num); linarith
  have hs5 : s^5 ≤ s^3 := by
    have := pow_le_pow_of_le_one hs hs1 (show 3 ≤ 5 by norm_num); linarith
  have hs8 : s^8 ≤ s^6/12 := by
    have h := mul_le_mul_of_nonneg_left hs2 (by positivity : (0:ℝ) ≤ s^6)
    have e : s^6*s^2=s^8 := by ring
    linarith
  have hsq : s^2 ≤ 1 := by linarith
  have hs2' : (0:ℝ) ≤ s^2 := by positivity
  have t3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le kL3) hs3
  have t4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le kL4) (by positivity : (0:ℝ) ≤ s^4)
  have t5 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le kL5) (by positivity : (0:ℝ) ≤ s^5)
  have q2 := mul_le_mul_of_nonneg_left (le_of_abs_le kQ2) hs
  have q3 := mul_le_mul_of_nonneg_left (le_of_abs_le kQ3) hs2'
  have q4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le kQ4) hs
  have q1 := neg_le_of_abs_le kQ1
  have f16 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le e16) hs
  have f15 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le e15) hs2'
  have f05 := mul_le_mul_of_nonneg_left (le_of_abs_le e05) hs
  have f06 := le_of_abs_le e06
  have m1 := mul_le_mul_of_nonneg_right hs1 hε
  have m2 := mul_le_mul_of_nonneg_right hsq hε
  have m3 := mul_le_mul_of_nonneg_right hs4 (by positivity : (0:ℝ) ≤ 10/3*η)
  have m4 := mul_le_mul_of_nonneg_right hs5 (by positivity : (0:ℝ) ≤ 4/3*η)
  have m5 := mul_le_mul_of_nonneg_right hs1 (by positivity : (0:ℝ) ≤ 4*(η*η))
  have m6 := mul_le_mul_of_nonneg_right hsq (by positivity : (0:ℝ) ≤ 5*(η*η))
  have hsqη : η^2=η*η := sq η
  linarith only [hid,t3,t4,t5,q1,q2,q3,q4,f16,f15,f05,f06,m1,m2,m3,m4,m5,m6,hs8,hsqη]

/-- **The stall inequality.** -/
theorem stall_core {s η ε : ℝ} (hs : 0 ≤ s) (hs2 : s^2 ≤ 1/12) (x0 x1 y5 y6 : ℕ → ℝ)
    (hx05 : x0 5=0) (hx06 : x0 6=0) (hx16 : x1 6=0) (hy50 : y5 0=0) (hy60 : y6 0=0)
    (hy61 : y6 1=0)
    (h0 : ∀ l, l ≤ 6 → |x0 l-tay0 s l| ≤ η) (h1 : ∀ l, l ≤ 6 → |x1 l-tay1 s l| ≤ η)
    (h5 : ∀ l, l ≤ 6 → |y5 l-tay5 s l| ≤ η) (h6 : ∀ l, l ≤ 6 → |y6 l-tay6 s l| ≤ η)
    (e05 : |∑ l ∈ range 7, x0 l*y5 l| ≤ ε) (e15 : |∑ l ∈ range 7, x1 l*y5 l| ≤ ε)
    (e16 : |∑ l ∈ range 7, x1 l*y6 l| ≤ ε) (e06 : |∑ l ∈ range 7, x0 l*y6 l| ≤ ε) :
    s^6 ≤ 72*(5*ε+6*η*s^3+19*η^2) := by
  simp only [sum_range_succ,sum_range_zero,zero_add,hx05,hx06,hx16,hy50,hy60,hy61,
    zero_mul,mul_zero,add_zero] at e05 e15 e16 e06
  have hη : 0 ≤ η := (abs_nonneg _).trans (h0 0 (by norm_num))
  have hε : 0 ≤ ε := (abs_nonneg _).trans e05
  have hs1 : s ≤ 1 := by nlinarith only [hs,hs2]
  -- deviations from the Taylor coefficients
  obtain ⟨a1,ea1,ba1⟩ := dev (h0 1 (by norm_num))
  obtain ⟨a2,ea2,ba2⟩ := dev (h0 2 (by norm_num))
  obtain ⟨a3,ea3,ba3⟩ := dev (h0 3 (by norm_num))
  obtain ⟨a4,ea4,ba4⟩ := dev (h0 4 (by norm_num))
  obtain ⟨b1,eb1,bb1⟩ := dev (h1 1 (by norm_num))
  obtain ⟨b2,eb2,bb2⟩ := dev (h1 2 (by norm_num))
  obtain ⟨b3,eb3,bb3⟩ := dev (h1 3 (by norm_num))
  obtain ⟨b4,eb4,bb4⟩ := dev (h1 4 (by norm_num))
  obtain ⟨b5,eb5,bb5⟩ := dev (h1 5 (by norm_num))
  obtain ⟨c1,ec1,bc1⟩ := dev (h5 1 (by norm_num))
  obtain ⟨c2,ec2,bc2⟩ := dev (h5 2 (by norm_num))
  obtain ⟨c3,ec3,bc3⟩ := dev (h5 3 (by norm_num))
  obtain ⟨c4,ec4,bc4⟩ := dev (h5 4 (by norm_num))
  obtain ⟨c5,ec5,bc5⟩ := dev (h5 5 (by norm_num))
  obtain ⟨d2,ed2,bd2⟩ := dev (h6 2 (by norm_num))
  obtain ⟨d3,ed3,bd3⟩ := dev (h6 3 (by norm_num))
  obtain ⟨d4,ed4,bd4⟩ := dev (h6 4 (by norm_num))
  obtain ⟨d5,ed5,bd5⟩ := dev (h6 5 (by norm_num))
  simp only [tay0] at ea1 ea2 ea3 ea4
  simp only [tay1] at eb1 eb2 eb3 eb4 eb5
  simp only [tay5] at ec1 ec2 ec3 ec4 ec5
  simp only [tay6] at ed2 ed3 ed4 ed5
  rw [ea1,ea2,ea3,ea4,ec1,ec2,ec3,ec4] at e05
  rw [eb1,eb2,eb3,eb4,eb5,ec1,ec2,ec3,ec4,ec5] at e15
  rw [eb2,eb3,eb4,eb5,ed2,ed3,ed4,ed5] at e16
  rw [ea2,ea3,ea4,ed2,ed3,ed4] at e06
  have hid := stall_identity s a1 a2 a3 a4 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 d2 d3 d4 d5
  refine stall_assembly hs hs2 hη hε hid e05 e15 e16 e06 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := abs_le.mp ba3; have := abs_le.mp bb4; have := abs_le.mp bc2; have := abs_le.mp bd3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp ba2; have := abs_le.mp ba4; have := abs_le.mp bb3; have := abs_le.mp bb5
    have := abs_le.mp bc1; have := abs_le.mp bc3; have := abs_le.mp bd2; have := abs_le.mp bd4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp bb2; have := abs_le.mp bb4; have := abs_le.mp bc2; have := abs_le.mp bc4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp (prod_le ba2 bd2); have := abs_le.mp (prod_le ba3 bd3)
    have := abs_le.mp (prod_le ba4 bd4)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp (prod_le bb2 bd2); have := abs_le.mp (prod_le bb3 bd3)
    have := abs_le.mp (prod_le bb4 bd4); have := abs_le.mp (prod_le bb5 bd5)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp (prod_le bb1 bc1); have := abs_le.mp (prod_le bb2 bc2)
    have := abs_le.mp (prod_le bb3 bc3); have := abs_le.mp (prod_le bb4 bc4)
    have := abs_le.mp (prod_le bb5 bc5)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have := abs_le.mp (prod_le ba1 bc1); have := abs_le.mp (prod_le ba2 bc2)
    have := abs_le.mp (prod_le ba3 bc3); have := abs_le.mp (prod_le ba4 bc4)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.FreeStall
