import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Linearizing the date specified by a spectral clock

A perturbation of size ρ gives amplitude tρ at the unperturbed date
t. Using one common perturbation interval permits many different
dates on a single draw. -/

open Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section

def radius (D J L : ℝ) := D^3*J/L

variable {D J L u v ρ B W A G w : ℝ}

theorem radius_bounds (hd : 4 ≤ D) (hj : 1 ≤ J) (hl : D^40*J^2 ≤ L) :
    0 < L ∧ 0 < radius D J L ∧ D^9 * radius D J L ≤ 1 ∧
      D^25*(D*L)*(radius D J L)^2 ≤ 1 := by
  have hp : 1 ≤ D := by linarith only [hd]
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  refine ⟨hL,by unfold radius; positivity,?_,?_⟩
  · rw [radius,←mul_div_assoc,div_le_one hL,←mul_assoc,←pow_add]
    exact (mul_le_mul (pow_le_pow_right₀ hp (by omega))
      (by rw [sq]; exact le_mul_of_one_le_left (by positivity) hj) (by positivity)
      (by positivity)).trans hl
  · have h : D^32*J^2 ≤ L :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) (sq_nonneg _)).trans hl
    rw [show D^25*(D*L)*(radius D J L)^2=D^32*J^2/L by unfold radius; field_simp,
      div_le_one hL]
    exact h

theorem clock_bounds (hd : 4 ≤ D) (hj : 1 ≤ J) (hl : D^40*J^2 ≤ L)
    (hu : u ∈ Icc L (D*L)) (hw : W ∈ Icc 1 (D^3)) :
    let t := u/W
    let B := t*radius D J L
    0 < t ∧ J ≤ B ∧ D^20*(D^5*B^2) ≤ t := by
  intro t B
  obtain ⟨hL,hR,_,hcap⟩ := radius_bounds hd hj hl
  have h₀ := hL.trans_le hu.1
  have h₁ := zero_lt_one.trans_le hw.1
  have hp : 0 < t := div_pos h₀ h₁
  have ht : t ≤ D*L := (div_le_self h₀.le hw.1).trans hu.2
  refine ⟨hp,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (div_le_div₀ h₀.le hu.1 h₁ hw.2) hR.le)
    exact le_of_eq (by unfold radius; field_simp)
  · have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ D^25)) (sq_nonneg _)).trans hcap
    calc
      _ = t*(D^25*t*radius D J L^2) := by unfold B; ring
      _ ≤ t := mul_le_of_le_one_right hp.le hh

private theorem small_shift (hd : 4 ≤ D) (hj : 1 ≤ J) (hl : D^40*J^2 ≤ L)
    (hr : ρ ∈ Icc 0 (radius D J L)) (ha : |A| ≤ D^3)
    (he : |G-W-ρ*A| ≤ D^9*ρ^2) : |G-W| ≤ D^4*ρ ∧ D^4*ρ ≤ 1 := by
  obtain ⟨_,hR,h,_⟩ := radius_bounds hd hj hl
  have hρ := hr.1
  have h₁ : 1 ≤ D := by linarith only [hd]
  have hs : D^9 * ρ ≤ 1 := (mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans h
  have hb : 1 + D^3 ≤ D^4 := by
    rw [show D^4=D^3*D from pow_succ D 3]
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D^3),
      one_le_pow₀ (n:=3) h₁]
  refine ⟨?_,(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega)) hρ).trans hs⟩
  apply (le_trans _ (mul_le_mul_of_nonneg_right hb hρ))
  rw [add_mul,one_mul]
  have h₀ : D^9*ρ^2 ≤ ρ := by
    rw [sq,←mul_assoc]
    exact mul_le_of_le_one_left hρ hs
  have hv : |ρ*A| ≤ D^3*ρ := by
    rw [abs_mul,abs_of_nonneg hρ,mul_comm]
    exact mul_le_mul_of_nonneg_right ha hρ
  linarith only [he,h₀,hv,abs_sub_abs_le_abs_sub (G-W) (ρ*A)]

/-- The nonlinear time lies within a half-window of the tangent date.
G is the perturbed gap, W the initial gap and A its linear response. -/
theorem retime (hd : 4 ≤ D) (hj : 1 ≤ J) (hl : D^40*J^2 ≤ L)
    (hu : u ∈ Icc L (D*L)) (hw : 8 ≤ w)
    (hr : ρ ∈ Icc 0 (radius D J L)) (ha : |A| ≤ D^3)
    (he : |G-W-ρ*A| ≤ D^9*ρ^2) (hg : 2 ≤ G)
    (hv : v*G ∈ Icc u (u+w/8)) :
    1 ≤ W ∧ |v - (u/W + (-A/W)*(u/W*ρ))| ≤ w/2 := by
  obtain ⟨hL,hR,_,hcap⟩ := radius_bounds hd hj hl
  obtain ⟨hgap,h₀⟩ := small_shift hd hj hl hr ha he
  have hW : 1 ≤ W := by linarith only [hg,(abs_le.mp hgap).2,h₀]
  have hp := zero_lt_one.trans_le hW
  have hG : 0 < G := by linarith only [hg]
  have h₁ : 1 ≤ D := by linarith only [hd]
  have hρ := hr.1
  let t := u/W
  let a := -A/W
  have ht : 0 < t := div_pos (hL.trans_le hu.1) hp
  have ht' : t ≤ D*L := (div_le_self (hL.le.trans hu.1) hW).trans hu.2
  have hb : |a| ≤ D^3 := by
    rw [show a = -A/W from rfl,abs_div,abs_neg,abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) hW).trans ha
  have hsmall (p : ℕ) (h : p ≤ 25) : D^p*t*ρ^2 ≤ 1 :=
    (mul_le_mul (mul_le_mul (pow_le_pow_right₀ h₁ h) ht' ht.le (by positivity))
      (pow_le_pow_left₀ hρ hr.2 2) (sq_nonneg _) (by positivity)).trans hcap
  have hlin : |t*(G-W-ρ*A)| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left he ht.le).trans
    rw [←mul_assoc,mul_comm t]
    exact hsmall 9 (by omega)
  have hcross : |a*(t*ρ)*(G-W)| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg ht.le hρ)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) hgap
      (abs_nonneg _) (by positivity)).trans
    rw [show D^3*(t*ρ)*(D^4*ρ)=D^7*t*ρ^2 by ring]
    exact hsmall 7 (by omega)
  refine ⟨hW,?_⟩
  have hid : (v-(t+a*(t*ρ)))*G = (v*G-u)-t*(G-W-ρ*A)-a*(t*ρ)*(G-W) := by
    unfold a t
    field_simp
    ring
  have hu' : |v*G-u| ≤ w/8 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    exact sub_le_iff_le_add'.mpr hv.2
  apply le_of_mul_le_mul_right _ hG
  rw [←abs_of_pos hG,←abs_mul,hid,abs_of_pos hG]
  apply (abs_sub ..).trans
  apply (add_le_add ((abs_sub ..).trans (add_le_add hu' hlin)) hcross).trans
  linarith only [hw,mul_le_mul_of_nonneg_left hg (by linarith only [hw] : 0 ≤ w)]

#print axioms clock_bounds
#print axioms retime

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
