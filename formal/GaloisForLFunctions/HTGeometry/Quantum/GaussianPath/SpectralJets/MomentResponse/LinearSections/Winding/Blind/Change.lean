import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

/-! # Changing the base angle in one field plane -/

open Set MeasureTheory Filter
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
noncomputable section
open scoped ENNReal

def relative (a b : ℝ) := (b-a)/(1+a*b)
def turnFrom (a r : ℝ) := (a+r)/(1-a*r)

theorem relative_mem {a b R : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc a (a+R)) :
    relative a b ∈ Icc 0 R := by
  have hp : 1 ≤ 1+a*b := le_add_of_nonneg_right (mul_nonneg ha.1 (ha.1.trans hb.1))
  have hn := sub_nonneg.mpr hb.1
  exact ⟨div_nonneg hn (zero_le_one.trans hp),
    (div_le_self hn hp).trans (sub_le_iff_le_add'.mpr hb.2)⟩

theorem turn_relative {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    turnFrom a (relative a b) = b := by
  have hp : 0 < 1+a*b := by positivity
  have h₀ : 0 < 1-a*relative a b := by
    rw [relative,←mul_div_assoc,sub_pos,div_lt_one hp]
    linarith only [sq_nonneg a]
  rw [turnFrom,div_eq_iff h₀.ne',relative]
  field_simp
  ring

private theorem denominator {a r : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) (1/2)) :
    1/2 ≤ 1-a*r := by
  linarith only [(mul_le_of_le_one_left hr.1 ha.2).trans hr.2]

private theorem change_length {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Icc (0:ℝ) (1/2)) :
    volume (turnFrom a '' S) ≤ ENNReal.ofReal 8 * volume S := by
  let d (r : ℝ) := (1+a^2)/(1-a*r)^2
  have hden (r) (hr : r ∈ S) : 0 < 1-a*r :=
    lt_of_lt_of_le (by norm_num) (denominator ha (hs hr))
  have hd (r) (hr : r ∈ S) : HasDerivWithinAt (turnFrom a) (d r) S r := by
    have h := ((hasDerivAt_id' r).const_add a).div
      (((hasDerivAt_id' r).const_mul a).const_sub 1) (hden r hr).ne'
    rw [show d r = (1*(1-a*r)-(a+r)*(-(a*1)))/(1-a*r)^2 by unfold d; ring]
    exact h.hasDerivWithinAt
  have hmono : MonotoneOn (turnFrom a) S := by
    intro r hr s hh h
    rw [turnFrom,turnFrom,div_le_div_iff₀ (hden r hr) (hden s hh)]
    linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 1+a^2) (sub_nonneg.mpr h)]
  rw [←lintegral_deriv_eq_volume_image_of_monotoneOn hm hd hmono,←setLIntegral_const]
  apply setLIntegral_mono measurable_const
  intro r hr
  apply ENNReal.ofReal_le_ofReal
  unfold d
  rw [div_le_iff₀ (pow_pos (hden r hr) 2)]
  have h₁ := pow_le_pow_left₀ ha.1 ha.2 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (denominator ha (hs hr)) 2
  linarith only [h₁,h₂]

theorem angular_length {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ Icc (0:ℝ) (1/2)) (B : Set ℝ)
    (h : ∀ b ∈ B, 0 ≤ b ∧ relative a b ∈ S) :
    volume.real B ≤ 8 * volume.real S := by
  have hsub : B ⊆ turnFrom a '' S :=
    fun b hb => ⟨relative a b,(h b hb).2,turn_relative ha.1 (h b hb).1⟩
  have hn : volume S ≠ ⊤ := measure_ne_top_of_subset hs measure_Icc_lt_top.ne
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn)
    ((measure_mono hsub).trans (change_length ha hm hs))).trans_eq
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤8)]
  rfl

#print axioms angular_length

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding.Blind
