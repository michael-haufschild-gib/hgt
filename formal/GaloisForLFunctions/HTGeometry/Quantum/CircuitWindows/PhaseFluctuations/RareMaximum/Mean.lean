import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.ProductMoment
import GaloisForLFunctions.HTGeometry.DiagonalProjectorClockPackingLaw
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # A sub-Gaussian bound for a block average of independent phases -/

open Set MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

variable {B : ℕ}

def phaseSum (z : UnitAddTorus (Fin B)) : ℂ := ∑ j, ((z j).toCircle:ℂ)

theorem phaseSum_continuous (B : ℕ) : Continuous (phaseSum (B:=B)) := by
  unfold phaseSum
  exact continuous_finsetSum _ fun j _ =>
    (AddCircle.continuous_toCircle.comp (continuous_apply j)).subtype_val

private def component (c : ℂ) (z : UnitAddTorus (Fin B)) : ℝ := (phaseSum z * c).re

private theorem range_component {c : ℂ} (hc : ‖c‖=1) (z : UnitAddTorus (Fin B)) :
    component c z ∈ Icc (-(B:ℝ)) B := by
  apply abs_le.mp
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,hc,mul_one,phaseSum]
  apply (norm_sum_le ..).trans
  simp only [Circle.norm_coe,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact le_rfl

private theorem component_change {c : ℂ} (hc : ‖c‖=1) (i : Fin B)
    (x y : UnitAddTorus (Fin B)) (h : ∀ j, j≠i → x j=y j) :
    component c x-component c y ≤ 2 := by
  have he : phaseSum x - phaseSum y = ((x i).toCircle:ℂ) - (y i).toCircle := by
    rw [phaseSum,phaseSum,←Finset.sum_sub_distrib]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by rw [h j hj,sub_self]
  rw [component,component,←Complex.sub_re,←sub_mul,he]
  apply (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans _)
  rw [norm_mul,hc,mul_one]
  exact (norm_sub_le ..).trans (by rw [Circle.norm_coe,Circle.norm_coe]; norm_num)

private theorem component_mean (B : ℕ) (c : ℂ) :
    (∫ z : UnitAddTorus (Fin B), component c z) = 0 := by
  letI : (volume : Measure (UnitAddTorus (Fin B))).IsAddHaarMeasure := {}
  let u : UnitAddTorus (Fin B) := fun _ => ((1/2:ℝ) : UnitAddCircle)
  have h (z : UnitAddTorus (Fin B)) : component c (u+z) = -component c z := by
    have h' : phaseSum (u+z) = -phaseSum z := by
      simp only [phaseSum,Pi.add_apply,u,AddCircle.toCircle_add,Circle.coe_mul,
        coe_toCircle_half,neg_one_mul,Finset.sum_neg_distrib]
    rw [component,h',neg_mul,Complex.neg_re,component]
  have h₀ := integral_add_left_eq_self (μ:=volume) (component c) u
  simp_rw [h] at h₀
  rw [integral_neg] at h₀
  linarith only [h₀]

private theorem component_tail (hb : 0 < B) {c : ℂ} (hc : ‖c‖=1) :
    volume.real {z : UnitAddTorus (Fin B) | (B:ℝ)/64 ≤ |component c z|} ≤
      2*Real.exp (-(B:ℝ)/8192) := by
  have hm : Measurable (component (B:=B) c) :=
    (Complex.continuous_re.comp ((phaseSum_continuous B).mul_const c)).measurable
  have h := product_moment volume 2 B (component c) hm (range_component hc)
    (fun i x y hxy => by rw [NNReal.coe_ofNat]; exact component_change hc i x y hxy)
  change HasSubgaussianMGF (fun z => component c z -
    ∫ y : UnitAddTorus (Fin B), component c y) (B*((2:NNReal)/2)^2)
      (volume : Measure (UnitAddTorus (Fin B))) at h
  simp only [component_mean,sub_zero,div_self (by norm_num : (2:NNReal)≠0),one_pow,mul_one] at h
  have hq : -((B:ℝ)/64)^2/(2*(B:ℝ)) = -(B:ℝ)/8192 := by field_simp; ring
  let A := {z : UnitAddTorus (Fin B) | (B:ℝ)/64 ≤ component c z}
  let D := {z : UnitAddTorus (Fin B) | (B:ℝ)/64 ≤ -component c z}
  have ha : volume.real A ≤ Real.exp (-(B:ℝ)/8192) := by
    simpa only [NNReal.coe_natCast,hq] using h.measure_ge_le (by positivity : (0:ℝ) ≤ B/64)
  have hd : volume.real D ≤ Real.exp (-(B:ℝ)/8192) := by
    simpa only [Pi.neg_apply,NNReal.coe_natCast,hq] using h.neg.measure_ge_le (by positivity : (0:ℝ) ≤ B/64)
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le A D).trans (add_le_add ha hd))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change (B:ℝ)/64 ≤ |component c z| at hz
  rw [abs_eq_max_neg,le_max_iff] at hz
  exact hz

/-- Large complex average forces a large real or imaginary projection. -/
theorem block_tail (hb : 0 < B) :
    volume.real {z : UnitAddTorus (Fin B) | (B:ℝ)/32 < ‖phaseSum z‖} ≤
      4*Real.exp (-(B:ℝ)/8192) := by
  let A (c : ℂ) := {z : UnitAddTorus (Fin B) | (B:ℝ)/64 ≤ |component c z|}
  have h₁ := component_tail hb (norm_one (α:=ℂ))
  have h₂ := component_tail hb Complex.norm_I
  have he := (measureReal_union_le (μ:=volume) (A 1) (A Complex.I)).trans (add_le_add h₁ h₂)
  apply le_trans _ (he.trans_eq (by ring))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  change (B:ℝ)/32 < _ at hz
  change (B:ℝ)/64 ≤ |component 1 z| ∨ (B:ℝ)/64 ≤ |component Complex.I z|
  rw [component,mul_one,component,Complex.mul_I_re,abs_neg]
  exact or_iff_not_imp_left.mpr fun h =>
    by linarith only [hz,Complex.norm_le_abs_re_add_abs_im (phaseSum z),lt_of_not_ge h]

#print axioms block_tail
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
