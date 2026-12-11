import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.Neighbours

/-! # Independent positive collision dates in a scalar return window -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
noncomputable section
open Finset Set Real
open EmptyVisitFlux EmptyVisitFlux.PairClocks PrecisionResponse
open private phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc
open scoped Classical
variable {I : Type*} [Fintype I]

private theorem beat (w : I → ℝ) (hw : Function.Injective w) {r t R : ℝ}
    (hr : 0≤r) (hR : 0≤R) (ht : R<t) (hf : flow w t∈enclosingUnitArc r)
    (a b : I) (hg : w a ≠ w b) (hgap : r≤R*|w a-w b|) :
    ∃ z : ℤ, z≠0 ∧ let v := (z:ℝ)/(w a-w b)
      v∈neighbours w t R ∧ flow w v a=flow w v b := by
  obtain ⟨z,hz⟩ := integer_beats_of_fit w t hr hf a b
  let g := w a-w b
  have hg₀ : g≠0 := sub_ne_zero.mpr hg
  let v := (z:ℝ)/g
  have hturn : v*g=(z:ℝ) := div_mul_cancel₀ _ hg₀
  have hd : |t-v|≤R := by
    apply (mul_le_mul_iff_of_pos_right (abs_pos.mpr hg₀)).mp
    rw [←abs_mul,sub_mul,hturn]
    exact hz.trans hgap
  have hh := abs_le.mp hd
  have hL : t-R≤v := by linarith only [hh.2]
  have hU : v≤t+R := by linarith only [hh.1]
  have hv : 0<v := (sub_pos.mpr ht).trans_le hL
  have hzne : z≠0 := fun h => hv.ne' (by simp only [v,h,Int.cast_zero,zero_div])
  have hcol : flow w v a = flow w v b := by
    apply sub_eq_zero.mp
    rw [←phase,hturn]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by simp [zsmul_eq_mul]⟩
  refine ⟨z,hzne,mem_filter.mpr ⟨(mem_collisionDates w hw (by linarith only [hR,ht])).mpr
    ⟨hv,hU,fun hi => hg (congrArg w (hi hcol))⟩,hL⟩,hcol⟩

/-- Each sufficiently fast partner of one anchor supplies an independent
collision date. Calendar time carries one common unit factor; individual
winding numbers only rescale the rows by nonzero rationals. -/
theorem independent_beats (E : I → ℝ) (hE : Function.Injective E) (a : I)
    (hi : LinearIndependent ℚ (fun j : Row a => (E a-E j.val)⁻¹))
    (S : Finset I) {r t R : ℝ} (hr : 0≤r) (hR : 0≤R) (ht : R<t) :
    let w := fun j => -E j/(2*π)
    flow w t∈enclosingUnitArc r →
    (∀ j∈S, j≠a ∧ r≤R*|w a-w j|) →
    ∃ v : S → ℝ, (∀ j, v j∈neighbours w t R ∧ flow w (v j) a=flow w (v j) j.val) ∧
      LinearIndependent ℚ v := by
  intro w hf hS
  have hw : Function.Injective w := fun i j he => hE (neg_injective ((div_left_inj' two_pi_pos.ne').mp he))
  choose z hz hdate using fun j : S => beat w hw hr hR ht hf a j.val
    (hw.ne (hS _ j.property).1.symm) (hS _ j.property).2
  let v (j : S) := (z j:ℝ)/(w a-w j.val)
  refine ⟨v,hdate,?_⟩
  let f (j : S) : Row a := ⟨j.val,(hS _ j.property).1⟩
  have hrow := hi.comp f (fun i j h => Subtype.ext (congrArg (fun x : Row a => x.val) h))
  let u (j : S) : ℚˣ := Units.mk0 (z j:ℚ) (by exact_mod_cast hz j)
  have hu := hrow.units_smul u
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp hu c
  have hrel (j : S) : c j • v j = (-2*π)*(c j • ((u j:ℚ) • ((E a-E (f j).val)⁻¹))) := by
    simp only [Rat.smul_def,v,w,u,f,Units.val_mk0,Rat.cast_intCast]
    rw [show -E a/(2*π)- -E j.val/(2*π)= -(E a-E j.val)/(2*π) by ring,div_div_eq_mul_div,div_neg,div_eq_mul_inv]
    ring
  have hs : (-2*π)*(∑ j : S, c j • ((u j:ℚ) • ((E a-E (f j).val)⁻¹)))=0 := by
    rw [mul_sum]
    exact (sum_congr rfl fun j _ => (hrel j).symm).trans hc
  exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero (by norm_num) pi_ne_zero)

#print axioms independent_beats
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps
