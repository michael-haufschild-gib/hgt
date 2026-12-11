import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry

/-! # Detecting a scalar return by all pair beat clocks -/
open Set Finset
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
open private lifts_at_visit from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem pair_lifts {p : I→UnitAddCircle} {r : ℝ} (hr : 0≤r)
    (hf : p∈enclosingUnitArc r) (i j : I) :
    ∃ d∈Icc (-r) r, (d:UnitAddCircle)=p i-p j := by
  obtain ⟨b,hb⟩ := lifts_at_visit hr hf
  obtain ⟨x,hx,hxp⟩ := hb i
  obtain ⟨y,hy,hyp⟩ := hb j
  exact ⟨x-y,⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩,by
    rw [AddCircle.coe_sub,hxp,hyp,sub_sub_sub_cancel_right]⟩

/-- Below a third turn, the pairwise short lifts are mutually consistent.
Their largest difference equals the enclosing width. -/
theorem short_arc_iff_pairs (p : I→UnitAddCircle) {r : ℝ} (hr : 0≤r) (hs : 3*r<1) :
    p∈enclosingUnitArc r ↔ ∀ i j, ∃ d∈Icc (-r) r, (d:UnitAddCircle)=p i-p j := by
  constructor
  · exact pair_lifts hr
  · intro h
    let b := Classical.arbitrary I
    choose x hx hxphase using fun i => h i b
    have span (i j : I) : x i-x j≤r := by
      obtain ⟨d,hd,hp⟩ := h i j
      have hzero : ((x i-x j-d:ℝ):UnitAddCircle)=0 := by
        rw [AddCircle.coe_sub,AddCircle.coe_sub,hxphase,hxphase,sub_sub_sub_cancel_right,hp,sub_self]
      obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hzero
      rw [zsmul_eq_mul,mul_one] at hn
      have hl : (-1:ℝ)< n := by linarith only [hn,(hx i).1,(hx j).2,hd.2,hs]
      have hu : (n:ℝ)<1 := by linarith only [hn,(hx i).2,(hx j).1,hd.1,hs]
      have hl' : (-1:ℤ)<n := by exact_mod_cast hl
      have hu' : n<1 := by exact_mod_cast hu
      have h0 : n=0 := by omega
      rw [h0,Int.cast_zero] at hn
      linarith only [hn,hd.2]
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty x
    refine mem_iUnion.mpr ⟨j,fun i _ => ⟨x i-x j,⟨?_,span i j⟩,?_⟩⟩
    · exact sub_nonneg.mpr (hj.symm.trans_le (inf'_le x (mem_univ i)))
    · rw [AddCircle.coe_sub,hxphase,hxphase,sub_sub_sub_cancel_right]

omit [Fintype I] [Nonempty I] in
private theorem phase (w : I→ℝ) (t : ℝ) (i j : I) :
    ((t*(w i-w j):ℝ):UnitAddCircle)=flow w t i-flow w t j := by
  rw [mul_sub,AddCircle.coe_sub]; rfl

omit [Nonempty I] in
/-- Every energy pair lies within r turns of an integer at a scalar fit. -/
theorem integer_beats_of_fit (w : I→ℝ) (t : ℝ) {r : ℝ} (hr : 0≤r)
    (hf : flow w t∈enclosingUnitArc r) (i j : I) : ∃ n : ℤ, |t*(w i-w j)-n|≤r := by
  obtain ⟨d,hd,he⟩ := pair_lifts hr hf i j
  have hz : ((t*(w i-w j)-d:ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,phase,he,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul,mul_one] at hn
  exact ⟨n,abs_le.mpr ⟨by linarith only [hd.1,hn],by linarith only [hd.2,hn]⟩⟩

/-- Below a third turn a scalar fit is precisely simultaneous
proximity to the full turns of every positive energy gap. -/
theorem fit_iff_integer_beats (w : I→ℝ) (t : ℝ) {r : ℝ} (hr : 0≤r) (hs : 3*r<1) :
    flow w t∈enclosingUnitArc r ↔ ∀ i j, w j<w i → ∃ n : ℤ, |t*(w i-w j)-n|≤r := by
  constructor
  · exact fun hf i j _ => integer_beats_of_fit w t hr hf i j
  · intro h
    apply (short_arc_iff_pairs _ hr hs).mpr
    have get (i j : I) (hg : w j<w i) : ∃ d∈Icc (-r) r, (d:UnitAddCircle)=flow w t i-flow w t j := by
      obtain ⟨n,hn⟩ := h i j hg
      refine ⟨t*(w i-w j)-n,abs_le.mp hn,?_⟩
      have h0 : ((n:ℝ):UnitAddCircle)=0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n,by simp [zsmul_eq_mul]⟩
      rw [AddCircle.coe_sub,h0,sub_zero,phase]
    intro i j
    rcases lt_trichotomy (w j) (w i) with hg|he|hg
    · exact get i j hg
    · exact ⟨0,⟨neg_nonpos.mpr hr,hr⟩,by simp [flow,he]⟩
    · obtain ⟨d,hd,hp⟩ := get j i hg
      exact ⟨-d,⟨by linarith only [hd.2],by linarith only [hd.1]⟩,by rw [AddCircle.coe_neg,hp,neg_sub]⟩

#print axioms short_arc_iff_pairs
#print axioms fit_iff_integer_beats
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.PairClocks
