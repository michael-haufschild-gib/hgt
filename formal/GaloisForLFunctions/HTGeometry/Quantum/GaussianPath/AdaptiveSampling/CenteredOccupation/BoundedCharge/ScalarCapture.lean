import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.CenteredOccupation.PerturbedBoxes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.ArcLaw

/-! # A centered box of eigenphases gives a zero-gate fit -/

open Set MeasureTheory Finset
namespace GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
noncomputable section

private theorem short_lift (z : UnitAddCircle) : ∃ v : ℝ, (v:UnitAddCircle)=z ∧ |v|=‖z‖ := by
  let v := ((AddCircle.equivIoc 1 (-(1/2:ℝ)) z):ℝ)
  have hv : (v:UnitAddCircle)=z := AddCircle.coe_equivIoc
  have hmem := (AddCircle.equivIoc 1 (-(1/2:ℝ)) z).property
  change -(1/2:ℝ)<v ∧ v≤ -(1/2:ℝ)+1 at hmem
  have ha : |v|≤|(1:ℝ)|/2 := by
    rw [abs_one]
    exact abs_le.mpr ⟨hmem.1.le,by linarith only [hmem.2]⟩
  exact ⟨v,hv,hv ▸ ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ha).symm⟩

/-- The reference eigenphase and all phases within y/2 turns of it fit
in one circular interval of length y. -/
theorem centered_capture {I : Type} [Fintype I] [Nonempty I] (p : I) {y : ℝ} (hy : 0<y) :
    arcBox 0 (fun _ : {i : I // i≠p} => y) ⊆ relativeEnclosingUnitArc p y := by
  classical
  intro z hz
  let u := relativeUnitPhasePacket p z
  have hu (i : I) : ‖u i‖≤y/2 := by
    by_cases hi : i≠p
    · have h : dist (z ⟨i,hi⟩) 0<y/2 := hz ⟨i,hi⟩ (mem_univ _)
      simpa only [u,relativeUnitPhasePacket,dif_pos hi,dist_zero_right] using h.le
    · simpa only [u,relativeUnitPhasePacket,dif_neg hi,norm_zero] using (half_pos hy).le
  choose v hv ha using fun i => short_lift (u i)
  obtain ⟨b,_,hb⟩ := exists_min_image univ v univ_nonempty
  change u∈enclosingUnitArc y
  refine mem_iUnion.mpr ⟨b,fun i _ => ⟨v i-v b,⟨sub_nonneg.mpr (hb i (mem_univ i)),?_⟩,?_⟩⟩
  · have hi := abs_le.mp ((ha i).trans_le (hu i))
    have hbase := abs_le.mp ((ha b).trans_le (hu b))
    linarith only [hi.2,hbase.1]
  · rw [AddCircle.coe_sub,hv,hv]

#print axioms centered_capture
end
end GaloisForLFunctions.HTGeometry.AdaptiveSampling.CenteredOccupation
