import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests.RobustOrder
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.GaussianLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.PathBasis
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.CollisionSpacings.Capacity

/-! # Admissible transverse boxes determined by a fine spectral centre -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open Real Finset Set EmptyVisitFlux EmptyVisitFlux.PairClocks SharpOccupation
open PrecisionReturns.LatticeWindows PrecisionReturns.LatticeWindows.CollisionSpacings
open private phase from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc
open scoped Classical

private theorem arc_bounds :
    1/64 < physicalArc (1/10) ∧ physicalArc (1/10) < 1/16 := by
  obtain ⟨hx,htol⟩ := physicalArc_spec (by norm_num : (0:ℝ) < 1/10)
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num) : (1/10:ℝ) < sqrt 2)
  have hsmall : zeroGateArcTolerance (1/64) < (1/10:ℝ) := by
    have hsin := Real.sin_le (show 0 ≤ Real.pi*(1/64)/2 by positivity)
    dsimp only [zeroGateArcTolerance]
    linarith only [hsin,Real.pi_lt_four]
  have hlarge : (1/10:ℝ) < zeroGateArcTolerance (1/16) :=
    (by norm_num : (1/10:ℝ) < 3*(1/16)).trans_le (three_mul_le_arcTolerance (by norm_num) (by norm_num))
  exact ⟨(strictMonoOn_zeroGateArcTolerance.lt_iff_lt (by norm_num) ⟨hx.1.le,hx.2.le⟩).mp (by rwa [htol]),
    (strictMonoOn_zeroGateArcTolerance.lt_iff_lt ⟨hx.1.le,hx.2.le⟩ (by norm_num)).mp (by rwa [htol])⟩

/-- Each centre and deleted label fix one path, its integer differences and its widths.
The true phases need not have the same ordering as their centre values. -/
theorem cell_collision {I : Type*} [Fintype I] {m : ℕ} (hm : 0 < m) (a b : I)
    (e₀ : Fin (m+1) ≃ {i : I // i≠a}) (E z : I→ℝ) {t : ℝ} (hab : E a≠E b)
    (hnear : ∀ j, |t/(2*π)*(E a-E j)-z j| ≤ 1/(256*((m:ℝ)+2)))
    (hfit : flow (fun i => -E i/(2*π)) t∈enclosingUnitArc (physicalArc (1/10)))
    (hcol : flow (fun i => -E i/(2*π)) t a=flow (fun i => -E i/(2*π)) t b) :
    let η := 1/(256*((m:ℝ)+2))
    let w := fun i => -E i/(2*π)
    let e := centreOrder Subtype.val e₀ z
    let ρ := fun j => edgeRadius (fun i => residual (z (e i).val)) η j+η
    let q := fun j => ⌊z j+1/2⌋
    (∀ i, 0 < ρ i) ∧ (∑ i, ρ i) ≤ 2*physicalArc (1/10) ∧ AdmissibleBoxScales m ((4:ℝ)^m) ρ ∧
      let n := -q b
      (n:ℝ)=t*(w a-w b) ∧ ∀ j : Fin m,
        |(n:ℝ)*direction w b e j-((q (e j.succ).val-q (e j.castSucc).val:ℤ):ℝ)| < ρ j := by
  intro η w e ρ q
  let r := physicalArc (1/10)
  obtain ⟨hr,hr'⟩ := arc_bounds
  have hη : 0 < η := by dsimp only [η]; positivity
  have hlay : (3*(m:ℝ)+2)*η ≤ 1/64 := by
    dsimp only [η]; rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hsmall : r+η < 1/2 := by
    have hh : η ≤ 1/64 := by
      apply le_trans _ hlay
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ 3*(m:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) m]) hη.le
      simpa only [one_mul] using h
    linarith only [hr',hh]
  obtain ⟨c,hc,hc',Q,hQ⟩ := common_lift E a (by linarith only [hr]) hfit
  obtain ⟨hq,hedge,hsum⟩ := stable_path Subtype.val e₀ (fun j => t/(2*π)*(E a-E j)) z Q hc hc' hη.le hQ hnear hsmall
  have hpos (i : Fin m) : 0 < ρ i := add_pos_of_nonneg_of_pos (hedge i).1 hη
  have hs : (∑ i, ρ i) ≤ 2*r := by
    simp only [ρ,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [hsum,hlay,hr]
  refine ⟨hpos,hs,sum_radius_capacity hm ρ hpos hs (by linarith only [hr']),?_⟩
  have hturn : ((t*(w a-w b):ℝ):UnitAddCircle)=0 := (phase w t a b).trans (sub_eq_zero.mpr hcol)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hturn
  have hcal : (n:ℝ)=t*(w a-w b) := by simpa only [zsmul_eq_mul,mul_one] using hn
  have hgap : w a-w b≠0 := sub_ne_zero.mpr fun he => hab (neg_inj.mp ((div_left_inj' two_pi_pos.ne').mp he))
  have hx : t/(2*π)*(E a-E b)=-(n:ℝ) := by rw [hcal]; dsimp only [w]; ring
  have hnear_b := abs_le.mp (hnear b)
  rw [hx] at hnear_b
  have hb : q b = -n := by
    change ⌊z b+1/2⌋ = -n
    rw [Int.floor_eq_iff,Int.cast_neg]
    constructor <;> linarith only [hnear_b.1,hnear_b.2,hsmall,hr]
  change ((-q b:ℤ):ℝ)=_ ∧ _
  rw [hb,neg_neg]
  refine ⟨hcal,fun j => ?_⟩
  have he : (n:ℝ)*direction w b e j=t/(2*π)*(E a-E (e j.succ).val)-t/(2*π)*(E a-E (e j.castSucc).val) := by
    calc _ = t*CollisionSpacings.edgeGap w e j := by rw [hcal,direction]; field_simp [hgap]
         _ = _ := by dsimp only [CollisionSpacings.edgeGap,w]; ring
  rw [he,Int.cast_sub,show q (e j.succ).val=Q _ from hq _,show q (e j.castSucc).val=Q _ from hq _]
  exact lt_of_le_of_lt (hedge j).2 (lt_add_of_pos_right _ hη)

#print axioms cell_collision
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
