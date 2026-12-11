import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.DetunedWindows.TimeMesh
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # First affordable reading of a nearly resonant scalar-entry clock -/

open Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
open SharpOccupation ReturnSpacing.PhysicalComponents
noncomputable section

/-- Nonnegative scalar entries whose dilated reading admits an s-gate fit. -/
def markedTimes {K : ℕ} (H : selfAdjoint (Register K)) (a : ℝ) (s : ℕ)
    (η e δ : ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ Entry (visitSet H 0 η) t ∧ a+(1+δ)*t ∈ visitSet H s e}

private theorem least_of_separated {S : Set ℝ} (hne : S.Nonempty)
    (hb : BddBelow S) (hs : ∀ t∈S, ∀ u∈S, t<u → 1<u-t) :
    IsLeast S (sInf S) := by
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) zero_lt_one)
  have hmin : IsLeast S u := by
    refine ⟨hu,fun t ht => ?_⟩
    by_contra! hlt
    linarith only [hs t ht u hu hlt,csInf_le hb ht,hu']
  rw [hmin.csInf_eq]
  exact hmin

/-- The first rescaled reading is bracketed by physical first visits. A
small tolerance buffer covers the mesh error even at an isolated contact. -/
theorem first_marked_bounds {K : ℕ} (H : selfAdjoint (Register K)) {η G δ e : ℝ}
    (hη : 0<η) (he : 0<e) (hδ : 0<δ)
    (hgaps : ∀ b : ℝ, ∃ t ∈ Icc b (b+G), Entry (visitSet H 0 η) t)
    (hsep : ∀ t, Entry (visitSet H 0 η) t → ∀ u, Entry (visitSet H 0 η) u → t<u → 1<u-t)
    (hmesh : (circuitHamiltonianSpectralWidth H/2)*(δ*G) ≤ η) (a : ℝ) (s : ℕ) :
    let S := markedTimes H a s η (e+2*η) δ
    IsLeast S (sInf S) ∧ a+δ*sInf S ∈
      Icc (PrecisionReturns.firstVisit H a s (e+3*η)) (PrecisionReturns.firstVisit H a s e+δ*G) := by
  intro S
  let v := PrecisionReturns.firstVisit H a s e
  have hv := PrecisionReturns.firstVisit_isLeast H a s he
  obtain ⟨t,ht,hent,_,hup,hread⟩ := next_sample H hgaps δ hδ a v
  have hfit : orbitCircuitDistance H s v ≤ e := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hv.1.2
  have hmem : t∈S := ⟨(div_nonneg (sub_nonneg.mpr hv.1.1) hδ.le).trans ht.1,hent,
    (hasProjectiveCircuitApproximation_iff_infDist ..).mpr (by
      change orbitCircuitDistance H s (a+(1+δ)*t) ≤ e+2*η
      linarith only [(abs_le.mp (hread s)).2,hmesh,hfit])⟩
  have hmin := least_of_separated (S:=S) ⟨t,hmem⟩ ⟨0,fun _ h => h.1⟩
    (fun u hu w hw => hsep u hu.2.1 w hw.2.1)
  let m := sInf S
  have hraw : orbitCircuitDistance H s (a+(1+δ)*m) ≤ e+2*η :=
    (hasProjectiveCircuitApproximation_iff_infDist ..).mp hmin.1.2.2
  have hmove := TrajectoryProfiles.scalar_shift_all_distances H hmin.1.2.1.1 s (a+δ*m)
  rw [show a+δ*m+sInf S=a+(1+δ)*m by dsimp only [m]; ring] at hmove
  refine ⟨hmin,(PrecisionReturns.firstVisit_isLeast H a s (by positivity : 0<e+3*η)).2
    ⟨le_add_of_nonneg_right (mul_nonneg hδ.le hmin.1.1), (hasProjectiveCircuitApproximation_iff_infDist ..).mpr ?_⟩,?_⟩
  · change orbitCircuitDistance H s (a+δ*m) ≤ _
    linarith only [(abs_le.mp hmove).1,hraw]
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmin.2 hmem) hδ.le)).trans hup

/-- Before any fixed date strictly earlier than the physical first visit,
the minimum defect on the closed intervening interval has positive clearance. -/
theorem first_visit_right_clearance {K : ℕ} (H : selfAdjoint (Register K))
    (a : ℝ) (s : ℕ) {e h : ℝ} (he : 0<e) (hh : 0<h) :
    ∃ κ > (0:ℝ), ∀ e' ∈ Icc e (e+κ),
      PrecisionReturns.firstVisit H a s e-h < PrecisionReturns.firstVisit H a s e' := by
  let v := PrecisionReturns.firstVisit H a s e
  by_cases hleft : v-h<a
  · exact ⟨1,zero_lt_one,fun _ h' => hleft.trans_le (PrecisionReturns.firstVisit_isLeast H a s (he.trans_le h'.1)).1.1⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_of_not_gt hleft))
    (orbitCircuitDistance_lipschitz H s).continuous.continuousOn
  have hhigh : e < orbitCircuitDistance H s t := by
    by_contra! hlo
    have h := (PrecisionReturns.firstVisit_isLeast H a s he).2
      ⟨ht.1,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr hlo⟩
    change v≤t at h
    linarith only [ht.2,h,hh]
  refine ⟨(orbitCircuitDistance H s t-e)/2,by linarith only [hhigh],?_⟩
  intro e' h'
  have hv' := (PrecisionReturns.firstVisit_isLeast H a s (he.trans_le h'.1)).1
  by_contra! hbad
  have hcomp := isMinOn_iff.mp hm _ ⟨hv'.1,hbad⟩
  have hcost : orbitCircuitDistance H s (PrecisionReturns.firstVisit H a s e') ≤ e' :=
    (hasProjectiveCircuitApproximation_iff_infDist ..).mp hv'.2
  linarith only [hcomp,hcost,h'.2,hhigh]

#print axioms first_marked_bounds
#print axioms first_visit_right_clearance
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.DetunedWindows
