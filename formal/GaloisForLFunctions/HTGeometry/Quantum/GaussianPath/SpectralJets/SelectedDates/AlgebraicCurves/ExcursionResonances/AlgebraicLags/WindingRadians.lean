import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.ClosingGap
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.ClosingTurn

/-! # Transcendence of every lift of the scalar closing angle in radians -/

open Real
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open private angular_exponential from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.ClosingGap
noncomputable section

/-- Every winding of the one-tenth closing arc has a transcendental
radian angle: its nonzero imaginary exponential is algebraic. -/
theorem winding_radians_transcendental (q : ℤ) :
    Transcendental ℚ (2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))) := by
  let κ := 2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  have hn : κ≠0 := mul_ne_zero (mul_ne_zero (by norm_num) pi_ne_zero) (by
    intro he
    apply EntrySensitivity.PrescribedCharacters.physicalArc_tenth_irrational
    refine ⟨-(q:ℚ),?_⟩
    push_cast
    linarith only [he])
  let E (b : Bool) : ℝ := if b then 1 else 0
  have h := anchor_div_at_closing_gap E (i:=true) (j:=false) (t:=κ) (ε:=1/10) (q:=q)
    (by simp [E,κ])
  have hc : Complex.exp (Complex.I*((-κ:ℝ):ℂ))=closingRatio (1/10) := by
    simpa [anchorPhase,E,Complex.ofReal_neg] using h
  have ht : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ha := (closingRatio_algebraic_iff (by norm_num : (0:ℝ)<1/10) ht).mpr
    (show IsAlgebraic ℚ (((1/10:ℝ):ℂ)) by simpa using (isAlgebraic_algebraMap (A:=ℂ) (1/10:ℚ)))
  intro hk
  let S := algebraicClosure ℚ ℝ
  have hm : IsAlgebraic ℚ (-κ) := mem_algebraicClosure_iff.mp (S.neg_mem (mem_algebraicClosure_iff.mpr hk))
  exact angular_exponential hm (neg_ne_zero.mpr hn) (hc.symm ▸ ha)

#print axioms winding_radians_transcendental
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
