import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.ClockSelection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Laboratory

/-! # Many distinct circuit-corrected pair coincidences near a true fit -/
open Set Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open AngularWindings.PhysicalTubes SharpOccupation
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
noncomputable section

/-- Correcting the diagonal argument on an energy line gives a rotation
with the original energy velocity and a circuit-dependent initial phase. -/
private theorem eq_at_turn {N : ℕ} (H : selfAdjoint (PrecisionReturns.Register N)) (C : TwoQubitCircuit N)
    (t : ℝ) (i j : Fin N→Bool) (m : ℤ) :
    let E := H.2.isHermitian.eigenvalues
    let w (k) := -E k/(2*π)
    let d (k) := (lineValue H C k).arg/(2*π)
    t*(w i-w j)-(d i-d j)=(m:ℝ) →
      anchorPhase E i t/unitPhase (lineValue H C i)=anchorPhase E j t/unitPhase (lineValue H C j) := by
  intro E w d hm
  have realEq : -(t*E i)-(lineValue H C i).arg=
      (m:ℝ)*(2*π)+(-(t*E j)-(lineValue H C j).arg) := by
    dsimp only [w,d] at hm
    field_simp [pi_ne_zero] at hm
    linarith only [hm]
  unfold anchorPhase unitPhase
  rw [←Complex.exp_sub,←Complex.exp_sub]
  have ex : -(Complex.I*((t:ℂ)*(E i:ℂ)))-((lineValue H C i).arg:ℂ)*Complex.I =
      (m:ℂ)*(2*π*Complex.I)+(-(Complex.I*((t:ℂ)*(E j:ℂ)))-((lineValue H C j).arg:ℂ)*Complex.I) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)*Complex.I) realEq
    push_cast at h
    linear_combination h
  rw [ex,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]

/-- For one fitting circuit, collect the corrected coincidences generated
by the specified fast pairs. The capacity of each rational clock gives
a lower bound on pairwise incommensurable physical dates. -/
private theorem window_count {N : ℕ} (H : selfAdjoint (PrecisionReturns.Register N)) (C : TwoQubitCircuit N)
    {t e R : ℝ} (he : e∈Ioo (0:ℝ) (sqrt 2)) (_hR : 0≤R) (ht : R<t)
    (hfit : t∈laboratoryDates H C.eval e) (S : Finset ((Fin N→Bool)×(Fin N→Bool))) :
    let E := H.2.isHermitian.eigenvalues
    let w (i) := -E i/(2*π)
    let q (z : ℝ) (i) := anchorPhase E i z/unitPhase (lineValue H C i)
    let L := 16*C.gateCount+1
    (∀ p∈S, w p.2<w p.1 ∧ physicalArc e≤R*(w p.1-w p.2)) →
    (∀ z>0, 2*(univ.filter (fun y : (Fin N→Bool)×(Fin N→Bool) => E y.1<E y.2 ∧
      ∃ u, sameClock u z ∧ q u y.1=q u y.2)).card≤L*(L+1)) →
    ∃ F : Finset ℝ, (∀ z∈F, z∈Icc (t-R) (t+R) ∧
      ∃ p∈S, q z p.1=q z p.2) ∧ (F:Set ℝ).Pairwise (fun u v => ¬sameClock u v) ∧
      2*S.card≤F.card*(L*(L+1)) := by
  intro E w q L hfast hcap
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let W := V⁻¹*C.eval*V
  let d := circuitTurns W
  rw [laboratoryDates_eq] at hfit
  obtain ⟨m,p,hm,_⟩ := (date_iff_lift W w he).mp hfit
  let g (y : (Fin N→Bool)×(Fin N→Bool)) := w y.1-w y.2
  let u (y : (Fin N→Bool)×(Fin N→Bool)) := ((m y.1:ℝ)-(m y.2:ℝ)+(d y.1-d y.2))/g y
  have hit (y) (hy : y∈S) : u y∈Icc (t-R) (t+R) ∧ q (u y) y.1=q (u y) y.2 := by
    obtain ⟨hg,hs⟩ := hfast y hy
    have hg' : 0<g y := sub_pos.mpr hg
    have hu : u y*g y=(m y.1:ℝ)-(m y.2:ℝ)+(d y.1-d y.2) := div_mul_cancel₀ _ hg'.ne'
    have h₁ := abs_le.mp (hm y.1)
    have h₂ := abs_le.mp (hm y.2)
    change physicalArc e≤R*g y at hs
    refine ⟨⟨(mul_le_mul_iff_of_pos_right hg').mp ?_,(mul_le_mul_iff_of_pos_right hg').mp ?_⟩,?_⟩
    · rw [hu,sub_mul]
      dsimp only [g,d] at hs ⊢
      linarith only [hs,h₁.2,h₂.1]
    · rw [hu,add_mul]
      dsimp only [g,d] at hs ⊢
      linarith only [hs,h₁.1,h₂.2]
    · apply eq_at_turn H C (u y) y.1 y.2 (m y.1-m y.2)
      change u y*g y-(d y.1-d y.2)=_
      rw [hu,add_sub_cancel_right,Int.cast_sub]
  obtain ⟨F,hF,hirr,hcard⟩ := select_clock_dates S u (L*(L+1)) (by
    intro y hy
    have hu := (sub_pos.mpr ht).trans_le (hit y hy).1.1
    apply (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)).trans (hcap (u y) hu)
    intro x hx
    obtain ⟨hx,hclock⟩ := mem_filter.mp hx
    have hE := (div_lt_div_iff_of_pos_right two_pi_pos).mp (hfast x hx).1
    exact mem_filter.mpr ⟨mem_univ _,neg_lt_neg_iff.mp hE,u x,hclock,(hit x hx).2⟩)
  refine ⟨F,?_,hirr,hcard⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hF hz)
  exact ⟨(hit y hy).1,y,hy,(hit y hy).2⟩

#print axioms window_count
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
