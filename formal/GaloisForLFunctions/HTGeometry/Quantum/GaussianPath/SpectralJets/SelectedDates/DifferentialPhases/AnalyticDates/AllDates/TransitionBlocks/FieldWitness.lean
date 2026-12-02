import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.IndependentMinor
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Nonsingular spectral blocks with the anchor fixed -/

open Matrix Finset MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section

variable {I S F L : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Field F] [Infinite F] [Field L] [Algebra F L]

private def pinned {A : Type*} [One A] (b : I) (x : I → A) (i : I) : A :=
  if i=b then 1 else x i

private theorem eval_pinned {A : Type*} [Field A] [Algebra F A] (b : I)
    (W : I → Matrix S S F) (x : I → A) :
    aeval x (reading C W (pinned b X)).det =
      (reading (algebraMap F A) W (pinned b x)).det := by
  let φ := (aeval (R:=F) x).toRingHom
  change φ _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change φ (∑ k, _ * _) = ∑ k, _ * _
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : k=b <;> simp [φ,pinned,h]

/-- A nonzero minor anywhere on the anchored spectral slice is
already nonzero at weights in the projector coefficient field. -/
theorem base_witness (b : I) (W : I → Matrix S S F) (x : I → L) (hb : x b=1)
    (hx : (reading (algebraMap F L) W x).det ≠ 0) :
    ∃ w : I → F, w b=1 ∧ (reading (RingHom.id F) W w).det ≠ 0 := by
  let f := (reading C W (pinned b X)).det
  have he : pinned b x=x := by
    funext i
    by_cases h : i=b <;> simp [pinned,h,hb]
  have hf : f ≠ 0 := by
    intro h
    apply hx
    have hv := eval_pinned b W x
    change aeval _ f = _ at hv
    rw [h,map_zero,he] at hv
    exact hv.symm
  obtain ⟨v,hv⟩ : ∃ v : I → F, eval v f ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.funext fun a => (h a).trans (map_zero _).symm)
  refine ⟨pinned b v,by simp [pinned],?_⟩
  rw [←MvPolynomial.aeval_eq_eval] at hv
  exact (eval_pinned b W v) ▸ hv

end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
