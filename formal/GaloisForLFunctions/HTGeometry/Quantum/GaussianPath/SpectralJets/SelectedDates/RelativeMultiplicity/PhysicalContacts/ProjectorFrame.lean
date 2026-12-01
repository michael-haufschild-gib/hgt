import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.ProjectorWeights
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A physical spectral frame over the coupling and energy field -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
open PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section
variable {F ι : Type*} [Field F] [Algebra F ℂ] [Fintype ι] [DecidableEq ι]

/-- Multiply each eigenvector column by one nonzero dual entry.
Every resulting entry is then a spectral-projector coefficient. -/
theorem projector_frame (K : IntermediateField F ℂ) {H : Matrix ι ι ℂ}
    (h : H.IsHermitian) (hh : EntriesIn K H) (he : ∀ j, (h.eigenvalues j:ℂ)∈K)
    (hi : Function.Injective h.eigenvalues) :
    ∃ B : Matrix ι ι ℂ, EntriesIn K B ∧ IsUnit B.det ∧ ∀ t : ℝ,
      unitaryEvolution H t*B=B*diagonal (fun j => anchorPhase h.eigenvalues j t) := by
  classical
  let V := hermitianEigenbasisUnitary h
  have hleft : (V⁻¹).val*V.val=1 := (Unitary.mem_iff.mp V.2).1
  have hp (i : ι) : ∃ j, (V⁻¹).val i j≠0 := by
    by_contra! hz
    have hx := congrArg (fun M : Matrix ι ι ℂ => M i i) hleft
    exact zero_ne_one (by simpa only [Matrix.mul_apply,hz,zero_mul,sum_const_zero,Matrix.one_apply_eq] using hx)
  choose s hs using hp
  let w (i : ι) := (V⁻¹).val i (s i)
  let B := V.val*diagonal w
  have hd : IsUnit (diagonal w).det := by
    rw [det_diagonal,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  have hV : IsUnit V.val.det := (V.val.isUnit_iff_isUnit_det).mp Unitary.isUnit_coe
  refine ⟨B,?_,by simpa only [B,det_mul] using hV.mul hd,?_⟩
  · intro i j
    rw [show B i j=V.val i j*w j from Matrix.mul_diagonal ..]
    exact projector_weight_mem K h hh he hi i (s j) j
  intro t
  let D := diagonal (fun j => anchorPhase h.eigenvalues j t)
  have hu : unitaryEvolution H t=V.val*D*(V⁻¹).val := unitaryEvolution_spectral h t
  have hc : D*diagonal w=diagonal w*D := by
    dsimp only [D]
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm ..
  change unitaryEvolution H t*(V.val*diagonal w)=(V.val*diagonal w)*D
  rw [hu,←Matrix.mul_assoc _ V.val,Matrix.mul_assoc _ (V⁻¹).val,hleft,mul_one,Matrix.mul_assoc,hc,←Matrix.mul_assoc]

#print axioms projector_frame
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.RelativeMultiplicity
