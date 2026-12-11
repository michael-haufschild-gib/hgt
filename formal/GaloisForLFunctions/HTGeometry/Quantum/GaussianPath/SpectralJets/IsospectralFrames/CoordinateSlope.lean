import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.SectorSlope
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Slicing.SortedGerms

/-! # A physical coordinate slope in the sorted labeling -/

open Finset Matrix Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {n D : ℕ} {P : Fin n → Matrix (Fin D) (Fin D) ℂ}

private theorem line_pencil (P : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (x : Fin n → ℝ) (i : Fin n) (z : ℂ) :
    ∑ a, coordLine (realEmbed x) i z a • P a = spectralEnsembleMatrix P x + z • P i := by
  simp only [coordLine,add_smul,sum_add_distrib,ite_smul,zero_smul,
    sum_ite_eq',mem_univ,if_true]
  rfl

private theorem line_analytic (x : Fin n → ℂ) (i : Fin n) :
    AnalyticAt ℂ (coordLine x i) 0 := by
  apply AnalyticAt.pi
  intro j
  by_cases h : j = i
  · simp only [coordLine,if_pos h]
    exact analyticAt_const.add analyticAt_id
  · simp only [coordLine,if_neg h,add_zero]
    exact analyticAt_const

/-- A two-sided eigenmatrix computes the real partial derivative in the
sorted chart without a choice of normalized eigenvector. -/
theorem coordinate_slope (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ)
    (hi : Function.Injective (isHermitian_spectralEnsembleMatrix hP x).eigenvalues)
    (j : Fin D) (i : Fin n) (E : Matrix (Fin D) (Fin D) ℂ)
    (hl : spectralEnsembleMatrix P x * E = sortedEnsembleSpectrum hP x j • E)
    (hr : E * spectralEnsembleMatrix P x = sortedEnsembleSpectrum hP x j • E) :
    trace (E * P i) = (realMixed [i] (fun y => sortedEnsembleSpectrum hP y j) x:ℂ) * trace E := by
  let hH := isHermitian_spectralEnsembleMatrix hP x
  let k := Tuple.sort hH.eigenvalues j
  obtain ⟨F,hf,h0,hz⟩ := exists_analyticBranches_spectralEnsemble hP x hi
  have hs := injective_sortedTuple hi
  obtain ⟨l,hl'⟩ := branch_sorted_germ hP hs (hf k).continuousAt (hz k)
  have he : l = j := hs (Complex.ofReal_injective (hl'.self_of_nhds.symm.trans (h0 k)))
  subst l
  rw [←mixed_of_real_germ (hf k) hl' [i]]
  have ha : AnalyticAt ℂ (fun z => F k (coordLine (realEmbed x) i z)) 0 :=
    (hf k).fun_comp_of_eq (line_analytic (realEmbed x) i) (coordLine_zero _ _)
  apply sector_slope hH hi k hl hr (P i) _ ha
  · rw [coordLine_zero]
    exact h0 k
  · filter_upwards [coordLine_tendsto (realEmbed x) i (hz k)] with z hz'
    rwa [←line_pencil P x i z]

#print axioms coordinate_slope
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
