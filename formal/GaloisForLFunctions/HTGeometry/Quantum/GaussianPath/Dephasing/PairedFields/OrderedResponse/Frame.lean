import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.OrderedResponse.Cuts
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
import GaloisForLFunctions.HTGeometry.FintypeSortedSpectrum

/-! # Signed spread loss for any orthonormal frame

Rows are numbered in an arbitrary order, fixed before sorting the
new spectrum. No simplicity or spectral separation is required. -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
noncomputable section
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis

variable {I : Type} [Fintype I]
abbrev Place (I : Type) [Fintype I] := Fin (Fintype.card I)

def numbering (v : I → ℝ) : Place I ≃ I :=
  let e := (Fintype.equivFin I).symm
  (Tuple.sort (v ∘ e)).trans e

def ranked (v : I → ℝ) : Place I → ℝ := v ∘ numbering v

theorem ranked_increasing (v : I → ℝ) : Monotone (ranked v) :=
  monotone_sortedTuple (v ∘ (Fintype.equivFin I).symm)

theorem ranked_spread (v : I → ℝ) : 2*ordered (ranked v) = spread v := by
  rw [double_ordered (ranked_increasing v),spread,spread,
    ←Equiv.sum_comp (numbering v) (fun i => ∑ j, |v i-v j|)]
  exact sum_congr rfl fun i _ =>
    Equiv.sum_comp (numbering v) (fun j => |v (numbering v i)-v j|)

variable [DecidableEq I]

theorem diagonal_loss (U : unitaryGroup I ℂ) (B : selfAdjoint (Matrix I I ℂ))
    (q : Place I ≃ I) :
    let v := B.2.isHermitian.eigenvalues
    let f := diagonalEnergy U B.val ∘ q
    2*((∑ i, |f i-ranked v i|) + ordered f) ≤ spectralSpread B := by
  intro v f
  let W := U⁻¹ * B.2.isHermitian.eigenvectorUnitary
  let p := normSqMatrix W.val
  have hh := normSqMatrix_mem_doublyStochastic_of_unitary W.2
  rw [mem_doublyStochastic_iff_sum] at hh
  obtain ⟨hn,hr,hc⟩ := hh
  let r (i j : Place I) : ℝ := p (q i) (numbering v j)
  have hrow (i : Place I) : ∑ j, r i j=1 :=
    (Equiv.sum_comp (numbering v) (fun b => p (q i) b)).trans (hr _)
  have hcol (j : Place I) : ∑ i, r i j=1 :=
    (Equiv.sum_comp q (fun a => p a (numbering v j))).trans (hc _)
  have hf : f = rowMean r (ranked v) := by
    funext i
    unfold f
    rw [Function.comp_apply,diagonalEnergy_spectral U B.2.isHermitian]
    exact (Equiv.sum_comp (numbering v) (fun b => p (q i) b * v b)).symm
  apply le_trans _ (ranked_spread v).le
  exact mul_le_mul_of_nonneg_left
    (loss (fun _ _ => hn _ _) hrow hcol (ranked_increasing v) f hf) two_pos.le

omit [DecidableEq I] in
private theorem combine {v f g : Place I → ℝ} (h : ∀ i, f i + g i = 2*v i) :
    ordered f + ordered g = 2*ordered v := by
  simp only [ordered,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [if_pos hij]
    linarith only [h i,h j]
  simp [hij]

/-- Pairing both signs of the perturbation cancels the two linear terms. -/
theorem paired_loss (A B C : selfAdjoint (Matrix I I ℂ)) :
    let E := A.2.isHermitian.eigenvalues
    let V := A.2.isHermitian.eigenvectorUnitary
    let f := diagonalEnergy V B.val ∘ numbering E
    let g := diagonalEnergy V C.val ∘ numbering E
    (∀ i, f i + g i = 2*ranked E i) →
    2*((∑ i, |f i-ranked B.2.isHermitian.eigenvalues i|) +
      ∑ i, |g i-ranked C.2.isHermitian.eigenvalues i|) ≤
      spectralSpread B+spectralSpread C-2*spectralSpread A := by
  intro E V f g h
  have hh : ordered f+ordered g = spectralSpread A :=
    (combine (I:=I) h).trans (ranked_spread E)
  have h₁ := diagonal_loss V B (numbering E)
  have h₂ := diagonal_loss V C (numbering E)
  linarith only [h₁,h₂,hh]

#print axioms diagonal_loss
#print axioms paired_loss

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.OrderedResponse
