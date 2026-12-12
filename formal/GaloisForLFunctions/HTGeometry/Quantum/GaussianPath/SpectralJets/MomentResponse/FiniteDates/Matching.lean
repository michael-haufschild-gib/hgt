import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates

/-! # Predicting an entire list of eigenvalues without a minimum gap

Each diagonal entry is the mean of the spectrum with respect to its
overlap weights. One loss of spread pays for the errors in every row. -/

open Matrix Finset MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
open Dephasing.PairedFields
open _root_.RiemannGaussian.HermitianRankTrace
open private diagonalEnergy_spectral from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenBasis
open private excess_nonneg from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.PhysicalDates
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

omit [DecidableEq I] in
private theorem nearest {p : I → I → ℝ} (hn : ∀ j i, 0 ≤ p j i)
    (hr : ∀ j, ∑ i, p j i=1) (hc : ∀ i, ∑ j, p j i=1) (v : I → ℝ) (j : I) :
    ∃ k, |v k-rowMean p v j| + spread (rowMean p v) ≤ spread v := by
  let d (l : I) := rowMean p (fun i => |v i-rowMean p v l|) l
  have hd (l) (_ : l ∈ univ) : 0 ≤ d l :=
    sum_nonneg fun i _ => mul_nonneg (hn l i) (abs_nonneg _)
  have ha : d j + spread (rowMean p v) ≤ spread v :=
    (add_le_add_left (single_le_sum hd (mem_univ j)) _).trans (deviation_le_spread_loss hn hr hc v)
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => |v i-rowMean p v j|) ⟨j,mem_univ _⟩
  refine ⟨k,le_trans (add_le_add_left ?_ _) ha⟩
  calc
    _ = ∑ i, p j i * |v k-rowMean p v j| := by rw [←sum_mul,hr,one_mul]
    _ ≤ d j := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hk i hi) (hn j i)

private theorem nearby (U : unitaryGroup I ℂ) (B : selfAdjoint (Mat I)) (j : I) :
    ∃ k, |B.2.isHermitian.eigenvalues k-diagonalEnergy U B.val j| +
      spread (diagonalEnergy U B.val) ≤ spectralSpread B := by
  let W := U⁻¹*B.2.isHermitian.eigenvectorUnitary
  have h := normSqMatrix_mem_doublyStochastic_of_unitary W.2
  rw [mem_doublyStochastic_iff_sum] at h
  obtain ⟨hn,hr,hc⟩ := h
  rw [diagonalEnergy_spectral U B.2.isHermitian]
  exact nearest hn hr hc _ _

/-- Every predicted energy has a true eigenvalue within the excess.
Distinctness follows automatically when the predictions are separated. -/
theorem match_energy {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (x : FieldPair n)
    (j : Fin (n+2) → Bool) :
    let H := (generator (base x)).2.isHermitian
    ∃ k, |(generator (rotated a b x)).2.isHermitian.eigenvalues k -
      (a*H.eigenvalues j + b*∑ l, (x l).2 *
        FirstGate.ResponseWeights.localMean (WithLp.toLp 2 (base x)) l j)| ≤ excess a b x := by
  intro H
  let U := H.eigenvectorUnitary
  let B := fun (s : ℝ) => generator (rotated a s x)
  let f (s : ℝ) := diagonalEnergy U (B s).val
  have he (s : ℝ) (i) : f s i = a*H.eigenvalues i + s * ∑ l, (x l).2 *
      FirstGate.ResponseWeights.localMean (WithLp.toLp 2 (base x)) l i := affine_energies a s x i
  have hmid (i) : f b i+f (-b) i=2*a*H.eigenvalues i := by
    rw [he,he]
    ring
  have h := paired_spread H.eigenvalues _ _ a ha hmid
  obtain ⟨k,hk⟩ := nearby U (B b) j
  obtain ⟨l,hl⟩ := nearby U (B (-b)) j
  refine ⟨k,?_⟩
  rw [←he b j]
  change |(B b).2.isHermitian.eigenvalues k-f b j| ≤
    spectralSpread (B b)+spectralSpread (B (-b))-2*a*spread H.eigenvalues
  have hh : spread (f (-b)) ≤ spectralSpread (B (-b)) :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) hl
  change |(B b).2.isHermitian.eigenvalues k-f b j| + spread (f b) ≤ spectralSpread (B b) at hk
  linarith only [h,hh,hk]

theorem excess_price (n : ℕ) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a^2+b^2=1) (hd : 0 < δ) :
    (pairLaw n).real {x | δ ≤ excess a b x} ≤
      4*b^2*((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))/δ := by
  have hsmall : 1-a ≤ b^2 := by
    have ha' : a ≤ 1 := by nlinarith only [hab,sq_nonneg b,sq_nonneg (a-1)]
    nlinarith only [hab,mul_nonneg ha (sub_nonneg.mpr ha')]
  have ha₁ : 0 ≤ 1-a := by nlinarith only [hab,sq_nonneg b,sq_nonneg (a-1)]
  obtain ⟨hi,hm⟩ := mean_excess n hab
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun x => excess_nonneg ha b x)) hi δ
  rw [hm] at h
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm]
  apply (h.trans (mul_le_mul_of_nonneg_left (gaussian_spread_moment n).2
    (mul_nonneg (by norm_num) ha₁))).trans
  calc
    _ ≤ 2*b^2*(2*((2:ℝ)^(n+2))^2*Real.sqrt (Fintype.card (PathLabel n))) := by gcongr
    _ = _ := by ring

#print axioms match_energy
#print axioms excess_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.FiniteDates
