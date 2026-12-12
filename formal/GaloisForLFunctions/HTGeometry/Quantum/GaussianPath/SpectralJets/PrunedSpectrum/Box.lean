import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Clearing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Replacement

/-! # A single deletion set for every integer spectral charge -/

open MvPolynomial Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open IsospectralFrames
variable {K L : ℕ} {w : Rows K} {x : Coordinates K → ℝ}

def columnCap (K L : ℕ) (T : ℝ) : ℝ :=
  let R := pathBoxRadius K T + L + 3
  R*(2+4*(L:ℝ))^L*(pencilCap K R)^(2*L)

theorem columnCap_nonneg (K L : ℕ) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ columnCap K L T := by
  have h : 0 ≤ pathBoxRadius K T := hT.trans (pathBoxRadius_ge K hT)
  unfold columnCap
  dsimp only
  have hK := one_le_pencilCap K (R := pathBoxRadius K T + L + 3)
    (by linarith only [h,Nat.cast_nonneg (α := ℝ) L])
  exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hK) _)

private theorem sorted_row_cap {T : ℝ} (hT : 0 ≤ T) (hb : ∀ i, |x i| ≤ T)
    (j : Fin (2^K)) (v : Option (List (Coordinates K))) (hv : ∀ u ∈ v, u.length ≤ L) :
    ‖sortedEval (chainPauliFin_isHermitian K) (jetRow (pathCharacteristic K) L v) x j‖ ≤
      columnCap K L T := by
  let r := pathBoxRadius K T
  let R := r+L+3
  have hr : 0 ≤ r := hT.trans (pathBoxRadius_ge K hT)
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hr,Nat.cast_nonneg (α := ℝ) L]
  have hm : r+(L:ℝ)+2 ≤ R := by dsimp [R]; linarith
  have hx (i) : ‖realEmbed x i‖ ≤ T := by simpa [realEmbed,Real.norm_eq_abs] using hb i
  have hz : matrixCharpolyRelation
      (∑ a, realEmbed x a • chainPauliFin K a, (levels K x j : ℂ)) = 0 := by
    let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
    rw [show matrixCharpolyRelation (∑ a, realEmbed x a • chainPauliFin K a,
      (levels K x j : ℂ)) = (spectralEnsembleMatrix (chainPauliFin K) x).charpoly.eval
        (levels K x j : ℂ) from (Matrix.eval_charpoly _ _).symm]
    rw [H.charpoly_eq,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Tuple.sort H.eigenvalues j))
    simp [levels,sortedEnsembleSpectrum,sortedTuple]
  apply path_jetRow_box_bound K L hR hm v hv
  intro o
  cases o with
  | none => exact path_root_in_box K _ hT hx hz
  | some i => exact (hx i).trans (pathBoxRadius_ge K hT)

/-- The determinant price is paid once for the whole family. Every mode
supported away from a common exceptional set has a large derivative. -/
theorem box_response (hw : ∀ i v, v ∈ w i → v.length ≤ L)
    (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K))
    {T a : ℝ} (hT : 0 ≤ T) (hb : ∀ i, |x i| ≤ T) (r : ℕ) (ha : 0 < a)
    (hd : ((2^K).factorial * columnCap K L T ^ (2^K) * a^r)^2 <
      ‖eval₂Hom GaussianInt.toComplex (realEmbed x) (pathDetector K L w)‖) :
    ∃ S : Finset (Fin (2^K)), S.card < r ∧
      ∀ m : Fin (2^K) → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∃ i v, w i = some v ∧ a ≤ |sortedMode (chainPauliFin_isHermitian K)
        (pathCharacteristic K) (fun j => (m j : ℝ)) v x| := by
  have hs (j) : ‖scale L x j‖ ≤ columnCap K L T := by
    simpa only [scale,jetRow,sortedEval,map_pow] using
      sorted_row_cap (L := L) hT hb j none (by simp)
  have hm (i j) : ‖response w x i j * scale L x j‖ ≤ columnCap K L T := by
    rw [response_scale hw hx]
    exact sorted_row_cap hT hb j _ (hw i)
  rw [detector_value hw hx,norm_pow] at hd
  have hM := columnCap_nonneg K L hT
  obtain ⟨S,hS,hresp⟩ := delete_columns (response w x) (scale L x) hs hm r ha
    ((pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hd)
  refine ⟨S,hS,fun m hn hz hbal => ?_⟩
  obtain ⟨i,hi⟩ := hresp m hn hz
  exact ⟨i,row_response hx hbal ha i hi⟩

#print axioms box_response
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
