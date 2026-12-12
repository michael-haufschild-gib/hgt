import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.ProjectiveMinor

/-! # The integral detector and the ordered real minor -/

open Matrix MvPolynomial Filter Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section
variable {K n D : ℕ}

private theorem ordered_det {R : Type*} [CommRing R]
    (A : Fin n → Matrix (Fin D) (Fin D) R) (φ : R →+* ℂ)
    (P : Fin n → Matrix (Fin D) (Fin D) ℂ) (hm : (fun a => (A a).map φ) = P)
    (hP : ∀ a, (P a).IsHermitian) (θ : Fin n → ℝ) (hθ : θ ∈ simpleEnsembleLocus hP)
    (L : ℕ) (w : Fin D → Option (List (Fin n))) (hw : ∀ i v, v ∈ w i → v.length ≤ L) :
    eval₂Hom φ (realEmbed θ) (jetGram A L w) ≠ 0 ↔
    (Matrix.of fun i j => (w i).elim 1 (fun v =>
      realMixed v (fun y => sortedEnsembleSpectrum hP y j) θ)).det ≠ 0 := by
  subst P
  let x := realEmbed θ
  let H := isHermitian_spectralEnsembleMatrix hP θ
  let σ := (Tuple.sort H.eigenvalues).symm
  let B := Matrix.of fun i j => (w i).elim 1 (fun v =>
    realMixed v (fun y => sortedEnsembleSpectrum hP y j) θ)
  obtain ⟨f,hf,hs,he⟩ := simple_pencil_branch_detector A φ x H hθ
  have hi := injective_sortedEnsembleSpectrum hP hθ
  have hd (j v) : mixed v (f j) x =
      (realMixed v (fun y => sortedEnsembleSpectrum hP y (σ j)) θ:ℂ) := by
    obtain ⟨k,hk⟩ := branch_sorted_germ hP hi (hf j).1.continuousAt (hf j).2.2
    have hσ : f j x = (sortedEnsembleSpectrum hP θ (σ j):ℂ) :=
      (hf j).2.1.trans (congrArg Complex.ofReal (sortedTuple_symm_apply H.eigenvalues j).symm)
    have hkj := hi (Complex.ofReal_injective (hk.self_of_nhds.symm.trans hσ))
    exact mixed_of_real_germ (hf j).1 (hkj ▸ hk) v
  have hM : (Matrix.of fun i j => rowValue (w i) (f j) x) =
      (B.map Complex.ofRealHom).submatrix id σ := by
    ext i j
    cases h : w i <;> simp [B,h,rowValue,hd]
  have hmap : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det :=
    (Complex.ofRealHom.map_det B).symm
  have hprod := Finset.prod_ne_zero_iff.mpr fun j (_ : j ∈ Finset.univ) => pow_ne_zero (2*L) (hs j)
  have hsign : (((Equiv.Perm.sign σ:ℤ):ℂ)) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  rw [he L w hw,pow_ne_zero_iff two_ne_zero,mul_ne_zero_iff,and_iff_left hprod,
    hM,Matrix.det_permute',mul_ne_zero_iff,and_iff_right hsign,hmap]
  change (B.det:ℂ) ≠ 0 ↔ B.det ≠ 0
  simp

/-- Sorting permutes columns and clearing all denominators multiplies the
determinant by a nonzero factor at every simple physical point. -/
theorem detector_iff {w : Rows K} (hw : short w) (θ : Coordinates K → ℝ)
    (hθ : θ ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K)) :
    eval₂Hom GaussianInt.toComplex (realEmbed θ) (pathDetector K (K/2+1) w) ≠ 0 ↔
      (matrix w θ).det ≠ 0 :=
  ordered_det (integralGenerators K) GaussianInt.toComplex (chainPauliFin K)
    (funext (generators_map K)) (chainPauliFin_isHermitian K) θ hθ _ w hw.bound

theorem detector_witness (K : ℕ) : ∃ w : Rows K, short w ∧
    eval₂Hom GaussianInt.toComplex (realEmbed (witness K)) (pathDetector K (K/2+1) w) ≠ 0 := by
  obtain ⟨w,hw,hn⟩ := witness_minor K
  exact ⟨w,hw,(detector_iff hw _ (simple_witness K)).mpr hn⟩

#print axioms detector_witness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
