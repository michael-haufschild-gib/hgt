import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.RealWitness

/-! # A local-generator witness for transition rank at all physical dates -/

open Matrix Finset MvPolynomial MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
open FirstGate.Boundary
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool

private def blockPolynomial {n d : ℕ} (a c : Fin d → Bits (n+2)) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin (Fintype.card (ChainLabel (n+2)))) ℂ) :=
  fun i j => (∑ l : PathLabel n, X ((pathCoeffEquiv n).symm l) *
    C (finitePauliMatrix (pathWord l) (a i) (c j))) +
      C ((Complex.I • (1 : Matrix (Bits (n+2)) (Bits (n+2)) ℂ)) (a i) (c j))

private theorem eval_block {n d : ℕ} (a c : Fin d → Bits (n+2))
    (x : Fin (Fintype.card (ChainLabel (n+2)))→ℝ) (u : PathShell n)
    (hx : ∀ l, x ((pathCoeffEquiv n).symm l)=u l) :
    eval₂Hom (RingHom.id ℂ) (fun i => (x i:ℂ)) (blockPolynomial a c).det =
      ((pathHamiltonian u+Complex.I • 1).submatrix a c).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change eval₂Hom _ _ (_+_) = _
  simp only [map_add,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C,RingHom.id_apply,hx,
    Matrix.submatrix_apply,Matrix.add_apply,pathHamiltonian_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

private theorem gaussian_generator {n d : ℕ} (a c : Fin d → Bits (n+2))
    (hw : ∃ v : PathShell n, ((pathHamiltonian v+Complex.I • 1).submatrix a c).det≠0) :
    ∀ᵐ ω ∂pathPauliDisorderLaw,
      ((pathHamiltonian (pathPauliDisorderShell ω n)+Complex.I • 1).submatrix a c).det≠0 := by
  obtain ⟨v,hv⟩ := hw
  let x i := v (pathCoeffEquiv n i)
  have h := gaussian_ae_of_real_witness (RingHom.id ℂ) (blockPolynomial a c).det one_ne_zero
    ⟨x,(eval_block a c x v (fun _ => congrArg v ((pathCoeffEquiv n).apply_symm_apply _))).symm ▸ hv⟩
  filter_upwards [(gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae h] with ω hω
  let u := pathPauliDisorderShell ω n
  exact (eval_block a c (fun i => u (pathCoeffEquiv n i)) u
    (fun _ => congrArg u ((pathCoeffEquiv n).apply_symm_apply _))) ▸ hω

private theorem shifted_spectrum {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ}
    (h : H.IsHermitian) :
    spectralFunction (hermitianEigenbasisUnitary h) (fun i => (h.eigenvalues i:ℂ)+Complex.I)=
      H+Complex.I • 1 := by
  let φ := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  have hd : diagonal (fun i => (h.eigenvalues i:ℂ)+Complex.I) =
      diagonal (fun i => (h.eigenvalues i:ℂ))+Complex.I • 1 := by
    ext i j
    by_cases he : i=j
    · subst j; simp [Matrix.smul_apply]
    · simp [Matrix.diagonal_apply,Matrix.one_apply,he]
  change φ _=_
  rw [hd,map_add,map_smul,map_one]
  exact congrArg (·+Complex.I • 1) h.spectral_theorem.symm

/-- A nonsingular transition block of a single shifted path generator
certifies rank at least d−1 for the same block at every nonzero date of
almost every frozen chain. The witness may be chosen for the block. -/
theorem gaussian_all_date_generator_blocks :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, ∀ d : ℕ,
      ∀ a c : Fin d → Bits (k+3),
      (∃ v : PathShell (k+1), ((pathHamiltonian v+Complex.I • 1).submatrix a c).det≠0) →
      ∀ t : ℝ, t≠0 → d≤((unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) t).submatrix a c).rank+1 := by
  have h (k d : ℕ) (a c : Fin d → Bits (k+3)) : ∀ᵐ ω ∂pathPauliDisorderLaw,
      (∃ v : PathShell (k+1), ((pathHamiltonian v+Complex.I • 1).submatrix a c).det≠0) →
      ((pathHamiltonian (pathPauliDisorderShell ω (k+1))+Complex.I • 1).submatrix a c).det≠0 := by
    by_cases hw : ∃ v : PathShell (k+1), ((pathHamiltonian v+Complex.I • 1).submatrix a c).det≠0
    · filter_upwards [gaussian_generator a c hw] with ω hω _
      exact hω
    · exact Filter.Eventually.of_forall fun _ hbad => (hw hbad).elim
  filter_upwards [gaussian_all_date_block_rank,ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun d =>
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (h k d a))))] with ω hr hh k d a c hw t ht
  let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
  let hH := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian
  apply hr k t ht d a c (fun i => (hH.eigenvalues i:ℂ)+Complex.I)
  · intro i hi
    have he := congrArg Complex.im hi
    exact one_ne_zero (by simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,Complex.zero_im] using he : (1:ℝ)=0)
  · rw [shifted_spectrum]
    exact hh k d a c hw

#print axioms gaussian_all_date_generator_blocks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
