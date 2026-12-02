import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.NumberedBond
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.RootTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldPencils
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates

/-! # All onsite longitudinal responses survive deletion of one quarter of the spectrum -/

open Matrix MvPolynomial MeasureTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
open SpectralJets SpectralJets.Doublets
noncomputable section

/-- At every prefix of one frozen chain, every nonzero affine combination
of the energy and all onsite occupations is detected on at least a quarter
of the spectrum. The surviving readings separate all longitudinal field
directions even when the clock and global phase are adjusted. -/
theorem gaussian_quarter_spectral_response :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ n : ℕ, let K := n+2
      let θ := fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)
      let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) θ
      let U := H.eigenvectorUnitary.val
      let E (i : Fin (2^K)) := (H.eigenvalues i:ℂ)
      ∀ T : Finset (Fin (2^K)), 4*T.card<2^K →
        ∀ (b d : ℂ) (v : Fin K→ℂ),
          (∀ s∉T, b+d*E s+(∑ i, (Uᴴ*siteOccupation ℂ K i*U) s s*v i)=0) →
            d=0 ∧ (∀ i, v i=0) ∧ b=0 := by
  classical
  apply ae_all_iff.mpr
  intro n
  let K := n+2
  let M := spectralGenericMatrix (chainPauliFin K)
  let A := siteOccupation ℂ K
  obtain ⟨θ₀,F,hi,hd,hkernel⟩ := numbered_quarter_witness n
  let x₀ (i : Coordinates K) := (θ₀ i:ℂ)
  have hdiag : (eval x₀).mapMatrix M=diagonal F := (mapMatrix_spectralGenericMatrix _ θ₀).trans hd
  have ht (j : ℕ) : eval x₀ (M^j).trace=∑ s, F s^j := by
    rw [BoundaryField.eval_trace_of_map M x₀ hdiag,Matrix.diagonal_pow,Matrix.trace_diagonal]
  have hV : (eval x₀).mapMatrix M=(1 : unitaryGroup (Fin (2^K)) ℂ).val*diagonal F*(1 : unitaryGroup (Fin (2^K)) ℂ).valᴴ := by
    simpa only [OneMemClass.coe_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hdiag
  have hdisc : eval x₀ (rootProduct M 1)≠0 := by
    rw [eval_rootProduct M x₀ F ht]
    simpa only [map_one,Finset.prod_const_one,mul_one] using
      pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hi)
  have htyp (T : Finset (Fin (2^K))) (hT : 4*T.card<2^K) :
      ∀ᵐ θ ∂centredProductGaussian (Coordinates K) 1,
        let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) θ
        affineRigidity (fun s => (H.eigenvalues s:ℂ))
          (fun s i => (H.eigenvectorUnitary.valᴴ*A i*H.eigenvectorUnitary.val) s s) T := by
    have hw (σ : Equiv.Perm (Fin (2^K))) : affineRigidity F
        (fun s i => (((1 : unitaryGroup (Fin (2^K)) ℂ).val)ᴴ*A i*(1 : unitaryGroup (Fin (2^K)) ℂ).val) s s)
        (T.map σ.toEmbedding) := by
      simpa only [OneMemClass.coe_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
        hkernel (T.map σ.toEmbedding) (by simpa only [Finset.card_map] using hT)
    obtain ⟨p,h₀,hp⟩ := erased_rank_certificate M A T x₀ F hi ht 1 hV hw
    have hgood := gaussian_ae_of_real_witness (RingHom.id ℂ) (p*rootProduct M 1) (v:=1) one_ne_zero
      ⟨θ₀,by change eval x₀ (p*rootProduct M 1)≠0; rw [map_mul]; exact mul_ne_zero h₀ hdisc⟩
    filter_upwards [hgood] with θ hθ
    intro H
    let x (i : Coordinates K) := (θ i:ℂ)
    let E (s : Fin (2^K)) := (H.eigenvalues s:ℂ)
    have hM : (eval x).mapMatrix M=spectralEnsembleMatrix (chainPauliFin K) θ := mapMatrix_spectralGenericMatrix _ θ
    have htr (j : ℕ) : eval x (M^j).trace=∑ s, E s^j :=
      (BoundaryField.eval_trace_of_map M x hM j).trans (trace_pow_eq_sum_eigenvalues_pow H j)
    change eval x (p*rootProduct M 1)≠0 at hθ
    rw [map_mul,mul_ne_zero_iff] at hθ
    have hdet := hθ.2
    rw [eval_rootProduct M x E htr] at hdet
    simp only [map_one,Finset.prod_const_one,mul_one] at hdet
    have hE := Matrix.det_vandermonde_ne_zero_iff.mp (fun h => hdet (by rw [h]; norm_num))
    exact hp x E hE htr hθ.1 H.eigenvectorUnitary (hM.trans (isHermitian_eq_conj_diagonal H))
  apply ae_all_iff.mpr
  intro T
  by_cases hT : 4*T.card<2^K
  · exact ((gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae (htyp T hT)).mono
      fun ω h _ => h
  · exact .of_forall fun _ h => (hT h).elim

#print axioms gaussian_quarter_spectral_response
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
