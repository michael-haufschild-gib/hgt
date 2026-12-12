import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.FirstGate.ResponseWeights.PauliTrace
import GaloisForLFunctions.HTGeometry.DisjointPacketSpectrum
import GaloisForLFunctions.HTGeometry.PauliEnsembleSimpleSpectrum

/-! # The selected rows as expectations on the physical qubit register -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open FirstGate.ResponseWeights PathMonodromy
variable {n : ℕ}

def sites (p : PathShell n) (f : Fin (n+2) → (Fin (n+2) → Bool)) :
    Square (n+2) := Matrix.of fun i j => (localMean p (.inl (i,2)) (f j):ℂ)

theorem labels (p : PathShell n)
    (hi : (fun i => p (pathCoeffEquiv n i)) ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2))) :
    let hP := chainPauliFin_isHermitian (n+2)
    let x := fun i => p (pathCoeffEquiv n i)
    ∃ f : Fin (2^(n+2)) → (Fin (n+2) → Bool), Function.Injective f ∧
      ∀ j i, slope hP x j (axis n i) = (localMean p (.inl (i,2)) (f j):ℂ) := by
  intro hP x
  let e := qubitConfigFin (n+2)
  let H := (isSelfAdjoint_pathHamiltonian p).isHermitian
  let V := H.eigenvectorUnitary.val
  let U := reindex e e V
  let E := H.eigenvalues ∘ e.symm
  have hu : U*Uᴴ = 1 := by
    change reindex e e V * reindex e e Vᴴ = 1
    have hv : V*Vᴴ = 1 := (Unitary.mem_iff.mp H.eigenvectorUnitary.2).2
    rw [reindex_qubitConfigFin_mul,hv]
    exact map_one (reindexAlgEquiv ℂ ℂ e)
  have hd : Uᴴ * spectralEnsembleMatrix (chainPauliFin (n+2)) x * U =
      diagonal (fun j => (E j:ℂ)) := by
    rw [show spectralEnsembleMatrix (chainPauliFin (n+2)) x =
      reindex e e (pathHamiltonian p) from (reindex_pathHamiltonian p).symm]
    change reindex e e Vᴴ * reindex e e _ * reindex e e V = _
    rw [reindex_qubitConfigFin_mul,reindex_qubitConfigFin_mul,conjTranspose_mul_mul_eigenvectorUnitary H]
    ext i j
    simp only [reindex_apply,submatrix_apply,diagonal_apply,
      (qubitConfigFin (n+2)).symm.injective.eq_iff,E,e,Function.comp_apply]
  let G := isHermitian_spectralEnsembleMatrix hP x
  have hr := range_eigenvalues_reindex e H
  rw [isHermitian_eigenvalues_congr _ G (reindex_pathHamiltonian p)] at hr
  have hem (j) : sortedEnsembleSpectrum hP x j ∈ Set.range H.eigenvalues := by
    rw [←hr]
    exact ⟨Tuple.sort G.eigenvalues j,rfl⟩
  choose f hf using hem
  refine ⟨f,fun i j he => injective_sortedEnsembleSpectrum hP hi
    (by rw [←hf i,←hf j,he]),fun j i => ?_⟩
  have he : sortedEnsembleSpectrum hP x j = E (e (f j)) := by
    simp only [E,Function.comp_apply,e.symm_apply_apply,hf]
  have hg : chainPauliFin (n+2) (axis n i) =
      reindex e e (finitePauliMatrix (pathWord (.inl (i,2)))) := by
    simp only [axis,field,pathCoeffEquiv,chainPauliFin,Equiv.symm_trans_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,pathLabelEquiv_val,axisLabel,e]
  have hb := read_in_frame hP x hi U E hu hd _ j he (axis n i)
  rw [hg] at hb
  have ha (P) : Uᴴ * reindex e e P * U = reindex e e (star V * P * V) := by
    rw [←reindex_qubitConfigFin_mul,←reindex_qubitConfigFin_mul]
    rfl
  rw [ha,reindex_apply,submatrix_apply,e.symm_apply_apply] at hb
  have he' := congrArg Complex.re hb
  simp only [slope,Complex.ofReal_re] at he'
  exact congrArg Complex.ofReal he'

/-- Uniform in the number of discarded directions. The selected levels
can be used with the original Hamiltonian's eigenvector unitary. -/
theorem local_selection (p : PathShell n)
    (hi : (fun i => p (pathCoeffEquiv n i)) ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)))
    (h : large n (fun i => p (pathCoeffEquiv n i))) (hp : ‖pathHamiltonian p‖ ≤ ((n+2:ℕ):ℝ)^2) :
    let K := n+2
    ∃ f : Fin K → (Fin K → Bool), Function.Injective f ∧ ∀ q > 0,
      ∃ S : Finset (Fin K), S.card ≤ K/q ∧ Controls (sites p f) S (resolution K q) := by
  intro K
  obtain ⟨g,hg,he⟩ := labels p hi
  obtain ⟨f,hf,ht⟩ := selection _ h hi ((matrix_size p).le.trans hp)
  refine ⟨g ∘ f,hg.comp hf,fun q hq => ?_⟩
  have hb : sites p (g ∘ f) = gradient n (fun i => p (pathCoeffEquiv n i)) f := by
    ext i j
    exact (he (f j) i).symm
  rw [hb]
  exact ht q hq

#print axioms local_selection
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
