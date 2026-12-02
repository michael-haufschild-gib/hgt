import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.BondWitness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.MaskedRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.PhysicalMinors

/-! # The physical affine response witness in the numbered register -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
open SpectralJets SpectralJets.Doublets
noncomputable section

theorem numbered_quarter_witness (n : ℕ) :
    let K := n+2
    ∃ (θ : Coordinates K→ℝ) (E : Fin (2^K)→ℂ), Function.Injective E ∧
      spectralEnsembleMatrix (chainPauliFin K) θ=diagonal E ∧
      ∀ T : Finset (Fin (2^K)), 4*T.card<2^K →
        affineRigidity E (fun s i => siteOccupation ℂ K i s s) T := by
  intro K
  obtain ⟨u,F,hF,hdiag,hkernel⟩ := diagonal_quarter_witness n
  let e := qubitConfigFin K
  let E (j : Fin (2^K)) := (F (e.symm j):ℂ)
  let θ := fun i => u (pathCoeffEquiv n i)
  refine ⟨θ,E,(Complex.ofReal_injective.comp hF).comp e.symm.injective,?_,?_⟩
  · rw [←reindex_pathHamiltonian u,hdiag]
    ext i j
    change diagonal _ (e.symm i) (e.symm j)=diagonal _ i j
    simp only [Matrix.diagonal_apply,e.symm.injective.eq_iff,E]
  · intro T hT b d v hh
    let V := T.map e.symm.toEmbedding
    have hv : 4*V.card<Fintype.card (Fin K→Bool) := by
      simpa only [V,card_map,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hT
    apply hkernel V hv b d v
    intro x hx
    have ht : e x∉T := fun he => hx (mem_map.mpr ⟨e x,he,e.symm_apply_apply x⟩)
    simpa only [E,e.symm_apply_apply,siteOccupation,Matrix.diagonal_apply_eq] using hh (e x) ht

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
