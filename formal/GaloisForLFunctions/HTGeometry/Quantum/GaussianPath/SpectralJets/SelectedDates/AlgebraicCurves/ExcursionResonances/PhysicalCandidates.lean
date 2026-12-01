import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.TypicalPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FirstContact

/-! # Excluding mixed spectral clocks at the physical circuit crossing -/

open Set Filter MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases.AnalyticDates PrecisionReturns
noncomputable section

/-- Two balanced physical energy rows and two windings select a candidate
date. Every nonparallel candidate has full phase rank over the couplings. -/
theorem physical_mixed_phases :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let K := k+3
      let x := fun j => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) j)
      let E := (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω (k+1))).isHermitian.eigenvalues
      let V (m : (Fin K → Bool) → ℤ) := ∑ j, (m j:ℝ)*E j
      ∀ (a b : (Fin K → Bool) → ℤ) (q l : ℤ), l≠0 → (∑ j, a j)=0 → (∑ j, b j)=0 →
        (¬∃ r : ℝ, ∀ j, (a j:ℝ)=r*(b j:ℝ)) → V a≠0 → V b≠0 →
        let t := 2*Real.pi*(((q:ℝ)+SharpOccupation.physicalArc (1/10))/V a-(l:ℝ)/V b)
        ∀ i, AlgebraicIndependent (sampledField ℚ x)
          (fun j : {j // j≠i} => anchorPhase E j.val t/anchorPhase E i t) := by
  let χ := -Complex.I*(2*(Real.pi:ℂ))
  have hχ : χ≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have simple (k : ℕ) : ∀ᵐ ω ∂pathPauliDisorderLaw,
      (fun j => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) j)) ∈
        simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) := by
    let n := Fintype.card (ChainLabel (k+3))
    let P := chainPauliFin_isHermitian (k+3)
    have hm : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), MaximallyProjectiveEnergy (isHermitian_spectralEnsembleMatrix P x).eigenvalues :=
      ae_iff.mpr (volume_notMaximallyProjective_chain_eq_zero k)
    have hc : centredProductGaussian (Fin n) 1 ≪ volume := productGaussian_absolutelyContinuous _ one_ne_zero _
    exact (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae (hc.ae_le (hm.mono fun _ h => h.injective))
  filter_upwards [gaussian_mixed_phases χ hχ,gaussian_path_all_prefixes_maximally_projective,ae_all_iff.mpr simple] with ω hw hm hs k
  intro K x E V a b q l hl ha hb hd hna hnb t i
  obtain ⟨e,he⟩ := physical_sorted_order k ω (hm k).injective
  let P := chainPauliFin_isHermitian K
  let S := sortedEnsembleSpectrum P x
  change ∀ j, E j=S (e j) at he
  let a' := a ∘ e.symm
  let b' := b ∘ e.symm
  have hv (m : (Fin K → Bool) → ℤ) : rowValue (m ∘ e.symm) x=V m := by
    change (∑ j, (m (e.symm j):ℝ)*S j)=_
    rw [←Equiv.sum_comp e (fun j => (m (e.symm j):ℝ)*S j)]
    simp only [V,e.symm_apply_apply,←he]
    rfl
  have hrat : ¬∃ r : ℝ, ∀ j, (a' j:ℝ)=r*(b' j:ℝ) := by
    rintro ⟨r,hr⟩
    exact hd ⟨r,fun j => by simpa only [a',b',Function.comp_apply,e.symm_apply_apply] using hr (e j)⟩
  have hreg : x∈regularRows a' b' := ⟨hs k,(hv a).trans_ne hna,(hv b).trans_ne hnb⟩
  have hi := hw k a' b' q l (e i) hl ((Equiv.sum_comp e.symm a).trans ha) ((Equiv.sum_comp e.symm b).trans hb) hrat hreg
  let f (j : {j // j≠i}) : {j // j≠e i} := ⟨e j.val,e.injective.ne j.property⟩
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  convert hi.comp f hin using 1
  funext j
  rw [anchorPhase,anchorPhase,←Complex.exp_sub]
  apply congrArg Complex.exp
  change _=χ*(mixedClock a' b' q l x:ℂ)*((S (e j.val):ℂ)-(S (e i):ℂ))
  rw [mixedClock,hv a,hv b,←he,←he]
  dsimp only [χ,t]
  push_cast
  ring

#print axioms physical_mixed_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
