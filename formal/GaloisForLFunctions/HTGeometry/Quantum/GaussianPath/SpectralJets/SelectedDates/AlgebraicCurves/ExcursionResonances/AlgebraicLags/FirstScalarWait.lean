import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SelectedLags
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.WindingRadians

/-! # The original elapsed scalar waiting time is transcendental over the disorder -/

open Set Filter MeasureTheory Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open AlgebraicTimes DifferentialPhases.AnalyticDates PrecisionReturns EntrySensitivity.PrescribedCharacters
open private pair_balanced from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.FirstEntry
noncomputable section

/-- For almost every frozen chain, on all sufficiently long prefixes,
the elapsed time from the first robust crossing to its first scalar
return at error one tenth is transcendental over the coupling field. -/
theorem gaussian_first_scalar_wait_transcendental :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        Transcendental (parameterField x) (firstVisit H σ 0 (1/10)-σ) := by
  let κ (q : ℤ) := 2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  let χ := -Complex.I
  have law (q : ℤ) := gaussian_lag_phases (κ q) (winding_radians_transcendental q) χ (neg_ne_zero.mpr Complex.I_ne_zero)
  have simple (k : ℕ) : ∀ᵐ ω ∂pathPauliDisorderLaw,
      (fun j => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) j)) ∈
        simpleEnsembleLocus (chainPauliFin_isHermitian (k+3)) := by
    let n := Fintype.card (ChainLabel (k+3))
    let P := chainPauliFin_isHermitian (k+3)
    have hm : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), MaximallyProjectiveEnergy (isHermitian_spectralEnsembleMatrix P x).eigenvalues :=
      ae_iff.mpr (volume_notMaximallyProjective_chain_eq_zero k)
    have hc : centredProductGaussian (Fin n) 1 ≪ volume := productGaussian_absolutelyContinuous _ one_ne_zero _
    exact (gaussian_pauli_prefix_coordinates_law (k+1)).quasiMeasurePreserving.ae (hc.ae_le (hm.mono fun _ h => h.injective))
  have he : (0:ℝ)<1/10 := by norm_num
  have ht : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [ae_all_iff.mpr law,ae_all_iff.mpr simple,gaussian_first_wait_closing_angle,
    gaussian_first_contact_phase_rank,gaussian_path_all_prefixes_maximally_projective,
    gaussian_first_entry_character ∅ countable_empty (1/10) he ht] with ω hω hs hangle hrank hm hentry
  filter_upwards [hangle,hrank] with k hangle hrank
  intro K u x H P
  obtain ⟨σ,hσ,hcross,hpre,hangle⟩ := hangle
  obtain ⟨s,hs₀,hsc,hsp,⟨b,_,hdep⟩,_⟩ := hrank
  have hid : s=σ := by
    rcases lt_trichotomy s σ with h|h|h
    · exact ((hpre s ⟨hs₀.le,h⟩).ne hsc).elim
    · exact h
    · exact ((hsp σ ⟨hσ.le,h⟩).ne hcross).elim
  subst s
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  let v := firstVisit H σ 0 (1/10)
  let E := H.2.isHermitian.eigenvalues
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    have hh : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    linarith only [hcross,hh]
  obtain ⟨i,j,hij,⟨q,hq⟩,_⟩ := hentry k σ hσ hout
  have htr := hangle.2 i j hij (anchor_div_at_closing_gap E hq)
  obtain ⟨e,he'⟩ := physical_sorted_order k ω (hm k).injective
  let S := sortedEnsembleSpectrum (chainPauliFin_isHermitian K) x
  change ∀ j, E j=S (e j) at he'
  let a := pairCharge (e i) (e j)
  have hA : rowValue a x=E i-E j := by
    change (∑ l, (a l:ℝ)*S l)=_
    rw [pair_action (e i) (e j) S,←he',←he']
  have hne := hA.trans_ne (sub_ne_zero.mpr ((hm k).injective.ne hij))
  have hc : κ q/rowValue a x-(v-σ)=σ := by
    have hκ : v*rowValue a x=κ q := hA.symm ▸ hq
    rw [←hκ,mul_div_cancel_right₀ _ hne,sub_sub_cancel]
  have hreg : x∈regularRows a a := ⟨hs k,hne,hne⟩
  intro halg
  have hcorr : Transcendental ℚ (rowValue a x*(v-σ)) := by rw [hA,mul_comm]; exact htr
  have hi := hω q k a (e b) (pair_balanced _ _) hreg (v-σ) hcorr halg
  let f (z : {j // j≠b}) : {j // j≠e b} := ⟨e z.val,e.injective.ne z.property⟩
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  apply hdep
  convert hi.comp f hin using 1
  funext z
  change anchorPhase E z.val σ/anchorPhase E b σ=Complex.exp (χ*((κ q/rowValue a x-(v-σ):ℝ):ℂ)*
    ((S (e z.val):ℂ)-(S (e b):ℂ)))
  rw [hc,←he',←he',anchorPhase,anchorPhase,←Complex.exp_sub]
  congr 1
  dsimp only [χ]
  ring

#print axioms gaussian_first_scalar_wait_transcendental
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
