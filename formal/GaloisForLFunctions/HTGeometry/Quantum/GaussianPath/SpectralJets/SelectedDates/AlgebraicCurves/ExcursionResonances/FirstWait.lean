import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.PhysicalCandidates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.FirstEntry

/-! # The only possible integer resonance of the original first scalar wait -/

open Set Filter MeasureTheory Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases.AnalyticDates PrecisionReturns EntrySensitivity.PrescribedCharacters
open private pair_balanced from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EntrySensitivity.PrescribedCharacters.FirstEntry
noncomputable section

/-- On the first physical excursion, any resonant balanced charge of the
elapsed time is an integer multiple of the actual closing pair. Both the
starting crossing and the ending scalar visit are selected on this draw. -/
theorem gaussian_first_wait_resonances :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      let E := H.2.isHermitian.eigenvalues
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ i j, i≠j ∧ (∃ q : ℤ, v*(E i-E j)=2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10))) ∧
          ∀ m : (Fin K → Bool) → ℤ, (∑ p, m p)=0 →
            (∃ l : ℤ, (v-σ)*(∑ p, (m p:ℝ)*E p)=2*π*l) →
              ∀ p, m p=m i*pairCharge i j p := by
  have ht : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  filter_upwards [physical_mixed_phases,gaussian_first_contact_phase_rank,
    gaussian_first_entry_character ∅ countable_empty (1/10) (by norm_num) ht,
    gaussian_path_all_prefixes_maximally_projective] with ω hmix hσ hent hmax
  filter_upwards [hσ] with k hk
  intro K u H P E
  obtain ⟨σ,hpos,hcross,hpre,⟨i₀,_,hdep⟩,_⟩ := hk
  have he : (0:ℝ)<1/10 := by norm_num
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    have hh : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    linarith only [hcross,hh]
  let v := firstVisit H σ 0 (1/10)
  have hv : σ<v := by
    apply (firstVisit_isLeast H σ 0 he).1.1.lt_of_ne
    intro h
    have hfit : orbitCircuitDistance H 0 v≤1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp (firstVisit_isLeast H σ 0 he).1.2
    apply hout.not_ge
    change σ=v at h
    rw [h]
    exact hfit
  obtain ⟨i,j,hij,⟨q,hq⟩,_⟩ := hent k σ hpos hout
  refine ⟨σ,hpos,hcross,hpre,i,j,hij,⟨q,hq⟩,?_⟩
  intro m hm hl
  obtain ⟨l,hl⟩ := hl
  let V (s : (Fin K → Bool) → ℤ) := ∑ p, (s p:ℝ)*E p
  let a := pairCharge i j
  have hai : a i=1 := by simp [a,pairCharge,hij]
  have hgap : V a=E i-E j := pair_action i j E
  have han : V a≠0 := hgap.trans_ne (sub_ne_zero.mpr ((hmax k).injective.ne hij))
  by_cases hn : V m=0
  · have hzero : m=0 := hmax k m hm hn
    simp [hzero]
  have hln : l≠0 := by
    intro hz
    exact mul_ne_zero (sub_ne_zero.mpr hv.ne') hn (by simpa only [hz,Int.cast_zero,mul_zero] using hl)
  have hpar : ∃ r : ℝ, ∀ p, (a p:ℝ)=r*(m p:ℝ) := by
    by_contra hnp
    have hind := hmix k a m q l hln (pair_balanced i j) hm hnp han hn i₀
    have heq : 2*π*(((q:ℝ)+SharpOccupation.physicalArc (1/10))/V a-(l:ℝ)/V m)=σ := by
      have hq' : v*V a=2*π*((q:ℝ)+SharpOccupation.physicalArc (1/10)) := by rw [hgap]; exact hq
      have h₁ : 2*π*(((q:ℝ)+SharpOccupation.physicalArc (1/10))/V a)=v := by
        rw [←mul_div_assoc,←hq',mul_div_cancel_right₀ _ han]
      have h₂ : 2*π*((l:ℝ)/V m)=v-σ := by
        rw [←mul_div_assoc,←hl,mul_div_cancel_right₀ _ hn]
      rw [mul_sub,h₁,h₂,sub_sub_cancel]
    change AlgebraicIndependent _ (fun z : {j // j≠i₀} => anchorPhase E z.val _/anchorPhase E i₀ _) at hind
    rw [heq] at hind
    exact hdep hind
  obtain ⟨r,hr⟩ := hpar
  have hi : r*(m i:ℝ)=1 := (hr i).symm.trans (by rw [hai,Int.cast_one])
  intro p
  apply Int.cast_injective (α:=ℝ)
  rw [Int.cast_mul,←show a p=pairCharge i j p from rfl,hr p]
  calc (m p:ℝ) = 1*(m p:ℝ) := (one_mul _).symm
       _ = (m i:ℝ)*(r*(m p:ℝ)) := by rw [←hi]; ring

#print axioms gaussian_first_wait_resonances
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
