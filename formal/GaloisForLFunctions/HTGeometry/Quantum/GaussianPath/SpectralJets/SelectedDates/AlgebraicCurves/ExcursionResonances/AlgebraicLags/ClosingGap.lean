import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.PrescribedConstants
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.FirstWait
import GaloisForLFunctions.RHTower.ExpAlgebraicTranscendental

/-! # Arithmetic of the closing energy gap during the original scalar wait -/

open Filter Set MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open PrecisionReturns EntrySensitivity.PrescribedCharacters
noncomputable section

private theorem angular_exponential {r : ℝ} (hr : IsAlgebraic ℚ r) (hn : r ≠ 0) :
    Transcendental ℚ (Complex.exp (Complex.I*(r:ℂ))) := by
  let F := algebraicClosure ℚ ℂ
  have hr' : (r:ℂ) ∈ F := mem_algebraicClosure_iff.mpr (by
    simpa [Complex.coe_algebraMap] using hr.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  have hI : Complex.I ∈ F := mem_algebraicClosure_iff.mpr GaloisForLFunctions.RHTower.isAlgebraic_I
  exact GaloisForLFunctions.RHTower.exp_algebraic_transcendental
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (mem_algebraicClosure_iff.mp (F.mul_mem hI hr')))
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hn))

private theorem scaled_angular_exponential {z : ℂ} (hz : IsAlgebraic ℚ z) (hnz : z≠0)
    {r : ℝ} (hr : IsAlgebraic ℚ r) (hn : r≠0) :
    Transcendental ℚ (z*Complex.exp (Complex.I*(r:ℂ))) := by
  intro h
  let F := algebraicClosure ℚ ℂ
  have ha := F.div_mem (mem_algebraicClosure_iff.mpr h) (mem_algebraicClosure_iff.mpr hz)
  rw [mul_div_cancel_left₀ _ hnz] at ha
  exact angular_exponential hr hn (mem_algebraicClosure_iff.mp ha)

private theorem ratio_elapsed {I : Type} (E : I → ℝ) (i j : I) (σ v : ℝ) :
    anchorPhase E i σ/anchorPhase E j σ = (anchorPhase E i v/anchorPhase E j v)*
      Complex.exp (Complex.I*(((v-σ)*(E i-E j):ℝ):ℂ)) := by
  simp only [anchorPhase,←Complex.exp_sub,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Every pair closing the one-tenth arc has a transcendental gap angle in
radians during the actual elapsed wait. The crossing and dip belong to the
same frozen prefix and the same original excursion. -/
theorem gaussian_first_wait_closing_angle :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        (∃ i j, i≠j ∧ anchorPhase E i v/anchorPhase E j v=closingRatio (1/10)) ∧
        ∀ i j, i≠j → anchorPhase E i v/anchorPhase E j v=closingRatio (1/10) →
          Transcendental ℚ ((v-σ)*(E i-E j)) := by
  have he : (0:ℝ)<1/10 := by norm_num
  have ht : (1/10:ℝ)<sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let z := closingRatio (1/10)
  have hz : IsAlgebraic ℚ z := (closingRatio_algebraic_iff he ht).mpr (by
    have h := isAlgebraic_algebraMap (A:=ℂ) (1/10:ℚ)
    simpa using h)
  have hnz : z≠0 := Complex.exp_ne_zero _
  letI : Countable {r : ℝ // IsAlgebraic ℚ r} := (Algebraic.countable ℚ ℝ).to_subtype
  let C := range (fun r : {r : ℝ // IsAlgebraic ℚ r} => z*Complex.exp (Complex.I*((r:ℝ):ℂ)))
  filter_upwards [gaussian_contact_constants C (countable_range _),gaussian_path_all_prefixes_maximally_projective,
    gaussian_first_entry_character ∅ countable_empty (1/10) he ht] with ω hω hs hentry
  filter_upwards [hω] with k hk
  intro K H E P
  obtain ⟨σ,hσ,hcross,hpre,hconst⟩ := hk
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨c,hc,W,hW,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr h
    have hcheap : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨c,hc,W,hW.trans (Nat.zero_le _),hfit⟩
    linarith only [hcross,hcheap]
  let v := firstVisit H σ 0 (1/10)
  have hv : σ<v := by
    apply (firstVisit_isLeast H σ 0 he).1.1.lt_of_ne
    intro h
    have hfit := (hasProjectiveCircuitApproximation_iff_infDist ..).mp (firstVisit_isLeast H σ 0 he).1.2
    apply hout.not_ge
    change σ=v at h
    rw [h]
    exact hfit
  obtain ⟨i,j,hij,⟨q,hgap⟩,_⟩ := hentry k σ hσ hout
  refine ⟨σ,hσ,hcross,hpre,⟨i,j,hij,anchor_div_at_closing_gap E hgap⟩,?_⟩
  intro i j hij hpair ha
  let r := (v-σ)*(E i-E j)
  have hr : r≠0 := mul_ne_zero (sub_pos.mpr hv).ne' (sub_ne_zero.mpr ((hs k).injective.ne hij))
  let c := z*Complex.exp (Complex.I*(r:ℂ))
  have hC : c∈C := ⟨⟨r,ha⟩,rfl⟩
  have htr := (hconst c hC (scaled_angular_exponential hz hnz ha hr)).1
  have hratio := ratio_elapsed E i j σ v
  rw [hpair] at hratio
  have hmem : c ∈ contactPhaseField (fun a => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) a)) E σ := by
    exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl (i,j),hratio⟩
  exact htr (isAlgebraic_algebraMap (⟨c,hmem⟩ : contactPhaseField _ E σ))

#print axioms gaussian_first_wait_closing_angle
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
