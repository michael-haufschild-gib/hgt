import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactContacts.CoarseVisits.FreeBasisFloor

/-! # A uniform fine-error gate floor on compact records away from the identity date -/

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open PrecisionReturns ExactContacts.CoarseVisits
noncomputable section

/-- On any compact set of nonzero dates, one positive precision rules
out every circuit below the relative-phase dimension bound. The basis
can be chosen separately at every date. -/
theorem gaussian_compact_all_basis_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (Register N) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∀ S : Set ℝ, IsCompact S → 0∉S → ∃ δ>(0:ℝ), ∀ t∈S, ∀ W : unitaryGroup (Fin N → Bool) ℂ,
        ¬HasProjectiveCircuitApproximation N δ ((2^N-3)/16) (W.val*unitaryEvolution H.val t*star W.val) := by
  filter_upwards [gaussian_all_date_phase_rank] with ω hω k
  intro N H S hS hzero
  rcases S.eq_empty_or_nonempty with hS'|hne
  · subst S
    exact ⟨1,zero_lt_one,fun _ h => h.elim⟩
  let x := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
  let s := (2^N-3)/16
  let B := unitaryGroup (Fin N → Bool) ℂ
  letI : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_matrixUnitaryGroup
  let f (p : ℝ × B) := Metric.infDist (p.2.val*unitaryEvolution H.val p.1*star p.2.val) (phaseCircuitMatrixImageAtMost N s)
  have hf : Continuous f := (Metric.continuous_infDist_pt _).comp
    (((continuous_subtype_val.comp continuous_snd).mul (continuous_unitaryEvolution.comp (continuous_const.prodMk continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd).star)
  obtain ⟨p,hp,hmin⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set B))).exists_isMinOn (hne.prod univ_nonempty) hf.continuousOn
  have hpos : 0<f p := by
    by_contra! h
    obtain ⟨z,hz,C,hC,he⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ s 0).mpr h
    obtain ⟨b,σ,hi⟩ := hω k p.1 (fun h => hzero (h ▸ hp.1))
    have hi' := hi.restrictScalars (R:=ℚ) (algebraMap ℚ (sampledField ℚ x)).injective
    have hr := exact_ratio_bound H p.1 b σ hi' p.2 C z hz (sub_eq_zero.mp (norm_le_zero_iff.mp he))
    rw [Fintype.card_fin] at hr
    have hd : 3≤(2:ℕ)^N := (by norm_num : 3≤2^3).trans (Nat.pow_le_pow_right (by decide) (show 3≤k+3 by omega))
    change C.gateCount≤(2^N-3)/16 at hC
    have hcost : C.gateCount*16≤2^N-3 := (Nat.mul_le_mul_right 16 hC).trans (Nat.div_mul_le_self _ _)
    change 2^N-2≤C.gateCount*16 at hr
    have hbad := hr.trans hcost
    omega
  refine ⟨f p/2,half_pos hpos,?_⟩
  intro t ht W hfit
  have hbound := (isMinOn_iff.mp hmin (t,W) ⟨ht,mem_univ _⟩).trans ((hasProjectiveCircuitApproximation_iff_infDist ..).mp hfit)
  exact (half_lt_self hpos).not_ge hbound

#print axioms gaussian_compact_all_basis_floor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
