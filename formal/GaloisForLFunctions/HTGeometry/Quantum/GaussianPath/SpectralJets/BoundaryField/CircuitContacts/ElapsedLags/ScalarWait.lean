import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PhaseRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FirstEntries
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CrossingDates

/-! # Conditional singular mass of the first elapsed scalar wait -/

open Set Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes SelectedDates.DifferentialPhases.AnalyticDates PrecisionReturns
open private frontier_of_left_contact from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FirstEntries
noncomputable section

/-- Candidate singular lags read from two rational field settings, a closing
winding, a closing pair and a balanced sum of energies. -/
def scalarSecantLags (ω : PathPauliDisorder) (k : ℕ) : Set ℝ :=
  ⋃ (q : ℤ) (r : Config k) (i : Config k) (j : Config k),
    exceptionalLags (2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10)))
      (fun y => orderedBoundaryEnergy ω k y i-orderedBoundaryEnergy ω k y j) (fieldGaps ω k r)

theorem countable_scalarSecantLags (ω : PathPauliDisorder) (k : ℕ) :
    (scalarSecantLags ω k).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_iUnion fun _ => countable_exceptionalLags ..

/-- Conditional on all but one longitudinal field, the first elapsed scalar
wait misses every null forecast outside the rational spectral secants. -/
theorem gaussian_conditional_first_scalar_lag :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ∀ S : Set ℝ, volume S=0 → ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let K := k+3
        let H : selfAdjoint (Register K) := ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
        let P := nearHilbertContinuousCircuitBudget K
        ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
          firstVisit H σ 0 (1/10)-σ ∉ S \ scalarSecantLags ω k := by
  filter_upwards [gaussian_closing_clock_phase_rank,gaussian_boundary_projective_slopes,
    gaussian_boundary_crossing_return_dates] with ω ht hs hc
  filter_upwards [hc] with k hk
  let κ (q : ℤ) := 2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10))
  let E := orderedBoundaryEnergy ω k
  let a (i j : Config k) (y : ℝ) := E y i-E y j
  let C := scalarSecantLags ω k
  intro S hS
  obtain ⟨F,hF,hdetect⟩ := exists_transition_spectral_field ω k (by norm_num : (0:ℝ)<9/80)
  letI : Countable F := hF
  have htest (q : ℤ) (r i j : Config k) : ∀ᵐ y : ℝ ∂(volume : Measure ℝ), i≠j → ∀ d∈S \ C,
      AlgebraicIndependent (sampledField F (fun _ : Fin 1 => y)) (fieldPhaseValue (fieldGaps ω k r) (κ q/a i j y-d) y) := by
    by_cases h : i=j
    · exact .of_forall fun _ hn => (hn h).elim
    filter_upwards [ht k r i j h F (κ q) S hS] with y hy _ d hd
    apply hy d ⟨hd.1,?_⟩
    exact fun hh => hd.2 (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hh⟩⟩⟩⟩)
  obtain ⟨B,hB,hgood⟩ := hs k
  obtain ⟨B',hB',hcross⟩ := hk ∅ countable_empty
  have hall := ae_all_iff.mpr fun q => ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (htest q r i)
  filter_upwards [hall,measure_eq_zero_iff_ae_notMem.mp (hB.measure_zero volume),
    measure_eq_zero_iff_ae_notMem.mp (hB'.measure_zero volume)] with y hy hreg hpos
  intro K H P
  obtain ⟨σ,hσ,he,hpre,_⟩ := hcross y hpos
  refine ⟨σ,hσ,he,hpre,?_⟩
  intro hd
  let v := firstVisit H σ 0 (1/10)
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! h
    obtain ⟨z,hz,Q,hQ,herr⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 _).mpr h
    have hcheap : orbitCircuitDistance H P σ≤1/10 := (hasProjectiveCircuitApproximation_iff_infDist _ P _).mp
      ⟨z,hz,Q,hQ.trans (Nat.zero_le _),herr⟩
    linarith only [he,hcheap]
  have htol : (1/10:ℝ)<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  obtain ⟨hv,u₁,u₂,q,hne,hgap⟩ := first_entry_gap H hσ (by norm_num : (0:ℝ)<1/10) htol hout
  let e := Fintype.equivFin (Config k)
  let b := (e.trans (Tuple.sort (H.2.isHermitian.eigenvalues ∘ e.symm))).trans e.symm
  let i := b.symm u₁
  let j := b.symm u₂
  have hij : i≠j := b.symm.injective.ne hne
  have hread (u : Config k) : E y (b.symm u)=H.2.isHermitian.eigenvalues u := by
    change H.2.isHermitian.eigenvalues (b (b.symm u))=H.2.isHermitian.eigenvalues u
    rw [Equiv.apply_symm_apply]
  have hg : a i j y=κ q/v := by
    change E y (b.symm u₁)-E y (b.symm u₂)=κ q/v
    rw [hread,hread]
    exact hgap
  have han : a i j y≠0 := sub_ne_zero.mpr ((hgood y hreg).1.injective.ne hij)
  have hclock : κ q/a i j y-(v-σ)=σ := by
    have hmult := (eq_div_iff hv.ne').mp hg
    rw [←hmult,mul_div_cancel_left₀ _ han,sub_sub_cancel]
  have hphase r := hy q r i j hij (v-σ) hd
  simp only [hclock] at hphase
  apply hdetect y (hgood y hreg).1 σ hphase P
  exact frontier_of_left_contact (orbitCircuitDistance_lipschitz H P).continuous hσ (by norm_num) he
    (fun t h => (hpre t ⟨h.1.le,h.2⟩).ne)

#print axioms gaussian_conditional_first_scalar_lag
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
