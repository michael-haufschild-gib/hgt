import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.NullDates.FieldRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicTimes.PauliCoefficients
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.OrbitFunctions
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.FiniteTransitions
import GaloisForLFunctions.HTGeometry.TranscendentalBaseExistence
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.PhaseClock

/-! # Conditional absolute continuity of positive-budget transition dates -/

open Set Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
open NestedPrefixes SelectedDates.AlgebraicTimes SelectedDates.DifferentialPhases.AnalyticDates
open PhaseBoundary PhaseBoundary.FiniteCertificates PhaseBoundary.FiniteCertificates.SpectralCoordinates PrecisionReturns
noncomputable section

/-- Reindex ordered phase gaps by the energy labels of the physical basis. -/
private theorem physical_ratios {F : Type*} [Field F] [Algebra F ℂ]
    (ω : PathPauliDisorder) (k : ℕ) (t y : ℝ)
    (h : ∀ r : Config k, AlgebraicIndependent F (fieldPhaseValue (fieldGaps ω k r) t y))
    (b : Config k) :
    let E := (boundaryHermitian ω k y).eigenvalues
    AlgebraicIndependent F (fun i : {j // j≠b} => anchorPhase E i.val t/anchorPhase E b t) := by
  intro E
  let e := Fintype.equivFin (Config k)
  let perm := (e.trans (Tuple.sort (E ∘ e.symm))).trans e.symm
  let r := perm.symm b
  let f (i : {j : Config k // j≠b}) : {j : Config k // j≠r} := ⟨perm.symm i.val,perm.symm.injective.ne i.property⟩
  have hfi : Function.Injective f := fun i j hh => Subtype.ext (perm.symm.injective (congrArg Subtype.val hh))
  have hh := (h r).comp f hfi
  have he (j : Config k) : orderedBoundaryEnergy ω k y (perm.symm j)=E j := by
    change E (perm (perm.symm j))=E j
    rw [Equiv.apply_symm_apply]
  convert hh using 1
  funext i
  change anchorPhase E i.val t/anchorPhase E b t=fieldPhaseValue (fieldGaps ω k (perm.symm b)) t y (f i)
  simp only [f,anchorPhase,fieldPhaseValue,fieldGaps,he,Complex.ofReal_sub,←Complex.exp_sub]
  congr 1
  ring

/-- The entries of the pencil and the prescribed height generate one
countable coefficient field that detects every budget's transitions. -/
theorem exists_transition_spectral_field (ω : PathPauliDisorder) (k : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ F : Subfield ℂ, Countable F ∧ ∀ y, MaximallyProjectiveEnergy (orderedBoundaryEnergy ω k y) →
      ∀ t, (∀ r, AlgebraicIndependent (sampledField F (fun _ : Fin 1 => y))
        (fieldPhaseValue (fieldGaps ω k r) t y)) →
      let H : selfAdjoint (Square (Config k)) := ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
      ∀ s : ℕ, t∉frontier {u | orbitCircuitDistance H s u=ε} := by
  let N := k+3
  let A := pathHamiltonian (pathPauliDisorderShell ω (k+1))
  let Z := SpinExtension.lastPauli (k+2) 2
  let B := (insert Complex.I {(ε:ℂ)} ∪ range (fun ij : Config k × Config k => A ij.1 ij.2)) ∪
    range (fun ij : Config k × Config k => Z ij.1 ij.2)
  let F := Subfield.closure B
  haveI : Countable F := GaloisForLFunctions.countable_subfield_closure
    ((((countable_singleton (ε:ℂ)).insert Complex.I).union (countable_range _)).union (countable_range _))
  refine ⟨F,inferInstance,?_⟩
  intro y hsimple t hphase H s hfront
  let L := sampledField F (fun _ : Fin 1 => y)
  let K := algebraicClosure L ℂ
  have hFL {z : ℂ} (hz : z∈B) : z∈L := L.algebraMap_mem (⟨z,Subfield.subset_closure hz⟩ : F)
  have hLK {z : ℂ} (hz : z∈L) : z∈K := K.algebraMap_mem (⟨z,hz⟩ : L)
  have hi : Complex.I∈K := hLK (hFL (Or.inl (Or.inl (Or.inl rfl))))
  have heps : (ε:ℂ)∈K := hLK (hFL (Or.inl (Or.inl (Or.inr rfl))))
  have hyL : (y:ℂ)∈L := IntermediateField.subset_adjoin F _ ⟨0,rfl⟩
  have hM : EntriesIn K H.val := by
    intro i j
    apply hLK
    exact L.add_mem (hFL (Or.inl (Or.inr ⟨(i,j),rfl⟩))) (L.mul_mem hyL (hFL (Or.inr ⟨(i,j),rfl⟩)))
  have hE (j) : (H.2.isHermitian.eigenvalues j:ℂ)∈K := mem_algebraicClosure_iff.mpr
    (algebraic_matrix_root H.val (fun i l => mem_algebraicClosure_iff.mp (hM i l))
      (hermitianEigenvalue_matrixCharpolyRelation _ H.2.isHermitian j))
  let e₀ := Fintype.equivFin (Config k)
  let perm := (e₀.trans (Tuple.sort (H.2.isHermitian.eigenvalues ∘ e₀.symm))).trans e₀.symm
  have hin : Function.Injective H.2.isHermitian.eigenvalues := by
    intro u v huv
    apply perm.symm.injective
    apply hsimple.injective
    change H.2.isHermitian.eigenvalues (perm (perm.symm u))=H.2.isHermitian.eigenvalues (perm (perm.symm v))
    simpa only [Equiv.apply_symm_apply] using huv
  let d := 2^N-1
  let e : Config k ≃ Fin (d+1) := e₀.trans (finCongr (by
    have hc : Fintype.card (Config k)=2^N := by simp only [Config,N,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    change Fintype.card (Config k)=2^N-1+1
    rw [hc,Nat.sub_add_cancel (Nat.two_pow_pos N)]))
  let R := K.toSubfield.comap Complex.ofRealHom
  let a : R := ⟨ε,heps⟩
  obtain ⟨T,hT,hcover⟩ := orbit_level_tests R.subtype e H s a hε
  obtain ⟨q,hq,hz⟩ := hcover t hfront
  have hr := physical_ratios (F:=L) ω k t y hphase (e.symm 0)
  exact contact_dependent R.subtype e H K (fun z => z.property) hi hM hE hin q t hz (hT q hq) hr.algebraicClosure

/-- Reveal all couplings except the terminal longitudinal field. Any null
set of nonzero absolute dates then misses every entry or exit from a
prescribed positive circuit-distance level, at every gate budget, almost
surely in the remaining field. The date set and level may use the exterior. -/
theorem gaussian_conditional_transition_dates :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k : ℕ) (ε : ℝ), 0<ε → ∀ S : Set ℝ, volume S=0 →
      ∀ᵐ y : ℝ ∂(volume : Measure ℝ), let H : selfAdjoint (Square (Config k)) :=
        ⟨boundaryHamiltonian ω k y,(boundaryHermitian ω k y).isSelfAdjoint⟩
        ∀ s : ℕ, ∀ t∈S, t≠0 → t∉frontier {u | orbitCircuitDistance H s u=ε} := by
  filter_upwards [gaussian_null_date_phase_rank,gaussian_boundary_projective_slopes] with ω hω hs k ε hε S hS
  obtain ⟨F,hF,hfront⟩ := exists_transition_spectral_field ω k hε
  letI : Countable F := hF
  obtain ⟨C,hC,hgood⟩ := hs k
  have hphase := ae_all_iff.mpr fun r : Config k => hω k r F S hS
  filter_upwards [hphase,measure_eq_zero_iff_ae_notMem.mp (hC.measure_zero volume)] with y hy hreg
  intro H s t ht ht0
  exact hfront y (hgood y hreg).1 t (fun r => hy r t ht ht0) s

#print axioms gaussian_conditional_transition_dates
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts
