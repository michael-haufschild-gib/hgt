import GaloisForLFunctions.HTGeometry.PrescribedModulusPhases
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.ContactFields
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.AlgebraicLags.SampledCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.FirstContact

/-! # Transcendental constants at the original crossing and first affordable visits -/

open Set MeasureTheory Filter Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open DifferentialPhases.AnalyticDates AlgebraicTimes PrecisionReturns
open PhaseBoundary PhaseBoundary.FiniteCertificates PhaseBoundary.FiniteCertificates.SpectralCoordinates
noncomputable section

/-- The physical coefficients and all relative eigenphases, with no designated reference level. -/
def contactPhaseField {X I : Type} (x : X → ℝ) (E : I → ℝ) (t : ℝ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (range (Sum.elim (fun ij : I×I => anchorPhase E ij.1 t/anchorPhase E ij.2 t)
    (fun i => (x i:ℂ))))

private theorem field_at_anchor {X I : Type} (x : X → ℝ) (E : I → ℝ) (t : ℝ) (b : I) :
    contactPhaseField x E t = IntermediateField.adjoin ℚ (range (Sum.elim
      (fun j : {i // i≠b} => anchorPhase E j.val t/anchorPhase E b t) (fun i => (x i:ℂ)))) := by
  let p (i : I) := anchorPhase E i t
  let K := IntermediateField.adjoin ℚ (range (Sum.elim (fun j : {i // i≠b} => p j.val/p b) (fun i => (x i:ℂ))))
  have hn : p b ≠ 0 := Complex.exp_ne_zero _
  have hm (j : I) : p j / p b ∈ K := by
    by_cases h : j=b
    · subst j; rw [div_self hn]; exact K.one_mem
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl ⟨j,h⟩,rfl⟩
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩|i,rfl⟩
    · change p i / p j ∈ K
      have h := K.div_mem (hm i) (hm j)
      simpa only [div_div_div_cancel_right₀ hn] using h
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr i,rfl⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j|i,rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl (j.val,b),rfl⟩
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr i,rfl⟩

/-- Simultaneously for a prescribed countable set, each transcendental constant
remains transcendental after adjoining
every sampled coupling and every relative phase at the original crossing and
each of its first returns. All budgets through the crossing budget are included. -/
theorem gaussian_contact_constants (C : Set ℂ) (hC : C.Countable) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun i => u (pathCoeffEquiv (k+1) i)
      let H : selfAdjoint (Square (Bits N)) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget N
      let E := H.2.isHermitian.eigenvalues
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ c ∈ C, Transcendental ℚ c → Transcendental (contactPhaseField x E σ) c ∧ ∀ s ≤ P,
          Transcendental (contactPhaseField x E (firstVisit H σ s (1/10))) c := by
  classical
  letI : Countable C := hC.to_subtype
  let F (c : C) := IntermediateField.adjoin ℚ (range fun _ : Unit => (c:ℂ))
  letI (c : C) : Countable (F c) :=
    (countable_intermediateFieldAdjoin (countable_range _)).to_subtype
  have law (c : C) := (gaussian_all_date_phase_rank_over (F c)).and (gaussian_sample_coordinates (F c))
  filter_upwards [gaussian_first_contact_equations,ae_all_iff.mpr law,
    gaussian_path_all_prefixes_maximally_projective] with ω hσ hω hm
  filter_upwards [hσ] with k hk
  intro N u x H P E
  obtain ⟨σ,ht,hcross,hpre,hcert⟩ := hk
  let d := 2^N-1
  let e₀ : Bits N ≃ Fin (d+1) := (Fintype.equivFin _).trans (finCongr (by
    have hn := Nat.two_pow_pos N
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; dsimp only [d]; omega))
  let K := algebraicClosure (sampledField ℚ x) ℂ
  have hκ (r : ℚ) : ((Rat.castHom ℝ r:ℝ):ℂ)∈K := by simp
  obtain ⟨hI,hM,hE⟩ := frozen_matrix_entries k ω
  refine ⟨σ,ht,hcross,hpre,?_⟩
  intro c hmem hc
  obtain ⟨hf,hx⟩ := hω ⟨c,hmem⟩
  have tr (v : ℝ) (hv : 0<v) (h : ∀ e : Bits N ≃ Fin (d+1), ∃ p : EntryPolynomial N ℚ,
      entryEval (Rat.castHom ℝ) (relativeOrbit e H v) p=0 ∧ ∃ t, entryEval (Rat.castHom ℝ) (relativeOrbit e H t) p≠0) :
      Transcendental (contactPhaseField x E v) c := by
    obtain ⟨b,f,hi⟩ := hf k v hv.ne'
    let e := (Equiv.swap b (e₀.symm 0)).trans e₀
    have he : e.symm 0=b := by simp [e]
    obtain ⟨p,hp,hn⟩ := h e
    have hdep := contact_dependent _ e H K hκ hI hM hE (hm k).injective p v hp hn
    dsimp only at hdep
    rw [he] at hdep
    let z (i : Bits N) := anchorPhase E i v/anchorPhase E b v
    let off (j : {i // i≠b}) := z j.val
    have hd : Fintype.card {i // i≠b} = Fintype.card (Fin (2^N-2))+1 := by
      rw [Fintype.card_subtype_compl (fun i => i=b),Fintype.card_subtype_eq]
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      change 2^N-1=2^N-2+1
      have hD : 2 ≤ (2:ℕ)^N := (by decide : 2 ≤ 2^3).trans
        (Nat.pow_le_pow_right (by decide) (show 3≤k+3 by omega))
      omega
    rw [field_at_anchor x E v b]
    apply contact_field_constant (fun i => (x i:ℂ)) off (z ∘ f) c hc (hx k) hi
      (fun hh => hdep hh.algebraicClosure) hd
    intro j
    by_cases h : f j=b
    · change anchorPhase E (f j) v/anchorPhase E b v ∈ _
      rw [h,div_self (show anchorPhase E b v ≠ 0 from Complex.exp_ne_zero _)]
      exact IntermediateField.one_mem _
    · exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl ⟨f j,h⟩,rfl⟩
  exact ⟨tr σ ht (fun e => (hcert e).1),fun s hs => tr _
    (ht.trans_le (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1.1) (fun e => (hcert e).2 s hs)⟩

#print axioms gaussian_contact_constants
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
