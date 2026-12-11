import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.RankBudget
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.PauliDegree.Commutator

/-! # All-date circuit obstruction for transporting low-degree observables -/
open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
open SpectralJets.SelectedDates SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
open LocalLogarithms.PauliDegree
noncomputable section

/-- A circuit implementing the physical conjugation of A can support
at most two nonzero commutator rows per independent complex parameter,
including those used to specify A after observing the chain. -/
theorem gaussian_transport_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H := pathHamiltonian u
      let x := fun i => u (pathCoeffEquiv (k+1) i)
      let K := algebraicClosure (sampledField ℚ x) ℂ
      ∀ m : ℕ, ∀ f : Fin m→ℂ, ∀ A : Mat N, EntriesIn (IntermediateField.adjoin K (range f)) A →
        ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N,
          unitaryEvolution H t*A=(C.eval.val*A*(C.eval⁻¹).val)*unitaryEvolution H t →
          (H*A-A*H).rank ≤ 2*(m+C.gateCount*16+1) := by
  filter_upwards [gaussian_all_date_phase_rank,gaussian_path_all_prefixes_maximally_projective] with ω hi hs k
  intro N u H x K m f A hA t ht C hAC
  obtain ⟨b,σ,halg⟩ := hi k t ht
  obtain ⟨_,hH,hE⟩ := AlgebraicTimes.frozen_matrix_entries k ω
  obtain ⟨g,hg⟩ := C.exists_sixteenGenerators_eval_entries (K:=K)
  let s : Fin m ⊕ Fin (C.gateCount*16) → ℂ := Sum.elim f g
  let F := IntermediateField.adjoin K (range s)
  have hgen (i) : s i∈F := IntermediateField.subset_adjoin _ _ (mem_range_self i)
  have ha : IntermediateField.adjoin K (range f) ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    rintro a ⟨i,rfl⟩; exact hgen (.inl i))
  have hc : Algebra.adjoin K (range g) ≤ F.toSubalgebra := Algebra.adjoin_le (by
    rintro a ⟨i,rfl⟩; exact hgen (.inr i))
  have hC : EntriesIn F C.eval.val := fun i j => hc (hg i j)
  have hI : EntriesIn F (C.eval⁻¹).val := by
    have he : C.eval.val⁻¹=(C.eval⁻¹).val := Matrix.inv_eq_left_inv (Unitary.mem_iff.mp C.eval.2).1
    exact he ▸ hC.inv
  have ha' : EntriesIn F A := fun i j => ha (hA i j)
  have hF : Algebra.trdeg K F≤((m+C.gateCount*16:ℕ):Cardinal) := by
    have h := trdeg_intermediateFieldAdjoin_range_le (F:=K) s
    simpa only [Cardinal.mk_fintype,Fintype.card_sum,Fintype.card_fin] using h
  have incl (z : ℂ) (hz : z∈K) : z∈F := F.algebraMap_mem (⟨z,hz⟩:K)
  apply transport_rank (isSelfAdjoint_pathHamiltonian u).isHermitian F
    (fun i j => incl _ (hH i j)) (fun i => incl _ (hE i)) (hs k).injective A _ ha'
    ((hC.mul ha').mul hI) t hAC hF b σ halg.algebraicClosure
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  change 2^N+(m+C.gateCount*16)≤(2^N-2)+1+(m+C.gateCount*16+1)
  omega

/-- A short circuit can reproduce the physical transport of an
algebraically described low-degree observable only if it is conserved. -/
theorem gaussian_transport_low_degree :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H := pathHamiltonian u
      let K := algebraicClosure (sampledField ℚ (fun i => u (pathCoeffEquiv (k+1) i))) ℂ
      ∀ m r : ℕ, ∀ f : Fin m→ℂ, ∀ A∈degreeSpan N r, EntriesIn (IntermediateField.adjoin K (range f)) A →
        ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N, 2*(m+C.gateCount*16+1)<2^(N-(r+1)) →
          unitaryEvolution H t*A=(C.eval.val*A*(C.eval⁻¹).val)*unitaryEvolution H t →
          H*A=A*H := by
  filter_upwards [gaussian_transport_rank] with ω h k
  intro N u H K m r f A hd hA t ht C hsmall hfit
  by_contra hn
  exact hsmall.not_ge ((path_bracket_rank u hd hn).trans (h k m f A hA t ht C hfit))

#print axioms gaussian_transport_low_degree
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
