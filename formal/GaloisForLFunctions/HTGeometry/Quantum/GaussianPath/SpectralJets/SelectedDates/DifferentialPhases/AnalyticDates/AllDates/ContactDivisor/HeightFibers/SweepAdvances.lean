import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.HeightFibers.FlatLevels
import GaloisForLFunctions.HTGeometry.PrescribedModulusPhases
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.MultiplexedPhases.Eigenlines

/-! # Finite exceptional first-return errors on the whole frozen orbit -/

open Set Filter MeasureTheory MvPolynomial Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts PrecisionReturns PhaseBoundary PhaseBoundary.FiniteCertificates
open SelectedDates.AlgebraicTimes SelectedDates.DifferentialPhases.AnalyticDates
open private simple_of_rank from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.PhysicalContacts
noncomputable section

/-- At phase rank at least card(I)−2, stationary equations in every
reference chart cannot all be squarefree. -/
private theorem no_stationary_charts {I F : Type*} [Fintype I] [DecidableEq I]
    [Field F] [Algebra F ℂ] {n : ℕ} (E : I→ℝ) (hE : ∀ i, (E i:ℂ)∈algebraicClosure F ℂ)
    (hm : MaximallyProjectiveEnergy E) (v : ℝ) (hc : Fintype.card I=n+2)
    (hr : ∃ (b : I) (f : Fin n→I), AlgebraicIndependent F (fun j => anchorPhase E (f j) v/anchorPhase E b v)) :
    ¬∀ b : I, ∃ q : MvPolynomial {i : I // i≠b} (algebraicClosure F ℂ),
      let g (t : ℝ) := aeval (fun i => energyPhase (projectiveFrequency E b i) t) q
      Squarefree q ∧ g v=0 ∧ deriv g v=0 := by
  intro hall
  obtain ⟨b,f,hi⟩ := hr
  have hs : SimpleContact (algebraicClosure F ℂ) E v := by
    apply simple_of_rank E hE hm v b f hc hi
    intro hind
    obtain ⟨q,hsq,hz,_⟩ := hall b
    have he (i : {j : I // j≠b}) : anchorPhase E i.val v/anchorPhase E b v =
        energyPhase (projectiveFrequency E b i) v := by
      rw [anchorPhase,anchorPhase,←Complex.exp_sub]
      dsimp [energyPhase,projectiveFrequency]
      congr 1
      push_cast
      ring
    have hi' := hind.algebraicClosure
    simp only [he] at hi'
    exact hsq.ne_zero (hi'.eq_zero_of_aeval_eq_zero q hz)
  obtain ⟨b',p,hp,_,_,htest,_⟩ := hs
  obtain ⟨q,hsq,hz,hd⟩ := hall b'
  exact hp.not_isUnit (hsq p (by simpa only [pow_two] using (htest q).2.mp ⟨hz,hd⟩))

/-- A tied first visit forces quadratic incoming contact for the larger
budget throughout a left neighborhood. -/
private theorem tied_contact {n : ℕ} (x : PathShell n) (s : ℕ) {a e : ℝ} (he : 0<e) :
    let H := BudgetComparisons.generator x
    let S := s+(n+1)
    let v := firstVisit H a s e
    e<orbitCircuitDistance H s a → ¬firstVisit H a S e<v →
    a<v ∧ orbitCircuitDistance H S v=e ∧
      (∀ᶠ t in 𝓝[<] v, e<orbitCircuitDistance H S t) ∧
      ∀ᶠ t in 𝓝[<] v, |orbitCircuitDistance H S t-e|≤(84*‖x‖^2)*|t-v|^2 := by
  intro H S v hout hn
  obtain ⟨hav,hsv,_⟩ := firstVisit_left_contact H s a he hout
  have hfit := (firstVisit_isLeast H a s he).1
  have hv : firstVisit H a S e=v := by
    apply le_antisymm _ (le_of_not_gt hn)
    obtain ⟨z,hz,C,hC,h⟩ := hfit.2
    exact (firstVisit_isLeast H a S he).2 ⟨hfit.1,z,hz,C,hC.trans (Nat.le_add_right ..),h⟩
  have hS : e<orbitCircuitDistance H S a := by
    by_contra! h
    exact hn (((firstVisit_isLeast H a S he).2
      ⟨le_rfl,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr h⟩).trans_lt hav)
  obtain ⟨_,hd,hpre⟩ := firstVisit_left_contact H S a he hS
  rw [hv] at hd hpre
  have hh : ∀ᶠ t in 𝓝[<] v, e<orbitCircuitDistance H S t := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hav)] with t ht ha
    exact hpre t ⟨ha,ht⟩
  refine ⟨hav,hd,hh,?_⟩
  filter_upwards [hh] with t ht
  rw [abs_of_pos (sub_pos.mpr ht)]
  apply sub_le_iff_le_add'.mpr
  exact (BudgetComparisons.bond_increment x s t v).trans (add_le_add hsv.le le_rfl)

/-- For all errors algebraic over the sampled couplings and a prescribed
countable field, one finite exceptional set suffices for every circuit
budget and every outside origin on the prefix. -/
theorem gaussian_sweep_advances_over (G : IntermediateField ℚ ℂ) [Countable G] :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H := BudgetComparisons.generator u
      let x := fun i => u (pathCoeffEquiv (k+1) i)
      ∃ bad : Set ℝ, bad.Finite ∧ ∀ e>(0:ℝ), IsAlgebraic (sampledField G x) (e:ℂ) →
        e∉bad → ∀ s : ℕ, ∀ a≥0,
        e<orbitCircuitDistance H s a →
        firstVisit H a (s+(N-1)) e < firstVisit H a s e := by
  classical
  filter_upwards [gaussian_all_date_phase_rank_over G,gaussian_path_all_prefixes_maximally_projective]
    with ω hr hm k
  intro N u H x
  let P := 35*(2^N)^2
  let F := sampledField G x
  let K := algebraicClosure F ℂ
  let E := H.2.isHermitian.eigenvalues
  have hle : sampledField ℚ x ≤ F.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin G _)
  have lift {z : ℂ} (hz : z∈algebraicClosure (sampledField ℚ x) ℂ) : z∈K := by
    apply mem_algebraicClosure_iff.mpr
    exact IsAlgebraic.tower_top_of_subalgebra_le
      (show (sampledField ℚ x).toSubalgebra≤(F.restrictScalars ℚ).toSubalgebra from hle)
      (mem_algebraicClosure_iff.mp hz)
  obtain ⟨hi,hmat,heig⟩ := frozen_matrix_entries k ω
  have hI := lift hi
  have hM : EntriesIn K H.val := fun i j => lift (hmat i j)
  have hE (j) : (E j:ℂ)∈K := lift (heig j)
  have hcard : Fintype.card (Bits N)=(2^N-2)+2 := by
    have h : 2≤2^N := (by decide : 2≤2^3).trans
      (Nat.pow_le_pow_right (by decide) (show 3≤N by dsimp [N]; omega))
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    omega
  choose bad hfin hreg using fun (s : Fin (P+1)) (b : Bits N) =>
    stationary_section_outside_finite H K hI hM hE (hm k).injective b (s.val+(N-1))
  refine ⟨⋃ s, ⋃ b, bad s b,finite_iUnion (fun s => finite_iUnion (hfin s)),?_⟩
  intro e he halg hgood s a ha hout
  have hs : s≤P := by
    by_contra! h
    obtain ⟨z,hz,C,hC,hfit⟩ := (DiagonalSynthesis.MultiplexedPhases.quadratic_evolution_gate_cap
      (show 2≤N by dsimp [N]; omega) H a).approx he.le
    exact hout.not_ge ((hasProjectiveCircuitApproximation_iff_infDist ..).mp
      ⟨z,hz,C,hC.trans h.le,hfit⟩)
  let i : Fin (P+1) := ⟨s,Nat.lt_succ_of_le hs⟩
  let v := firstVisit H a s e
  have heK : (e:ℂ)∈K := mem_algebraicClosure_iff.mpr halg
  by_contra hn
  obtain ⟨hav,hd,habove,hquad⟩ := tied_contact u s he hout hn
  apply no_stationary_charts E hE (hm k) v hcard (hr k v (ha.trans_lt hav).ne')
  intro b
  have hb : e∉bad i b := fun h => hgood (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,h⟩⟩)
  have hlevel : orbitCircuitDistance H (i.val+(N-1)) v=e := hd
  apply hreg i b v (84*‖u‖^2)
  · rwa [hlevel]
  · rwa [hlevel]
  · rwa [hlevel]
  · rwa [hlevel]

/-- Fix a countable collection of laboratory errors before sampling. Almost
surely on every prefix, adding one bond sweep advances every first visit
at all but finitely many of these errors, uniformly over budgets and origins. -/
theorem gaussian_sweep_advances_outside_finite (A : Set ℝ) (hA : A.Countable) :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H := BudgetComparisons.generator u
      ∃ bad : Set ℝ, bad.Finite ∧ ∀ e∈A, 0<e → e∉bad → ∀ s : ℕ, ∀ a≥0,
        e<orbitCircuitDistance H s a → firstVisit H a (s+(N-1)) e < firstVisit H a s e := by
  let G := IntermediateField.adjoin ℚ (Complex.ofReal '' A)
  letI : Countable G := (countable_intermediateFieldAdjoin (hA.image _)).to_subtype
  filter_upwards [gaussian_sweep_advances_over G] with ω hω k
  intro N u H
  let x := fun i => u (pathCoeffEquiv (k+1) i)
  let F := sampledField G x
  obtain ⟨bad,hfin,hreg⟩ := hω k
  refine ⟨bad,hfin,?_⟩
  intro e heA he
  have heG : (e:ℂ)∈G := IntermediateField.subset_adjoin ℚ _ ⟨e,heA,rfl⟩
  have heF : (e:ℂ)∈F := F.algebraMap_mem (⟨_,heG⟩ : G)
  exact hreg e he (mem_algebraicClosure_iff.mp ((algebraicClosure F ℂ).algebraMap_mem (⟨_,heF⟩ : F)))

#print axioms gaussian_sweep_advances_over
#print axioms gaussian_sweep_advances_outside_finite
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
