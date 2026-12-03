import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.GraphSpecialization
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.HeightFamily
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.SpectralCoordinates.Entries.RelativeCharacters

/-! # A nonzero threshold specialization at an actual tied circuit return -/

open Set Filter MeasureTheory MvPolynomial Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts PrecisionReturns PhaseBoundary PhaseBoundary.FiniteCertificates
open PhaseBoundary.FiniteCertificates.SpectralCoordinates
open SelectedDates.AlgebraicTimes SelectedDates.DifferentialPhases.AnalyticDates
open private continuous_entryEval from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.MatrixLevels
noncomputable section

private theorem factor_tests {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    (P : A) (hP : P≠0) : ∃ B : Finset A, (∀ r∈B, Irreducible r ∧ r∣P) ∧
      ∀ φ : A →+* ℂ, φ P=0 → ∃ r∈B, φ r=0 := by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hP rfl).elim
  | unit a ha => exact ⟨∅,by simp,fun φ h => ((ha.map φ).ne_zero h).elim⟩
  | mul a i hna hi ih =>
    obtain ⟨B,hB,hroot⟩ := ih hna
    refine ⟨insert i B,?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact ⟨hi,⟨a,rfl⟩⟩
      · exact ⟨(hB r h).1,(hB r h).2.trans ⟨i,mul_comm _ _⟩⟩
    · intro φ hz
      rcases mul_eq_zero.mp ((map_mul φ i a).symm.trans hz) with h | h
      · exact ⟨i,Finset.mem_insert_self ..,h⟩
      · obtain ⟨r,hr,hz'⟩ := hroot φ h
        exact ⟨r,Finset.mem_insert_of_mem hr,hz'⟩

/-- At a fixed budget and reference energy, finitely many equations cover
every optimized distance away from one tenth. No threshold specialization
vanishes identically on the orbit. -/
theorem orbit_height_family {F : Type*} [Field F] [Algebra F ℂ] {N : ℕ}
    (H : selfAdjoint (Square (Bits N))) (K : IntermediateField F ℂ)
    (hI : Complex.I∈K) (hH : EntriesIn K H.val) (hE : ∀ j, (H.2.isHermitian.eigenvalues j:ℂ)∈K)
    (hinj : Function.Injective H.2.isHermitian.eigenvalues) (b : Bits N) (s : ℕ) :
    let w := projectiveFrequency H.2.isHermitian.eigenvalues b
    let h (t : ℝ) := orbitCircuitDistance H s t - 1/10
    ∃ T : Finset (Polynomial (MvPolynomial {j : Bits N // j≠b} K)),
      (∀ Q∈T, Irreducible Q ∧ ∃ u, aeval (fun i => energyPhase (w i) u) (Q.coeff 0)≠0) ∧
      ∀ t, h t≠0 → ∃ Q∈T, graphReading w h Q t=0 := by
  classical
  intro w h
  let E := H.2.isHermitian.eigenvalues
  let z (t : ℝ) (i : {j : Bits N // j≠b}) := energyPhase (w i) t
  let d := 2^N-1
  let e₀ : Bits N ≃ Fin (d+1) := (Fintype.equivFin _).trans (finCongr (by
    have hn := Nat.two_pow_pos N
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; dsimp only [d]; omega))
  let e := (Equiv.swap b (e₀.symm 0)).trans e₀
  have he : e.symm 0=b := by simp [e]
  let κ := Rat.castHom ℝ
  let U := relativeOrbit e H
  let φ : EntryPolynomial N ℚ →+* (ℝ → ℝ) := RingHom.pi fun t => entryEval κ (U t)
  let ρ (t : ℝ) : φ.range →+* ℝ := (Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp φ.range.subtype
  have hrep (p : EntryPolynomial N ℚ) (t : ℝ) : ρ t (φ.rangeRestrict p)=entryEval κ (U t) p := rfl
  have hc (a : φ.range) : Continuous (fun t => ρ t a) := by
    obtain ⟨p,hp⟩ := a.property
    change Continuous (fun t => a.val t)
    rw [←hp]
    exact continuous_entryEval κ (continuous_relativeOrbit e H) p
  have hm : MatrixRep ρ U := by
    intro i j
    exact ⟨⟨φ.rangeRestrict (MvPolynomial.X (i,j,false)),fun t => (hrep _ t).trans (MvPolynomial.eval₂Hom_X' ..)⟩,
      ⟨φ.rangeRestrict (MvPolynomial.X (i,j,true)),fun t => (hrep _ t).trans (MvPolynomial.eval₂Hom_X' ..)⟩⟩
  have hκ (r : ℚ) : ((κ r:ℝ):ℂ)∈K := by simp [κ]
  have hrat (a : φ.range) : (fun t => (ρ t a:ℂ)) ∈ phaseFunctionRing K z := by
    obtain ⟨p,hp⟩ := a.property
    have hmem := relative_polynomial_mem κ e H K hκ hI hH hE hinj p
    dsimp only at hmem
    rw [he] at hmem
    have hphase (t : ℝ) (i : {j : Bits N // j≠b}) :
        anchorPhase E i.val t / anchorPhase E b t = z t i := by
      rw [anchorPhase,anchorPhase,←Complex.exp_sub]
      dsimp [z,w,energyPhase,projectiveFrequency,E]
      congr 1
      push_cast
      ring
    change (fun t => (entryEval κ (U t) p:ℂ)) ∈
      phaseFunctionRing K (fun t (i : {j : Bits N // j≠b}) => anchorPhase E i.val t/anchorPhase E b t) at hmem
    rw [show (fun t (i : {j : Bits N // j≠b}) => anchorPhase E i.val t/anchorPhase E b t)=z
      from funext fun t => funext (hphase t)] at hmem
    change (fun t => (a.val t:ℂ)) ∈ _
    rw [←hp]
    exact hmem
  have faithful (a : φ.range) (ha : a≠0) : ∃ t, ρ t a≠0 := by
    by_contra! hh
    exact ha (Subtype.ext (funext hh))
  let a := φ.rangeRestrict (MvPolynomial.C (1/10:ℚ))
  have ha (t : ℝ) : ρ t a=1/10 := by
    rw [show ρ t a=κ (1/10) from (hrep _ t).trans (MvPolynomial.eval₂Hom_C ..)]
    norm_num [κ]
  obtain ⟨T,hT,hroot⟩ := distance_graph_family ρ hc U hm s
  have hroots (t : ℝ) : ∃ P∈T,P.eval₂ (ρ t) (orbitCircuitDistance H s t)=0 := by
    simpa only [U,infDist_relativeOrbit] using hroot t
  let c : K := ⟨(κ (1/10):ℂ),hκ (1/10)⟩
  obtain ⟨S,hS,hcover⟩ := reduced_height_family K z ρ hrat faithful a c (1/10) ha
    (by norm_num [c,κ]) (orbitCircuitDistance H s) T hT hroots
  have hn (q : S) : q.val≠0 := by
    obtain ⟨t,ht⟩ := hS q.val q.property
    intro heq
    exact ht (by rw [heq,Polynomial.coeff_zero,map_zero])
  choose B hB hrootB using fun q : S => factor_tests q.val (hn q)
  refine ⟨Finset.univ.biUnion B,?_,?_⟩
  · intro R hR
    obtain ⟨q,_,hr⟩ := Finset.mem_biUnion.mp hR
    obtain ⟨u,hu⟩ := hS q.val q.property
    obtain ⟨A,hA⟩ := (hB q R hr).2
    refine ⟨(hB q R hr).1,u,fun hzero => hu ?_⟩
    rw [hA,Polynomial.mul_coeff_zero,map_mul,hzero,zero_mul]
  · intro t ht
    obtain ⟨q,hq,hzero⟩ := hcover t (sub_ne_zero.mp ht)
    let φ : Polynomial (MvPolynomial {j : Bits N // j≠b} K) →+* ℂ :=
      Polynomial.eval₂RingHom (aeval (z t)).toRingHom (h t:ℂ)
    obtain ⟨R,hR,hr⟩ := hrootB ⟨q,hq⟩ φ hzero
    exact ⟨R,Finset.mem_biUnion.mpr ⟨⟨q,hq⟩,Finset.mem_univ _,hR⟩,hr⟩

/-- At a tied first return one member of the finite graph family has a
nonzero threshold specialization containing the square of the contact
factor. The family also represents the distance away from the return. -/
theorem gaussian_tied_return_repeated_factor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let N := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let x := fun j => u (pathCoeffEquiv (k+1) j)
      let H := PhaseBoundary.FiniteCertificates.BudgetComparisons.generator u
      let F := algebraicClosure (sampledField ℚ x) ℂ
      let E := H.2.isHermitian.eigenvalues
      let P := nearHilbertContinuousCircuitBudget N
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ s≤P, let v := firstVisit H σ s (1/10)
          let S := s+(N-1)
          let h (t : ℝ) := orbitCircuitDistance H S t-1/10
          ∃ b : Bits N, let J := {i : Bits N // i≠b}
            let w := projectiveFrequency E b
            ∃ T : Finset (Polynomial (MvPolynomial J F)),
              (∀ Q∈T, Irreducible Q ∧ ∃ t, aeval (fun i => energyPhase (w i) t) (Q.coeff 0)≠0) ∧
              (∀ t, h t≠0 → ∃ Q∈T, graphReading w h Q t=0) ∧
              (firstVisit H σ S (1/10)<v ∨ ∃ (p : MvPolynomial J F) (Q : Polynomial (MvPolynomial J F)),
                Irreducible p ∧ aeval (fun i => energyPhase (w i) v) p=0 ∧
                Q∈T ∧ (∃ᶠ t in 𝓝[<] v, graphReading w h Q t=0) ∧ p^2 ∣ Q.coeff 0) := by
  filter_upwards [gaussian_sweep_graph_specializations,gaussian_path_all_prefixes_maximally_projective] with ω hω hm
  filter_upwards [hω] with k hk
  intro N u x H F E P
  obtain ⟨σ,hσ,hcross,hpre,hvis⟩ := hk
  obtain ⟨hI,hM,hE⟩ := frozen_matrix_entries k ω
  refine ⟨σ,hσ,hcross,hpre,?_⟩
  intro s hs v S h
  obtain ⟨b,p,hp,hzero,halt⟩ := hvis s hs
  let w := projectiveFrequency E b
  obtain ⟨T,hT,hcover⟩ := orbit_height_family H F hI hM hE (hm k).injective b S
  refine ⟨b,T,hT,hcover,?_⟩
  by_cases hearly : firstVisit H σ S (1/10)<v
  · exact Or.inl hearly
  right
  have he : (0:ℝ)<1/10 := by norm_num
  have hfit := (firstVisit_isLeast H σ s he).1
  have hv : σ<v := by
    refine lt_of_le_of_ne hfit.1 ?_
    intro hh
    obtain ⟨z,hz,C,hC,happrox⟩ := hfit.2
    have hdist : orbitCircuitDistance H P v≤1/10 :=
      (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans hs,happrox⟩
    rw [←hh,hcross] at hdist
    norm_num at hdist
  have hne : ∀ᶠ t in 𝓝[<] v, h t≠0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hv)] with t ht hσt heq
    exact hearly (((firstVisit_isLeast H σ S he).2 ⟨hσt.le,
      (hasProjectiveCircuitApproximation_iff_infDist ..).mpr (sub_eq_zero.mp heq).le⟩).trans_lt ht)
  have hfreq : ∃ᶠ t in 𝓝[<] v, ∃ Q∈T, graphReading w h Q t=0 :=
    (hne.mono fun t ht => hcover t ht).frequently
  obtain ⟨Q,hQ,hinc⟩ := (Filter.frequently_exists_finset T).mp hfreq
  exact ⟨p,Q,hp,hzero,hQ,hinc,halt.resolve_left hearly Q hinc⟩

#print axioms gaussian_tied_return_repeated_factor
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
