import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.HeightFibers.FlatSection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.HeightFibers.ReducedFibers
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.ContactDivisor.PhysicalGraphFamily

/-! # Exceptional heights for flat contacts of the optimized distance -/

open Set Filter MeasureTheory MvPolynomial Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
open ExactContacts PrecisionReturns PhaseBoundary PhaseBoundary.FiniteCertificates
open SelectedDates.AlgebraicTimes SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- The exceptional set depends on the register, budget, and reference
energy. It works at every date. Outside it a quadratic contact forces a
squarefree phase equation with a stationary zero. -/
theorem stationary_section_outside_finite {F : Type*} [Field F] [Algebra F ℂ] {N : ℕ}
    (H : selfAdjoint (Square (Bits N))) (K : IntermediateField F ℂ)
    (hI : Complex.I∈K) (hH : EntriesIn K H.val) (hE : ∀ j, (H.2.isHermitian.eigenvalues j:ℂ)∈K)
    (hinj : Function.Injective H.2.isHermitian.eigenvalues) (b : Bits N) (s : ℕ) :
    let w := projectiveFrequency H.2.isHermitian.eigenvalues b
    let d := orbitCircuitDistance H s
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ (v B : ℝ), (d v:ℂ)∈K → d v∉bad →
      (∀ᶠ t in 𝓝[<] v, d v<d t) → (∀ᶠ t in 𝓝[<] v, |d t-d v|≤B*|t-v|^2) →
      ∃ q : MvPolynomial {j : Bits N // j≠b} K,
        let g (t : ℝ) := aeval (fun i => energyPhase (w i) t) q
        Squarefree q ∧ g v=0 ∧ deriv g v=0 := by
  classical
  intro w d
  let h (t : ℝ) := d t-1/10
  obtain ⟨T,hT,hcover⟩ := orbit_height_family H K hI hH hE hinj b s
  let bad := ⋃ Q∈T, {c : K | ¬Squarefree (Q.eval (MvPolynomial.C c))}
  have hb : bad.Finite := T.finite_toSet.biUnion fun Q hQ => finite_nonreduced_heights Q (hT Q hQ).1
  let height (c : K) : ℝ := (c:ℂ).re+1/10
  refine ⟨height '' bad,hb.image height,?_⟩
  intro v B hmem hgood hstrict hquad
  let c : K := ⟨((h v:ℝ):ℂ),by
    rw [show ((h v:ℝ):ℂ)=(d v:ℂ)-(1/10:ℂ) by simp [h]]
    exact K.sub_mem hmem (K.div_mem K.one_mem (K.natCast_mem 10))⟩
  have hh : height c=d v := by simp only [height,c,Complex.ofReal_re,h,sub_add_cancel]
  have hreg (Q) (hQ : Q∈T) : Squarefree (Q.eval (MvPolynomial.C c)) := by
    by_contra hn
    exact hgood ⟨c,mem_iUnion.mpr ⟨Q,mem_iUnion.mpr ⟨hQ,hn⟩⟩,hh⟩
  have hc : Continuous h := (orbitCircuitDistance_lipschitz H s).continuous.sub continuous_const
  have hne : ∀ᶠ t in 𝓝[<] v, h t≠0 := by
    by_cases hz : d v=1/10
    · exact hstrict.mono fun t ht => sub_ne_zero.mpr (hz.symm.trans_lt ht).ne'
    · exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne (sub_ne_zero.mpr hz))
  have hfreq : ∃ᶠ t in 𝓝[<] v, ∃ Q∈T, graphReading w h Q t=0 :=
    (hne.mono fun t ht => hcover t ht).frequently
  obtain ⟨Q,hQ,hread⟩ := (Filter.frequently_exists_finset T).mp hfreq
  refine ⟨Q.eval (MvPolynomial.C c),hreg Q hQ,stationary_height_section (B:=B) w hc c rfl ?_ Q hread⟩
  have heq (t : ℝ) : h t-h v=d t-d v := by dsimp only [h]; ring
  simpa only [heq] using hquad

#print axioms stationary_section_outside_finite
end
end GaloisForLFunctions.HTGeometry.SpectralJets.ContactDivisor
