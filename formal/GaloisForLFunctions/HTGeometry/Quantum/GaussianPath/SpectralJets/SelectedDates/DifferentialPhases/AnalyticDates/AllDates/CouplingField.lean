import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.JointTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CoefficientTests

/-! # Algebraically independent phases over the actual coupling field -/

open Set Filter MeasureTheory Matrix MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section
variable {n d : ℕ} {P : Fin n → Matrix (Fin (d+2)) (Fin (d+2)) ℂ}

variable (F : Type*) [Field F] [Algebra F ℂ]

private abbrev liftParameters (n : ℕ) : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) ℂ :=
  MvPolynomial.map (algebraMap F ℂ)

private theorem specialize_lift (x : Fin n → ℝ) :
    (couplingEval x).comp (liftParameters F n)=(aeval (R:=F) (fun i => (x i:ℂ))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [couplingEval,liftParameters]
  · intro j
    simp [couplingEval,liftParameters]

/-- After drawing the coupling vector, every nonzero date retains
at least D−2 independent relative phases over its coupling field. -/
theorem ae_all_date_phases [Countable F] (hd : 0<d) (hP : ∀ i, (P i).IsHermitian)
    (hs : SpectrumEscapesRealRelations (range (spectralEnsembleMatrix P))) :
    ∀ᵐ x ∂volume, x∈simpleEnsembleLocus hP → ∀ t : ℝ, t≠0 →
      ∃ σ : Fin d → Fin (d+1), AlgebraicIndependent (sampledField F x)
        (relativeReading hP x t ∘ σ) := by
  classical
  let S := Fin d → Fin (d+1)
  let A := MvPolynomial (Fin d) (MvPolynomial (Fin n) F)
  letI : Countable (MvPolynomial (Fin n) F) := AddMonoidAlgebra.coeff_injective.countable
  letI : Countable A := AddMonoidAlgebra.coeff_injective.countable
  have hall (a : S → A) := ae_avoid_joint_tests hd hP hs (fun σ => (a σ).map (liftParameters F n))
  filter_upwards [ae_all_iff.mpr hall] with x hx hsimple t ht
  by_contra! hfail
  let φ := (aeval (R:=F) (fun i => (x i:ℂ))).toRingHom
  have obs (σ : S) : ∃ q : A, q.map φ≠0 ∧
      q.eval₂ φ (relativeReading hP x t ∘ σ)=0 := by
    by_contra! h
    exact hfail σ (independent_of_sampled_tests F x _ (fun q hq => h q hq))
  choose q hq hz using obs
  have hcoeff (σ : S) : ((q σ).map (liftParameters F n)).map (couplingEval x)≠0 := by
    rw [MvPolynomial.map_map,specialize_lift]
    exact hq σ
  obtain ⟨σ,hne⟩ := hx q hsimple hcoeff t ht
  apply hne
  change ((q σ).map (liftParameters F n)).eval₂ (couplingEval x) _=0
  rw [MvPolynomial.eval₂_map,specialize_lift]
  exact hz σ

#print axioms ae_all_date_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates
