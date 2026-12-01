import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.FieldCapture

import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.CrossingOrigin

/-! # One gate-budget test at an exterior-selected date on the original chain -/

open Set Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open PrefixCouplings
noncomputable section

private theorem zero_field_capture (ω : PathPauliDisorder) (k s : ℕ) (ε t : ℝ) :
    HasProjectiveCircuitApproximation (k+3) ε s (unitaryEvolution (boundaryHamiltonian ω k 0) t) ↔
      PrescribedTimes.pathGateDistance (k+1) s
        (fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)) t≤ε := by
  simp only [boundaryHamiltonian,Complex.ofReal_zero,zero_smul,add_zero,
    PrescribedTimes.pathGateDistance,PrescribedTimes.numberedGenerator_shell,hasProjectiveCircuitApproximation_iff_infDist]

private theorem measurable_circuit_snapshot (k s : ℕ) (ε : ℝ)
    {t : PathPauliDisorder → ℝ} (ht : Measurable t) :
    MeasurableSet {ω | HasProjectiveCircuitApproximation (k+3) ε s
      (unitaryEvolution (boundaryHamiltonian ω k 0) (t ω))} := by
  let x (ω : PathPauliDisorder) := fun i => pathPauliDisorderShell ω (k+1) (pathCoeffEquiv (k+1) i)
  have hx : Measurable x := (gaussian_pauli_prefix_coordinates_law (k+1)).measurable
  have hm := (PrescribedTimes.continuous_distance (k+1) s).measurable.comp (hx.prodMk ht)
  have he : {ω | HasProjectiveCircuitApproximation (k+3) ε s (unitaryEvolution (boundaryHamiltonian ω k 0) (t ω))} =
      {ω | PrescribedTimes.pathGateDistance (k+1) s (x ω) (t ω)≤ε} := Set.ext fun ω => zero_field_capture ω k s ε (t ω)
  rw [he]
  exact measurableSet_le hm measurable_const

/-- Integrating conditional tests over the revealed background preserves their
common upper probability. Replacing the hidden coordinate by a fresh Gaussian
has the same law as the original draw. -/
private theorem resampling_upper (i : ℕ × PathPauliDirections) (A : ℕ → Set PathPauliDisorder)
    (hA : ∀ n, MeasurableSet (A n)) (p : ℝ≥0∞)
    (hbound : ∀ᵐ ω ∂pathPauliDisorderLaw, atTop.limsup (fun n => gaussianReal 0 1
      {y | Function.update ω i y ∈ A n}) ≤ p) :
    atTop.limsup (fun n => pathPauliDisorderLaw (A n)) ≤ p := by
  let P := pathPauliDisorderLaw
  let μ := gaussianReal 0 1
  haveI : IsProbabilityMeasure P := by dsimp only [P,pathPauliDisorderLaw]; infer_instance
  let R (u : PathPauliDisorder×ℝ) := Function.update u.1 i u.2
  have hR : MeasurePreserving R (P.prod μ) P := resample_preserving μ i
  let F (n : ℕ) (ω : PathPauliDisorder) := μ (Prod.mk ω ⁻¹' (R ⁻¹' A n))
  have hF (n : ℕ) : Measurable (F n) := measurable_measure_prodMk_left ((hA n).preimage hR.measurable)
  have hP (n : ℕ) : P (A n)=∫⁻ ω, F n ω ∂P := by
    exact (hR.measure_preimage (hA n).nullMeasurableSet).symm.trans (Measure.prod_apply ((hA n).preimage hR.measurable))
  have hlim : ∀ᵐ ω ∂P, atTop.limsup (fun n => F n ω) ≤ p := hbound
  have fatou := limsup_lintegral_le (μ:=P) (fun _ => 1) hF
    (fun n => .of_forall fun ω => (show μ _≤1 from prob_le_one)) (by simp)
  have h := fatou.trans (lintegral_mono_ae hlim)
  simpa only [←hP,lintegral_const,measure_univ,mul_one] using h

/-- A single observation may use every coefficient of the infinite chain
except the terminal longitudinal field. Its time origin and the optimizing circuit
may use the entire draw, including the field. -/
theorem original_circuit_capture (k s : ℕ) {ε η : ℝ} (hε : ε<η)
    (o : PathPauliDisorder → ℝ) (ho : Measurable o) (t : ℕ → PathPauliDisorder → ℝ) (ht : ∀ n, Measurable (t n))
    (hdiv : ∀ᵐ ω ∂pathPauliDisorderLaw, Tendsto (fun n => t n (eraseTerminal k ω)) atTop atTop) :
    atTop.limsup (fun n => pathPauliDisorderLaw {ω | HasProjectiveCircuitApproximation (k+3) ε s
      (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) (o ω+t n (eraseTerminal k ω)))}) ≤
      frameCapacity (k+3) s η := by
  let μ := gaussianReal 0 1
  let i := terminalCoordinate k
  let A (n : ℕ) := {ω | HasProjectiveCircuitApproximation (k+3) ε s
    (unitaryEvolution (boundaryHamiltonian ω k 0) (o ω+t n (eraseTerminal k ω)))}
  have hA (n : ℕ) : MeasurableSet (A n) := measurable_circuit_snapshot k s ε
    (ho.add ((ht n).comp (continuous_eraseTerminal k).measurable))
  have hbound : ∀ᵐ ω ∂pathPauliDisorderLaw, atTop.limsup (fun n => μ {y | Function.update ω i y∈A n})≤
      frameCapacity (k+3) s η := by
    filter_upwards [gaussian_conditional_circuit_capture,hdiv] with ω hw hT
    let offset (y : ℝ) := o (Function.update ω i y)
    have hu : Measurable (fun y : ℝ => Function.update ω i y) :=
      (resample_preserving μ i).measurable.comp (measurable_prodMk_left (x:=ω))
    have hh := hw k μ (gaussianReal_absolutelyContinuous 0 one_ne_zero) offset (ho.comp hu) s ε η hε _ hT
    have he (n : ℕ) : {y | Function.update ω i y∈A n} =
        {y | HasProjectiveCircuitApproximation (k+3) ε s (unitaryEvolution
          (boundaryHamiltonian ω k (y-ω i)) (offset y+t n (eraseTerminal k ω)))} := by
      apply Set.ext
      intro y
      change HasProjectiveCircuitApproximation _ _ _ (unitaryEvolution (boundaryHamiltonian (Function.update ω i y) k 0)
        (offset y+t n (Function.update (Function.update ω i y) i 0))) ↔ _
      simp only [boundary_update,add_zero,Function.update_idem,eraseTerminal,i,mem_setOf_eq]
    simp_rw [he]
    exact hh
  have hl := resampling_upper i A hA _ hbound
  simpa only [A,boundaryHamiltonian,Complex.ofReal_zero,zero_smul,add_zero] using hl

#print axioms original_circuit_capture
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
