import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.FirstExcursion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.OrthogonalForecasts.IndependentPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.FrozenChain

/-! # Independent first-return readings at perpendicular disorder angles -/

open Set Real MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
noncomputable section

abbrev Arrays := PathPauliDisorder × PathPauliDisorder

/-- First elapsed return of the same frozen mixed Hamiltonian at both
endpoints of the excursion. -/
def wait (n j s : ℕ) (u : ℝ) (p : Arrays) : ℝ :=
  crossingWait n j s (coefficients n (mixedDisorder u p))

theorem measurable_wait (n j s : ℕ) : Measurable (fun z : ℝ × Arrays => wait n j s z.1 z.2) :=
  (measurable_crossingWait n j s).comp
    ((gaussian_pauli_prefix_coordinates_law n).measurable.comp measurable_mixedDisorder)

def perpendicularPrefixes (n : ℕ) (u : ℝ) (p : Arrays) :=
  (coefficients n (mixedDisorder u p),coefficients n (mixedDisorder (u-π/2) p))

/-- A quarter turn supplies an independent physical prefix at the same
qubit count and with the original Gaussian law. -/
theorem perpendicular_prefix_law (n : ℕ) (u : ℝ) :
    let μ := centredProductGaussian (PrefixIndex n) 1
    MeasurePreserving (perpendicularPrefixes n u) disorderPairs (μ.prod μ) := by
  intro μ
  let num (x : Dephasing.PairedFields.Coeff n) (i : PrefixIndex n) := x (pathCoeffEquiv n i)
  have hn : MeasurePreserving num (Dephasing.PairedFields.fieldLaw n) μ := by
    convert measurePreserving_piCongrLeft (α:=fun _ : PrefixIndex n => ℝ)
      (fun _ => gaussianReal 0 1) (pathCoeffEquiv n).symm using 1
    · funext x i
      obtain ⟨l,rfl⟩ := (pathCoeffEquiv n).symm.surjective i
      simp only [num,MeasurableEquiv.piCongrLeft_apply_apply,Equiv.apply_symm_apply]
    · rfl
  have hsplit := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (PathLabel n)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hrot := Dephasing.PairedFields.observation_law n (Real.cos_sq_add_sin_sq u)
  convert (hn.prod hn).comp (hsplit.comp hrot) using 1
  funext p
  apply Prod.ext
  · change coefficients n (mixedDisorder u p)=_
    rw [coefficients_mixed]
    rfl
  · change coefficients n (mixedDisorder (u-π/2) p)=_
    rw [coefficients_mixed]
    funext i
    change cos (u-π/2)*coefficients n p.1 i+sin (u-π/2)*coefficients n p.2 i=
      sin u*coefficients n p.1 i-cos u*coefficients n p.2 i
    rw [cos_sub_pi_div_two,sin_sub_pi_div_two,neg_mul,sub_eq_add_neg]

/-- The first and second observation may use different crossing and
return budgets. Only the second clock enters the coincidence price. -/
theorem perpendicular_wait_price (n j₁ s₁ j₂ s₂ : ℕ) (u : ℝ) {r : ℝ} (hr : 1≤r) :
    disorderPairs.real {p | closeReadings r (wait n j₁ s₁ u p) (wait n j₂ s₂ (u-π/2) p)} ≤
      1024*sqrt (Fintype.card (ChainLabel (n+2)))*(r^2-1) := by
  let a := crossingWait n j₁ s₁
  let b := crossingWait n j₂ s₂
  let E := {z : (PrefixIndex n→ℝ) × (PrefixIndex n→ℝ) | closeReadings r (a z.1) (b z.2)}
  have hm : MeasurableSet E := measurable_close ((measurable_crossingWait n j₁ s₁).comp measurable_fst)
    ((measurable_crossingWait n j₂ s₂).comp measurable_snd) r
  have h := independent_relative_price n j₂ s₂ a (measurable_crossingWait n j₁ s₁) hr
  change disorderPairs.real (perpendicularPrefixes n u ⁻¹' E)≤_
  rw [(perpendicular_prefix_law n u).measureReal_preimage hm.nullMeasurableSet]
  exact h

#print axioms perpendicular_wait_price
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.OrthogonalForecasts
