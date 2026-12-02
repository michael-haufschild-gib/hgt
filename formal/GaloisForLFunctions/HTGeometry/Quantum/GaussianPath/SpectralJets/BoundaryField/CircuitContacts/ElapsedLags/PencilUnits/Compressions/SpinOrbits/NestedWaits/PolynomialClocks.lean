import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.NestedWaits.OriginalWaits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.JointActions
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.Roots

/-! # Each new scalar wait escapes every polynomial in the smaller-prefix waits -/

open Set Filter MeasureTheory Polynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open NestedPrefixes NestedPrefixes.SingleObservation PrescribedTimes.ShortWindows
noncomputable section

/-- Evaluate coefficients on all the smaller distinguished waits of this draw. -/
def earlierWaitEval (k : ℕ) (ω : PathPauliDisorder) : MvPolynomial (Fin k) ℚ →+* ℝ :=
  (MvPolynomial.eval (fun i : Fin k => scalarWait i.val ω)).comp (MvPolynomial.map (Rat.castHom ℝ))

private theorem measurable_earlier (k : ℕ) (p : MvPolynomial (Fin k) ℚ) :
    Measurable fun ω => earlierWaitEval k ω p :=
  (MvPolynomial.continuous_eval (MvPolynomial.map (Rat.castHom ℝ) p)).measurable.comp
    (measurable_pi_lambda _ fun i => measurable_scalarWait i.val)

private theorem earlier_erase (k : ℕ) (ω : PathPauliDisorder) :
    earlierWaitEval k (eraseTerminal k ω)=earlierWaitEval k ω := by
  have he (i : Fin k) : prefixPoint i.val (eraseTerminal k ω)=prefixPoint i.val ω := by
    funext l
    change pathPauliDisorderShell (eraseTerminal k ω) (i.val+1) _=pathPauliDisorderShell ω (i.val+1) _
    rw [shell_before i.isLt]
  have hw (i : Fin k) : scalarWait i.val (eraseTerminal k ω)=scalarWait i.val ω := by
    unfold scalarWait prefixDip prefixCrossing
    rw [he]
  unfold earlierWaitEval
  rw [funext hw]

/-- Eventually no nonzero specialized polynomial in the new wait can
vanish. Its coefficients may be arbitrary rational polynomials in all
the earlier waits, including ones that already satisfy relations. -/
theorem gaussian_nested_scalar_waits :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop, let k := j+1
      ∀ p : Polynomial (MvPolynomial (Fin k) ℚ), p.map (earlierWaitEval k ω)≠0 →
        (p.map (earlierWaitEval k ω)).eval (scalarWait k ω)≠0 := by
  classical
  letI (k : ℕ) : Countable (MvPolynomial (Fin k) ℚ) := AddMonoidAlgebra.coeff_injective.countable
  letI (k : ℕ) : Countable (Polynomial (MvPolynomial (Fin k) ℚ)) :=
    (AddMonoidAlgebra.coeff_injective.comp (Polynomial.toFinsuppIso (MvPolynomial (Fin k) ℚ)).injective).countable
  let B (k : ℕ) (p : Polynomial (MvPolynomial (Fin k) ℚ)) (n : ℕ) : Set (PathPauliDisorder×ℝ) :=
    {w | earlierWaitEval k w.1 (p.coeff n)≠0 ∧ (p.map (earlierWaitEval k w.1)).eval w.2=0}
  let S (k : ℕ) := ⋃ p, ⋃ n, B k p n
  have hm (k : ℕ) : MeasurableSet (S k) := by
    apply MeasurableSet.iUnion
    intro p
    apply MeasurableSet.iUnion
    intro n
    have ht : Measurable (fun w : PathPauliDisorder×ℝ => (p.map (earlierWaitEval k w.1)).eval w.2) := by
      simp only [Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum]
      exact Finset.measurable_fun_sum _ fun j _ =>
        ((measurable_earlier k _).comp measurable_fst).mul (measurable_snd.pow_const j)
    exact ((measurableSet_singleton (0:ℝ)).preimage ((measurable_earlier k _).comp measurable_fst)).compl.inter
      ((measurableSet_singleton (0:ℝ)).preimage ht)
  have hn (k : ℕ) (ω : PathPauliDisorder) : volume (Prod.mk ω ⁻¹' S k)=0 := by
    simp only [S,preimage_iUnion]
    apply measure_iUnion_null
    intro p
    apply measure_iUnion_null
    intro n
    by_cases h : earlierWaitEval k ω (p.coeff n)=0
    · simp [B,h]
    · have hp : p.map (earlierWaitEval k ω)≠0 := fun hz => h (by
        simpa only [Polynomial.coeff_map,Polynomial.coeff_zero] using congrArg (fun q : Polynomial ℝ => q.coeff n) hz)
      exact measure_mono_null (fun _ hy => hy.2) ((Polynomial.finite_setOf_isRoot hp).countable.measure_zero volume)
  filter_upwards [gaussian_scalar_wait_avoids_forecasts S hm hn] with ω hw
  filter_upwards [hw] with j hj
  intro k p hp hroot
  obtain ⟨n,hn⟩ : ∃ n, (p.map (earlierWaitEval k ω)).coeff n≠0 := by
    by_contra! h
    exact hp (Polynomial.ext fun n => (h n).trans (Polynomial.coeff_zero n).symm)
  apply hj
  refine mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨n,?_⟩⟩
  change earlierWaitEval k (eraseTerminal k ω) (p.coeff n)≠0 ∧
    (p.map (earlierWaitEval k (eraseTerminal k ω))).eval (scalarWait k ω)=0
  rw [earlier_erase]
  exact ⟨by simpa only [Polynomial.coeff_map] using hn,hroot⟩

#print axioms gaussian_nested_scalar_waits
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
