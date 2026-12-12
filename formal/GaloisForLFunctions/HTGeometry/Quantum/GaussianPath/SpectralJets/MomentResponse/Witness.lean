import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Detector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PauliDetector
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IntegralSublevel
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Factorization
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Diagonal

/-! # An integral longitudinal detector on the physical pencil -/

open Matrix MvPolynomial ProbabilityTheory MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open PathMonodromy
variable {n : ℕ}

/-- Numbered onsite longitudinal fields. -/
def axis (n : ℕ) (j : Fin (n+2)) : Coordinates (n+2) := field n (.inl j)

def response (n : ℕ) (x : Coordinates (n+2) → ℝ) :=
  block (spectralEnsembleMatrix (chainPauliFin (n+2)) x) (fun j => chainPauliFin (n+2) (axis n j))

private def test (n : ℕ) := detector (integralGenerators (n+2)) (axis n)

private theorem eval_test (x : Coordinates (n+2) → ℝ) :
    eval₂Hom GaussianInt.toComplex (realEmbed x) (test n) = (response n x).det := by
  rw [test,detector_eval]
  simp only [generators_map]
  rfl

private def onsite (z : Fin (n+2) → ℝ) : PathShell n := WithLp.toLp 2 fun l => match l with
  | .inl (i,a) => if a = 2 then z i else 0
  | .inr _ => 0

private theorem diagonal_value (z : Fin (n+2) → ℝ) :
    spectralEnsembleMatrix (chainPauliFin (n+2)) (onsite z ∘ pathCoeffEquiv n) =
    Matrix.diagonal (fun i => (energy z ((qubitConfigFin (n+2)).symm i):ℂ)) := by
  have hz : ∀ l, ¬IsDiagLabel l → onsite z l = 0 := by
    rintro (⟨i,a⟩|b) h
    · change a ≠ 2 at h
      simp only [onsite,WithLp.ofLp_toLp,if_neg h]
    · rfl
  rw [Function.comp_def,←reindex_pathHamiltonian,pathHamiltonian_eq_diagonal _ hz]
  ext i j
  simp [diagonal_apply,reindex_apply,(qubitConfigFin (n+2)).symm.injective.eq_iff,
    pathDiagEnergy,onsite,energy,spin,zSetSign]

theorem axis_value (j : Fin (n+2)) (i : Fin (2^(n+2))) :
    chainPauliFin (n+2) (axis n j) i i = (spin j ((qubitConfigFin (n+2)).symm i):ℂ) := by
  have he : ((Fintype.equivFin (ChainLabel (n+2))).symm (axis n j)).val = onsiteWord j 2 := by
    simp only [axis,field,pathCoeffEquiv,Equiv.symm_trans_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,pathLabelEquiv_val,axisLabel,pathWord]
  rw [chainPauliFin,he,reindex_apply,submatrix_apply,onsiteWord_two,
    finitePauliMatrix_pauliZSetLabel,if_pos rfl]
  simp only [zSetSign,Finset.prod_singleton,spin]

private theorem response_onsite (z : Fin (n+2) → ℝ) :
    response n (onsite z ∘ pathCoeffEquiv n) = Complex.ofRealHom.mapMatrix (oddBlock z) := by
  ext i j
  rw [response,diagonal_value,block,Matrix.of_apply,diagonal_pow,trace]
  change _ = (moment z (2*i.val+1) j : ℂ)
  rw [moment,Complex.ofReal_sum]
  apply Fintype.sum_equiv (qubitConfigFin (n+2)).symm
  intro k
  rw [diag_apply,diagonal_mul,Pi.pow_apply,axis_value,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]

/-- The witness uses only commuting fields. The determinant is evaluated
on the entire nearest-neighbour pencil, including all transverse couplings. -/
private theorem test_ne (n : ℕ) : map GaussianInt.toComplex (test n) ≠ 0 := by
  obtain ⟨z,hz⟩ := odd_witness (n+2)
  intro h
  have hh := congrArg (eval (realEmbed (onsite z ∘ pathCoeffEquiv n))) h
  rw [eval_map,map_zero] at hh
  have ht := (eval_test (n:=n) (onsite z ∘ pathCoeffEquiv n)).symm.trans hh
  rw [response_onsite,←RingHom.map_det] at ht
  exact hz (Complex.ofReal_injective (show ((oddBlock z).det:ℂ) = ((0:ℝ):ℂ) from ht.trans (by simp)))

theorem response_tail (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1)
      {x | ‖(response n x).det‖ < r^((n+2)^2)} ≤
        ENNReal.ofReal (2*(((n+2)^2:ℕ):ℝ)*r) := by
  refine (measure_mono ?_).trans
    (gaussianInt_sublevel_of_degree_le (test n) ((n+2)^2) (detector_degree ..) (test_ne n) hr hr')
  intro x h
  change ‖eval₂Hom GaussianInt.toComplex (realEmbed x) (test n)‖ < _
  rwa [eval_test]

#print axioms response_tail
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
