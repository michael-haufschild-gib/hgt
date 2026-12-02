import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.PathConjugation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.GaussianAction
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube

/-! # A Gaussian spin rotation joining the laboratory and Pythagorean frames -/

open Matrix MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open Dephasing.GappedSpin.CentralCut.FreeAxis AccuracyScales.TenthPlateau
open private rotation spinor spinor_unitary spinor_conjugates rotation_orthogonal from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.QubitFrame
open private labelMatrix rotateLabels_eq_matrix labelMatrix_orthogonal from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.GaussianAction
noncomputable section

private theorem rotation_coefficients (a b c : ℝ) (i j : Fin 3) : rotation a b c i j =
    match i,j with
    | 0,0 => a^2-b^2+c^2 | 0,1 => -2*b*c | 0,2 => 2*a*b
    | 1,0 => -2*b*c | 1,1 => a^2+b^2-c^2 | 1,2 => 2*a*c
    | 2,0 => -2*a*b | 2,1 => -2*a*c | 2,2 => a^2-b^2-c^2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The normalized spinor has unnormalized coordinates (2,s,s). Its
action on the three real Pauli coefficients has a positive denominator. -/
def axisRotation (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => rotation 2 s s i j/(4+2*s^2)

private theorem axis_frame (s : ℝ) : ∃ F : SpinFrame, F.R=axisRotation s := by
  let w := Real.sqrt (4+2*s^2)
  have hw : 0<w := Real.sqrt_pos.mpr (by positivity)
  have hw₂ : w^2=4+2*s^2 := Real.sq_sqrt (by positivity)
  have hn : (2/w)^2+(s/w)^2+(s/w)^2=1 := by
    simp only [div_pow,←add_div]
    rw [div_eq_one_iff_eq (pow_ne_zero _ hw.ne'),hw₂]
    ring
  let F : SpinFrame := ⟨spinor (2/w) (s/w) (s/w),rotation (2/w) (s/w) (s/w),
    spinor_unitary _ _ _ hn,rotation_orthogonal _ _ _ hn,spinor_conjugates _ _ _⟩
  refine ⟨F,?_⟩
  ext i j
  change rotation (2/w) (s/w) (s/w) i j=rotation 2 s s i j/(4+2*s^2)
  rw [←hw₂]
  fin_cases i <;> fin_cases j <;> simp only [rotation_coefficients] <;> field_simp

theorem axis_rotation_zero : axisRotation 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axisRotation,rotation_coefficients,Matrix.one_apply]

theorem axis_rotation_one : axisRotation 1=pythRotMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axisRotation,rotation_coefficients,pythRotMat]

theorem analytic_axis_rotation (i j : Fin 3) (s : ℝ) : AnalyticAt ℝ (fun t => axisRotation t i j) s := by
  have hd : 4+2*s^2≠0 := (by positivity : (0:ℝ)<4+2*s^2).ne'
  change AnalyticAt ℝ ((fun t : ℝ => rotation 2 t t i j)/(fun t : ℝ => 4+2*t^2)) s
  refine AnalyticAt.div ?_ ?_ hd
  · fin_cases i <;> fin_cases j <;> simp only [rotation_coefficients] <;> fun_prop
  · fun_prop

/-- Each member of the rotating family preserves the original product Gaussian law. -/
theorem rotate_preserving (n : ℕ) (s : ℝ) :
    let μ := Measure.pi fun _ : PathLabel n => gaussianReal 0 1
    MeasurePreserving (rotateLabels (axisRotation s) n) μ μ := by
  obtain ⟨F,hF⟩ := axis_frame s
  let M := labelMatrix F.R n
  have h := labelMatrix_orthogonal F.R F.orthogonal n
  have hm := measurePreserving_pi_gaussian_orthogonal M h (mul_eq_one_comm.mp h)
  simpa only [←hF,funext (rotateLabels_eq_matrix F.R n)] using hm

theorem analytic_rotated_label {n : ℕ} (h : PathLabel n→ℝ) (i : PathLabel n) (s : ℝ) :
    AnalyticAt ℝ (fun t => rotateLabels (axisRotation t) n h i) s := by
  rcases i with ⟨v,a⟩|⟨v,a,b⟩
  · exact Finset.analyticAt_fun_sum _ fun j _ => (analytic_axis_rotation a j s).mul analyticAt_const
  · exact Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun l _ =>
      ((analytic_axis_rotation a j s).mul (analytic_axis_rotation b l s)).mul analyticAt_const

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
