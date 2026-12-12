import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Detector

/-! # The differential of a vector of ordered energy readings -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets

variable {n D r : ℕ} {P : Fin n → Box D} (hP : ∀ i, (P i).IsHermitian)

def readings (c : Fin r → Fin D → ℝ) (x : Fin n → ℝ) (i : Fin r) : ℝ :=
  ∑ j, sortedEnsembleSpectrum hP x j * c i j

theorem continuous_readings (c : Fin r → Fin D → ℝ) : Continuous (readings hP c) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp (continuous_sortedEnsembleSpectrum hP)).mul continuous_const)

private def unitDir (i : Fin n) (j : Fin n) : ℝ := if j=i then 1 else 0

/-- Insert an increment vector in the specified directions. -/
def directions (a : Fin r → Fin n) : (Fin r → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => ∑ i, v i • unitDir (a i)
    map_add' := fun v w => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun z v => by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,
      smul_eq_mul] }

private theorem line_deriv (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (realLine x i) (unitDir i) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j=i
  · simpa only [realLine,unitDir,if_pos h] using (hasDerivAt_id' (0:ℝ)).const_add (x j)
  simpa only [realLine,unitDir,if_neg h] using hasDerivAt_const (0:ℝ) (x j + 0)

private theorem level_deriv {x : Fin n → ℝ} (hx : x ∈ simpleEnsembleLocus hP)
    (i : Fin n) (j : Fin D) :
    HasDerivAt (fun t => sortedEnsembleSpectrum hP (realLine x i t) j)
      (realMixed [i] (fun y => sortedEnsembleSpectrum hP y j) x) 0 := by
  have h := (analyticAt_sortedEnsembleSpectrum hP hx j).hasStrictFDerivAt.hasFDerivAt
  have hd := h.comp_hasDerivAt_of_eq 0 (line_deriv x i) (by ext; simp [realLine])
  exact hd.differentiableAt.hasDerivAt

private theorem derivative_column {x : Fin n → ℝ} (hx : x ∈ simpleEnsembleLocus hP)
    (c : Fin r → Fin D → ℝ) {A : (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hA : HasStrictFDerivAt (readings hP c) A x) (i : Fin n) :
    A (unitDir i) = fun l => ∑ j, realMixed [i] (fun y => sortedEnsembleSpectrum hP y j) x * c l j := by
  have h := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv x i) (by ext; simp [realLine])
  apply h.unique
  apply hasDerivAt_pi.mpr
  intro l
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j t => sortedEnsembleSpectrum hP (realLine x i t) j * c l j)
    (A' := fun j => realMixed [i] (fun y => sortedEnsembleSpectrum hP y j) x * c l j)
    (fun j _ => (level_deriv hP hx i j).mul_const (c l j))

theorem submersion_readings {x : Fin n → ℝ} (hx : x ∈ simpleEnsembleLocus hP)
    (a : Fin r → Fin n) (c : Fin r → Fin D → ℝ)
    (hm : (pairing (response hP x (fun i => [a i])) c 1).det ≠ 0) :
    ∃ A, HasStrictFDerivAt (readings hP c) A x ∧ Function.Injective (A.comp (directions a)) := by
  have ha : AnalyticAt ℝ (readings hP c) x := by
    apply AnalyticAt.pi
    intro i
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_sortedEnsembleSpectrum hP hx j).mul analyticAt_const
  let A := fderiv ℝ (readings hP c) x
  let M := pairing (response hP x (fun i => [a i])) c 1
  refine ⟨A,ha.hasStrictFDerivAt,?_⟩
  have he : ⇑(A.comp (directions a)) = fun v => v ᵥ* M := by
    funext v l
    change A (∑ i, v i • unitDir (a i)) l = _
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    change (∑ i, v i * A (unitDir (a i)) l) = ∑ i, v i * M i l
    apply Finset.sum_congr rfl
    intro i _
    rw [derivative_column hP hx c ha.hasStrictFDerivAt (a i)]
    rfl
  rw [he]
  exact Matrix.vecMul_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr hm))

#print axioms submersion_readings
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
