import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.SpinPath
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.PhysicalWitness
import GaloisForLFunctions.HTGeometry.AnalyticNullPreimage
import GaloisForLFunctions.HTGeometry.FiniteSpecialUnitaryExponentialAnalytic
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.EntryWindows.GapDeterminant

/-! # Null orientation sets for every prescribed nonzero compressed gap -/

open Matrix MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open EntryWindows Dephasing.GappedSpin.CentralCut.FreeAxis AccuracyScales.TenthPlateau
open private prodPyth_conj_pathHamiltonian from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.HiddenRotatedIsingTube
noncomputable section

/-- Characteristic determinant of the within-sector gap operator. -/
def spinGapDet {k : ℕ} (h : PathLabel (k+1)→ℝ) (b : Bool) (g : ℝ) : ℂ :=
  (Matrix.scalar _ (g:ℂ) - gapOperator (spinCompression (k+2) b (pathHamiltonian (WithLp.toLp 2 h)))).det

private theorem det_reads_gap {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    (hM : M.IsHermitian) (g : ℝ) :
    (Matrix.scalar _ (g:ℂ)-gapOperator M).det=0 ↔ ∃ i j, g=hM.eigenvalues i-hM.eigenvalues j := by
  rw [gap_determinant M hM,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨i,j⟩,_,hp⟩
    exact ⟨i,j,Complex.ofReal_injective (by rw [Complex.ofReal_sub]; exact sub_eq_zero.mp hp)⟩
  · rintro ⟨i,j,hg⟩
    exact ⟨(i,j),Finset.mem_univ _,by rw [hg,Complex.ofReal_sub,sub_self]⟩

private theorem rotate_zero {n : ℕ} (h : PathLabel n→ℝ) : rotateLabels (axisRotation 0) n h=h := by
  rw [axis_rotation_zero]
  funext i
  rcases i with ⟨v,a⟩|⟨e,a,b⟩ <;> simp [rotateLabels,Matrix.one_apply]

private theorem endpoint_tests {k : ℕ} (u : PathShell (k+2)) (a b : Bool)
    (hsep : (axisComparison (k+3) a b 1 (pathHamiltonian u)).charpoly.Separable) {g : ℝ} (hg : g≠0) :
    spinGapDet u.ofLp a g≠0 ∨ spinGapDet (rotateLabels (axisRotation 1) (k+2) u.ofLp) b g≠0 := by
  let A := pathHamiltonian u
  have hh := (isSelfAdjoint_pathHamiltonian u).isHermitian
  have h₁ := (compression_hermitian hh a).1
  have h₂ := (compression_hermitian hh b).2
  have hdis := (gapComparison_separable _ _ h₁ h₂ 1).mp hsep
  by_contra! hz
  have hfirst : (Matrix.scalar _ (g:ℂ)-gapOperator (spinCompression _ a A)).det=0 := hz.1
  have hlast : (Matrix.scalar _ (g:ℂ)-gapOperator (rotatedCompression _ b A)).det=0 := by
    have hc := prodPyth_conj_pathHamiltonian u
    rw [axis_rotation_one] at hz
    change (Matrix.scalar _ (g:ℂ)-gapOperator (spinCompression _ b (pythFrame _*A*(pythFrame _)ᴴ))).det=0
    rw [show pythFrame _*A*(pythFrame _)ᴴ=_ from hc]
    exact hz.2
  obtain ⟨i,j,hij⟩ := (det_reads_gap h₁ g).mp hfirst
  obtain ⟨x,y,hxy⟩ := (det_reads_gap h₂ g).mp hlast
  have he : (i,x)=(j,y) := hdis (by
    change h₁.eigenvalues i-1*h₂.eigenvalues x=h₁.eigenvalues j-1*h₂.eigenvalues y
    linarith only [hij,hxy])
  have hsame : i=j := congrArg Prod.fst he
  exact hg (by rw [hij,hsame,sub_self])

private theorem analytic_spin_test {k : ℕ} (h : PathLabel (k+1)→ℝ) (b : Bool) (g s : ℝ) :
    AnalyticAt ℝ (fun t => spinGapDet (rotateLabels (axisRotation t) (k+1) h) b g) s := by
  let F (t : ℝ) := pathHamiltonian (WithLp.toLp 2 (rotateLabels (axisRotation t) (k+1) h))
  have hf (i j) : AnalyticAt ℝ (fun t => F t i j) s := by
    simp only [F,pathHamiltonian_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro l _
    exact ((Complex.ofRealCLM.analyticAt _).comp (analytic_rotated_label h l s)).mul analyticAt_const
  apply analyticAt_matrix_det_real
  intro i j
  change AnalyticAt ℝ (fun t => Matrix.scalar _ (g:ℂ) i j -
    (F t (spinInclusion _ b i.1) (spinInclusion _ b j.1)*(1 : SpinExtension.Register (k+2)) i.2 j.2 -
      (1 : SpinExtension.Register (k+2)) i.1 j.1*F t (spinInclusion _ b i.2) (spinInclusion _ b j.2))) s
  exact analyticAt_const.sub (((hf ..).mul analyticAt_const).sub (analyticAt_const.mul (hf ..)))

/-- For every prescribed nonzero gap, its occurrence in any terminal
sector is confined to countably many laboratory rotations. The value
may be chosen from the original realization before rotating it. -/
theorem gaussian_spin_gap_orientations :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let u := pathPauliDisorderShell ω (k+2)
      ∀ g : ℝ, g≠0 → {s : ℝ | ∃ b, spinGapDet (rotateLabels (axisRotation s) (k+2) u.ofLp) b g=0}.Countable := by
  filter_upwards [gaussian_axis_comparisons (fun _ => 1)] with ω h k u g hg
  have hb (b : Bool) : {s : ℝ | spinGapDet (rotateLabels (axisRotation s) (k+2) u.ofLp) b g=0}.Countable := by
    let f (s : ℝ) := spinGapDet (rotateLabels (axisRotation s) (k+2) u.ofLp) b g
    have ha (s) : AnalyticAt ℝ f s := analytic_spin_test _ _ _ _
    have hn : ∃ s, f s≠0 := by
      rcases endpoint_tests u b b (h k 0 one_ne_zero b b) hg with hz|hz
      · exact ⟨0,by simpa only [f,rotate_zero] using hz⟩
      · exact ⟨1,hz⟩
    obtain ⟨s,hs⟩ := hn
    obtain ⟨L,hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, L (f s)≠0 := by
      by_cases hr : (f s).re=0
      · exact ⟨Complex.imCLM,fun hi => hs (Complex.ext hr hi)⟩
      · exact ⟨Complex.reCLM,hr⟩
    have hnull := analytic_zero_set_countable (fun t _ => (L.analyticAt _).comp (ha t)) ⟨s,hL⟩
    exact hnull.mono fun t ht => by change L (f t)=0; rw [show f t=0 from ht,map_zero]
  exact (countable_iUnion hb).mono fun s hs => by
    obtain ⟨b,hh⟩ := hs
    exact mem_iUnion.mpr ⟨b,hh⟩

#print axioms gaussian_spin_gap_orientations
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
