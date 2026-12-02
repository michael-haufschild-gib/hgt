import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.CircuitContacts.ElapsedLags.PencilUnits.Compressions.SpinOrbits.RotationTests
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.DateTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.GaussianFields

/-! # Physical clock readings independent of the choice of laboratory spin axes -/

open Set MeasureTheory Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
open Dephasing.GappedSpin.CentralCut.FreeAxis EntryWindows
noncomputable section

private theorem measurable_rotation (n : ℕ) :
    Measurable (fun w : (PathLabel n→ℝ)×ℝ => rotateLabels (axisRotation w.2) n w.1) := by
  apply measurable_pi_lambda
  intro i
  have ha (a b : Fin 3) : Continuous (fun s => axisRotation s a b) :=
    continuous_iff_continuousAt.mpr fun s => (analytic_axis_rotation a b s).continuousAt
  rcases i with ⟨v,a⟩|⟨e,a,b⟩
  · apply Finset.measurable_fun_sum
    intro j _
    exact ((ha a j).measurable.comp measurable_snd).mul ((measurable_pi_apply _).comp measurable_fst)
  · apply Finset.measurable_fun_sum
    intro j _
    apply Finset.measurable_fun_sum
    intro l _
    exact (((ha a j).measurable.comp measurable_snd).mul ((ha b l).measurable.comp measurable_snd)).mul
      ((measurable_pi_apply _).comp measurable_fst)

private theorem measurable_spin_test (k : ℕ) (b : Bool) :
    Measurable (fun w : (PathLabel (k+1)→ℝ)×ℝ => spinGapDet w.1 b w.2) := by
  let M (w : (PathLabel (k+1)→ℝ)×ℝ) :=
    spinCompression (k+2) b (pathHamiltonian (WithLp.toLp 2 w.1))
  have hM (i j) : Continuous (fun w => M w i j) := by
    change Continuous (fun w : (PathLabel (k+1)→ℝ)×ℝ =>
      pathHamiltonian (WithLp.toLp 2 w.1) (spinInclusion _ b i) (spinInclusion _ b j))
    simp only [pathHamiltonian_eq_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  apply Continuous.measurable
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun w : (PathLabel (k+1)→ℝ)×ℝ =>
    (Matrix.scalar _ (w.2:ℂ)) i j-(M w i.1 j.1*(1 : SpinExtension.Register (k+2)) i.2 j.2-
      (1 : SpinExtension.Register (k+2)) i.1 j.1*M w i.2 j.2))
  refine Continuous.sub ?_ (((hM ..).mul continuous_const).sub (continuous_const.mul (hM ..)))
  by_cases hij : i=j <;> simp only [Matrix.scalar_apply,Matrix.diagonal_apply,hij,if_pos,if_false] <;> fun_prop

private theorem null_of_rotations {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure X} (F : Ω→X)
    (hF : MeasurePreserving F μ ν) (R : ℝ→X→X) (hr : ∀ t, MeasurePreserving (R t) ν ν)
    (hm : Measurable (fun p : X×ℝ => R p.2 p.1)) (E : Set X) (hE : MeasurableSet E)
    (h : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ ∂volume, R t (F ω)∉E) : ∀ᵐ x ∂ν, x∉E := by
  have hpre : MeasurableSet {p : Ω×ℝ | R p.2 (F p.1)∉E} :=
    hE.compl.preimage (hm.comp ((hF.measurable.comp measurable_fst).prodMk measurable_snd))
  have hswap : ∀ᵐ t : ℝ ∂volume, ∀ᵐ ω ∂μ, R t (F ω)∉E :=
    (Measure.ae_ae_comm (p:=fun ω t => R t (F ω)∉E) hpre).mp h
  obtain ⟨t,ht⟩ := hswap.exists
  have hmap := (hr t).comp hF
  rw [←hmap.map_eq]
  exact (ae_map_iff hmap.measurable.aemeasurable hE.compl).mpr ht

private theorem measurable_gap_event {X : Type*} [MeasurableSpace X] (T : Bool→X×ℝ→ℂ)
    (hT : ∀ b, Measurable (T b)) (G : X→ℝ) (hG : Measurable G) :
    MeasurableSet {x | G x≠0 ∧ ∃ b, T b (x,G x)=0} := by
  have hpair : Measurable (fun x : X => (x,G x)) := measurable_id.prodMk hG
  have hs (b : Bool) : MeasurableSet {x | T b (x,G x)=0} :=
    (measurableSet_singleton (0:ℂ)).preimage ((hT b).comp hpair)
  have he : {x | G x≠0 ∧ ∃ b, T b (x,G x)=0} =
      {x | G x≠0} ∩ ⋃ b : Bool, {x | T b (x,G x)=0} := by
    ext x
    simp only [mem_setOf_eq,mem_inter_iff,mem_iUnion]
  rw [he]
  exact ((measurableSet_singleton (0:ℝ)).preimage hG).compl.inter (MeasurableSet.iUnion hs)

/-- A measurable reading unchanged by physical spin rotations almost surely
misses every nonzero gap of either terminal compression. It may otherwise
use all couplings of this same physical prefix. -/
theorem gauge_reading_misses_gaps (k : ℕ) (G : (PathLabel (k+2)→ℝ)→ℝ) (hG : Measurable G)
    (hinv : ∀ s h, G (rotateLabels (axisRotation s) (k+2) h)=G h) :
    ∀ᵐ h ∂Dephasing.PairedFields.fieldLaw (k+2), G h≠0 → ∀ b : Bool, spinGapDet (k:=k+1) h b (G h)≠0 := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  let E : Set (PathLabel (k+2)→ℝ) := {h | G h≠0 ∧ ∃ b : Bool, spinGapDet (k:=k+1) h b (G h)=0}
  have hE : MeasurableSet E := measurable_gap_event
    (fun (b : Bool) (p : (PathLabel (k+2)→ℝ)×ℝ) => spinGapDet (k:=k+1) p.1 b p.2)
    (measurable_spin_test (k+1)) G hG
  let X (ω : PathPauliDisorder) := (pathPauliDisorderShell ω (k+2)).ofLp
  have hX : MeasurePreserving X pathPauliDisorderLaw (Dephasing.PairedFields.fieldLaw (k+2)) :=
    BlockDilations.prefix_measure _
  have hgood : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      rotateLabels (axisRotation t) (k+2) (X ω)∉E := by
    filter_upwards [gaussian_spin_gap_orientations] with ω hw
    by_cases hz : G (X ω)=0
    · exact .of_forall fun t ht => ht.1 ((hinv t (X ω)).trans hz)
    · have hn := measure_eq_zero_iff_ae_notMem.mp ((hw k (G (X ω)) hz).measure_zero volume)
      filter_upwards [hn] with t ht
      rintro ⟨_,b,hb⟩
      exact ht ⟨b,by rwa [←hinv t (X ω)]⟩
  have he : ∀ᵐ h ∂Dephasing.PairedFields.fieldLaw (k+2), h∉E := by
    exact null_of_rotations X hX (fun t => rotateLabels (axisRotation t) (k+2))
      (rotate_preserving (k+2)) (measurable_rotation (k+2)) E hE hgood
  exact he.mono fun h hh hn b hb => hh ⟨hn,b,hb⟩

#print axioms gauge_reading_misses_gaps
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.CircuitContacts.PencilUnits
