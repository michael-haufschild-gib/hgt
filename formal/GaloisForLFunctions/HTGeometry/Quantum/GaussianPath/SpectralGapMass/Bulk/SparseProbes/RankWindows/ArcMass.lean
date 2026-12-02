import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.PhysicalTimes.AngularBins
import GaloisForLFunctions.RHTower.OddHarmonicExpConvergence

/-! # Haar mass of a spectral operator-error ball -/

open MeasureTheory Set Filter Real
open scoped Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open _root_.RHTower.PrimeCirclePeriodization
noncomputable section
private abbrev Ang := AddCircle (2*π)

/-- Chordal error of a relative eigenphase. -/
def chord (z : Ang) : ℝ := ‖1-fourier 1 z‖

private theorem continuous_chord : Continuous chord :=
  (continuous_const.sub (fourier (1:ℤ)).continuous).norm

private theorem chord_coe {θ : ℝ} (ht : |θ|≤π) : chord (θ:Ang)=2*sin (|θ|/2) := by
  have he : (θ:Ang)=phase 1 θ := by simp [phase]
  rw [he,chord,fourier_phase]
  simp only [Int.cast_one,one_mul,Complex.ofReal_one,_root_.RHTower.norm_one_sub_exp_mul_I]
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
                                          linarith only [ht,pi_pos]),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

private theorem angle_chord_strict : StrictMonoOn (fun t : ℝ => 2*sin (t/2)) (Icc 0 π) := by
  intro s hs t ht hst
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  exact strictMonoOn_sin ⟨by linarith only [hs.1,pi_pos],by linarith only [hs.2]⟩
    ⟨by linarith only [ht.1,pi_pos],by linarith only [ht.2]⟩ (by linarith only [hst])

/-- Use the representative in (−π,π]. An error ball cuts out the real
interval [−a,a], and its boundary meets only the two endpoints. -/
private theorem haar_chord {a : ℝ} (ha : a∈Ioo (0:ℝ) π) :
    let E := {z : Ang | chord z≤2*sin (a/2)}
    (PhysicalTimes.uniformAngles : Measure Ang).real E=a/π ∧
      (PhysicalTimes.uniformAngles : Measure Ang) (frontier E)=0 := by
  intro E
  let F := Ioc (-π) (-π+2*π)
  let lift (x : ℝ) := (x:Ang)
  have dom {x : ℝ} (hx : x∈F) : |x|≤π := abs_le.mpr
    ⟨hx.1.le,by linarith only [hx.2]⟩
  have hpre : lift ⁻¹' E ∩ F=Icc (-a) a := by
    ext x
    constructor
    · rintro ⟨he,hx⟩
      change chord (x:Ang)≤_ at he
      rw [chord_coe (dom hx)] at he
      exact abs_le.mp ((angle_chord_strict.le_iff_le ⟨abs_nonneg _,dom hx⟩ ⟨ha.1.le,ha.2.le⟩).mp he)
    · intro hx
      have h : |x|≤a := abs_le.mpr hx
      have hπ := h.trans ha.2.le
      exact ⟨(chord_coe hπ).le.trans (angle_chord_strict.monotoneOn ⟨abs_nonneg _,hπ⟩
        ⟨ha.1.le,ha.2.le⟩ h),by exact ⟨by linarith only [hx.1,ha.2],by linarith only [hx.2,ha.2]⟩⟩
  have hE : IsClosed E := isClosed_le continuous_chord continuous_const
  have transfer (S : Set Ang) (hs : MeasurableSet S) :
      (volume : Measure Ang) S=volume (lift ⁻¹' S ∩ F) := by
    rw [←(AddCircle.measurePreserving_mk (T:=2*π) (t:= -π)).measure_preimage hs.nullMeasurableSet,
      Measure.restrict_apply (hs.preimage (AddCircle.measurable_mk' (a:=2*π)))]
  have hV := transfer E hE.measurableSet
  rw [hpre,Real.volume_Icc,AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at hV
  have hr := congrArg ENNReal.toReal hV
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal Real.two_pi_pos.le,
    ENNReal.toReal_ofReal (by linarith only [ha.1] : 0≤a- -a)] at hr
  refine ⟨(eq_div_iff pi_ne_zero).mpr ?_,?_⟩
  · change (AddCircle.haarAddCircle E).toReal*π=a
    linarith only [hr]
  · have hb := frontier_le_subset_eq continuous_chord (continuous_const (y:=2*sin (a/2)))
    have hsub : lift ⁻¹' frontier E ∩ F ⊆ ({-a,a} : Set ℝ) := by
      rintro x ⟨he,hx⟩
      have hh : chord (x:Ang)=2*sin (a/2) := hb he
      rw [chord_coe (dom hx)] at hh
      have h := (angle_chord_strict.eq_iff_eq ⟨abs_nonneg _,dom hx⟩ ⟨ha.1.le,ha.2.le⟩).mp hh
      rcases le_total 0 x with hp|hn
      · exact Or.inr (mem_singleton_iff.mpr (by simpa only [abs_of_nonneg hp] using h))
      · exact Or.inl (by rw [abs_of_nonpos hn] at h; linarith only [h])
    have hz := (transfer (frontier E) isClosed_frontier.measurableSet).trans
      (measure_mono_null hsub (((finite_singleton a).insert (-a)).measure_zero _))
    rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hz
    exact hz.resolve_left (ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos)

/-- Weakly uniform spectra have the sharp retained-rank fraction a/π
at operator error 2 sin(a/2). -/
theorem chord_mass_of_haar (μ : ℕ→ProbabilityMeasure Ang) (h : Tendsto μ atTop (𝓝 PhysicalTimes.uniformAngles))
    {a : ℝ} (ha : a∈Ioo (0:ℝ) π) :
    Tendsto (fun n => (μ n : Measure Ang).real {z | chord z≤2*sin (a/2)}) atTop (𝓝 (a/π)) := by
  obtain ⟨hm,hb⟩ := haar_chord ha
  rw [←hm]
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hb)

#print axioms chord_mass_of_haar
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
