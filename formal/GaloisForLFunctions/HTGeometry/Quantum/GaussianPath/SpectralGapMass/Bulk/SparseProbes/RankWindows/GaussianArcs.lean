import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.CriticalSpectrum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ArcMass
import GaloisForLFunctions.HTGeometry.LogDerivProximityBound

/-! # Maximal arc mass of the wrapped Gaussian -/

open Set MeasureTheory Filter ProbabilityTheory Real
open scoped Topology ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open _root_.RHTower.PrimeCirclePeriodization
open private continuous_chord chord_coe angle_chord_strict from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.ArcMass
noncomputable section

/-- Chordal arc of half-angle a, centered at the identity phase. -/
def cap (a : ℝ) := {z : Angle | chord z≤2*sin (a/2)}

theorem closed_cap (a : ℝ) : IsClosed (cap a) := isClosed_le continuous_chord continuous_const

private theorem frontier_cap {a : ℝ} (ha : a∈Ioo (0:ℝ) π) :
    frontier (cap a) ⊆ ({((-a:ℝ):Angle),(a:Angle)} : Set Angle) := by
  intro z hz
  let t := ((AddCircle.equivIoc (2*π) (-π) z):ℝ)
  have ht : (t:Angle)=z := AddCircle.coe_equivIoc
  have hmem := (AddCircle.equivIoc (2*π) (-π) z).property
  change -π<t ∧ t≤ -π+2*π at hmem
  have hπ : |t|≤π := abs_le.mpr ⟨hmem.1.le,by linarith only [hmem.2]⟩
  have he : chord z=2*sin (a/2) := frontier_le_subset_eq continuous_chord continuous_const hz
  rw [←ht,chord_coe hπ] at he
  have h := (angle_chord_strict.eq_iff_eq ⟨abs_nonneg _,hπ⟩ ⟨ha.1.le,ha.2.le⟩).mp he
  rcases (abs_eq ha.1.le).mp h with h|h
  · exact Or.inr (mem_singleton_iff.mpr (ht.symm.trans (congrArg (fun r : ℝ => (r:Angle)) h)))
  · exact Or.inl (ht.symm.trans (congrArg (fun r : ℝ => (r:Angle)) h))

private theorem atomless_wrapped {x : NNReal} (hx : x≠0) : NullSingletonClass (wrapped x : Measure Angle) := by
  constructor
  intro z
  rw [wrapped,ProbabilityMeasure.toMeasure_map,Measure.map_apply (measurable_phase 1) (measurableSet_singleton z)]
  letI := nullSingletonClass_gaussianReal (μ:=0) (v:=12*x) (mul_ne_zero (by norm_num) hx)
  apply Set.Countable.measure_zero _ (gaussianReal 0 (12*x))
  apply (countable_circle_preimage_point zero_lt_one (fourier 1 z)).mono
  intro t ht
  have he : phase 1 t=z := ht
  have h := congrArg (fun y : Angle => fourier 1 y) he
  change ((1:ℝ):ℂ)*Complex.exp (t*Complex.I) = _
  simpa only [fourier_phase,Int.cast_one,one_mul,Complex.ofReal_one] using h

private theorem atomless_sum {μ ν : ProbabilityMeasure Angle} (hν : NullSingletonClass (ν : Measure Angle)) :
    NullSingletonClass (sumLaw μ ν : Measure Angle) := by
  letI := hν
  constructor
  intro z
  rw [sumLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply continuous_add.measurable (measurableSet_singleton z),
    ProbabilityMeasure.toMeasure_prod,Measure.prod_apply (continuous_add.measurable (measurableSet_singleton z))]
  have he (b : Angle) : Prod.mk b ⁻¹' ((fun v : Angle×Angle => v.1+v.2) ⁻¹' {z})={z-b} := by
    ext y
    simp [eq_sub_iff_add_eq,add_comm]
  simp only [he,measure_singleton,lintegral_zero]

/-- Largest Gaussian arc probability over all global phases, in extended nonnegative reals. -/
def peak (x : NNReal) (a : ℝ) : ℝ≥0∞ :=
  ⨆ b : Angle, (wrapped x : Measure Angle) ((fun y => b+y) ⁻¹' cap a)

theorem peak_le_one (x : NNReal) (a : ℝ) : peak x a≤1 := iSup_le fun _ => prob_le_one

/-- Convolution averages translates; even a completely arbitrary circuit
spectrum cannot give the arc more mass than its best scalar translate. -/
theorem sum_cap_le (μ : ProbabilityMeasure Angle) (x : NNReal) (a : ℝ) :
    (sumLaw μ (wrapped x) : Measure Angle) (cap a)≤peak x a := by
  have hs := (closed_cap a).measurableSet
  rw [sumLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply continuous_add.measurable hs,
    ProbabilityMeasure.toMeasure_prod,Measure.prod_apply (continuous_add.measurable hs)]
  exact (lintegral_mono fun b => le_iSup (fun b : Angle =>
    (wrapped x : Measure Angle) ((fun y => b+y) ⁻¹' cap a)) b).trans_eq (by simp [peak])

/-- At positive variance both endpoints have zero mass after every convolution. -/
theorem sum_cap_continuity (μ : ProbabilityMeasure Angle) {x : NNReal} (hx : x≠0)
    {a : ℝ} (ha : a∈Ioo (0:ℝ) π) : (sumLaw μ (wrapped x) : Measure Angle) (frontier (cap a))=0 := by
  letI := atomless_sum (μ:=μ) (atomless_wrapped hx)
  exact measure_mono_null (frontier_cap ha) (((finite_singleton _).insert _).measure_zero _)

#print axioms sum_cap_le
#print axioms sum_cap_continuity
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
