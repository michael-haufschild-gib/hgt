import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.Majority.Median

/-! # Buffered majority fits preserve the one-fortieth squared-error bound -/

open Set MeasureTheory Metric Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open CircuitSynthesis.PauliAverages.Interpolation.Chords
open private phased from GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Interpolation.Chords.CircuitEndpoints
noncomputable section
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
private abbrev Bits (K : ℕ) := Fin K → Bool
private abbrev Reg (K : ℕ) := Matrix (Bits K) (Bits K) ℂ
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Error at which a majority can be tested while maintaining the original
mean-square calibration constants at twice the gate budget. -/
def bufferedError : ℝ := 1/10+1/100000

/-- Angular doubling saves a fixed chord margin compared with adding the two
input errors. This compensates both the majority buffer and its squared cost. -/
private theorem angular_product {K s : ℕ} {U V : Reg K}
    (hu : U∈unitary (Reg K)) (hv : V∈unitary (Reg K))
    (hU : HasProjectiveCircuitApproximation K bufferedError s U)
    (hV : HasProjectiveCircuitApproximation K bufferedError s V) :
    HasProjectiveCircuitApproximation K (999/5000) (s+s) (U*V) := by
  let x : ℝ := bufferedError/2
  let θ := Real.arcsin x
  have ht : 0 ≤ θ := Real.arcsin_nonneg.mpr (by norm_num [x,bufferedError])
  have hs : Real.sin θ = x := Real.sin_arcsin (by norm_num [x,bufferedError]) (by norm_num [x,bufferedError])
  have hpi : Real.arcsin (1/2) = Real.pi/6 := by
    rw [←Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith only [Real.pi_pos]
  have ht' := Real.arcsin_le_arcsin (show x≤1/2 by norm_num [x,bufferedError])
  rw [hpi] at ht'
  have hinput : 2*Real.sin θ=bufferedError := by rw [hs]; dsimp only [x]; ring
  have h := AngularError.affordable_product_angle hu hv ht (by change 2*Real.arcsin x≤_; linarith only [ht',Real.pi_pos])
    (hinput ▸ hU) (hinput ▸ hV)
  obtain ⟨z,hz,C,hC,hfit⟩ := h
  refine ⟨z,hz,C,hC,hfit.trans ?_⟩
  rw [Real.sin_two_mul,hs,show Real.cos θ = Real.sqrt (1-x^2) from Real.cos_arcsin x]
  have hc : Real.sqrt (1-x^2) ≤ 9989/10000 := Real.sqrt_le_iff.mpr (by norm_num [x,bufferedError])
  dsimp only [x,bufferedError]
  dsimp only [x,bufferedError] at hc
  linarith only [hc]

private theorem buffered_anchor {K d s : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (hp : 1/2 < volume.real (projectiveContinuousCircuitCaptureTarget e V s bufferedError))
    (z : Tor d) : ∃ A : unitary (Reg K), A.val∈phaseCircuitMatrixImageAtMost K (s+s) ∧
      ‖projectiveSpectralMatrix e V z-A.val‖≤999/5000 := by
  let G := projectiveContinuousCircuitCaptureTarget e V s bufferedError
  have hG : MeasurableSet G := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  letI : (volume : Measure (Tor d)).IsNegInvariant :=
    ⟨(volume_preserving_pi (fun _ : Fin d => volume.measurePreserving_neg (G:=UnitAddCircle))).map_eq⟩
  have hx : ∃ x∈G, z-x∈G := by
    by_contra! hn
    have hsub : G⊆(fun x => z-x) ⁻¹' Gᶜ := fun x hx => hn x hx
    have hpre : volume.real ((fun x => z-x) ⁻¹' Gᶜ)=volume.real Gᶜ :=
      congrArg ENNReal.toReal ((volume.measurePreserving_sub_left z).measure_preimage hG.compl.nullMeasurableSet)
    have h := measureReal_mono (μ:=volume) hsub
    rw [hpre,measureReal_compl hG,probReal_univ] at h
    change 1/2<volume.real G at hp
    linarith only [h,hp]
  obtain ⟨x,hx,hy⟩ := hx
  have h := angular_product (projectiveSpectralUnitary e V x).2 (projectiveSpectralUnitary e V (z-x)).2
    ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx) ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hy)
  change HasProjectiveCircuitApproximation K _ _ (projectiveSpectralMatrix e V x*projectiveSpectralMatrix e V (z-x)) at h
  rw [PhaseFluctuations.phase_mul,show x+(z-x)=z by abel] at h
  obtain ⟨w,hw,C,hC,hfit⟩ := h
  exact ⟨phased C w hw,mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨w,hw,C,hC,rfl⟩,hfit⟩

/-- A majority at the buffered tolerance gives both a pointwise anchor and
a mean squared defect at most 1/40 after doubling the budget. -/
theorem buffered_errors {K d s : ℕ} (e : Bits K ≃ Fin (d+1)) (V : unitary (Reg K))
    (hp : 1/2 < volume.real (projectiveContinuousCircuitCaptureTarget e V s bufferedError)) :
    let D := projectiveSpectralMatrix e V
    let f y := infDist (D y) (phaseCircuitMatrixImageAtMost K (s+s))
    (∀ y, ∃ A : unitary (Reg K), A.val∈phaseCircuitMatrixImageAtMost K (s+s) ∧ ‖D y-A.val‖≤1/5) ∧
    (∀ y, f y≤1/5) ∧ (∫ y, f y^2) ≤ 1/40 := by
  intro D f
  let G := projectiveContinuousCircuitCaptureTarget e V s bufferedError
  have hG : MeasurableSet G := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  have ha := buffered_anchor e V hp
  have hc (y) : f y ≤ 999/5000 := by
    obtain ⟨A,hA,he⟩ := ha y
    exact (infDist_le_dist_of_mem hA).trans (by simpa only [dist_eq_norm] using he)
  have hg (y) (hy : y∈G) : f y≤bufferedError := by
    obtain ⟨z,hz,C,hC,hh⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hy
    exact (hasProjectiveCircuitApproximation_iff_infDist ..).mp ⟨z,hz,C,hC.trans (by omega),hh⟩
  let b := Gᶜ.indicator fun _ => (999/5000:ℝ)^2-bufferedError^2
  have hb : Integrable b volume := (integrable_const _).indicator hG.compl
  have hpoint (y) : f y^2 ≤ bufferedError^2+b y := by
    by_cases hy : y∈G
    · rw [show b y=0 from indicator_of_notMem (show y∉Gᶜ from fun h => h hy) _,add_zero]
      exact pow_le_pow_left₀ infDist_nonneg (hg y hy) 2
    · rw [show b y=_ from indicator_of_mem hy _,add_sub_cancel]
      exact pow_le_pow_left₀ infDist_nonneg (hc y) 2
  have hcont : Continuous f := (Metric.continuous_infDist_pt _).comp (continuous_projectiveSpectralMatrix e V)
  have hi := integral_mono ((hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const (bufferedError^2)).add hb) hpoint
  change (∫ y, f y^2) ≤ ∫ y, bufferedError^2+b y at hi
  rw [integral_add (integrable_const _) hb,integral_const,probReal_univ,one_smul,
    show (∫ y, b y)=volume.real Gᶜ*((999/5000:ℝ)^2-bufferedError^2) by
      rw [show (∫ y, b y)=∫ _y in Gᶜ, _ from integral_indicator hG.compl,setIntegral_const,smul_eq_mul],
    measureReal_compl hG,probReal_univ] at hi
  change 1/2 < volume.real G at hp
  refine ⟨fun y => (ha y).imp (fun A h => ⟨h.1,h.2.trans (by norm_num)⟩),fun y => (hc y).trans (by norm_num),?_⟩
  dsimp only [bufferedError] at hi
  linarith only [hi,hp]

#print axioms buffered_errors
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
