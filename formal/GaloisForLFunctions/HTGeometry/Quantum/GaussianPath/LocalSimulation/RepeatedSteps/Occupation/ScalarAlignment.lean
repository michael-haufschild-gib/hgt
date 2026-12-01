import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.ObservedPowers
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.HarmonicRuns.Itineraries
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.PhysicalTolerance

/-! # A scalar simulator attains the Haar occupation floor on finite records -/

open Set Filter MeasureTheory Topology Finset Matrix
open scoped Matrix.Norms.L2Operator Classical
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open SharpOccupation
open private translated_return_density from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.HarmonicRuns.Itineraries
noncomputable section

/-- If every point lies in few of a finite family of sets, their total
length inside the observation interval is bounded by that multiplicity. -/
private theorem interval_overlap (E : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (E i))
    (n : ℕ) (a T b : ℝ) (hT : a<T)
    (h : ∀ u≥a, (Nat.count (fun i => u∈E i) n:ℝ) ≤ b) :
    (∑ i∈range n, volume.real (E i ∩ Icc a T)/(T-a)) ≤ b := by
  let J := Icc a T
  let μ := volume.restrict J
  letI : IsFiniteMeasure μ := ⟨by rw [show μ=volume.restrict (Icc a T) from rfl,Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  let f (i : ℕ) := (E i).indicator (fun _ : ℝ => (1:ℝ))
  have hI (i) : Integrable (f i) μ := (integrable_const _).indicator (hm i)
  have hmean (i) : ∫ u, f i u ∂μ = volume.real (E i∩J) := by
    calc
      _ = μ.real (E i) := integral_indicator_one (hm i)
      _ = _ := by
        change ((volume.restrict J) (E i)).toReal=(volume (E i∩J)).toReal
        rw [Measure.restrict_apply (hm i)]
  have hh : ∀ᵐ u ∂μ, ∑ i∈range n, f i u ≤ b := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=J) measurableSet_Icc] with u hu
    simpa only [Nat.count_eq_card_filter_range,card_filter,Nat.cast_sum,Set.indicator_apply,
      f,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h u hu.1
  have hbound := integral_mono_ae (integrable_finsetSum _ fun i _ => hI i) (integrable_const b) hh
  rw [integral_finsetSum _ (fun i _ => hI i),integral_const] at hbound
  have hmass : μ.real univ=T-a := by
    rw [Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le)]
  rw [hmass,smul_eq_mul,mul_comm] at hbound
  rw [←sum_div,div_le_iff₀ (sub_pos.mpr hT)]
  simpa only [hmean] using hbound

/-- For any finite record and any prescribed step time, arbitrarily late
physical origins give the scalar simulator at least every strict lower
bound on the scalar Haar fraction. -/
theorem scalar_record_floor {K : ℕ} (H : selfAdjoint (Register K))
    (hrank : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) (τ a : ℝ) (M : ℕ)
    {e b : ℝ} (he : e∈Ioo (0:ℝ) (Real.sqrt 2))
    (hb : b<zeroGateArcDensity (2^K) (physicalArc e)) :
    ∃ u≥a, b < powerFrequency H u τ 1 1 e M := by
  obtain ⟨hx,heq⟩ := physicalArc_spec he.1 he.2
  let r : Icc (0:ℝ) (1/2) := ⟨physicalArc e,hx.1.le,hx.2.le⟩
  let Z := zeroGateReturnSet H r
  let E (j : ℕ) := (fun t : ℝ => t-(-((j:ℝ)*τ))) ⁻¹' Z
  have hZ : IsClosed Z := isClosed_le (orbitCircuitDistance_lipschitz H 0).continuous continuous_const
  have hE (j) : MeasurableSet (E j) := hZ.measurableSet.preimage (continuous_id.sub continuous_const).measurable
  let p := zeroGateArcDensity (2^K) r
  have hlim (j : ℕ) := translated_return_density H hrank r a (-((j:ℝ)*τ))
  have hsum : Tendsto (fun T => ∑ j∈range (M+1), volume.real (E j∩Icc a T)/(T-a))
      atTop (𝓝 (((M:ℝ)+1)*p)) := by
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using
      (tendsto_finsetSum (range (M+1)) fun j _ => hlim j)
  by_contra! hfail
  have hpos : 0<(M:ℝ)+1 := by positivity
  have bound (u : ℝ) (hu : a≤u) : (Nat.count (fun j => u∈E j) (M+1):ℝ) ≤ b*((M:ℝ)+1) := by
    have h := (div_le_iff₀ hpos).mp (hfail u hu)
    apply le_trans _ h
    apply Nat.cast_le.mpr
    apply Nat.count_mono_left
    intro j _ hj
    have hz : orbitCircuitDistance H 0 (u+(j:ℝ)*τ)≤e := by
      change orbitCircuitDistance H 0 (u-(-((j:ℝ)*τ)))≤zeroGateArcTolerance _ at hj
      rwa [sub_neg_eq_add,show zeroGateArcTolerance (r:ℝ)=e from heq] at hj
    obtain ⟨c,hc,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist ..).mpr hz
    refine ⟨c,hc,?_⟩
    simpa only [OneMemClass.coe_one,one_pow,one_mul,zeroGateCircuit_eval C hC] using hfit
  have hle := le_of_tendsto hsum ((eventually_gt_atTop a).mono fun T hT => interval_overlap E hE (M+1) a T _ hT bound)
  exact (mul_lt_mul_of_pos_left hb hpos).not_ge (by simpa only [mul_comm b] using hle)

#print axioms scalar_record_floor
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
