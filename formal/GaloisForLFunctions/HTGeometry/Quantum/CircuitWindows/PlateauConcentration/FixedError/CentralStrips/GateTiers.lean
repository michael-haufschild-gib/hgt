import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.CentralStrips.ProductProfile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.CentralStrips.Odds
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.PhysicalProfile

/-! # Positive occupation of every central gate strip at the original error -/

open Set Filter MeasureTheory Matrix Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
open SharpOccupation PrescribedTimes.ResonantDraws
open private replace_coordinate_linear from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.DimensionBounds.HaarMoment
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Every point connected by a coordinate line to A lies in B. Its outer
strip then carries at least the Bernoulli variance divided by √d. -/
theorem one_sided_strip {X : Type*} [MeasurableSpace X] [Nonempty X] (μ : Measure X)
    [IsProbabilityMeasure μ] {d : ℕ} {A B : Set (Fin d→X)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A⊆B)
    (hline : ∀ i : Fin d, ∀ x∈A, ∀ y, (∀ j, j≠i → y j=x j) → y∈B) :
    let ν := Measure.pi (fun _ : Fin d => μ)
    profile (ν.real A) ≤ Real.sqrt d*(ν.real B-ν.real A) := by
  classical
  intro ν
  let f := Aᶜ.indicator fun _ => (1:ℝ)
  let g := (B \ A).indicator fun _ => (1:ℝ)
  have hb x : 0≤g x ∧ g x≤f x ∧ f x≤1 := by
    by_cases ha : x∈A <;> by_cases h : x∈B <;> simp [f,g,ha,h]
  have hchange (i : Fin d) (x y : Fin d→X) (h : ∀ j, j≠i → x j=y j) : f x-f y≤g x := by
    by_cases ha : x∈A
    · by_cases hy : y∈A <;> simp [f,g,ha,hy]
    · by_cases hy : y∈A
      · have hbx := hline i y hy x h
        simp [f,g,ha,hy,hbx]
      · simpa [f,ha,hy] using (hb x).1
  have h := product_profile μ d f g (measurable_const.indicator hA.compl)
    (measurable_const.indicator (hB.diff hA)) hb hchange
  have hf : (∫ x, f x ∂ν)=1-ν.real A := by
    rw [show (∫ x, f x ∂ν)=∫ _x in Aᶜ, (1:ℝ) ∂ν from integral_indicator hA.compl,
      setIntegral_const,smul_eq_mul,mul_one,measureReal_compl hA,probReal_univ]
  have he : (fun x => energy d (f x) (g x)) = (B \ A).indicator (fun _ => Real.sqrt (d:ℝ)) := by
    funext x
    by_cases ha : x∈A <;> by_cases h : x∈B <;> simp [f,g,ha,h,energy,profile]
  change profile (∫ x, f x ∂ν) ≤ ∫ x, energy d (f x) (g x) ∂ν at h
  rw [hf,he,integral_indicator (hB.diff hA),setIntegral_const,smul_eq_mul,
    measureReal_sdiff hAB hA] at h
  dsimp only [profile] at h ⊢
  linarith only [h]

/-- At any tolerance, each additional eigenline rotation opens a strip
whose Haar mass controls both endpoint variances. -/
theorem spectral_central_strip {K d : ℕ} (hK : 2≤K)
    (e : (Fin K→Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K→Bool) ℂ) (ε : ℝ) (s : ℕ) :
    let A (j : ℕ) := projectiveContinuousCircuitCaptureTarget e V j ε
    let L := 35*2^K
    max (profile (volume.real (A s))) (profile (volume.real (A (s+L)))) ≤
      Real.sqrt d*(volume.real (A (s+L))-volume.real (A s)) := by
  intro A L
  have hA j : MeasurableSet (A j) := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  have hrepair (i : Fin d) (x) (hx : x∈A s) (y) (h : ∀ j, j≠i→y j=x j) : y∈A (s+L) := by
    have hh := replace_coordinate_linear hK e V i h ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx)
    apply (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
    change HasProjectiveCircuitApproximation K ε (s+L) (projectiveSpectralMatrix e V y)
    rw [Nat.add_comm s L]
    exact hh
  have hsub : A s⊆A (s+L) := by
    intro x hx
    obtain ⟨z,hz,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx
    exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr ⟨z,hz,C,by omega,hfit⟩
  apply max_le (one_sided_strip volume (hA s) (hA _) hsub hrepair)
  have h := one_sided_strip volume (hA (s+L)).compl (hA s).compl (compl_subset_compl.mpr hsub)
    (fun i x hx y h hy => hx (hrepair i y hy x (fun j hj => (h j hj).symm)))
  change profile (volume.real (A (s+L))ᶜ) ≤ Real.sqrt d*(volume.real (A s)ᶜ-volume.real (A (s+L))ᶜ) at h
  rw [measureReal_compl (hA _),measureReal_compl (hA _),probReal_univ] at h
  change profile (volume.real (A (s+L))) ≤ Real.sqrt d*(volume.real (A (s+L))-volume.real (A s))
  dsimp only [profile] at h ⊢
  linarith only [h]

/-- Subtracting nested visit sets gives the occupation of the intervening
gate counts on any translated physical record. -/
private theorem translated_strip {K s j : ℕ} (H : selfAdjoint (Register K)) {ε p q : ℝ}
    (hsj : s≤j) (a : ℝ→ℝ)
    (hs : Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p))
    (hj : Tendsto (fun T => visitFraction H j ε (a T) (a T+T)) atTop (𝓝 q)) :
    Tendsto (fun T => volume.real ((visitSet H j ε \ visitSet H s ε) ∩ Icc (a T) (a T+T))/T)
      atTop (𝓝 (q-p)) := by
  apply (hj.sub hs).congr'
  filter_upwards with T
  let I := Icc (a T) (a T+T)
  have hsub : visitSet H s ε⊆visitSet H j ε := by
    rintro t ⟨z,hz,C,hC,he⟩
    exact ⟨z,hz,C,hC.trans hsj,he⟩
  have hm : MeasurableSet (visitSet H s ε) := by
    have he : visitSet H s ε=(orbitCircuitDistance H s) ⁻¹' Iic ε :=
      Set.ext (fun _ => hasProjectiveCircuitApproximation_iff_infDist ..)
    rw [he]
    exact measurableSet_Iic.preimage (orbitCircuitDistance_lipschitz H s).continuous.measurable
  have hset : (visitSet H j ε \ visitSet H s ε) ∩ I=(visitSet H j ε ∩ I) \ (visitSet H s ε ∩ I) := by
    ext t
    simp only [Set.mem_sdiff,mem_inter_iff]
    tauto
  change volume.real (visitSet H j ε∩I)/(a T+T-a T)-volume.real (visitSet H s ε∩I)/(a T+T-a T)=_
  rw [add_sub_cancel_left,←sub_div,hset,measureReal_sdiff (inter_subset_inter hsub (Subset.refl I))
    (hm.inter measurableSet_Icc) (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)]

/-- Every strip of 35D gates carries the stated fraction of physical time.
Its two Bernoulli factors measure how central the lower and upper endpoints
are relative to the actual recurrent maximum. -/
theorem gaussian_fixed_error_central_strips :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let H : selfAdjoint (Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      ∃ (m : ℕ) (F : ℕ→ℝ), 0 < m ∧ IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        (∀ s : ℕ, ∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s (1/10) (a T) (a T+T)) atTop (𝓝 (F s))) ∧
        (∀ s, F s = 1 ↔ m ≤ s) ∧ (∀ s : ℕ,
          (∀ a : ℝ→ℝ, Tendsto (fun T => volume.real ((visitSet H (s+L) (1/10) \ visitSet H s (1/10)) ∩
            Icc (a T) (a T+T))/T) atTop (𝓝 (F (s+L)-F s))) ∧
          max (profile (F s)) (profile (F (s+L))) ≤ Real.sqrt d * (F (s+L)-F s)) ∧
        ∀ s r : ℕ, s+r*L < m → (1+1/Real.sqrt d)^r*(F s/(1-F s)) ≤ F (s+r*L)/(1-F (s+r*L)) := by
  filter_upwards [gaussian_fixed_error_gate_profile,PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hw ho k
  intro K d L H
  obtain ⟨m,F,hm0,hm,_,hocc,hfull,_,_,_⟩ := hw k
  refine ⟨m,F,hm0,hm,hocc,fun s => (hfull s).2.2,?_⟩
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let A (s : ℕ) := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have hmass (s : ℕ) : F s=volume.real (A s) :=
    tendsto_nhds_unique (hocc s (fun _=>0)) (ho k s (1/10) (fun _=>0))
  have hK : 2≤K := by dsimp only [K]; omega
  have hstrip s : max (profile (F s)) (profile (F (s+L))) ≤ Real.sqrt d*(F (s+L)-F s) := by
    rw [hmass s,hmass (s+L)]
    exact spectral_central_strip hK e V (1/10) s
  constructor
  · intro s
    exact ⟨fun a => translated_strip H (by omega) a (hocc s a) (hocc (s+L) a),hstrip s⟩
  · intro s r hr
    have hp := Nat.pow_le_pow_right (by norm_num : 0<2) hK
    have hd : 0<d := by dsimp only [d]; omega
    apply odds_growth (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) (fun j => ⟨(hfull j).1.le,(hfull j).2.1⟩)
      (fun j => (le_max_left ..).trans (hstrip j))
    exact lt_of_le_of_ne (hfull _).2.1 (fun he => hr.not_ge ((hfull _).2.2.mp he))

#print axioms gaussian_fixed_error_central_strips
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError.CentralStrips
