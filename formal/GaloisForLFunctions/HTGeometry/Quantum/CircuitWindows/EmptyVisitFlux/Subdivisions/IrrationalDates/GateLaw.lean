import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.IrrationalDates.ConditionalHaar
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.SpectralTargets.NullBoundary
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.GaussianOccupation
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.ExactSynthesis.DimensionBounds.MaximumWindows

/-! # The full gate-count distribution at fractional scalar-entry dates -/
open Set Filter MeasureTheory Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
open SharpOccupation
noncomputable section

/-- On one frozen Gaussian chain, outside a single countable set of
dilations, every scalar-entry record samples the ordinary limiting
minimum-gate distribution of the same prefix at the same physical error. -/
theorem gaussian_fractional_entry_complexity :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ B : Set ℝ, B.Countable ∧ ∀ k : ℕ,
      let K := k+3
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∀ (s : ℕ) (ε : ℝ), ∃ p : ℝ,
        (∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s ε (a T) (a T+T)) atTop (𝓝 p)) ∧
        ∀ α∉B, ∀ η ∈ Ioo (0:ℝ) (Real.sqrt 2), ∀ o : ℝ,
          let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => o+α*t ∈ visitSet H s ε)).card:ℝ)/
            ((F T).card:ℝ)) atTop (𝓝 p) := by
  classical
  filter_upwards [gaussian_path_all_prefixes_maximally_projective,PhaseBoundary.gaussian_uniform_affordable_fraction]
    with ω hs ho
  let H (k : ℕ) : selfAdjoint (Register (k+3)) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
    isSelfAdjoint_pathHamiltonian _⟩
  let e (k : ℕ) := (qubitConfigFin (k+3)).trans (prefixPhaseEnergyEquiv k)
  let E (k : ℕ) := (H k).2.isHermitian.eigenvalues ∘ (e k).symm
  let f (k : ℕ) := RHTower.zeroProjectiveFrequency (E k)
  have hmax (k : ℕ) : MaximallyProjectiveEnergy (E k) := (hs k).comp_equiv (e k).symm
  have hg (k : ℕ) : RationallyIndependentFrequency (f k) :=
    RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent (E k) (hmax k)
  choose B hB hα using fun k => entry_dilation_haar
    (fun l => -(H k).2.isHermitian.eigenvalues l) (maximallyProjectiveEnergy_neg (hs k)) (f k) (hg k)
  refine ⟨⋃ k, B k,countable_iUnion hB,?_⟩
  intro k K _ _ s ε
  let A := projectiveContinuousCircuitCaptureTarget (e k) (hermitianEigenbasisUnitary (H k).2.isHermitian) s ε
  have hA : IsClosed A := isClosed_projectiveContinuousCircuitCaptureTarget ..
  have hb : volume (frontier A)=0 := PhaseBoundary.spectral_target_null (e k) _ (E k) (hmax k) s ε
  have hmem (t : ℝ) : finiteClockPhasePoint (f k) t∈A ↔ t∈visitSet (H k) s ε :=
    (physical_circuit_approximation_iff_spectral_capture (e k) (H k) s ε t).symm
  refine ⟨volume.real A,ho k s ε,?_⟩
  intro α h η hη o F
  let z := finiteClockPhasePoint (f k) o
  let shift := Homeomorph.addRight z
  let Y := shift ⁻¹' A
  have hp : MeasurePreserving shift volume volume := measurePreserving_add_right volume z
  have hb' : volume (frontier Y)=0 := by
    rw [show frontier Y=shift ⁻¹' frontier A from (shift.preimage_frontier _).symm,
      hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,hb]
  have hx := (physicalArc_spec hη.1 hη.2).1
  have ht := hα k α (fun he => h (mem_iUnion.mpr ⟨k,he⟩)) _ hx.1 hx.2 Y
    (hA.measurableSet.preimage shift.continuous.measurable) hb'
  have hy : volume.real Y=volume.real A := hp.measureReal_preimage hA.measurableSet.nullMeasurableSet
  have heq (t : ℝ) : finiteClockPhasePoint (f k) (α*t)∈Y ↔ o+α*t∈visitSet (H k) s ε := by
    rw [←hmem]
    change finiteClockPhasePoint (f k) (α*t)+z∈A ↔ _
    have he : finiteClockPhasePoint (f k) (α*t)+z=finiteClockPhasePoint (f k) (o+α*t) := by
      funext j
      change ((_:ℝ):UnitAddCircle)+((_:ℝ):UnitAddCircle)=((_:ℝ):UnitAddCircle)
      rw [←AddCircle.coe_add]
      congr 1
      ring
    rw [he]
  simpa only [hy,heq] using ht

/-- At error one tenth, the fraction of scalar entries with complexity
below the scaled square root of the same-error orbit maximum is at most
(4/5)^D at every nonexceptional fractional observation. -/
theorem gaussian_fractional_entry_maximum :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∃ B : Set ℝ, B.Countable ∧ ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let E := fun l => -H.2.isHermitian.eigenvalues l
      ∃ m : ℕ, nearHilbertContinuousCircuitBudget K < m ∧ m ≤ 35*D^2 ∧
        IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ s : ℕ, 35*(14*(K+1)*s)^2 ≤ m → ∃ p : ℝ, p ≤ (4/5:ℝ)^D ∧ ∀ α∉B, ∀ η∈Ioo (0:ℝ) (Real.sqrt 2),
          ∀ o : ℝ, let F := entryDates E (physicalArc η)
          Tendsto (fun T : ℝ => (((F T).filter (fun t => o+α*t ∈ visitSet H s (1/10))).card:ℝ)/
            ((F T).card:ℝ)) atTop (𝓝 p) := by
  obtain ⟨c,hmax⟩ := DiagonalSynthesis.MultiplexedPhases.gaussian_maximum_windows
  filter_upwards [gaussian_fractional_entry_complexity,hmax] with ω hω hm
  obtain ⟨B,hB,hsample⟩ := hω
  refine ⟨B,hB,?_⟩
  filter_upwards [hm] with k hk
  intro K D H E
  let G := (2:ℝ)^(D^c)
  obtain ⟨m,hm1,hm2,hm,F,hF,hw,hcost⟩ := hk
  refine ⟨m,hm1,hm2,hm,?_⟩
  intro s hs
  obtain ⟨p,hp,hd⟩ := hsample k s (1/10)
  refine ⟨p,?_,hd⟩
  let b := (4/5:ℝ)^D
  have hl : Tendsto (fun T : ℝ => volume.real (visitSet H s (1/10)∩Icc 0 T)/T) atTop (𝓝 p) := by
    simpa only [visitFraction,zero_add,sub_zero] using hp (fun _ => 0)
  have hR : 0≤(D:ℝ)/2^(14*K.sqrt) := by positivity
  have hfrac : ∀ᶠ T : ℝ in atTop, volume.real (visitSet H s (1/10)∩Icc 0 T)/T ≤ b*(1+G/T) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have hsub : visitSet H s (1/10)∩Icc 0 T ⊆ Icc 0 T \ F := by
      intro t ht
      refine ⟨ht.2,?_⟩
      intro hz
      have hfit : HasProjectiveCircuitApproximation K (1/10) s (unitaryEvolution H.val t) := ht.1
      exact (not_lt_of_ge hs) (hcost t hz 0 (by simpa only [abs_zero] using hR) s
        (by simpa only [add_zero] using hfit))
    have hval := measureReal_mono (μ:=volume) hsub
      (measure_ne_top_of_subset sdiff_subset measure_Icc_lt_top.ne)
    have hbnd : volume.real (Icc 0 T \ F) ≤ b*(T+G) := by simpa only [zero_add] using hw 0 T hT.le
    calc
      _ ≤ b*(T+G)/T := div_le_div_of_nonneg_right (hval.trans hbnd) hT.le
      _ = b*(1+G/T) := by field_simp
  have hu : Tendsto (fun T : ℝ => b*(1+G/T)) atTop (𝓝 b) := by
    simpa only [add_zero,mul_one,id_eq] using ((tendsto_const_nhds (x:= (1:ℝ))).add
      ((tendsto_id (x:=(atTop : Filter ℝ))).const_div_atTop G)).const_mul b
  exact le_of_tendsto_of_tendsto hl hu hfrac

#print axioms gaussian_fractional_entry_maximum

#print axioms gaussian_fractional_entry_complexity
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.IrrationalDates
