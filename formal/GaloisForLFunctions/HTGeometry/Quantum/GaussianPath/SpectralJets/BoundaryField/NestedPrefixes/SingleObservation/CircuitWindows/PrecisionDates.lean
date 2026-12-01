import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.ReturnClock
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.CompactGateFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ShortWindows.PrefixProbability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Deterministic precisions for the first post-crossing visit of a smaller prefix -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns SharpOccupation
open SelectedDates.DifferentialPhases.AnalyticDates
noncomputable section

/-- First physical separation of the near-Hilbert budget at the robust threshold. -/
def prefixCrossing (j : ℕ) (ω : PathPauliDisorder) : ℝ :=
  crossingOrigin (j+1) (nearHilbertContinuousCircuitBudget (j+3)) (9/80) (prefixPoint j ω)

/-- First affordable visit after the smaller register's own separation. -/
def prefixDip (j s : ℕ) (ε : ℝ) (ω : PathPauliDisorder) :=
  firstVisit (prefixGenerator (j+1) (prefixPoint j ω)) (prefixCrossing j ω) s ε

theorem measurable_prefixDip (j s : ℕ) {ε : ℝ} (he : 0<ε) : Measurable (prefixDip j s ε) :=
  (measurable_first_visit _ _ _ (measurable_crossingOrigin ..) he).comp
    (gaussian_pauli_prefix_coordinates_law (j+1)).measurable

/-- The deadline may use all couplings of the same chain. The precision
is deterministic. Almost surely, all sufficiently large prefixes with
positive crossing miss their deadlines at every finer precision and
every budget below the relative-phase dimension bound. -/
theorem gaussian_first_dip_after_deadlines (T : ℕ→PathPauliDisorder→ℝ) (hT : ∀ j, Measurable (T j)) :
    ∃ δ : ℕ→ℝ, (∀ j, 0<δ j ∧ δ j≤1/((j:ℝ)+1)) ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ j : ℕ in atTop, 0<prefixCrossing j ω →
        ∀ s≤(2^(j+3)-3)/16, ∀ ε∈Ioc (0:ℝ) (δ j), T j ω<prefixDip j s ε ω := by
  let μ := pathPauliDisorderLaw
  haveI : IsProbabilityMeasure μ := by dsimp only [μ,pathPauliDisorderLaw]; infer_instance
  let e (n : ℕ) := 1/((n:ℝ)+1)
  let q (j : ℕ) := (2^(j+3)-3)/16
  let A (j n : ℕ) := {ω | 0<prefixCrossing j ω ∧ prefixDip j (q j) (e n) ω≤T j ω}
  have hm (j n : ℕ) : MeasurableSet (A j n) :=
    (measurableSet_lt measurable_const ((measurable_crossingOrigin ..).comp
      (gaussian_pauli_prefix_coordinates_law (j+1)).measurable)).inter
      (measurableSet_le (measurable_prefixDip j _ (one_div_pos.mpr (by positivity : 0<(n:ℝ)+1))) (hT j))
  have hlim (j : ℕ) : Tendsto (fun n => μ.real (A j n)) atTop (𝓝 0) := by
    apply probability_vanishes _ _ (hm j)
    filter_upwards [gaussian_compact_all_basis_floor] with ω hω
    by_cases hσ : 0<prefixCrossing j ω
    · let S := Icc (prefixCrossing j ω) (T j ω)
      obtain ⟨η,hη,hfloor⟩ := hω j S isCompact_Icc (fun h => hσ.not_ge h.1)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη] with n hn
      rintro ⟨_,ht⟩
      have hv := firstVisit_isLeast (prefixGenerator (j+1) (prefixPoint j ω)) (prefixCrossing j ω)
        (q j) (one_div_pos.mpr (by positivity : 0<(n:ℝ)+1))
      have hn' := hfloor (prefixDip j (q j) (e n) ω) ⟨hv.1.1,ht⟩ 1
      simp only [OneMemClass.coe_one,one_mul,star_one,mul_one] at hn'
      apply hn'
      obtain ⟨z,hz,W,hW,hfit⟩ := hv.1.2
      refine ⟨z,hz,W,hW,?_⟩
      change ‖unitaryEvolution (numberedGenerator (j+1) (prefixPoint j ω)) _ - _‖≤_ at hfit
      rw [numberedGenerator_shell] at hfit
      exact hfit.trans hn.le
    · exact .of_forall fun _ h => hσ h.1
  have hidx (j : ℕ) : ∃ n≥j, μ.real (A j n)≤(1/2:ℝ)^j :=
    ((eventually_ge_atTop j).and ((hlim j).eventually_lt_const (pow_pos (by norm_num : (0:ℝ)<1/2) j))).exists.imp
      fun n h => ⟨h.1,h.2.le⟩
  choose N hN hp using hidx
  have hsum : Summable (fun j => μ.real (A j (N j))) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).of_norm_bounded
      (fun j => by simpa only [Real.norm_of_nonneg measureReal_nonneg] using hp j)
  have havoid : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω∉A j (N j) := by
    apply ae_eventually_notMem
    simpa only [ofReal_measureReal (measure_ne_top μ _)] using hsum.tsum_ofReal_ne_top
  refine ⟨fun j => e (N j),fun j => ⟨by dsimp only [e]; positivity,
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr (hN j)) (le_refl 1))⟩,?_⟩
  filter_upwards [havoid] with ω hω
  filter_upwards [hω] with j hgood hpos s hs ε he
  have hlate : T j ω<prefixDip j (q j) (e (N j)) ω := lt_of_not_ge fun h => hgood ⟨hpos,h⟩
  apply hlate.trans_le
  have hmin := firstVisit_isLeast (prefixGenerator (j+1) (prefixPoint j ω)) (prefixCrossing j ω)
    (q j) (one_div_pos.mpr (by positivity : 0<((N j:ℕ):ℝ)+1))
  have hv := firstVisit_isLeast (prefixGenerator (j+1) (prefixPoint j ω)) (prefixCrossing j ω) s he.1
  obtain ⟨z,hz,W,hW,hfit⟩ := hv.1.2
  exact hmin.2 ⟨hv.1.1,z,hz,W,hW.trans hs,hfit.trans he.2⟩

#print axioms gaussian_first_dip_after_deadlines
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
