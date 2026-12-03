import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.GaussianArcs
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Sharp fraction of singular directions needed on the critical ascent -/

open MeasureTheory Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private retained_fraction from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction
noncomputable section

private theorem ranked_limit {x : NNReal} (hx : x≠0) {a : ℝ} (ha : a∈Ioo (0:ℝ) Real.pi)
    {N : ℕ→ℕ} (V : (j : ℕ)→unitary (Matrix (Fin (N j)→Bool) (Fin (N j)→Bool) ℂ))
    {ν : ProbabilityMeasure Angle} (h : Tendsto (fun j => spectralLaw (V j)) atTop (𝓝 (sumLaw ν (wrapped x)))) :
    Tendsto (fun j => (tailRank (V j) (2*Real.sin (a/2)):ℝ)/(2:ℝ)^(N j)) atTop
      (𝓝 (1-(sumLaw ν (wrapped x) : Measure Angle).real (cap a))) := by
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (sum_cap_continuity ν hx ha)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hh
  change Tendsto (fun j => (spectralLaw (V j) : Measure Angle).real (cap a)) _ _ at hr
  exact (hr.const_sub 1).congr fun j => by rw [cap,retained_fraction,sub_sub_cancel]

/-- No choice of a sublinear circuit and phase can keep more than the largest
Gaussian arc mass at Kt²→x. The circuit may depend on the entire disorder. -/
theorem gaussian_critical_rank_floor :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ) (x : NNReal),
      x≠0 → Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop (𝓝 (x:ℝ)) →
      Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) →
      ∀ (z : ℕ→ℂ) (hz : ∀ n, ‖z n‖=1) (a : ℝ), a∈Ioo (0:ℝ) Real.pi → ∀ β<1-(peak x a).toReal,
        ∀ᶠ n : ℕ in atTop, β < (tailRank (relativeUnitary (pathPauliDisorderShell ω n)
          (C n) (t n) (z n) (hz n)) (2*Real.sin (a/2)):ℝ)/(2:ℝ)^(n+2) := by
  filter_upwards [gaussian_critical_relative_spectrum] with ω hw
  intro C t x hx ht hc z hz a ha β hβ
  let U (n) := relativeUnitary (pathPauliDisorderShell ω n) (C n) (t n) (z n) (hz n)
  by_contra bad
  obtain ⟨f,hf,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  obtain ⟨ν,g,hg,hν⟩ := CompactSpace.tendsto_subseq (fun j => spectralLaw
    (inverseFrame (C (f j)) (z (f j)) (hz (f j))))
  let q := f ∘ g
  have hlim := hw C t x ht hc z hz q (hf.comp hg.tendsto_atTop) ν hν
  have hr := ranked_limit hx ha (fun j => U (q j)) hlim
  have hpeak := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ((peak_le_one x a).trans_lt ENNReal.one_lt_top).ne).mpr
    (sum_cap_le ν x a)
  have hlt := hr.eventually_const_lt (hβ.trans_le (sub_le_sub_left hpeak 1))
  obtain ⟨j,hj⟩ := hlt.exists
  exact hbad (g j) hj

#print axioms gaussian_critical_rank_floor
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
