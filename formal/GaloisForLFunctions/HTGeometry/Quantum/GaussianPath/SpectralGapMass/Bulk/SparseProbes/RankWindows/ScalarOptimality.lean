import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.CriticalRanks

/-! # An optimal scalar phase attains the critical rank threshold -/

open MeasureTheory Matrix Set Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private ranked_limit from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.CriticalRanks
noncomputable section

/-- The empty circuit can place its comparison phase at any point of the circle. -/
private theorem empty_frame (N : ℕ) (b : Angle) :
    ∃ z : ℂ, ∃ hz : ‖z‖=1, spectralLaw (inverseFrame (TwoQubitCircuit.one N) z hz)=diracProba b := by
  let w : ℂ := b.toCircle
  have hw : ‖w‖=1 := Circle.norm_coe _
  refine ⟨star w,by rwa [norm_star],?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply addCircle_measure_eq_of_nat_fourier_integral_eq
  intro p
  rw [spectral_moment,diracProba,ProbabilityMeasure.coe_mk,integral_dirac]
  change regTrace ((star (star w • (TwoQubitCircuit.one N).eval.val))^p)=_
  rw [TwoQubitCircuit.one_eval,OneMemClass.coe_one,star_smul,star_star,star_one,smul_pow,one_pow]
  simp only [regTrace,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _
      (pow_ne_zero _ (by norm_num : (2:ℂ)≠0)),fourier_apply,AddCircle.toCircle_zsmul,
    zpow_natCast,Circle.coe_pow,w]

private theorem dirac_cap (x : NNReal) (b : Angle) (a : ℝ) :
    (sumLaw (diracProba b) (wrapped x) : Measure Angle) (cap a) =
      (wrapped x : Measure Angle) ((fun y => b+y) ⁻¹' cap a) := by
  have hs := (closed_cap a).measurableSet
  rw [sumLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply continuous_add.measurable hs,
    ProbabilityMeasure.toMeasure_prod,Measure.prod_apply (continuous_add.measurable hs),
    diracProba,ProbabilityMeasure.coe_mk,lintegral_dirac]
  rfl

/-- Every discarded fraction strictly above the Gaussian threshold is attained
by zero gates with a choice of global phase. This matches the floor against
all disorder-dependent sublinear circuits at the same tolerance. -/
theorem gaussian_empty_critical_rank :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (t : ℕ→ℝ) (x : NNReal), x≠0 →
      Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop (𝓝 (x:ℝ)) →
      ∀ a∈Ioo (0:ℝ) Real.pi, ∀ β>1-(peak x a).toReal, ∃ z : ℕ→ℂ, ∃ hz : ∀ n, ‖z n‖=1,
        ∀ᶠ n : ℕ in atTop, (tailRank (relativeUnitary (pathPauliDisorderShell ω n)
          (TwoQubitCircuit.one (n+2)) (t n) (z n) (hz n)) (2*Real.sin (a/2)):ℝ)/(2:ℝ)^(n+2)<β := by
  filter_upwards [gaussian_critical_relative_spectrum] with ω hw
  intro t x hx ht a ha β hβ
  obtain ⟨b,hb⟩ : ∃ b : Angle, 1-β<(wrapped x : Measure Angle).real ((fun y => b+y) ⁻¹' cap a) := by
    by_contra! h
    have hh : (peak x a).toReal≤1-β := by
      rw [peak,ENNReal.toReal_iSup fun _ => measure_ne_top _ _]
      exact ciSup_le h
    linarith only [hβ,hh]
  let C (n : ℕ) := TwoQubitCircuit.one (n+2)
  choose z hz hW using fun n : ℕ => empty_frame (n+2) b
  refine ⟨z,hz,?_⟩
  have hc : Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) := by
    simpa only [C,TwoQubitCircuit.one,Nat.cast_zero,zero_div] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  have hlim := hw C t x ht hc z hz id tendsto_id (diracProba b) (by
    simpa only [id_eq,C,hW] using (tendsto_const_nhds (x:=diracProba b) (f:=atTop (α:=ℕ))))
  have hr := ranked_limit hx ha _ hlim
  have hmean : 1-(sumLaw (diracProba b) (wrapped x) : Measure Angle).real (cap a)<β := by
    rw [measureReal_def,dirac_cap]
    dsimp only [measureReal_def] at hb
    linarith only [hb]
  exact hr.eventually_lt_const hmean

#print axioms gaussian_empty_critical_rank
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
