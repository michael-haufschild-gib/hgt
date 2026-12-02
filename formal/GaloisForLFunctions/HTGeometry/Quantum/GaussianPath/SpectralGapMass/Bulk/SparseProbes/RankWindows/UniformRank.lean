import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction

/-! # Uniform sharp rank fractions through any bounded physical time horizon -/

open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private relative_norm from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RelativeHaar
open private retained_fraction from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.RankFraction
noncomputable section

/-- Finitely many harmonics test the mass of a fixed continuity arc of Haar. -/
private theorem finite_modes {a η : ℝ} (ha : a∈Ioo (0:ℝ) Real.pi) (hη : 0<η) :
    ∃ k : ℕ, ∀ μ : ProbabilityMeasure Angle,
      (∀ p<k, ‖∫ z, fourier ((p+1:ℕ):ℤ) z ∂(μ : Measure Angle)‖≤1/((k:ℝ)+1)) →
      |(μ : Measure Angle).real {z | chord z≤2*Real.sin (a/2)}-a/Real.pi|<η := by
  by_contra! bad
  choose μ hm hh using bad
  have hlim := PhysicalTimes.haar_of_positive_moments μ (fun p => by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop p] with k hk
    exact hm k p hk)
  have h := Metric.tendsto_nhds.mp (chord_mass_of_haar μ hlim ha) η hη
  obtain ⟨k,hk⟩ := h.exists
  exact (hh k).not_gt (by simpa only [Real.dist_eq] using hk)

private theorem finite_uniform_decay (k : ℕ) (T κ : ℝ) (hκ : 0<κ) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ, A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ C : TwoQubitCircuit (n+2),
      (C.gateCount:ℝ)≤c*(n+2:ℕ) → ∀ p<k,
      ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)^(p+1))‖<κ := by
  induction k with
  | zero =>
    exact ⟨1,1,zero_lt_one,zero_lt_one,Eventually.of_forall fun _ => Eventually.of_forall
      fun _ _ _ _ _ _ p hp => (Nat.not_lt_zero p hp).elim⟩
  | succ k ih =>
    obtain ⟨A,c,hA,hc,h⟩ := ih
    obtain ⟨B,d,hB,hd,g⟩ := gaussian_bounded_relative_mode (k+1) (Nat.succ_pos _) (T:=T) hκ
    refine ⟨max A B,min c d,hA.trans_le (le_max_left ..),lt_min hc hd,?_⟩
    filter_upwards [h,g] with ω hw gw
    filter_upwards [hw,gw] with n hn gn
    intro t ht hT C hC p hp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt|rfl
    · exact hn t ((le_max_left ..).trans ht) hT C (hC.trans (mul_le_mul_of_nonneg_right
        (min_le_left ..) (Nat.cast_nonneg _))) p hlt
    · exact gn t ((le_max_right ..).trans ht) hT C (hC.trans (mul_le_mul_of_nonneg_right
        (min_le_right ..) (Nat.cast_nonneg _)))

/-- The error in the discarded fraction fixes a deterministic time threshold
and a positive admissible gate density, uniformly on each frozen prefix. -/
theorem gaussian_uniform_tail_rank (T : ℝ) {a η : ℝ} (ha : a∈Ioo (0:ℝ) Real.pi) (hη : 0<η) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (t : ℝ), A≤(n+2:ℕ)*t^2 → |t|≤T → ∀ C : TwoQubitCircuit (n+2),
      (C.gateCount:ℝ)≤c*(n+2:ℕ) → ∀ (z : ℂ) (hz : ‖z‖=1),
        let U := relativeUnitary (pathPauliDisorderShell ω n) C t z hz
        |(tailRank U (2*Real.sin (a/2)):ℝ)/(2:ℝ)^(n+2)-(1-a/Real.pi)|<η := by
  obtain ⟨k,hk⟩ := finite_modes ha hη
  obtain ⟨A,c,hA,hc,h⟩ := finite_uniform_decay k T _ (by positivity : 0<1/((k:ℝ)+1))
  refine ⟨A,c,hA,hc,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro t ht hT C hC z hz U
  have hh := hk (spectralLaw U) (fun p hp => by
    rw [spectral_moment,show U=relativeUnitary _ _ _ _ _ from rfl,relative_norm]
    exact (hn t ht hT C hC p hp).le)
  rw [retained_fraction,←abs_neg] at hh
  apply lt_of_eq_of_lt _ hh
  congr 1
  ring

#print axioms gaussian_uniform_tail_rank
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
