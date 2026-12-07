import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros.DiskCounts
import GaloisForLFunctions.RHTower.RiemannGaussian.FiniteToEntireLocalDivisor

/-! # Which zeta zeros can finite measurements locate? -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
open Filter Metric Set Topology GaloisForLFunctions.HTGeometry RiemannGaussian

/-- Around each nontrivial zero there are arbitrarily small disks in which all
sufficiently large finite traces count its analytic multiplicity. -/
theorem recover_multiplicity {s : ℂ} (hs : s.re = 1/2) (ρ : NontrivialZetaZero) {r : ℝ}
    (hr : 0 < r) : ∃ R, 0 < R ∧ R < r ∧ ∀ᶠ N in atTop,
      (∀ z ∈ sphere ρ.val R, trace s N z ≠ 0) ∧
      zeroSumBall (trace s N) ρ.val R = (analyticZetaZeroMultiplicity ρ : ℂ) := by
  have inside : ρ.val ∈ strip := ⟨ρ.zero_lt_re,ρ.re_lt_one⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (open_strip.mem_nhds inside)
  obtain ⟨R,hR,hsmall,hiso,hint⟩ := AnalyticAt.exists_lt_circleIntegral_logDeriv_eq_order
    (analyticAt_riemannZeta_nontrivialZero ρ) (analyticOrderAt_riemannZeta_nontrivialZero_ne_top ρ)
    (lt_min hr hδ)
  have sub := (closedBall_subset_ball (hsmall.trans_le (min_le_right _ _))).trans hsub
  have boundary : ∀ z ∈ sphere ρ.val R, riemannZeta z ≠ 0 := by
    intro z hz
    apply hiso z (sphere_subset_closedBall hz)
    rintro rfl
    exact hR.ne (by simpa only [mem_sphere,dist_self] using hz)
  refine ⟨R,hR,hsmall.trans_le (min_le_left _ _),?_⟩
  have count : zeroSumBall riemannZeta ρ.val R = (analyticZetaZeroMultiplicity ρ : ℂ) := by
    unfold zeroSumBall
    rw [hint]
    push_cast
    rw [mul_assoc,mul_div_cancel_right₀ _ twoPiI_ne_zero]
    rfl
  simpa only [count] using critical_disk hs hR sub boundary

/-- A positive count gives a genuine root of the finite exponential sum for every
sufficiently large cutoff, inside any prescribed neighborhood. -/
theorem recover_zero {s : ℂ} (hs : s.re = 1/2) (ρ : NontrivialZetaZero) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N in atTop, ∃ z ∈ ball ρ.val r, trace s N z = 0 := by
  obtain ⟨R,hR,hle,ev⟩ := recover_multiplicity hs ρ hr
  filter_upwards [ev] with N hN
  obtain ⟨Z,interior,roots,total⟩ := exists_zeroSet_zeroSumBall hR (lt_add_one R)
    isOpen_univ (subset_univ _) (holomorphic s N).differentiableOn hN.1
  have nz : Z.Nonempty := by
    by_contra empty
    have noTerms : (∑ z ∈ Z, (zeroMult (trace s N) z : ℂ)) = 0 :=
      Finset.sum_eq_zero fun z hz => (empty ⟨z,hz⟩).elim
    have e := hN.2.symm.trans (total.trans noTerms)
    exact (Nat.cast_ne_zero.mpr (analyticZetaZeroMultiplicity_positive ρ).ne') e
  obtain ⟨z,hz⟩ := nz
  exact ⟨z,ball_subset_ball hle.le (interior z hz),(roots z (interior z hz)).mpr hz⟩

/-- RH in terms of zeros of finite measurements alone. In every compact subset of
the strip disjoint from the isometry line, every sufficiently large cutoff is zero-free. -/
theorem rh_iff_finite_zero_free {s : ℂ} (hs : s.re = 1/2) :
    RiemannHypothesis ↔ ∀ K : Set ℂ, IsCompact K → K ⊆ strip →
      (∀ z ∈ K, z.re ≠ 1/2) → ∀ᶠ N in atTop, ∀ z ∈ K, trace s N z ≠ 0 := by
  rw [rh_iff_trace_zero_forces_isometry]
  constructor
  · intro h K compact sub away
    apply critical_zero_free hs compact sub
    intro z hz root
    let p : OpenStrip := ⟨z,sub hz⟩
    exact away z hz ((split_isometric_iff z).mp (h p ((adjacentTrace_zero_iff p).mpr root)))
  · intro h p zero
    apply (split_isometric_iff _).mpr
    by_contra off
    let U := strip ∩ Complex.re ⁻¹' ({1/2}ᶜ : Set ℝ)
    have hU : IsOpen U := open_strip.inter (isClosed_singleton.isOpen_compl.preimage Complex.continuous_re)
    have hp : p.val ∈ U := ⟨p.2,off⟩
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    have small : closedBall p.val (r/2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans sub
    have exclude := h _ (isCompact_closedBall p.val (r/2)) (fun _ hz => (small hz).1)
      (fun _ hz => (small hz).2)
    let ρ : NontrivialZetaZero := ⟨p.val,zeta_zero p.2 ((adjacentTrace_zero_iff p).mp zero)⟩
    have hit := recover_zero hs ρ (half_pos hr)
    obtain ⟨N,absent,z,hz,vanishes⟩ := (exclude.and hit).exists
    exact absent z (ball_subset_closedBall hz) vanishes

#print axioms recover_multiplicity
#print axioms recover_zero
#print axioms rh_iff_finite_zero_free
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
