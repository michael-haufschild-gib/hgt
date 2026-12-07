import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros.LocalLimits
import GaloisForLFunctions.HTGeometry.ZeroDivisorCount
import GaloisForLFunctions.RHTower.RiemannGaussian.RiemannXiSuzukiPositiveCriticalStripEtaFlux
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Finite zero counts for observed partition functions -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
open Filter Metric Set Topology GaloisForLFunctions.HTGeometry

abbrev strip := {z : ℂ | 0 < z.re ∧ z.re < 1}

theorem open_strip : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

private theorem bigger_disk {c : ℂ} {r : ℝ} (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U)
    (sub : closedBall c r ⊆ U) : ∃ R, r < R ∧ closedBall c R ⊆ U := by
  obtain ⟨δ,hδ,hs⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open hU sub
  rw [cthickening_closedBall hδ.le hr.le] at hs
  exact ⟨δ+r,by linarith only [hδ],hs⟩

/-- Uniform convergence on a slightly larger disk transfers both boundary nonvanishing
and the exact number of interior zeros, with analytic multiplicity. -/
theorem disk_stability {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ N, DifferentiableOn ℂ (F N) U)
    (hg : DifferentiableOn ℂ g U)
    (lim : TendstoLocallyUniformlyOn F g atTop U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (sub : closedBall c r ⊆ U) (hne : ∀ z ∈ sphere c r, g z ≠ 0) :
    ∀ᶠ N in atTop, (∀ z ∈ sphere c r, F N z ≠ 0) ∧
      zeroSumBall (F N) c r = zeroSumBall g c r := by
  obtain ⟨R,hR,hs⟩ := bigger_disk hr hU sub
  obtain ⟨ε,hε,stable⟩ := exists_eps_zeroSumBall_eq hr hR hU hs hg hne
  have uni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall c R)).mp
    (lim.mono hs)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni ε hε] with N hN
  apply stable _ (hF N)
  intro z hz
  simpa only [dist_eq_norm,norm_sub_rev] using (hN z hz).le

/-- A compact set avoiding the limiting zeros eventually contains no finite zeros. -/
theorem compact_nonzero {S : ℕ → ℂ} {g : ℂ → ℂ} {K U : Set ℂ} (hK : IsCompact K)
    (sub : K ⊆ U) (hg : ContinuousOn g K)
    (lim : TendstoLocallyUniformlyOn (fun N => trace (S N) N) g atTop U)
    (hne : ∀ z ∈ K, g z ≠ 0) : ∀ᶠ N in atTop, ∀ z ∈ K, trace (S N) N z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨w,hw,hmin⟩ := hK.exists_isMinOn ne hg.norm
  have uni := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (lim.mono sub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni _ (norm_pos_iff.mpr (hne w hw))] with N hN
  intro z hz hzero
  have close := hN z hz
  rw [hzero,dist_zero_right] at close
  exact (not_lt_of_ge (hmin hz)) close

theorem left_zero_free {s : ℂ} (hs : s.re < 1/2) {K : Set ℂ} (hK : IsCompact K) (sub : K ⊆ halfPlane) :
    ∀ᶠ N in atTop, ∀ z ∈ K, trace s N z ≠ 0 :=
  compact_nonzero hK sub continuousOn_const (left_uniform hs) fun _ _ => one_ne_zero

theorem eta_zero {z : ℂ} (hz : z ∈ strip) : RiemannGaussian.pairedEtaCore z = 0 ↔ riemannZeta z = 0 := by
  have h := adjacentTrace_zero_iff (⟨z,hz⟩ : OpenStrip)
  rwa [adjacentTrace_eq_eta] at h

private theorem zeta_diff : DifferentiableOn ℂ riemannZeta strip := by
  intro z hz
  apply (differentiableAt_riemannZeta _).differentiableWithinAt
  intro he
  exact hz.2.ne (congrArg Complex.re he)

theorem zeta_zero {z : ℂ} (hz : z ∈ strip) (zero : riemannZeta z = 0) :
    RiemannGaussian.IsNontrivialZetaZero z := by
  refine ⟨zero,?_,?_⟩
  · rintro ⟨n,hn⟩
    have h := hz.1
    rw [hn] at h
    norm_num [Complex.mul_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro he
    exact hz.2.ne (congrArg Complex.re he)

private theorem eta_diff : DifferentiableOn ℂ RiemannGaussian.pairedEtaCore strip :=
  RiemannGaussian.analyticOnNhd_pairedEtaCore.differentiableOn.mono fun _ h => h.1

theorem critical_zero_free {s : ℂ} (hs : s.re=1/2) {K : Set ℂ} (hK : IsCompact K) (sub : K ⊆ strip)
    (hne : ∀ z ∈ K, riemannZeta z ≠ 0) : ∀ᶠ N in atTop, ∀ z ∈ K, trace s N z ≠ 0 :=
  compact_nonzero hK (fun _ hz => (sub hz).1) (eta_diff.continuousOn.mono sub)
    (critical_uniform hs) fun z hz e => hne z hz ((eta_zero (sub hz)).mp e)

/-- The nonvanishing eta factor preserves each multiplicity inside the strip. -/
theorem eta_disk_eq {c : ℂ} {r : ℝ} (hr : 0 < r) (sub : closedBall c r ⊆ strip)
    (hne : ∀ z ∈ sphere c r, riemannZeta z ≠ 0) :
    zeroSumBall RiemannGaussian.pairedEtaCore c r = zeroSumBall riemannZeta c r := by
  classical
  obtain ⟨R,hR,big⟩ := bigger_disk hr open_strip sub
  have etaNe : ∀ z ∈ sphere c r, RiemannGaussian.pairedEtaCore z ≠ 0 :=
    fun z hz e => hne z hz ((eta_zero (sub (sphere_subset_closedBall hz))).mp e)
  obtain ⟨A,inA,zerosA,countA⟩ := exists_zeroSet_zeroSumBall hr hR open_strip big eta_diff etaNe
  obtain ⟨B,inB,zerosB,countB⟩ := exists_zeroSet_zeroSumBall hr hR open_strip big zeta_diff hne
  have same : A=B := by
    ext z
    constructor
    · intro h
      have inside := inA z h
      exact (zerosB z inside).mp ((eta_zero (sub (ball_subset_closedBall inside))).mp ((zerosA z inside).mpr h))
    · intro h
      have inside := inB z h
      exact (zerosA z inside).mp ((eta_zero (sub (ball_subset_closedBall inside))).mpr ((zerosB z inside).mpr h))
  rw [countA,countB,same]
  apply Finset.sum_congr rfl
  intro z hz
  have inside := inB z hz
  have zz := zeta_zero (sub (ball_subset_closedBall inside)) ((zerosB z inside).mpr hz)
  have order := RiemannGaussian.analyticOrderAt_pairedEtaCore_eq_riemannZeta ⟨z,zz⟩
  exact congrArg (fun n => (n.toNat : ℂ)) order

/-- Every sufficiently large cutoff recovers the full zeta zero count in every interior
disk with zero-free boundary. This holds equally for even and odd cutoffs. -/
theorem critical_disk {s c : ℂ} (hs : s.re=1/2) {r : ℝ} (hr : 0 < r) (sub : closedBall c r ⊆ strip)
    (hne : ∀ z ∈ sphere c r, riemannZeta z ≠ 0) :
    ∀ᶠ N in atTop, (∀ z ∈ sphere c r, trace s N z ≠ 0) ∧
      zeroSumBall (trace s N) c r = zeroSumBall riemannZeta c r := by
  rw [←eta_disk_eq hr sub hne]
  exact disk_stability open_strip (fun N => (holomorphic s N).differentiableOn) eta_diff
    ((critical_uniform hs).mono (fun _ h => h.1)) hr sub
    fun z hz e => hne z hz ((eta_zero (sub (sphere_subset_closedBall hz))).mp e)

#print axioms critical_disk
#print axioms left_zero_free
#print axioms critical_zero_free
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.FiniteZeros
