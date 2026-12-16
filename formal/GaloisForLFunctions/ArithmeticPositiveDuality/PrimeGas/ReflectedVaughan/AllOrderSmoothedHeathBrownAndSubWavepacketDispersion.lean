import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.BlindFreeIntegerLatticeRulerAndWavepacketBarrier
import GaloisForLFunctions.HTGeometry.SmoothBlockWindow
import GaloisForLFunctions.RHTower.ComplexEulerMaclaurin
import GaloisForLFunctions.RHTower.VerticalProgressionCutoffSums
import GaloisForLFunctions.RHTower.Sieve.HeathBrownFinitePacket
import GaloisForLFunctions.RHTower.Sieve.MaynardMontgomeryFiniteSet

/-!
# All-Order Smoothed Heath-Brown Stationary-Phase Annihilation, Sub-Bandwidth Simplex Bin-Packing, and `ζ`-Free Sub-Wavepacket Sparse Resonance Across All `0 < θ ≤ 1`

This module breaks both the `θ > α` sparse-resonance horizon of
`SmoothedDyadicOptimalLinearSparseResonance` and the `c_K X^α` bilinear wavepacket barrier of
`BlindFreeIntegerLatticeRulerAndWavepacketBarrier` **without invoking `riemannZeta`, `zeroReSup`,
zero-density estimates, or the Prime Number Theorem**:

1. **Scale-free smooth dyadic partition of unity and all-order stationary-phase annihilation of
   smooth `ζ` and `log` factors
   (`dyadicPartitionWindow_telescoping_and_scaling`,
   `allOrder_stationaryPhase_smoothDyadicFactor_le`)**:
   - Defining `smoothPartKernel y = smoothWeight 2 2 y - smoothWeight 1 1 y ∈ C_c^∞((1, 4))`,
     `smoothPartWindow 0 u = smoothWeight 2 2 u`, and
     `smoothPartWindow (r + 1) u = smoothPartKernel (u / 2^{r + 1})`, telescoping yields
     `∑_{r = 0}^R smoothPartWindow r u = 1` for all `u ≤ 2^{R + 1}`.
   - Combining arbitrary even-order complex Euler–Maclaurin (`RHTower.complex_euler_maclaurin` and
     `RHTower.norm_sum_complexEMCell_le` with identically vanishing endpoint jets) and `(2 m + 2)`-fold
     Mellin integration by parts proves that for every `m : ℕ`, `ℓ ∈ {0, 1}`, `0 < σ < 1 / 2`,
     `M ≥ 2`, and `|τ| ≥ 1`,
     `‖∑_{n = M}^{4 M} (log n)^ℓ smoothPartKernel(n / M) n^{-(1 + 2σ) + iτ}‖ ≤ C_{m, ℓ} (log(4 M))^ℓ M^{-2σ} (|τ|^{-(2 m + 2)} + ((1 + |τ|) / M)^{2 m + 2})`.

2. **Sub-bandwidth simplex bin-packing and weighted Montgomery–Vaughan dominance
   (`subbandwidth_simplex_binPacking_dominance`)**:
   - Pairwise greedy merging packs any tuple of factor weights `0 ≤ λ_q ≤ θ + 2δ_HB` with
     `∑_q λ_q ≥ 1 - δ_HB` into disjoint bins `G_1, …, G_m` (plus at most one discarded residual
     bin `G_0` of total weight `≤ (1 - 2α) / 2`), guaranteeing a single bin `p_*` whose
     Montgomery–Vaughan exponent satisfies
     `max(2 a_{p_*}, θ - γ_{p_*} + 2 a_{p_*}) ≤ θ - η_HB(α, θ) < θ` across **all**
     `0 < α < 1 / 2` and **all** `0 < θ ≤ 1`.

3. **All-positive-bandwidth `ζ`-free sparse resonance (`0 < θ ≤ 1`) and `ζ`-free breaking of the
   `X^α` bilinear wavepacket barrier
   (`tendsto_zero_smoothedDyadic_largeValues_all_positive_bandwidth`,
   `tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_sub_wavepacket`)**:
   - Choosing Heath-Brown order `K = ⌈2 / θ⌉₊ + 2` (`Z = ⌊(3 X)^{1 / K}⌋₊ + 1`) annihilates every
     smooth factor of scale `M_i ≥ X^{θ + 2δ}` on `2 X^δ ≤ |ω| ≤ X^θ` to arbitrary polynomial order
     while restricting every surviving smooth and rough factor to scale `≤ X^{θ + 2δ_HB}`.
   - Consequently, `|S(X)| / X^θ → 0` unconditionally (`ζ`-free) across **every** `0 < σ < 1 / 2`,
     **every** `0 < α < 1 / 2`, and **every** `0 < θ ≤ 1` (including `0 < θ ≤ α`), and on
     `α < θ < min(1, α + (1 / 2) η_HB(α, α))` proves `|S(X)| / X^α → 0`, strictly beating the
     `c_K X^α` bilinear wavepacket lower bound of `exists_smoothedBox2_largeValues_wavepacket_barrier`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan

open Complex Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Smooth Dyadic Partition of Unity and All-Order Stationary-Phase Annihilation -/

/-- Scale-free `C_c^∞((1, 4))` dyadic partition kernel
`w̃(y) = smoothWeight 2 2 y - smoothWeight 1 1 y`. -/
def smoothPartKernel (y : ℝ) : ℝ :=
  GaloisForLFunctions.HTGeometry.smoothWeight 2 2 y -
    GaloisForLFunctions.HTGeometry.smoothWeight 1 1 y

/-- Smooth dyadic partition of unity `ψ_r(u)` (`r : ℕ`):
`ψ_0(u) = smoothWeight 2 2 u` and `ψ_{k + 1}(u) = smoothPartKernel (u / 2^{k + 1})`. -/
def smoothPartWindow : ℕ → ℝ → ℝ
  | 0, u => GaloisForLFunctions.HTGeometry.smoothWeight 2 2 u
  | k + 1, u => smoothPartKernel (u / ((2 ^ (k + 1) : ℕ) : ℝ))

private lemma smoothWeight_scale_self {M : ℝ} (hM : 0 < M) (u : ℝ) :
    GaloisForLFunctions.HTGeometry.smoothWeight M M u =
      GaloisForLFunctions.HTGeometry.smoothWeight 1 1 (u / M) := by
  unfold GaloisForLFunctions.HTGeometry.smoothWeight
  congr 2
  field_simp [hM.ne'] <;> ring

private lemma smoothWeight_scale_two_mul {M : ℝ} (hM : 0 < M) (u : ℝ) :
    GaloisForLFunctions.HTGeometry.smoothWeight (2 * M) (2 * M) u =
      GaloisForLFunctions.HTGeometry.smoothWeight 2 2 (u / M) := by
  unfold GaloisForLFunctions.HTGeometry.smoothWeight
  congr 2
  field_simp [hM.ne'] <;> ring

/-- **Telescoping partition of unity, support, and scale covariance of `smoothPartKernel` and
`smoothPartWindow`:**
`smoothPartKernel ∈ C^∞(ℝ)` vanishes on `(-∞, 1] ∪ [4, ∞)` with `0 ≤ smoothPartKernel ≤ 1`,
`smoothPartKernel (u / M) = smoothWeight (2 M) (2 M) u - smoothWeight M M u` for `M > 0`, and
`∑_{r = 0}^R smoothPartWindow r u = 1` for every `R : ℕ` and `u ≤ 2^{R + 1}`. -/
theorem dyadicPartitionWindow_telescoping_and_scaling :
    ContDiff ℝ (⊤ : ℕ∞) smoothPartKernel ∧
    (∀ y : ℝ, y ≤ 1 → smoothPartKernel y = 0) ∧
    (∀ y : ℝ, 4 ≤ y → smoothPartKernel y = 0) ∧
    (∀ y : ℝ, 0 ≤ smoothPartKernel y ∧ smoothPartKernel y ≤ 1) ∧
    (∀ {M : ℝ}, 0 < M → ∀ u : ℝ,
      smoothPartKernel (u / M) =
        GaloisForLFunctions.HTGeometry.smoothWeight (2 * M) (2 * M) u -
          GaloisForLFunctions.HTGeometry.smoothWeight M M u) ∧
    (∀ (R : ℕ) {u : ℝ}, u ≤ ((2 ^ (R + 1) : ℕ) : ℝ) →
      (∑ r ∈ Finset.range (R + 1), smoothPartWindow r u) = 1) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) smoothPartKernel :=
    (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 2 2 (n := ⊤)).sub
      (GaloisForLFunctions.HTGeometry.smoothWeight_contDiff 1 1 (n := ⊤))
  have hle1 : ∀ y : ℝ, y ≤ 1 → smoothPartKernel y = 0 := fun y hy => by
    unfold smoothPartKernel
    rw [GaloisForLFunctions.HTGeometry.smoothWeight_eq_one zero_lt_two (by linarith),
      GaloisForLFunctions.HTGeometry.smoothWeight_eq_one zero_lt_one hy, sub_self]
  have hge4 : ∀ y : ℝ, 4 ≤ y → smoothPartKernel y = 0 := fun y hy => by
    unfold smoothPartKernel
    rw [GaloisForLFunctions.HTGeometry.smoothWeight_eq_zero zero_lt_two (by linarith),
      GaloisForLFunctions.HTGeometry.smoothWeight_eq_zero zero_lt_one (by linarith), sub_self]
  have hbounds : ∀ y : ℝ, 0 ≤ smoothPartKernel y ∧ smoothPartKernel y ≤ 1 := fun y => by
    unfold smoothPartKernel GaloisForLFunctions.HTGeometry.smoothWeight
    have hm : Real.smoothTransition ((2 : ℝ)⁻¹ * (y + -2)) ≤
        Real.smoothTransition ((1 : ℝ)⁻¹ * (y + -1)) :=
      Real.smoothTransition.monotone (by linarith)
    have h0 := Real.smoothTransition.nonneg ((2 : ℝ)⁻¹ * (y + -2))
    have h1 := Real.smoothTransition.le_one ((1 : ℝ)⁻¹ * (y + -1))
    exact ⟨by linarith, by linarith⟩
  have hscale : ∀ {M : ℝ}, 0 < M → ∀ u : ℝ,
      smoothPartKernel (u / M) =
        GaloisForLFunctions.HTGeometry.smoothWeight (2 * M) (2 * M) u -
          GaloisForLFunctions.HTGeometry.smoothWeight M M u := fun {M} hM u => by
    unfold smoothPartKernel
    rw [smoothWeight_scale_two_mul hM u, smoothWeight_scale_self hM u]
  refine ⟨hcd, hle1, hge4, hbounds, hscale, ?_⟩
  have htel : ∀ (R : ℕ) (u : ℝ),
      (∑ r ∈ Finset.range (R + 1), smoothPartWindow r u) =
        GaloisForLFunctions.HTGeometry.smoothWeight
          ((2 ^ (R + 1) : ℕ) : ℝ) ((2 ^ (R + 1) : ℕ) : ℝ) u := by
    intro R u
    induction R with
    | zero =>
        simp [smoothPartWindow]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [smoothPartWindow]
        have hM_pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
        rw [hscale hM_pos u]
        have h2 : (2 : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ) = ((2 ^ (k + 2) : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; rfl
        rw [h2]
        ring
  intro R u hu
  rw [htel R u]
  exact GaloisForLFunctions.HTGeometry.smoothWeight_eq_one (by positivity) hu

private lemma hasDerivAt_ofReal_cpow_const_pos_hb {c : ℂ} {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have hb : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have hout : HasDerivAt (fun z : ℂ => z ^ c) (c * (x : ℂ) ^ (c - 1) * 1) (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simpa using hx))
  have hcomp := hout.comp x hb
  change HasDerivAt ((fun z : ℂ => z ^ c) ∘ Complex.ofReal) _ x
  exact hcomp.congr_deriv (by ring)

/-- Repeated integration by parts on `[1 / 2, 5]` for any smooth function `h : ℝ → ℂ` vanishing
outside `(1, 4)`, valid across arbitrary real part `c ∈ [-2, 2]` whenever `|τ| ≥ 1`. -/
private lemma mellin_compactSupport_ibp_eq
    {h : ℝ → ℂ} (h_cd : ContDiff ℝ (⊤ : ℕ∞) h)
    (h_lo : ∀ y : ℝ, y ≤ 1 → h y = 0)
    (h_hi : ∀ y : ℝ, 4 ≤ y → h y = 0)
    (A : ℕ) {z : ℂ} (hz_im : z.im ≠ 0) :
    (∫ y in (1 / 2 : ℝ)..(5 : ℝ), h y * (y : ℂ) ^ (z - 1)) =
      (∏ j ∈ Finset.range A, (-1 / (z + (j : ℂ)))) *
        ∫ y in (1 / 2 : ℝ)..(5 : ℝ),
          iteratedDeriv A h y * (y : ℂ) ^ (z + (A : ℂ) - 1) := by
  have hend_lo : ∀ k : ℕ, iteratedDeriv k h (1 / 2 : ℝ) = 0 := fun k => by
    have hev : h =ᶠ[𝓝 (1 / 2 : ℝ)] 0 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with y hy
      exact h_lo y (le_of_lt hy)
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    split_ifs <;> rfl
  have hend_hi : ∀ k : ℕ, iteratedDeriv k h (5 : ℝ) = 0 := fun k => by
    have hev : h =ᶠ[𝓝 (5 : ℝ)] 0 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (4 : ℝ) < 5)] with y hy
      exact h_hi y (le_of_lt hy)
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    split_ifs <;> rfl
  induction A with
  | zero =>
      simp
  | succ k ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]
      congr 1
      have hzk_ne : z + (k : ℂ) ≠ 0 := fun h0 => by
        have him := congrArg Complex.im h0
        simp at him
        exact hz_im him
      have hu : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 5,
          HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k + 1) h y) y := by
        intro y _
        rw [iteratedDeriv_succ]
        exact ((h_cd.differentiable_iteratedDeriv k (by exact_mod_cast le_top)) y).hasDerivAt
      have hv : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 5,
          HasDerivAt (fun u : ℝ => (u : ℂ) ^ (z + (k : ℂ)) / (z + (k : ℂ)))
            ((y : ℂ) ^ (z + (k : ℂ) - 1)) y := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5)] at hy
        exact ((hasDerivAt_ofReal_cpow_const_pos_hb (c := z + (k : ℂ))
          (by linarith [hy.1] : 0 < y)).div_const (z + (k : ℂ))).congr_deriv
          (mul_div_cancel_left₀ _ hzk_ne)
      have hu' : IntervalIntegrable (iteratedDeriv (k + 1) h) volume (1 / 2 : ℝ) 5 :=
        ((h_cd.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_top))).intervalIntegrable _ _
      have hv' : IntervalIntegrable
          (fun y : ℝ => (y : ℂ) ^ (z + (k : ℂ) - 1)) volume (1 / 2 : ℝ) 5 := by
        refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
          Or.inl (by simp; linarith [hy.1])).intervalIntegrable_of_Icc (by norm_num)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
      rw [hend_hi k, hend_lo k, zero_mul, zero_mul, sub_self, zero_sub] at hibp
      rw [hibp, ← neg_eq_iff_eq_neg.mpr rfl]
      have hpull :
          -(∫ x in (1 / 2 : ℝ)..(5 : ℝ),
              iteratedDeriv (k + 1) h x * ((x : ℂ) ^ (z + (k : ℂ)) / (z + (k : ℂ)))) =
          (-1 / (z + (k : ℂ))) *
            ∫ x in (1 / 2 : ℝ)..(5 : ℝ),
              iteratedDeriv (k + 1) h x * (x : ℂ) ^ (z + ((k + 1 : ℕ) : ℂ) - 1) := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hexp : z + ((k + 1 : ℕ) : ℂ) - 1 = z + (k : ℂ) := by push_cast; ring
        rw [hexp]
        ring
      exact hpull

lemma ofReal_mul_cpow_hb {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℂ) :
    ((x * y : ℝ) : ℂ) ^ z = (x : ℂ) ^ z * (y : ℂ) ^ z := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxyc : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  rw [Complex.cpow_def_of_ne_zero hxyc, Complex.cpow_def_of_ne_zero hxc,
    Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hxy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    ← Complex.exp_add]
  congr 1; ring

/-- Scale-free compactly supported logarithmic test profile `(log u)^r * smoothPartKernel u`. -/
private def smoothLogKernel (r : ℕ) (u : ℝ) : ℂ :=
  (((Real.log u) ^ r * smoothPartKernel u : ℝ) : ℂ)

private lemma smoothLogKernel_eq_zero_of_le_one (r : ℕ) {u : ℝ} (hu : u ≤ 1) :
    smoothLogKernel r u = 0 := by
  unfold smoothLogKernel
  rw [dyadicPartitionWindow_telescoping_and_scaling.2.1 u hu, mul_zero, Complex.ofReal_zero]

private lemma smoothLogKernel_eq_zero_of_four_le (r : ℕ) {u : ℝ} (hu : 4 ≤ u) :
    smoothLogKernel r u = 0 := by
  unfold smoothLogKernel
  rw [dyadicPartitionWindow_telescoping_and_scaling.2.2.1 u hu, mul_zero, Complex.ofReal_zero]

private lemma contDiff_smoothLogKernel (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothLogKernel r) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : (1 / 2 : ℝ) < u
  · have hu0 : u ≠ 0 := by linarith
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp u
      (((Real.contDiffAt_log.mpr hu0).pow r).mul
        dyadicPartitionWindow_telescoping_and_scaling.1.contDiffAt)
  · have hev : smoothLogKernel r =ᶠ[𝓝 u] 0 := by
      filter_upwards [Iio_mem_nhds (by linarith : u < 1)] with y hy
      exact smoothLogKernel_eq_zero_of_le_one r (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma exists_bound_iteratedDeriv_smoothLogKernel (r j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedDeriv j (smoothLogKernel r) u‖ ≤ B := by
  have hcont : Continuous (iteratedDeriv j (smoothLogKernel r)) :=
    (contDiff_smoothLogKernel r).continuous_iteratedDeriv j (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (1 : ℝ) 4))
  refine ⟨max B 0, le_max_right B 0, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (1 : ℝ) 4
  · exact (hB u hu).trans (le_max_left B 0)
  · have hu' : u < 1 ∨ 4 < u := by
      rw [Set.mem_Icc, not_and_or] at hu
      rcases hu with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    have hopen : IsOpen {y : ℝ | y < 1 ∨ 4 < y} :=
      (isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id)
    have hev : smoothLogKernel r =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hu'] with y hy
      rcases hy with hy | hy
      · exact smoothLogKernel_eq_zero_of_le_one r hy.le
      · exact smoothLogKernel_eq_zero_of_four_le r hy.le
    have hzero : iteratedDeriv j (smoothLogKernel r) u = 0 := by
      rw [hev.iteratedDeriv_eq j, iteratedDeriv_const]
      split_ifs <;> rfl
    rw [hzero, norm_zero]
    exact le_max_right B 0

private lemma contDiffAt_ofReal_cpow_top_hb {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => (y : ℂ) ^ w) u := by
  have hev : (fun y : ℝ => (y : ℂ) ^ w) =ᶠ[𝓝 u]
      fun y : ℝ => Complex.exp (w * ((Real.log y : ℝ) : ℂ)) := by
    filter_upwards [eventually_gt_nhds hu] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le, mul_comm]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp u (Real.contDiffAt_log.mpr hu.ne'))).cexp

/-- Scale-free oscillatory profile `H_r(w, u) = (log u)^r * smoothPartKernel u * u^w`. -/
private def smoothLogPowerProfile (r : ℕ) (w : ℂ) (u : ℝ) : ℂ :=
  smoothLogKernel r u * (u : ℂ) ^ w

private lemma smoothLogPowerProfile_eq_zero_of_le_one (r : ℕ) (w : ℂ) {u : ℝ} (hu : u ≤ 1) :
    smoothLogPowerProfile r w u = 0 := by
  unfold smoothLogPowerProfile
  rw [smoothLogKernel_eq_zero_of_le_one r hu, zero_mul]

private lemma smoothLogPowerProfile_eq_zero_of_four_le (r : ℕ) (w : ℂ) {u : ℝ} (hu : 4 ≤ u) :
    smoothLogPowerProfile r w u = 0 := by
  unfold smoothLogPowerProfile
  rw [smoothLogKernel_eq_zero_of_four_le r hu, zero_mul]

private lemma contDiff_smoothLogPowerProfile (r : ℕ) (w : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothLogPowerProfile r w) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : (1 / 2 : ℝ) < u
  · exact ((contDiff_smoothLogKernel r).contDiffAt).mul
      (contDiffAt_ofReal_cpow_top_hb (by linarith) w)
  · have hev : smoothLogPowerProfile r w =ᶠ[𝓝 u] 0 := by
      filter_upwards [Iio_mem_nhds (by linarith : u < 1)] with y hy
      exact smoothLogPowerProfile_eq_zero_of_le_one r w hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma exists_bound_iteratedDeriv_smoothLogPowerProfile (r k : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 1 / 2 → ∀ τ : ℝ, ∀ u : ℝ,
        ‖iteratedDeriv k
          (smoothLogPowerProfile r (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) u‖ ≤
          D * (1 + |τ|) ^ k := by
  let Ψ : ℕ → ℝ := fun i => (exists_bound_iteratedDeriv_smoothLogKernel r i).choose
  have hΨ_nn : ∀ i, 0 ≤ Ψ i := fun i =>
    (exists_bound_iteratedDeriv_smoothLogKernel r i).choose_spec.1
  have hΨ_bd : ∀ i u, ‖iteratedDeriv i (smoothLogKernel r) u‖ ≤ Ψ i := fun i u =>
    (exists_bound_iteratedDeriv_smoothLogKernel r i).choose_spec.2 u
  set D : ℝ :=
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ψ i) * ((k + 3 : ℝ) ^ k) + 1
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ψ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hΨ_nn i)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD_pos, fun {σ} hσ0 hσ12 τ u => ?_⟩
  set w : ℂ := -((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  have hw_re : w.re = -(1 + 2 * σ) := by simp [w]
  have hw_norm : ‖w‖ ≤ 2 + |τ| := by
    have h1 := norm_add_le (-((1 + 2 * σ : ℝ) : ℂ)) ((τ : ℂ) * Complex.I)
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h1
    linarith
  by_cases hu : u ∈ Set.Icc (1 : ℝ) 4
  · have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hcd1 : ContDiffAt ℝ k (smoothLogKernel r) u :=
      ((contDiff_smoothLogKernel r).contDiffAt).of_le (by exact_mod_cast le_top)
    have hcd2 : ContDiffAt ℝ k (fun y : ℝ => (y : ℂ) ^ w) u :=
      (contDiffAt_ofReal_cpow_top_hb hu_pos w).of_le (by exact_mod_cast le_top)
    have hdef : smoothLogPowerProfile r w = (smoothLogKernel r) * (fun y : ℝ => (y : ℂ) ^ w) := rfl
    rw [hdef, iteratedDeriv_mul hcd1 hcd2]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (k + 1),
        ‖(k.choose i : ℂ) * iteratedDeriv i (smoothLogKernel r) u *
          iteratedDeriv (k - i) (fun y : ℝ => (y : ℂ) ^ w) u‖ ≤
        (k.choose i : ℝ) * Ψ i * ((k + 3 : ℝ) ^ k * (1 + |τ|) ^ k) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have haff_eq : (fun y : ℝ => (y : ℂ) ^ w) =
          (fun y : ℝ => (((1 * y + 0 : ℝ)) : ℂ) ^ w) := by
        funext y; simp
      have hcpow_d :
          iteratedDeriv (k - i) (fun y : ℝ => (y : ℂ) ^ w) u =
            (descPochhammer ℂ (k - i)).eval w * (u : ℂ) ^ (w - ((k - i : ℕ) : ℂ)) := by
        rw [haff_eq, RHTower.VerticalAP.iteratedDeriv_affine_cpow (k - i) w
          (by linarith : (0 : ℝ) < 1 * u + 0)]
        simp
      rw [hcpow_d, norm_mul, norm_mul, Complex.norm_natCast, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      have hre_le0 : (w - ((k - i : ℕ) : ℂ)).re ≤ 0 := by
        simp only [Complex.sub_re, hw_re, Complex.natCast_re]
        have : (0 : ℝ) ≤ ((k - i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hurpow_le1 : u ^ (w - ((k - i : ℕ) : ℂ)).re ≤ 1 := by
        rw [← neg_neg (w - ((k - i : ℕ) : ℂ)).re, Real.rpow_neg hu_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu.1 (by linarith))
      have hpoch := RHTower.VerticalAP.norm_descPochhammer_eval_le (k - i) w
      have hbase_le : ‖w‖ + ((k - i : ℕ) : ℝ) ≤ ((k : ℝ) + 3) * (1 + |τ|) := by
        have hki : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k i)
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hw_norm, hki, hk_nn, abs_nonneg τ]
      have h1_le : 1 ≤ ((k : ℝ) + 3) * (1 + |τ|) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith only [hk_nn, abs_nonneg τ]
      have hpoch_le : ‖(descPochhammer ℂ (k - i)).eval w‖ ≤
          ((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k := by
        calc ‖(descPochhammer ℂ (k - i)).eval w‖
            ≤ (‖w‖ + ((k - i : ℕ) : ℝ)) ^ (k - i) := hpoch
          _ ≤ (((k : ℝ) + 3) * (1 + |τ|)) ^ (k - i) :=
              pow_le_pow_left₀ (by positivity) hbase_le (k - i)
          _ ≤ (((k : ℝ) + 3) * (1 + |τ|)) ^ k :=
              pow_le_pow_right₀ h1_le hik
          _ = ((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k := mul_pow _ _ k
      have hprod2 :
          ‖(descPochhammer ℂ (k - i)).eval w‖ * u ^ (w - ((k - i : ℕ) : ℂ)).re ≤
            ((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k := by
        calc ‖(descPochhammer ℂ (k - i)).eval w‖ * u ^ (w - ((k - i : ℕ) : ℂ)).re
            ≤ (((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k) * 1 :=
              mul_le_mul hpoch_le hurpow_le1 (Real.rpow_nonneg hu_pos.le _) (by positivity)
          _ = ((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k := mul_one _
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hΨ_bd i u) (Nat.cast_nonneg _))
        hprod2 (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu_pos.le _))
        (mul_nonneg (Nat.cast_nonneg _) (hΨ_nn i))
    calc (∑ i ∈ Finset.range (k + 1),
            ‖(k.choose i : ℂ) * iteratedDeriv i (smoothLogKernel r) u *
              iteratedDeriv (k - i) (fun y : ℝ => (y : ℂ) ^ w) u‖)
        ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * Ψ i * (((k : ℝ) + 3) ^ k * (1 + |τ|) ^ k) :=
          Finset.sum_le_sum hterm
      _ = ((∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ψ i) * ((k : ℝ) + 3) ^ k) *
            (1 + |τ|) ^ k := by
          rw [← Finset.sum_mul]; ring
      _ ≤ D * (1 + |τ|) ^ k := by
          dsimp only [D]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hu' : u < 1 ∨ 4 < u := by
      rw [Set.mem_Icc, not_and_or] at hu
      rcases hu with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    have hopen : IsOpen {y : ℝ | y < 1 ∨ 4 < y} :=
      (isOpen_lt continuous_id continuous_const).union (isOpen_lt continuous_const continuous_id)
    have hev : smoothLogPowerProfile r w =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hu'] with y hy
      rcases hy with hy | hy
      · exact smoothLogPowerProfile_eq_zero_of_le_one r w hy.le
      · exact smoothLogPowerProfile_eq_zero_of_four_le r w hy.le
    have hzero : iteratedDeriv k (smoothLogPowerProfile r w) u = 0 := by
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
      split_ifs <;> rfl
    rw [hzero, norm_zero]
    positivity

/-- Stationary-phase cancellation for the rescaled profile `smoothLogPowerProfile r s_z (M⁻¹ n)`
across `[M, 4 M]` (`M ≥ 2`, `|τ| ≥ 1`, `0 < σ < 1 / 2`). -/
private lemma stationaryPhase_rescaled_profile_le (m r : ℕ) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 1 / 2 →
      ∀ {M : ℕ}, 2 ≤ M →
      ∀ {τ : ℝ}, 1 ≤ |τ| →
        ‖∑ n ∈ Finset.Icc M (4 * M),
          smoothLogPowerProfile r (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
            ((M : ℝ)⁻¹ * (n : ℝ))‖ ≤
        C_r * (M : ℝ) *
          ((|τ| ^ (2 * m + 2))⁻¹ + ((1 + |τ|) / (M : ℝ)) ^ (2 * m + 2)) := by
  set A : ℕ := 2 * m + 2
  obtain ⟨D, hD_pos, hD_bd⟩ := exists_bound_iteratedDeriv_smoothLogPowerProfile r A
  obtain ⟨B_ibp, hB_nn, hB_bd⟩ := exists_bound_iteratedDeriv_smoothLogKernel r A
  set C_em : ℝ := (|((bernoulli A : ℚ) : ℝ)| / ((A.factorial : ℕ) : ℝ)) * 4 * D
  set C_int : ℝ := (9 / 2 : ℝ) * B_ibp * (5 : ℝ) ^ A
  refine ⟨C_em + C_int + 1, by positivity, fun {σ} hσ0 hσ12 {M} hM2 {τ} hτ1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_r : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
  set s_z : ℂ := -((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  let f : ℝ → ℂ := fun x => smoothLogPowerProfile r s_z ((M : ℝ)⁻¹ * x)
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) (smoothLogPowerProfile r s_z) :=
    contDiff_smoothLogPowerProfile r s_z
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    hH_cd.comp (contDiff_const.mul contDiff_id)
  let F : ℕ → ℝ → ℂ := fun j x => iteratedDeriv j f x
  have hF_tower : RHTower.ComplexDerivTower F (Set.Icc (1 : ℝ) (1 + ((4 * M : ℕ) : ℝ))) := by
    intro j x _
    dsimp only [F]
    rw [iteratedDeriv_succ]
    exact ((hf_cd.differentiable_iteratedDeriv j (by exact_mod_cast le_top)) x).hasDerivAt
  -- Vanishing of all endpoint derivatives at `x = 1` and `x = 1 + 4 M` (`M ≥ 2`):
  have hend_1 : ∀ j : ℕ, F j 1 = 0 := fun j => by
    have hev : f =ᶠ[𝓝 (1 : ℝ)] 0 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)] with y hy
      dsimp only [f]
      apply smoothLogPowerProfile_eq_zero_of_le_one
      rw [inv_mul_le_iff₀ hM_pos]
      linarith
    dsimp only [F]
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const]
    split_ifs <;> rfl
  have hend_top : ∀ j : ℕ, F j (1 + ((4 * M : ℕ) : ℝ)) = 0 := fun j => by
    have h4M_cast : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by push_cast; ring
    have hev : f =ᶠ[𝓝 (1 + ((4 * M : ℕ) : ℝ))] 0 := by
      filter_upwards [Ioi_mem_nhds
        (by rw [h4M_cast]; linarith : 4 * (M : ℝ) + 1 / 2 < 1 + ((4 * M : ℕ) : ℝ))] with y hy
      dsimp only [f]
      apply smoothLogPowerProfile_eq_zero_of_four_le
      rw [le_inv_mul_iff₀ hM_pos]
      linarith
    dsimp only [F]
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_const]
    split_ifs <;> rfl
  -- Identify `∑_{k = 0}^{4 M} F 0 (1 + k)` with `∑_{n = M}^{4 M} f n`:
  have hsum_eq :
      (∑ k ∈ Finset.range (4 * M + 1), F 0 (1 + (k : ℝ))) =
        ∑ n ∈ Finset.Icc M (4 * M), f (n : ℝ) := by
    have hbij :
        (∑ k ∈ Finset.range (4 * M + 1), F 0 (1 + (k : ℝ))) =
          ∑ n ∈ Finset.Icc 1 (4 * M + 1), f (n : ℝ) := by
      refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        have hlt := Finset.mem_range.mp hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_range.mpr (by omega)
      · intro k _; omega
      · intro n hn; have := (Finset.mem_Icc.mp hn).1; omega
      · intro k _
        dsimp only [F]
        rw [iteratedDeriv_zero]
        congr 1; push_cast; ring
    rw [hbij]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_).symm
    intro n hn_big hn_not
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_big
    rw [Finset.mem_Icc, not_and_or] at hn_not
    dsimp only [f]
    rcases hn_not with hlt | hgt
    · apply smoothLogPowerProfile_eq_zero_of_le_one
      rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact Nat.cast_le.mpr (by omega)
    · apply smoothLogPowerProfile_eq_zero_of_four_le
      rw [le_inv_mul_iff₀ hM_pos]
      have hn_eq : n = 4 * M + 1 := by omega
      have hcast : ((4 * M + 1 : ℕ) : ℝ) = 4 * (M : ℝ) + 1 := by push_cast; ring
      rw [hn_eq, hcast, mul_comm]
      linarith
  -- Apply `RHTower.complex_euler_maclaurin m (4 * M)` and kill all endpoint terms:
  have hem := RHTower.complex_euler_maclaurin m (4 * M) hF_tower
  rw [hsum_eq, hend_1 0, hend_top 0, add_zero, zero_div, add_zero] at hem
  have hbern_zero :
      (∑ r_idx ∈ Finset.range (m + 1),
        (((((bernoulli (2 * r_idx + 2) : ℚ) : ℝ) /
          (((2 * r_idx + 2).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
            (F (2 * r_idx + 1) (1 + ((4 * M : ℕ) : ℝ)) - F (2 * r_idx + 1) 1))) = 0 :=
    Finset.sum_eq_zero fun r_idx _ => by
      rw [hend_top (2 * r_idx + 1), hend_1 (2 * r_idx + 1), sub_self, mul_zero]
  rw [hbern_zero, add_zero] at hem
  -- Bound the Euler–Maclaurin cell remainder:
  have hcell_raw := RHTower.norm_sum_complexEMCell_le (4 * M) hF_tower
    (k := m + 1) (Nat.succ_ne_zero m)
  have h2m2 : 2 * (m + 1) = A := by dsimp only [A]; omega
  rw [h2m2] at hcell_raw
  have hf_deriv_le : ∀ x : ℝ,
      ‖F A x‖ ≤ D * ((1 + |τ|) / (M : ℝ)) ^ A := by
    intro x
    dsimp only [F, f]
    have hH_A : ContDiff ℝ A (smoothLogPowerProfile r s_z) :=
      hH_cd.of_le (by exact_mod_cast le_top)
    have hcomp := congrFun (iteratedDeriv_comp_const_smul hH_A (M : ℝ)⁻¹) x
    dsimp only [smul_eq_mul] at hcomp
    rw [hcomp, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hM_pos]
    calc ((M : ℝ)⁻¹) ^ A * ‖iteratedDeriv A (smoothLogPowerProfile r s_z) ((M : ℝ)⁻¹ * x)‖
        ≤ ((M : ℝ)⁻¹) ^ A * (D * (1 + |τ|) ^ A) :=
          mul_le_mul_of_nonneg_left (hD_bd hσ0 hσ12 τ ((M : ℝ)⁻¹ * x)) (by positivity)
      _ = D * ((1 + |τ|) / (M : ℝ)) ^ A := by
          rw [div_eq_mul_inv, mul_pow]; ring
  have hle_end : (1 : ℝ) ≤ 1 + ((4 * M : ℕ) : ℝ) := by positivity
  have hint_FA : IntervalIntegrable (fun x => ‖F A x‖) volume (1 : ℝ) (1 + ((4 * M : ℕ) : ℝ)) := by
    refine ((hf_cd.continuous_iteratedDeriv A (by exact_mod_cast le_top)).norm).intervalIntegrable _ _
  have hrem_le :
      ‖∑ n ∈ Finset.range (4 * M), RHTower.complexEMCell F A (1 + (n : ℝ))‖ ≤
        C_em * (M : ℝ) * ((1 + |τ|) / (M : ℝ)) ^ A := by
    have hint_mono :
        (∫ x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), ‖F A x‖) ≤
          ((4 * M : ℕ) : ℝ) * (D * ((1 + |τ|) / (M : ℝ)) ^ A) := by
      calc (∫ x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), ‖F A x‖)
          ≤ ∫ _x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), (D * ((1 + |τ|) / (M : ℝ)) ^ A) :=
            intervalIntegral.integral_mono_on hle_end hint_FA intervalIntegrable_const
              (fun x _ => hf_deriv_le x)
        _ = ((4 * M : ℕ) : ℝ) * (D * ((1 + |τ|) / (M : ℝ)) ^ A) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    refine hcell_raw.trans ?_
    have hcoeff_nn : 0 ≤ |((bernoulli A : ℚ) : ℝ)| / ((A.factorial : ℕ) : ℝ) := by positivity
    calc (|((bernoulli A : ℚ) : ℝ)| / ((A.factorial : ℕ) : ℝ)) *
            (∫ x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), ‖F A x‖)
        ≤ (|((bernoulli A : ℚ) : ℝ)| / ((A.factorial : ℕ) : ℝ)) *
            (((4 * M : ℕ) : ℝ) * (D * ((1 + |τ|) / (M : ℝ)) ^ A)) :=
          mul_le_mul_of_nonneg_left hint_mono hcoeff_nn
      _ = C_em * (M : ℝ) * ((1 + |τ|) / (M : ℝ)) ^ A := by
          dsimp only [C_em]; push_cast; ring
  -- Rescale the main integral `∫_1^{1 + 4 M} f(x) dx = M * ∫_{1/2}^5 smoothLogPowerProfile r s_z u du`
  -- and integrate by parts `A = 2 m + 2` times:
  have hint_H : ∀ a b : ℝ, IntervalIntegrable (smoothLogPowerProfile r s_z) volume a b :=
    fun a b => hH_cd.continuous.intervalIntegrable a b
  set a₀ : ℝ := (M : ℝ)⁻¹ * 1
  set b₀ : ℝ := (M : ℝ)⁻¹ * (1 + ((4 * M : ℕ) : ℝ))
  have ha₀_lo : (1 / 2 : ℝ) ≤ a₀ := by
    dsimp only [a₀]; rw [mul_one, one_div]; exact inv_anti₀ zero_lt_two hM2_r
  have ha₀_hi : a₀ ≤ 1 := by
    dsimp only [a₀]; rw [mul_one]; exact inv_le_one_of_one_le₀ (by linarith)
  have hb₀_eq : b₀ = 4 + (M : ℝ)⁻¹ := by
    dsimp only [b₀]; push_cast; field_simp [hM_pos.ne'] <;> ring
  have hb₀_lo : 4 ≤ b₀ := by rw [hb₀_eq]; positivity
  have hb₀_hi : b₀ ≤ 5 := by
    rw [hb₀_eq]
    have : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hzero_left : (∫ u in (1 / 2 : ℝ)..a₀, smoothLogPowerProfile r s_z u) = 0 := by
    rw [intervalIntegral.integral_of_le ha₀_lo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      smoothLogPowerProfile_eq_zero_of_le_one r s_z (hu.2.trans ha₀_hi)
  have hzero_right : (∫ u in b₀..(5 : ℝ), smoothLogPowerProfile r s_z u) = 0 := by
    rw [intervalIntegral.integral_of_le hb₀_hi]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      smoothLogPowerProfile_eq_zero_of_four_le r s_z (hb₀_lo.trans (le_of_lt hu.1))
  have hsplit_int :
      (∫ u in (1 / 2 : ℝ)..(5 : ℝ), smoothLogPowerProfile r s_z u) =
        ∫ u in a₀..b₀, smoothLogPowerProfile r s_z u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_H (1 / 2) a₀) (hint_H a₀ 5),
      hzero_left, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_H a₀ b₀) (hint_H b₀ 5),
      hzero_right, add_zero]
  have hcomp_int :
      (∫ x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), F 0 x) =
        ((M : ℝ) : ℂ) * ∫ u in (1 / 2 : ℝ)..(5 : ℝ), smoothLogPowerProfile r s_z u := by
    have hF0 : F 0 = fun x => smoothLogPowerProfile r s_z ((M : ℝ)⁻¹ * x) := by
      funext x; dsimp only [F, f]; rw [iteratedDeriv_zero]
    rw [hF0, intervalIntegral.integral_comp_mul_left (smoothLogPowerProfile r s_z)
      (inv_ne_zero hM_pos.ne'), inv_inv, Complex.real_smul, hsplit_int]
  have hz_im : (s_z + 1).im ≠ 0 := by
    have him : (s_z + 1).im = τ := by simp [s_z]
    rw [him]
    intro h0; rw [h0, abs_zero] at hτ1; linarith
  have hprof_eq :
      (∫ u in (1 / 2 : ℝ)..(5 : ℝ), smoothLogPowerProfile r s_z u) =
        ∫ u in (1 / 2 : ℝ)..(5 : ℝ), smoothLogKernel r u * (u : ℂ) ^ ((s_z + 1) - 1) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold smoothLogPowerProfile
    rw [add_sub_cancel_right]
  have hibp := mellin_compactSupport_ibp_eq (contDiff_smoothLogKernel r)
    (fun y hy => smoothLogKernel_eq_zero_of_le_one r hy)
    (fun y hy => smoothLogKernel_eq_zero_of_four_le r hy)
    A (z := s_z + 1) hz_im
  have hprod_ibp_le :
      ‖∏ j ∈ Finset.range A, (-1 / ((s_z + 1) + (j : ℂ)))‖ ≤ (|τ| ^ A)⁻¹ := by
    rw [norm_prod, ← inv_pow]
    calc (∏ j ∈ Finset.range A, ‖-1 / ((s_z + 1) + (j : ℂ))‖)
        ≤ ∏ _j ∈ Finset.range A, |τ|⁻¹ := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_div, norm_neg, norm_one, one_div]
          have him_le : |τ| ≤ ‖(s_z + 1) + (j : ℂ)‖ := by
            have h := Complex.abs_im_le_norm ((s_z + 1) + (j : ℂ))
            have him_eq : ((s_z + 1) + (j : ℂ)).im = τ := by simp [s_z]
            rwa [him_eq] at h
          exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hτ1) him_le
      _ = (|τ|⁻¹) ^ A := by rw [Finset.prod_const, Finset.card_range]
  have hint_ibp_le :
      ‖∫ y in (1 / 2 : ℝ)..(5 : ℝ),
        iteratedDeriv A (smoothLogKernel r) y * (y : ℂ) ^ ((s_z + 1) + (A : ℂ) - 1)‖ ≤
      C_int := by
    have hcont_ig : ContinuousOn
        (fun y : ℝ => ‖iteratedDeriv A (smoothLogKernel r) y *
          (y : ℂ) ^ ((s_z + 1) + (A : ℂ) - 1)‖) (Set.Icc (1 / 2 : ℝ) 5) := by
      refine (ContinuousOn.mul
        ((contDiff_smoothLogKernel r).continuous_iteratedDeriv A
          (by exact_mod_cast le_top)).continuousOn ?_).norm
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun y hy =>
        Or.inl (by simp; linarith [hy.1])
    calc ‖∫ y in (1 / 2 : ℝ)..(5 : ℝ),
            iteratedDeriv A (smoothLogKernel r) y * (y : ℂ) ^ ((s_z + 1) + (A : ℂ) - 1)‖
        ≤ ∫ y in (1 / 2 : ℝ)..(5 : ℝ),
            ‖iteratedDeriv A (smoothLogKernel r) y * (y : ℂ) ^ ((s_z + 1) + (A : ℂ) - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _y in (1 / 2 : ℝ)..(5 : ℝ), (B_ibp * (5 : ℝ) ^ A) := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (hcont_ig.intervalIntegrable_of_Icc (by norm_num))
            intervalIntegrable_const fun y hy => ?_
          have hy_pos : 0 < y := by linarith [hy.1]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
          have hre_eq : ((s_z + 1) + (A : ℂ) - 1).re = -2 * σ + (A : ℝ) - 1 := by
            simp [s_z]; ring
          have hA_ge2 : (2 : ℝ) ≤ (A : ℝ) := by
            dsimp only [A]; exact_mod_cast (by omega : 2 ≤ 2 * m + 2)
          have hre_nn : 0 ≤ ((s_z + 1) + (A : ℂ) - 1).re := by
            rw [hre_eq]; linarith
          have hre_leA : ((s_z + 1) + (A : ℂ) - 1).re ≤ (A : ℝ) := by
            rw [hre_eq]; linarith
          have hy_pow : y ^ ((s_z + 1) + (A : ℂ) - 1).re ≤ (5 : ℝ) ^ A := by
            calc y ^ ((s_z + 1) + (A : ℂ) - 1).re
                ≤ (5 : ℝ) ^ ((s_z + 1) + (A : ℂ) - 1).re :=
                  Real.rpow_le_rpow hy_pos.le hy.2 hre_nn
              _ ≤ (5 : ℝ) ^ (A : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hre_leA
              _ = (5 : ℝ) ^ A := Real.rpow_natCast 5 A
          exact mul_le_mul (hB_bd y) hy_pow (Real.rpow_nonneg hy_pos.le _) hB_nn
      _ = C_int := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp only [C_int]; ring
  have hmain_int_le :
      ‖∫ x in (1 : ℝ)..(1 + ((4 * M : ℕ) : ℝ)), F 0 x‖ ≤
        C_int * (M : ℝ) * (|τ| ^ A)⁻¹ := by
    rw [hcomp_int, hprof_eq, hibp, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
    have hprod_le :
        ‖∏ j ∈ Finset.range A, (-1 / ((s_z + 1) + (j : ℂ)))‖ *
          ‖∫ y in (1 / 2 : ℝ)..(5 : ℝ),
            iteratedDeriv A (smoothLogKernel r) y * (y : ℂ) ^ ((s_z + 1) + (A : ℂ) - 1)‖ ≤
        (|τ| ^ A)⁻¹ * C_int :=
      mul_le_mul hprod_ibp_le hint_ibp_le (norm_nonneg _) (by positivity)
    calc (M : ℝ) * (_ * _)
        ≤ (M : ℝ) * ((|τ| ^ A)⁻¹ * C_int) := mul_le_mul_of_nonneg_left hprod_le hM_pos.le
      _ = C_int * (M : ℝ) * (|τ| ^ A)⁻¹ := by ring
  -- Combine via triangle inequality:
  rw [hem]
  refine (norm_sub_le _ _).trans ?_
  have hsum_pos : 0 ≤ (M : ℝ) * ((|τ| ^ A)⁻¹ + ((1 + |τ|) / (M : ℝ)) ^ A) := by positivity
  have hCem_nn : 0 ≤ C_em := by dsimp only [C_em]; positivity
  have hCint_nn : 0 ≤ C_int := by dsimp only [C_int]; positivity
  have h1_nn : 0 ≤ (M : ℝ) * (|τ| ^ A)⁻¹ := by positivity
  have h2_nn : 0 ≤ (M : ℝ) * ((1 + |τ|) / (M : ℝ)) ^ A := by positivity
  nlinarith only [hmain_int_le, hrem_le, hsum_pos, hCem_nn, hCint_nn, h1_nn, h2_nn]

/-- **All-order stationary-phase annihilation of smooth `ζ` (`ℓ = 0`) and `log` (`ℓ = 1`) dyadic
factors (`smoothPartKernel`):**
for every `m : ℕ` and `ℓ ≤ 1`, there exists `C_sp > 0` such that across all `0 < σ < 1 / 2`,
`M ≥ 2`, and `|τ| ≥ 1`,
`‖∑_{n = M}^{4 M} (log n)^ℓ smoothPartKernel(n / M) n^{-(1 + 2σ) + iτ}‖ ≤ C_sp (log(4 M))^ℓ M^{-2σ} (|τ|^{-(2 m + 2)} + ((1 + |τ|) / M)^{2 m + 2})`. -/
theorem allOrder_stationaryPhase_smoothDyadicFactor_le
    (m : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    ∃ C_sp : ℝ, 0 < C_sp ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 1 / 2 →
      ∀ {M : ℕ}, 2 ≤ M →
      ∀ {τ : ℝ}, 1 ≤ |τ| →
        ‖∑ n ∈ Finset.Icc M (4 * M),
          (((Real.log (n : ℝ)) ^ ℓ *
            smoothPartKernel ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C_sp * (Real.log (4 * (M : ℝ))) ^ ℓ * (M : ℝ) ^ (-2 * σ) *
          ((|τ| ^ (2 * m + 2))⁻¹ + ((1 + |τ|) / (M : ℝ)) ^ (2 * m + 2)) := by
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ := stationaryPhase_rescaled_profile_le m 0
  obtain ⟨C₁, hC₁_pos, hbd₁⟩ := stationaryPhase_rescaled_profile_le m 1
  refine ⟨C₀ + C₁ + 1, by positivity, fun {σ} hσ0 hσ12 {M} hM2 {τ} hτ1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set s_z : ℂ := -((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I
  set E_sp : ℝ := (|τ| ^ (2 * m + 2))⁻¹ + ((1 + |τ|) / (M : ℝ)) ^ (2 * m + 2)
  have hE_nn : 0 ≤ E_sp := by dsimp only [E_sp]; positivity
  have hMs_norm : ‖((M : ℝ) : ℂ) ^ s_z‖ * (M : ℝ) = (M : ℝ) ^ (-2 * σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
    have hre : s_z.re = -(1 + 2 * σ) := by simp [s_z]
    rw [hre]
    calc (M : ℝ) ^ (-(1 + 2 * σ)) * (M : ℝ)
        = (M : ℝ) ^ (-(1 + 2 * σ)) * (M : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ (-(1 + 2 * σ) + 1) := (Real.rpow_add hM_pos _ _).symm
      _ = (M : ℝ) ^ (-2 * σ) := by congr 1; ring
  have hcpow_split : ∀ n ∈ Finset.Icc M (4 * M),
      (n : ℂ) ^ s_z = ((M : ℝ) : ℂ) ^ s_z * (((M : ℝ)⁻¹ * (n : ℝ) : ℝ) : ℂ) ^ s_z := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hq_pos : (0 : ℝ) < (M : ℝ)⁻¹ * (n : ℝ) := mul_pos (inv_pos.mpr hM_pos) hn_pos
    rw [← Complex.ofReal_natCast, ← ofReal_mul_cpow_hb hM_pos hq_pos s_z,
      mul_inv_cancel_left₀ hM_pos.ne']
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with rfl | rfl
  · -- Case `ℓ = 0`:
    have hfactor :
        (∑ n ∈ Finset.Icc M (4 * M),
          (((Real.log (n : ℝ)) ^ 0 *
            smoothPartKernel ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ s_z) =
        ((M : ℝ) : ℂ) ^ s_z *
          ∑ n ∈ Finset.Icc M (4 * M),
            smoothLogPowerProfile 0 s_z ((M : ℝ)⁻¹ * (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hcpow_split n hn]
      unfold smoothLogPowerProfile smoothLogKernel
      rw [div_eq_inv_mul, pow_zero, pow_zero]
      ring
    rw [hfactor, norm_mul, pow_zero, mul_one]
    calc ‖((M : ℝ) : ℂ) ^ s_z‖ *
            ‖∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 0 s_z ((M : ℝ)⁻¹ * (n : ℝ))‖
        ≤ ‖((M : ℝ) : ℂ) ^ s_z‖ * (C₀ * (M : ℝ) * E_sp) :=
          mul_le_mul_of_nonneg_left (hbd₀ hσ0 hσ12 hM2 hτ1) (norm_nonneg _)
      _ = C₀ * (‖((M : ℝ) : ℂ) ^ s_z‖ * (M : ℝ)) * E_sp := by ring
      _ = C₀ * (M : ℝ) ^ (-2 * σ) * E_sp := by rw [hMs_norm]
      _ ≤ (C₀ + C₁ + 1) * (M : ℝ) ^ (-2 * σ) * E_sp := by
          have : 0 ≤ (M : ℝ) ^ (-2 * σ) * E_sp := by positivity
          nlinarith only [hC₁_pos, this]
  · -- Case `ℓ = 1`:
    have hlog4M_ge1 : 1 ≤ Real.log (4 * (M : ℝ)) := by
      have hM2_r : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      have he1 := Real.exp_one_lt_d9
      have hle : Real.exp 1 ≤ 4 * (M : ℝ) := by linarith
      have h := Real.log_le_log (Real.exp_pos 1) hle
      rwa [Real.log_exp] at h
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log (4 * (M : ℝ)) :=
      Real.log_le_log hM_pos (by linarith)
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2; linarith)
    have hfactor :
        (∑ n ∈ Finset.Icc M (4 * M),
          (((Real.log (n : ℝ)) ^ 1 *
            smoothPartKernel ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * (n : ℂ) ^ s_z) =
        ((M : ℝ) : ℂ) ^ s_z *
          (((Real.log (M : ℝ) : ℂ) *
              ∑ n ∈ Finset.Icc M (4 * M),
                smoothLogPowerProfile 0 s_z ((M : ℝ)⁻¹ * (n : ℝ))) +
            ∑ n ∈ Finset.Icc M (4 * M),
              smoothLogPowerProfile 1 s_z ((M : ℝ)⁻¹ * (n : ℝ))) := by
      rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hq_pos : (0 : ℝ) < (M : ℝ)⁻¹ * (n : ℝ) := mul_pos (inv_pos.mpr hM_pos) hn_pos
      have hlog_split : Real.log (n : ℝ) = Real.log (M : ℝ) + Real.log ((M : ℝ)⁻¹ * (n : ℝ)) := by
        have hmul : (n : ℝ) = (M : ℝ) * ((M : ℝ)⁻¹ * (n : ℝ)) :=
          (mul_inv_cancel_left₀ hM_pos.ne' (n : ℝ)).symm
        conv_lhs => rw [hmul]
        exact Real.log_mul hM_pos.ne' hq_pos.ne'
      rw [hcpow_split n hn, pow_one, hlog_split]
      unfold smoothLogPowerProfile smoothLogKernel
      rw [div_eq_inv_mul, pow_zero, pow_one]
      push_cast; ring
    rw [hfactor, pow_one, norm_mul]
    have hsum_norm :
        ‖((Real.log (M : ℝ) : ℂ) *
            ∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 0 s_z ((M : ℝ)⁻¹ * (n : ℝ))) +
          ∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 1 s_z ((M : ℝ)⁻¹ * (n : ℝ))‖ ≤
        (C₀ + C₁ + 1) * Real.log (4 * (M : ℝ)) * (M : ℝ) * E_sp := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogM_nn]
      have h0_le :
          Real.log (M : ℝ) *
            ‖∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 0 s_z ((M : ℝ)⁻¹ * (n : ℝ))‖ ≤
          Real.log (4 * (M : ℝ)) * (C₀ * (M : ℝ) * E_sp) :=
        mul_le_mul hlogM_le (hbd₀ hσ0 hσ12 hM2 hτ1) (norm_nonneg _)
          (by linarith)
      have h1_le :
          ‖∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 1 s_z ((M : ℝ)⁻¹ * (n : ℝ))‖ ≤
          Real.log (4 * (M : ℝ)) * (C₁ * (M : ℝ) * E_sp) := by
        calc ‖∑ n ∈ Finset.Icc M (4 * M), smoothLogPowerProfile 1 s_z ((M : ℝ)⁻¹ * (n : ℝ))‖
            ≤ 1 * (C₁ * (M : ℝ) * E_sp) := by rw [one_mul]; exact hbd₁ hσ0 hσ12 hM2 hτ1
          _ ≤ Real.log (4 * (M : ℝ)) * (C₁ * (M : ℝ) * E_sp) :=
              mul_le_mul_of_nonneg_right hlog4M_ge1 (by positivity)
      have hME_nn : 0 ≤ Real.log (4 * (M : ℝ)) * (M : ℝ) * E_sp := by positivity
      nlinarith only [h0_le, h1_le, hME_nn]
    calc ‖((M : ℝ) : ℂ) ^ s_z‖ * _
        ≤ ‖((M : ℝ) : ℂ) ^ s_z‖ * ((C₀ + C₁ + 1) * Real.log (4 * (M : ℝ)) * (M : ℝ) * E_sp) :=
          mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
      _ = (C₀ + C₁ + 1) * Real.log (4 * (M : ℝ)) * (‖((M : ℝ) : ℂ) ^ s_z‖ * (M : ℝ)) * E_sp := by
          ring
      _ = (C₀ + C₁ + 1) * Real.log (4 * (M : ℝ)) * (M : ℝ) ^ (-2 * σ) * E_sp := by
          rw [hMs_norm]

/-! ### Part 2: Sub-Bandwidth Simplex Bin-Packing and Weighted Montgomery–Vaughan Dominance -/

/-- Positive Montgomery–Vaughan exponent saving `η_HB(α, θ) > 0` across all `0 < α < 1 / 2` and
`0 < θ ≤ 1`. -/
def hbDominanceGap (α θ : ℝ) : ℝ :=
  (θ / 4) * min ((1 - 2 * α) / (1 + 2 * α)) ((1 - 2 * α) ^ 2)

/-- Admissible slack threshold `δ_HB(α, θ) > 0` across all `0 < α < 1 / 2` and `0 < θ ≤ 1`. -/
def hbDominanceSlack (α θ : ℝ) : ℝ :=
  ((1 - 2 * α) * θ / (16 * (1 + 2 * α))) * min 1 θ

def IsBoundedBinPartition {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (B : ℝ) (U : Finset ι) (P : Finset (Finset ι)) : Prop :=
  (∀ G ∈ P, G.Nonempty ∧ G ⊆ U ∧ ∑ q ∈ G, w q ≤ B) ∧
  (P : Set (Finset ι)).PairwiseDisjoint id ∧
  P.biUnion id = U

private lemma exists_initial_singleton_partition {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (B : ℝ) (U : Finset ι) (hw : ∀ q ∈ U, w q ≤ B) :
    ∃ P : Finset (Finset ι), IsBoundedBinPartition w B U P := by
  induction U using Finset.induction_on with
  | empty =>
      refine ⟨∅, ?_⟩
      simp [IsBoundedBinPartition]
  | @insert a s ha ih =>
      obtain ⟨P_s, hinfo_s, hdisj_s, hcov_s⟩ :=
        ih (fun q hq => hw q (Finset.mem_insert_of_mem hq))
      refine ⟨insert ({a} : Finset ι) P_s, ?_, ?_, ?_⟩
      · intro G hG
        rcases Finset.mem_insert.mp hG with rfl | hGs
        · refine ⟨Finset.singleton_nonempty a, ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact Finset.mem_insert_self a s
          · rw [Finset.sum_singleton]
            exact hw a (Finset.mem_insert_self a s)
        · obtain ⟨hne, hsub, hsum⟩ := hinfo_s G hGs
          exact ⟨hne, hsub.trans (Finset.subset_insert a s), hsum⟩
      · rw [Finset.coe_insert]
        refine hdisj_s.insert fun G hGs _ => ?_
        dsimp only [id]
        rw [Finset.disjoint_singleton_left]
        intro haG
        exact ha ((hinfo_s G hGs).2.1 haG)
      · rw [Finset.biUnion_insert, hcov_s]
        dsimp only [id]
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

/-- Repeated pairwise merging of bins with combined weight `≤ B` produces an unmergeable partition
where every distinct pair `A ≠ C` in `P` satisfies `B < ∑_{q ∈ A} w q + ∑_{q ∈ C} w q`. -/
lemma exists_unmergeable_bin_partition {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (B : ℝ) (U : Finset ι) (hw : ∀ q ∈ U, w q ≤ B) :
    ∃ P : Finset (Finset ι),
      IsBoundedBinPartition w B U P ∧
      (∀ A ∈ P, ∀ C ∈ P, A ≠ C → B < (∑ q ∈ A, w q) + (∑ q ∈ C, w q)) := by
  obtain ⟨P₀, hP₀⟩ := exists_initial_singleton_partition w B U hw
  suffices hrec : ∀ (n : ℕ) (P : Finset (Finset ι)),
      P.card ≤ n → IsBoundedBinPartition w B U P →
      ∃ P' : Finset (Finset ι),
        IsBoundedBinPartition w B U P' ∧
        (∀ A ∈ P', ∀ C ∈ P', A ≠ C → B < (∑ q ∈ A, w q) + (∑ q ∈ C, w q)) from
    hrec P₀.card P₀ le_rfl hP₀
  intro n
  induction n with
  | zero =>
      intro P hcard hP
      have hPe : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hPe
      exact ⟨∅, hP, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ k ih =>
      intro P hcard hP
      by_cases hmerge : ∃ A ∈ P, ∃ C ∈ P, A ≠ C ∧ (∑ q ∈ A, w q) + (∑ q ∈ C, w q) ≤ B
      · obtain ⟨A, hAP, C, hCP, hAC_ne, hAC_sum⟩ := hmerge
        obtain ⟨hP_info, hP_disj, hP_cov⟩ := hP
        have hdisj_AC : Disjoint A C := hP_disj hAP hCP hAC_ne
        let R : Finset (Finset ι) := (P.erase A).erase C
        let P₁ : Finset (Finset ι) := insert (A ∪ C) R
        have hCP_er : C ∈ P.erase A := Finset.mem_erase.mpr ⟨hAC_ne.symm, hCP⟩
        have hnot_in_R : A ∪ C ∉ R := by
          intro hmem
          obtain ⟨x, hxA⟩ := (hP_info A hAP).1
          have hDR := Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2
          have hne_A : A ∪ C ≠ A := hDR.1
          have hdisj_self : Disjoint (A ∪ C) A := hP_disj hDR.2 hAP hne_A
          exact (Finset.disjoint_left.mp hdisj_self) (Finset.mem_union_left C hxA) hxA
        have hcard_R : R.card + 2 = P.card := by
          dsimp only [R]
          have h1 := Finset.card_erase_add_one hCP_er
          have h2 := Finset.card_erase_add_one hAP
          omega
        have hcard_P₁ : P₁.card ≤ k := by
          dsimp only [P₁]
          rw [Finset.card_insert_of_notMem hnot_in_R]
          omega
        have hP₁_part : IsBoundedBinPartition w B U P₁ := by
          refine ⟨?_, ?_, ?_⟩
          · intro G hG
            rcases Finset.mem_insert.mp hG with rfl | hGR
            · obtain ⟨⟨x, hxA⟩, hA_sub, _⟩ := hP_info A hAP
              obtain ⟨_, hC_sub, _⟩ := hP_info C hCP
              refine ⟨⟨x, Finset.mem_union_left C hxA⟩, Finset.union_subset hA_sub hC_sub, ?_⟩
              rw [Finset.sum_union hdisj_AC]
              exact hAC_sum
            · exact hP_info G (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hGR))
          · dsimp only [P₁]
            rw [Finset.coe_insert]
            have hR_sub : (R : Set (Finset ι)) ⊆ (P : Set (Finset ι)) := fun G hG =>
              Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_coe.mp hG)))
            refine (hP_disj.subset hR_sub).insert fun G hGR _ => ?_
            have hG_er1 := Finset.mem_erase.mp (Finset.mem_coe.mp hGR)
            have hG_er2 := Finset.mem_erase.mp hG_er1.2
            dsimp only [id]
            exact Finset.disjoint_union_left.mpr
              ⟨hP_disj hAP hG_er2.2 hG_er2.1.symm, hP_disj hCP hG_er2.2 hG_er1.1.symm⟩
          · dsimp only [P₁]
            rw [Finset.biUnion_insert, ← hP_cov]
            dsimp only [id]
            ext x
            simp only [Finset.mem_union, Finset.mem_biUnion, id_eq]
            constructor
            · rintro ((hxA | hxC) | ⟨G, hGR, hxG⟩)
              · exact ⟨A, hAP, hxA⟩
              · exact ⟨C, hCP, hxC⟩
              · exact ⟨G, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hGR), hxG⟩
            · rintro ⟨G, hGP, hxG⟩
              by_cases hGA : G = A
              · subst hGA; exact Or.inl (Or.inl hxG)
              · by_cases hGC : G = C
                · subst hGC; exact Or.inl (Or.inr hxG)
                · exact Or.inr ⟨G, Finset.mem_erase.mpr ⟨hGC, Finset.mem_erase.mpr ⟨hGA, hGP⟩⟩, hxG⟩
        exact ih P₁ hcard_P₁ hP₁_part
      · refine ⟨P, hP, fun A hAP C hCP hAC_ne => ?_⟩
        by_contra hle
        exact hmerge ⟨A, hAP, C, hCP, hAC_ne, not_lt.mp hle⟩

lemma exists_weighted_pigeonhole {ι : Type*} [DecidableEq ι]
    {Q : Finset ι} (hQ : Q.Nonempty) (γ a : ι → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hγ_pos : ∀ p ∈ Q, 0 < γ p) (ha_le : (∑ p ∈ Q, a p) ≤ α) :
    ∃ p_star ∈ Q, a p_star ≤ (α / (∑ p ∈ Q, γ p)) * γ p_star := by
  have hΓ_pos : 0 < ∑ p ∈ Q, γ p := Finset.sum_pos hγ_pos hQ
  by_contra hnot
  push Not at hnot
  have hlt_sum : (∑ p ∈ Q, (α / (∑ q ∈ Q, γ q)) * γ p) < ∑ p ∈ Q, a p :=
    Finset.sum_lt_sum_of_nonempty hQ hnot
  rw [← Finset.mul_sum, div_mul_cancel₀ α hΓ_pos.ne'] at hlt_sum
  linarith

/-- **Sub-bandwidth simplex bin-packing and weighted Montgomery–Vaughan dominance:**
for every `0 < α < 1 / 2`, `0 < θ ≤ 1`, and finite family `U : Finset ι` of weights
`0 ≤ w q ≤ θ + 2 * hbDominanceSlack α θ` with `1 - hbDominanceSlack α θ ≤ ∑ q ∈ U, w q`,
there exists a nonempty family `Q : Finset (Finset ι)` of pairwise-disjoint nonempty subsets of `U`
whose residual complement `G₀ = U \ Q.biUnion id` has weight `∑ q ∈ G₀, w q ≤ (1 - 2 * α) / 2`,
every bin `G ∈ Q` has weight `∑ q ∈ G, w q ≤ θ + 2 * hbDominanceSlack α θ`, and for every
deficiency assignment `a : Finset ι → ℝ` with `∀ G ∈ Q, 0 ≤ a G` and `∑ G ∈ Q, a G ≤ α`, some
bin `G_* ∈ Q` satisfies
`max (2 * a G_*) (θ - (∑ q ∈ G_*, w q) + 2 * a G_*) ≤ θ - hbDominanceGap α θ`. -/
theorem subbandwidth_simplex_binPacking_dominance
    {ι : Type*} [DecidableEq ι]
    {α θ : ℝ} (hα0 : 0 < α) (hα12 : α < 1 / 2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (U : Finset ι) (w : ι → ℝ)
    (hw_nn : ∀ q ∈ U, 0 ≤ w q)
    (hw_hi : ∀ q ∈ U, w q ≤ θ + 2 * hbDominanceSlack α θ)
    (hw_tot : 1 - hbDominanceSlack α θ ≤ ∑ q ∈ U, w q) :
    0 < hbDominanceGap α θ ∧
    0 < hbDominanceSlack α θ ∧
    ∃ Q : Finset (Finset ι),
      Q.Nonempty ∧
      (∀ G ∈ Q, G.Nonempty ∧ G ⊆ U ∧ ∑ q ∈ G, w q ≤ θ + 2 * hbDominanceSlack α θ) ∧
      (Q : Set (Finset ι)).PairwiseDisjoint id ∧
      (∑ q ∈ U \ Q.biUnion id, w q) ≤ (1 - 2 * α) / 2 ∧
      (∀ a : Finset ι → ℝ,
        (∀ G ∈ Q, 0 ≤ a G) →
        (∑ G ∈ Q, a G) ≤ α →
        ∃ G_star ∈ Q,
          max (2 * a G_star) (θ - (∑ q ∈ G_star, w q) + 2 * a G_star) ≤
            θ - hbDominanceGap α θ) := by
  set δ : ℝ := hbDominanceSlack α θ
  set η : ℝ := hbDominanceGap α θ
  have h1m2α : 0 < 1 - 2 * α := by linarith
  have h1p2α : 1 < 1 + 2 * α := by linarith
  have hη_pos : 0 < η := by
    dsimp only [η, hbDominanceGap]
    exact mul_pos (by positivity) (lt_min (div_pos h1m2α (by linarith)) (sq_pos_of_pos h1m2α))
  have hδ_pos : 0 < δ := by
    dsimp only [δ, hbDominanceSlack]
    exact mul_pos (div_pos (mul_pos h1m2α hθ0) (by linarith)) (lt_min zero_lt_one hθ0)
  have hδ_le_main : δ ≤ (1 - 2 * α) * θ / (16 * (1 + 2 * α)) := by
    dsimp only [δ, hbDominanceSlack]
    have hmin1 : min 1 θ ≤ 1 := min_le_left 1 θ
    calc ((1 - 2 * α) * θ / (16 * (1 + 2 * α))) * min 1 θ
        ≤ ((1 - 2 * α) * θ / (16 * (1 + 2 * α))) * 1 :=
          mul_le_mul_of_nonneg_left hmin1 (by positivity)
      _ = (1 - 2 * α) * θ / (16 * (1 + 2 * α)) := mul_one _
  have hδ_le_16 : δ ≤ (1 - 2 * α) / 16 := by
    calc δ ≤ (1 - 2 * α) * θ / (16 * (1 + 2 * α)) := hδ_le_main
      _ ≤ (1 - 2 * α) * 1 / (16 * 1) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith only [h1m2α, hθ1, h1p2α]
      _ = (1 - 2 * α) / 16 := by ring
  have hη_le_A : η ≤ (θ / 4) * ((1 - 2 * α) / (1 + 2 * α)) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hη_le_B : η ≤ (θ / 4) * (1 - 2 * α) ^ 2 :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  refine ⟨hη_pos, hδ_pos, ?_⟩
  set B : ℝ := θ + 2 * δ
  obtain ⟨P, ⟨hP_info, hP_disj, hP_cov⟩, hP_unmerge⟩ :=
    exists_unmergeable_bin_partition w B U hw_hi
  have hP_sum_eq : (∑ G ∈ P, ∑ q ∈ G, w q) = ∑ q ∈ U, w q := by
    rw [← Finset.sum_biUnion hP_disj, hP_cov]
  -- Check whether `P` contains a light bin `G₀` with `∑_{q ∈ G₀} w q ≤ B / 2` AND `≤ (1 - 2α) / 2`:
  by_cases hlightA : ∃ G₀ ∈ P, (∑ q ∈ G₀, w q) ≤ B / 2 ∧ (∑ q ∈ G₀, w q) ≤ (1 - 2 * α) / 2
  · -- Subcase A: discard the unique light bin `G₀`; every remaining bin in `Q = P.erase G₀` has
    -- weight `> B / 2 > θ / 2`.
    obtain ⟨G₀, hG₀P, hG₀_half, hG₀_cap⟩ := hlightA
    let Q : Finset (Finset ι) := P.erase G₀
    have hQ_sub_P : (Q : Set (Finset ι)) ⊆ (P : Set (Finset ι)) := fun _ h =>
      Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp h))
    have hQ_disj : (Q : Set (Finset ι)).PairwiseDisjoint id := hP_disj.subset hQ_sub_P
    have hQ_lower : ∀ G ∈ Q, B / 2 < ∑ q ∈ G, w q := by
      intro G hGQ
      obtain ⟨hG_ne, hGP⟩ := Finset.mem_erase.mp hGQ
      have hpair := hP_unmerge G hGP G₀ hG₀P hG_ne
      linarith
    have hQ_sum : (1 + 2 * α) / 2 - δ ≤ ∑ G ∈ Q, ∑ q ∈ G, w q := by
      have hsplit := Finset.add_sum_erase P (fun G => ∑ q ∈ G, w q) hG₀P
      change (∑ q ∈ G₀, w q) + (∑ G ∈ Q, ∑ q ∈ G, w q) = ∑ G ∈ P, ∑ q ∈ G, w q at hsplit
      rw [hP_sum_eq] at hsplit
      linarith
    have hQ_ne : Q.Nonempty := by
      by_contra hQe
      rw [Finset.not_nonempty_iff_eq_empty.mp hQe, Finset.sum_empty] at hQ_sum
      linarith
    have hres_sub : U \ Q.biUnion id ⊆ G₀ := by
      intro x hx
      obtain ⟨hxU, hx_notQ⟩ := Finset.mem_sdiff.mp hx
      rw [← hP_cov, Finset.mem_biUnion] at hxU
      obtain ⟨G, hGP, hxG⟩ := hxU
      by_cases hGG₀ : G = G₀
      · rwa [← hGG₀]
      · exfalso
        exact hx_notQ (Finset.mem_biUnion.mpr ⟨G, Finset.mem_erase.mpr ⟨hGG₀, hGP⟩, hxG⟩)
    have hres_le : (∑ q ∈ U \ Q.biUnion id, w q) ≤ (1 - 2 * α) / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hres_sub
        (fun q hq _ => hw_nn q ((hP_info G₀ hG₀P).2.1 hq))).trans hG₀_cap
    refine ⟨Q, hQ_ne, fun G hGQ => hP_info G (Finset.mem_of_mem_erase hGQ), hQ_disj, hres_le,
      fun a _ha_nn ha_tot => ?_⟩
    have hγ_pos : ∀ G ∈ Q, 0 < ∑ q ∈ G, w q := fun G hGQ =>
      lt_trans (by dsimp only [B]; positivity) (hQ_lower G hGQ)
    obtain ⟨G_star, hGs_mem, hGs_pig⟩ :=
      exists_weighted_pigeonhole hQ_ne (fun G => ∑ q ∈ G, w q) a hα0.le hγ_pos ha_tot
    set γs : ℝ := ∑ q ∈ G_star, w q
    have hγs_lo : θ / 2 < γs := by
      have := hQ_lower G_star hGs_mem; dsimp only [B] at this; linarith
    have hγs_hi : γs ≤ θ + 2 * δ := (hP_info G_star (Finset.mem_of_mem_erase hGs_mem)).2.2
    set Γ : ℝ := ∑ G ∈ Q, ∑ q ∈ G, w q
    have hΓ_lo : (1 + 2 * α) / 2 - δ ≤ Γ := hQ_sum
    have hden_pos : 0 < (1 + 2 * α) / 2 - δ := by linarith
    have hΓ_pos : 0 < Γ := lt_of_lt_of_le hden_pos hΓ_lo
    have h2a_le_frac : 2 * a G_star ≤ (2 * α / ((1 + 2 * α) / 2 - δ)) * γs := by
      have hdiv_le : α / Γ ≤ α / ((1 + 2 * α) / 2 - δ) :=
        div_le_div_of_nonneg_left hα0.le hden_pos hΓ_lo
      have h1 : a G_star ≤ (α / ((1 + 2 * α) / 2 - δ)) * γs :=
        hGs_pig.trans (mul_le_mul_of_nonneg_right hdiv_le (by linarith))
      calc 2 * a G_star ≤ 2 * ((α / ((1 + 2 * α) / 2 - δ)) * γs) := by linarith
        _ = (2 * α / ((1 + 2 * α) / 2 - δ)) * γs := by ring
    have hrho_gap :
        2 * α / ((1 + 2 * α) / 2 - δ) ≤ 1 - (1 - 2 * α) / (2 * (1 + 2 * α)) := by
      rw [div_le_iff₀ hden_pos]
      have hsub_eq :
          (1 - (1 - 2 * α) / (2 * (1 + 2 * α))) * ((1 + 2 * α) / 2 - δ) =
            2 * α + (1 - 2 * α) / 4 -
              δ * ((1 + 6 * α) / (2 * (1 + 2 * α))) := by
        field_simp [show (1 + 2 * α) ≠ 0 by linarith] <;> ring
      rw [hsub_eq]
      have hcoef_le1 : (1 + 6 * α) / (2 * (1 + 2 * α)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hδ_prod : δ * ((1 + 6 * α) / (2 * (1 + 2 * α))) ≤ 2 * δ := by
        nlinarith only [hδ_pos, hcoef_le1]
      linarith
    have h2a_le : 2 * a G_star ≤ (1 - (1 - 2 * α) / (2 * (1 + 2 * α))) * γs :=
      h2a_le_frac.trans (mul_le_mul_of_nonneg_right hrho_gap (by linarith))
    refine ⟨G_star, hGs_mem, max_le ?_ ?_⟩
    · -- Diagonal bound `2 a_{G_*} ≤ θ - η`:
      have hcoef_nn : 0 ≤ 1 - (1 - 2 * α) / (2 * (1 + 2 * α)) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      have h1 : 2 * a G_star ≤ (1 - (1 - 2 * α) / (2 * (1 + 2 * α))) * (θ + 2 * δ) :=
        h2a_le.trans (mul_le_mul_of_nonneg_left hγs_hi hcoef_nn)
      have h2 : ((1 - 2 * α) / (2 * (1 + 2 * α))) * (2 * δ) ≥ 0 := by positivity
      have h3 : 2 * δ ≤ (1 / 8) * ((1 - 2 * α) / (1 + 2 * α)) * θ := by
        have : (1 - 2 * α) * θ / (16 * (1 + 2 * α)) =
            (1 / 16) * ((1 - 2 * α) / (1 + 2 * α)) * θ := by ring
        linarith [hδ_le_main, this]
      have h4 : (1 - (1 - 2 * α) / (2 * (1 + 2 * α))) * (θ + 2 * δ) =
          θ - (1 / 2) * ((1 - 2 * α) / (1 + 2 * α)) * θ + 2 * δ -
            ((1 - 2 * α) / (2 * (1 + 2 * α))) * (2 * δ) := by ring
      have h5 : η ≤ (1 / 4) * ((1 - 2 * α) / (1 + 2 * α)) * θ := by
        linarith [hη_le_A, show (θ / 4) * ((1 - 2 * α) / (1 + 2 * α)) =
          (1 / 4) * ((1 - 2 * α) / (1 + 2 * α)) * θ by ring]
      linarith
    · -- Off-diagonal bound `θ - γs + 2 a_{G_*} ≤ θ - η`:
      have hgap_pos : 0 < (1 - 2 * α) / (2 * (1 + 2 * α)) := by positivity
      have h1 : θ - γs + 2 * a G_star ≤ θ - ((1 - 2 * α) / (2 * (1 + 2 * α))) * γs := by
        linarith
      have h2 : ((1 - 2 * α) / (2 * (1 + 2 * α))) * (θ / 2) ≤
          ((1 - 2 * α) / (2 * (1 + 2 * α))) * γs :=
        mul_le_mul_of_nonneg_left hγs_lo.le hgap_pos.le
      have h3 : ((1 - 2 * α) / (2 * (1 + 2 * α))) * (θ / 2) =
          (θ / 4) * ((1 - 2 * α) / (1 + 2 * α)) := by ring
      linarith
  · -- Subcase B: every bin `G ∈ P` has weight `> min (B / 2) ((1 - 2α) / 2) ≥ ((1 - 2α) / 2) * θ`;
    -- keep `Q = P` with empty residual `U \ P.biUnion id = ∅`.
    have hP_ne : P.Nonempty := by
      by_contra hPe
      rw [Finset.not_nonempty_iff_eq_empty.mp hPe, Finset.sum_empty] at hP_sum_eq
      linarith
    have hP_lower : ∀ G ∈ P, ((1 - 2 * α) / 2) * θ ≤ ∑ q ∈ G, w q := by
      intro G hGP
      by_cases hhalf : (∑ q ∈ G, w q) ≤ B / 2
      · have hgt : (1 - 2 * α) / 2 < ∑ q ∈ G, w q := by
          by_contra hle
          exact hlightA ⟨G, hGP, hhalf, not_lt.mp hle⟩
        have h1 : ((1 - 2 * α) / 2) * θ ≤ (1 - 2 * α) / 2 :=
          mul_le_of_le_one_right (by positivity) hθ1
        linarith
      · have hgt : B / 2 < ∑ q ∈ G, w q := not_lt.mp (fun h => hhalf h.le) |> fun _ => lt_of_not_ge hhalf
        have h1 : ((1 - 2 * α) / 2) * θ ≤ θ / 2 := by
          nlinarith only [hα0, hθ0]
        dsimp only [B] at hgt
        linarith
    have hres_zero : (∑ q ∈ U \ P.biUnion id, w q) ≤ (1 - 2 * α) / 2 := by
      rw [hP_cov, sdiff_self, Finset.bot_eq_empty, Finset.sum_empty]
      positivity
    refine ⟨P, hP_ne, hP_info, hP_disj, hres_zero, fun a _ha_nn ha_tot => ?_⟩
    have hγ_pos : ∀ G ∈ P, 0 < ∑ q ∈ G, w q := fun G hGP =>
      lt_of_lt_of_le (by positivity) (hP_lower G hGP)
    obtain ⟨G_star, hGs_mem, hGs_pig⟩ :=
      exists_weighted_pigeonhole hP_ne (fun G => ∑ q ∈ G, w q) a hα0.le hγ_pos ha_tot
    set γs : ℝ := ∑ q ∈ G_star, w q
    have hγs_lo : ((1 - 2 * α) / 2) * θ ≤ γs := hP_lower G_star hGs_mem
    have hγs_hi : γs ≤ θ + 2 * δ := (hP_info G_star hGs_mem).2.2
    set Γ : ℝ := ∑ G ∈ P, ∑ q ∈ G, w q
    have hΓ_lo : 1 - δ ≤ Γ := by rw [hP_sum_eq]; exact hw_tot
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have h2a_le_frac : 2 * a G_star ≤ (2 * α / (1 - δ)) * γs := by
      have hdiv_le : α / Γ ≤ α / (1 - δ) :=
        div_le_div_of_nonneg_left hα0.le h1mδ_pos hΓ_lo
      have h1 : a G_star ≤ (α / (1 - δ)) * γs :=
        hGs_pig.trans (mul_le_mul_of_nonneg_right hdiv_le (by linarith))
      calc 2 * a G_star ≤ 2 * ((α / (1 - δ)) * γs) := by linarith
        _ = (2 * α / (1 - δ)) * γs := by ring
    have hrho_gap : 2 * α / (1 - δ) ≤ 1 - (1 - 2 * α) / 2 := by
      rw [div_le_iff₀ h1mδ_pos]
      nlinarith only [hα0, hα12, hδ_pos, hδ_le_16]
    have h2a_le : 2 * a G_star ≤ (1 - (1 - 2 * α) / 2) * γs :=
      h2a_le_frac.trans (mul_le_mul_of_nonneg_right hrho_gap (by linarith))
    refine ⟨G_star, hGs_mem, max_le ?_ ?_⟩
    · -- Diagonal bound `2 a_{G_*} ≤ θ - η`:
      have hcoef_nn : 0 ≤ 1 - (1 - 2 * α) / 2 := by linarith
      have h1 : 2 * a G_star ≤ (1 - (1 - 2 * α) / 2) * (θ + 2 * δ) :=
        h2a_le.trans (mul_le_mul_of_nonneg_left hγs_hi hcoef_nn)
      have h2 : 2 * δ ≤ (1 / 8) * (1 - 2 * α) * θ := by
        have hmain2 : 2 * δ ≤ (1 / 8) * ((1 - 2 * α) / (1 + 2 * α)) * θ := by
          have : (1 - 2 * α) * θ / (16 * (1 + 2 * α)) =
              (1 / 16) * ((1 - 2 * α) / (1 + 2 * α)) * θ := by ring
          linarith [hδ_le_main, this]
        have hdiv_le1 : (1 - 2 * α) / (1 + 2 * α) ≤ 1 - 2 * α :=
          div_le_self h1m2α.le h1p2α.le
        have hmul : (1 / 8) * ((1 - 2 * α) / (1 + 2 * α)) * θ ≤ (1 / 8) * (1 - 2 * α) * θ := by
          nlinarith only [hdiv_le1, hθ0]
        linarith
      have hsq_le : (1 - 2 * α) ^ 2 ≤ 1 - 2 * α := by
        nlinarith only [hα0, h1m2α]
      have h3 : η ≤ (θ / 4) * (1 - 2 * α) :=
        hη_le_B.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))
      have h4 : ((1 - 2 * α) / 2) * (2 * δ) ≥ 0 := by positivity
      nlinarith only [h1, h2, h3, h4]
    · -- Off-diagonal bound `θ - γs + 2 a_{G_*} ≤ θ - η`:
      have h1 : θ - γs + 2 * a G_star ≤ θ - ((1 - 2 * α) / 2) * γs := by linarith
      have h2 : ((1 - 2 * α) / 2) * (((1 - 2 * α) / 2) * θ) ≤ ((1 - 2 * α) / 2) * γs :=
        mul_le_mul_of_nonneg_left hγs_lo (by positivity)
      have h3 : ((1 - 2 * α) / 2) * (((1 - 2 * α) / 2) * θ) = (θ / 4) * (1 - 2 * α) ^ 2 := by
        ring
      linarith

/-! ### Part 3: Higher-Order Smoothed Heath-Brown Expansion and `ζ`-Free All-Bandwidth / Sub-Wavepacket Sparse Resonance -/

/-- `(2 Δ + 2)`-thinning of bounded shifts `ω - η_fn ω` of a `1`-separated finite set `W`. -/
lemma exists_oneSeparated_shifted_subset_hb
    (W : Finset ℝ) (hsep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ |x - y|)
    (η_fn : ℝ → ℝ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hη : ∀ ω ∈ W, |η_fn ω| ≤ Δ) :
    ∃ W' : Finset ℝ,
      W' ⊆ W ∧
      (W.card : ℝ) ≤ (2 * Δ + 2) * (W'.card : ℝ) ∧
      (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|) := by
  classical
  set M : ℕ := ⌈2 * Δ⌉₊ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_ge : 2 * Δ + 1 ≤ (M : ℝ) := by
    dsimp only [M]; push_cast; linarith [Nat.le_ceil (2 * Δ)]
  have hM_le : (M : ℝ) ≤ 2 * Δ + 2 := by
    rcases eq_or_lt_of_le hΔ0 with rfl | hΔ_pos
    · dsimp only [M]; norm_num
    · have hlt : (⌈2 * Δ⌉₊ : ℝ) < 2 * Δ + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [M]; push_cast; linarith
  let e : Fin W.card ↪o ℝ := W.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin W.card, e i ∈ W := fun i => W.orderEmbOfFin_mem rfl i
  have he_step : ∀ (d : ℕ) (i j : Fin W.card), (j : ℕ) = (i : ℕ) + d →
      (d : ℝ) ≤ e j - e i := by
    intro d
    induction d with
    | zero =>
        intro i j hij
        have heq : i = j := Fin.ext (by omega)
        subst heq; simp
    | succ k ih =>
        intro i j hij
        let mid : Fin W.card := ⟨(i : ℕ) + k, by have := j.isLt; omega⟩
        have h1 : (k : ℝ) ≤ e mid - e i := ih i mid rfl
        have hlt_mj : mid < j := Fin.lt_def.mpr (by dsimp only [mid]; omega)
        have hne_mj : e j ≠ e mid := e.injective.ne hlt_mj.ne'
        have hle_mj : e mid ≤ e j := e.monotone hlt_mj.le
        have h2 : 1 ≤ |e j - e mid| := hsep (e j) (he_mem j) (e mid) (he_mem mid) hne_mj
        rw [abs_of_nonneg (sub_nonneg.mpr hle_mj)] at h2
        push_cast
        linarith
  let I₀ : Finset (Fin W.card) := Finset.univ.filter (fun i : Fin W.card => (i : ℕ) % M = 0)
  let W' : Finset ℝ := I₀.image (fun i => e i)
  have hW'_sub : W' ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact he_mem i
  have hW'_card : W'.card = I₀.card := Finset.card_image_of_injective _ e.injective
  have hcard_nat : W.card ≤ I₀.card * M := by
    let fiber : Fin W.card → Finset (Fin W.card) := fun i =>
      Finset.univ.filter (fun idx : Fin W.card => (i : ℕ) ≤ (idx : ℕ) ∧ (idx : ℕ) < (i : ℕ) + M)
    have hcov : (Finset.univ : Finset (Fin W.card)) ⊆ I₀.biUnion fiber := by
      intro idx _
      let q : Fin W.card :=
        ⟨((idx : ℕ) / M) * M, lt_of_le_of_lt (Nat.div_mul_le_self _ _) idx.isLt⟩
      have hq_mem : q ∈ I₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [q]; exact Nat.mul_mod_left _ _
      refine Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [q]
      have hdiv := Nat.div_add_mod (idx : ℕ) M
      have hmod := Nat.mod_lt (idx : ℕ) hM1
      rw [mul_comm ((idx : ℕ) / M) M]
      omega
    have hfib_le : ∀ i ∈ I₀, (fiber i).card ≤ M := by
      intro i _
      have hinj : Set.InjOn (fun a : Fin W.card => (a : ℕ)) (fiber i : Set (Fin W.card)) :=
        fun _ _ _ _ h => Fin.ext h
      have hmaps : Set.MapsTo (fun a : Fin W.card => (a : ℕ))
          (fiber i : Set (Fin W.card)) (Finset.Ico (i : ℕ) ((i : ℕ) + M) : Set ℕ) :=
        fun a ha => Finset.mem_coe.mpr
          (Finset.mem_Ico.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
      calc (fiber i).card ≤ (Finset.Ico (i : ℕ) ((i : ℕ) + M)).card :=
            Finset.card_le_card_of_injOn (fun a : Fin W.card => (a : ℕ)) hmaps hinj
        _ = M := by rw [Nat.card_Ico]; omega
    calc W.card = (Finset.univ : Finset (Fin W.card)).card := by simp
      _ ≤ (I₀.biUnion fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ i ∈ I₀, (fiber i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I₀, M := Finset.sum_le_sum hfib_le
      _ = I₀.card * M := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_real : (W.card : ℝ) ≤ (2 * Δ + 2) * (W'.card : ℝ) := by
    have hr : (W.card : ℝ) ≤ (I₀.card : ℝ) * (M : ℝ) := by exact_mod_cast hcard_nat
    rw [hW'_card, mul_comm (2 * Δ + 2)]
    exact hr.trans (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _))
  refine ⟨W', hW'_sub, hcard_real, fun x hx y hy hxy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hij_ne : i ≠ j := fun h => hxy (congrArg e h)
  have hi_mod : (i : ℕ) % M = 0 := (Finset.mem_filter.mp hi).2
  have hj_mod : (j : ℕ) % M = 0 := (Finset.mem_filter.mp hj).2
  have hgap_ij : 2 * Δ + 1 ≤ |e i - e j| := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hnat_lt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hlt
      have hM_le_diff : M ≤ (j : ℕ) - (i : ℕ) := by
        obtain ⟨qi, hqi⟩ := Nat.dvd_of_mod_eq_zero hi_mod
        obtain ⟨qj, hqj⟩ := Nat.dvd_of_mod_eq_zero hj_mod
        have hq_lt : qi < qj := by
          by_contra hnot
          have : M * qj ≤ M * qi := Nat.mul_le_mul_left M (not_lt.mp hnot)
          omega
        have : M * (qi + 1) ≤ M * qj := Nat.mul_le_mul_left M hq_lt
        rw [mul_add, mul_one] at this; omega
      have hstep := he_step ((j : ℕ) - (i : ℕ)) i j (by omega)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (e.monotone hlt.le))]
      have hMr : (M : ℝ) ≤ (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hM_le_diff
      linarith
    · exact absurd heq hij_ne
    · have hnat_lt : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hgt
      have hM_le_diff : M ≤ (i : ℕ) - (j : ℕ) := by
        obtain ⟨qi, hqi⟩ := Nat.dvd_of_mod_eq_zero hi_mod
        obtain ⟨qj, hqj⟩ := Nat.dvd_of_mod_eq_zero hj_mod
        have hq_lt : qj < qi := by
          by_contra hnot
          have : M * qi ≤ M * qj := Nat.mul_le_mul_left M (not_lt.mp hnot)
          omega
        have : M * (qj + 1) ≤ M * qi := Nat.mul_le_mul_left M hq_lt
        rw [mul_add, mul_one] at this; omega
      have hstep := he_step ((i : ℕ) - (j : ℕ)) j i (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr (e.monotone hgt.le))]
      have hMr : (M : ℝ) ≤ (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := Nat.cast_le.mpr hM_le_diff
      linarith
  have hη_i : |η_fn (e i)| ≤ Δ := hη (e i) (he_mem i)
  have hη_j : |η_fn (e j)| ≤ Δ := hη (e j) (he_mem j)
  have htri1 := abs_add_le
    ((e i - η_fn (e i)) - (e j - η_fn (e j)))
    (η_fn (e i) - η_fn (e j))
  have hsimp : ((e i - η_fn (e i)) - (e j - η_fn (e j))) + (η_fn (e i) - η_fn (e j)) =
      e i - e j := by ring
  rw [hsimp] at htri1
  have htri2 := abs_sub (η_fn (e i)) (η_fn (e j))
  linarith

private lemma mellin_line_one_tail_le_hb (m : ℕ) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {T_P : ℝ}, 1 ≤ T_P →
        (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) ≤
        C_t / T_P ^ m := by
  obtain ⟨C_m, hCm_pos, hbd⟩ := exists_bound_smoothDyadicMellinSymbol_strip
    (m + 1) (c₀ := 1) (c₁ := 1) zero_lt_one le_rfl
  set I_sq : ℝ := ∫ η : ℝ, (1 + η ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := MeasureTheory.integral_nonneg fun η => by positivity
  refine ⟨C_m * (I_sq + 1), by positivity, fun {T_P} hTP1 => ?_⟩
  have hTP_pos : 0 < T_P := lt_of_lt_of_le zero_lt_one hTP1
  have hint_sym : Integrable
      (fun η : ℝ => ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖) :=
    (integrable_smoothDyadicMellinSymbol_line zero_lt_one).norm
  have hint_dom : IntegrableOn
      (fun η : ℝ => (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹) ((Set.Icc (-T_P) T_P)ᶜ) :=
    (integrable_inv_one_add_sq.const_mul (C_m / T_P ^ m)).integrableOn
  have hpt : ∀ η ∈ (Set.Icc (-T_P) T_P)ᶜ,
      ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by
    intro η hη
    have h_abs : T_P < |η| := by
      by_contra hle
      exact hη (abs_le.mp (not_lt.mp hle))
    have h1 : T_P ^ m ≤ (1 + |η|) ^ m :=
      pow_le_pow_left₀ hTP_pos.le (by linarith) m
    have h2 : 1 + η ^ 2 ≤ (1 + |η|) ^ 2 := by
      have : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
      nlinarith only [this, abs_nonneg η]
    have hprod : T_P ^ m * (1 + η ^ 2) ≤ (1 + |η|) ^ (m + 2) := by
      rw [pow_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
        ≤ C_m / (1 + |η|) ^ (m + 2) := hbd 1 ⟨le_rfl, le_rfl⟩ η
      _ ≤ C_m / (T_P ^ m * (1 + η ^ 2)) :=
          div_le_div_of_nonneg_left hCm_pos.le (by positivity) hprod
      _ = (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hm := MeasureTheory.setIntegral_mono_on
    hint_sym.integrableOn hint_dom measurableSet_Icc.compl hpt
  calc (∫ η in (Set.Icc (-T_P) T_P)ᶜ,
          ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖)
      ≤ ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (C_m / T_P ^ m) * (1 + η ^ 2)⁻¹ := hm
    _ = (C_m / T_P ^ m) * ∫ η in (Set.Icc (-T_P) T_P)ᶜ, (1 + η ^ 2)⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (C_m / T_P ^ m) * I_sq := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact MeasureTheory.setIntegral_le_integral integrable_inv_one_add_sq
          (Eventually.of_forall fun η => by positivity)
    _ ≤ C_m * (I_sq + 1) / T_P ^ m := by
        have hpos : 0 ≤ C_m / T_P ^ m := by positivity
        calc (C_m / T_P ^ m) * I_sq ≤ (C_m / T_P ^ m) * (I_sq + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hpos
          _ = C_m * (I_sq + 1) / T_P ^ m := by ring

/-- Smooth dyadic partition arithmetic block `n ↦ (log n)^ℓ * smoothPartWindow r n` (`n ≥ 1`). -/
def smoothPartArithBlock (ℓ r : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (Real.log (n : ℝ)) ^ ℓ * smoothPartWindow r (n : ℝ)
  map_zero' := by simp

@[simp] lemma smoothPartArithBlock_apply (ℓ r n : ℕ) :
    smoothPartArithBlock ℓ r n =
      if n = 0 then 0 else (Real.log (n : ℝ)) ^ ℓ * smoothPartWindow r (n : ℝ) := rfl

lemma vanishesBelow_smoothPartArithBlock (ℓ r : ℕ) :
    RHTower.Sieve.VanishesBelow (smoothPartArithBlock ℓ r) (2 ^ r) := by
  intro n hn
  rcases r with _ | k
  · have hn0 : n = 0 := by simpa using hn
    subst hn0; simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [smoothPartArithBlock_apply, if_neg hn0]
      dsimp only [smoothPartWindow]
      have hpos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
      have hle1 : (n : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hpos]
        exact Nat.cast_le.mpr (le_of_lt hn)
      rw [dyadicPartitionWindow_telescoping_and_scaling.2.1 _ hle1, mul_zero]

lemma upperSupported_smoothPartArithBlock (ℓ r : ℕ) :
    RHTower.Sieve.UpperSupported (smoothPartArithBlock ℓ r) (4 * 2 ^ r) := by
  intro n hn
  have hn0 : n ≠ 0 := by
    intro h0; subst h0; exact hn (by simp)
  refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, ?_⟩
  by_contra hgt
  have hlt : 4 * 2 ^ r < n := not_le.mp hgt
  apply hn
  rw [smoothPartArithBlock_apply, if_neg hn0]
  rcases r with _ | k
  · dsimp only [smoothPartWindow]
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by
      have : 4 < n := by simpa using hlt
      exact_mod_cast this.le
    rw [GaloisForLFunctions.HTGeometry.smoothWeight_eq_zero zero_lt_two (by linarith), mul_zero]
  · dsimp only [smoothPartWindow]
    have hpos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hge4 : 4 ≤ (n : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]
      have hcast : ((4 * 2 ^ (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hlt.le
      push_cast at hcast ⊢
      linarith
    rw [dyadicPartitionWindow_telescoping_and_scaling.2.2.1 _ hge4, mul_zero]

lemma smoothPartWindow_nonneg_le_one (r : ℕ) (u : ℝ) :
    0 ≤ smoothPartWindow r u ∧ smoothPartWindow r u ≤ 1 := by
  rcases r with _ | k
  · dsimp only [smoothPartWindow]
    exact ⟨GaloisForLFunctions.HTGeometry.smoothWeight_nonneg 2 2 u,
      GaloisForLFunctions.HTGeometry.smoothWeight_le_one 2 2 u⟩
  · dsimp only [smoothPartWindow]
    exact dyadicPartitionWindow_telescoping_and_scaling.2.2.2.1 _

private lemma smoothPartArithBlock_agreeUpTo_zeta {M R : ℕ} (hMR : M ≤ 2 ^ (R + 1)) :
    RHTower.Sieve.AgreeUpTo
      (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 0 r)
      (RHTower.Sieve.coeffTrunc (ArithmeticFunction.zeta : ArithmeticFunction ℝ) M) M := by
  intro n hnM
  rw [RHTower.Sieve.arithmeticFinsetSum_apply, RHTower.Sieve.coeffTrunc_apply_of_le _ hnM]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnu : (n : ℝ) ≤ ((2 ^ (R + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (hnM.trans hMR)
    have hsum := dyadicPartitionWindow_telescoping_and_scaling.2.2.2.2.2 R hnu
    have hcongr :
        (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 0 r n) =
          ∑ r ∈ Finset.range (R + 1), smoothPartWindow r (n : ℝ) :=
      Finset.sum_congr rfl fun r _ => by simp [smoothPartArithBlock, hn0]
    rw [hcongr, hsum, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
      if_neg hn0, Nat.cast_one]

private lemma smoothPartArithBlock_agreeUpTo_log {M R : ℕ} (hMR : M ≤ 2 ^ (R + 1)) :
    RHTower.Sieve.AgreeUpTo
      (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 1 r)
      (RHTower.Sieve.coeffTrunc ArithmeticFunction.log M) M := by
  intro n hnM
  rw [RHTower.Sieve.arithmeticFinsetSum_apply, RHTower.Sieve.coeffTrunc_apply_of_le _ hnM]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnu : (n : ℝ) ≤ ((2 ^ (R + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (hnM.trans hMR)
    have hsum := dyadicPartitionWindow_telescoping_and_scaling.2.2.2.2.2 R hnu
    have hcongr :
        (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 1 r n) =
          Real.log (n : ℝ) * ∑ r ∈ Finset.range (R + 1), smoothPartWindow r (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp [smoothPartArithBlock, hn0]
    rw [hcongr, hsum, mul_one, ArithmeticFunction.log_apply]

/-- Support and exact `LSeries` factorization for any finite product `∏_{q ∈ S} F_q` of bounded-range
arithmetic functions `F_q` supported in `[M_q, B_q]` (`1 ≤ M_q ≤ B_q`). -/
lemma finset_prod_support_and_LSeries_hb
    {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (M B : ι → ℕ) (F : ι → ArithmeticFunction ℝ)
    (hM1 : ∀ q ∈ S, 1 ≤ M q)
    (hMB : ∀ q ∈ S, M q ≤ B q)
    (hlow : ∀ q ∈ S, RHTower.Sieve.VanishesBelow (F q) (M q))
    (hhigh : ∀ q ∈ S, RHTower.Sieve.UpperSupported (F q) (B q)) :
    RHTower.Sieve.VanishesBelow (∏ q ∈ S, F q) (∏ q ∈ S, M q) ∧
    RHTower.Sieve.UpperSupported (∏ q ∈ S, F q) (∏ q ∈ S, B q) ∧
    (∀ z : ℂ, LSeriesSummable (RHTower.Sieve.complexCoeff (∏ q ∈ S, F q)) z) ∧
    (∀ z : ℂ,
      LSeries (RHTower.Sieve.complexCoeff (∏ q ∈ S, F q)) z =
        ∏ q ∈ S, ∑ d ∈ Finset.Icc (M q) (B q), ((F q d : ℝ) : ℂ) * (d : ℂ) ^ (-z)) := by
  have hsupp_Icc : ∀ {G : ArithmeticFunction ℝ} {a b : ℕ},
      1 ≤ a → RHTower.Sieve.VanishesBelow G a → RHTower.Sieve.UpperSupported G b →
      ∀ n : ℕ, RHTower.Sieve.complexCoeff G n ≠ 0 → n ∈ Finset.Icc a b := by
    intro G a b _ hlo hhi n hne
    have hGn : G n ≠ 0 := fun h0 => hne (by simp [RHTower.Sieve.complexCoeff_apply, h0])
    have hub := (Finset.mem_Icc.mp (hhi n hGn)).2
    have hlb : a ≤ n := by
      by_contra hlt
      exact hGn (hlo n (not_le.mp hlt))
    exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
  have hlseries_single : ∀ {G : ArithmeticFunction ℝ} {a b : ℕ},
      1 ≤ a → RHTower.Sieve.VanishesBelow G a → RHTower.Sieve.UpperSupported G b →
      ∀ z : ℂ,
        LSeries (RHTower.Sieve.complexCoeff G) z =
          ∑ d ∈ Finset.Icc a b, ((G d : ℝ) : ℂ) * (d : ℂ) ^ (-z) := by
    intro G a b ha1 hlo hhi z
    rw [RHTower.Sieve.LSeries_eq_sum_term_of_support (hsupp_Icc ha1 hlo hhi) z]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := le_trans ha1 (Finset.mem_Icc.mp hd).1
    have hd0 : d ≠ 0 := by omega
    rw [LSeries.term_def, if_neg hd0, RHTower.Sieve.complexCoeff_apply,
      Complex.cpow_neg, div_eq_mul_inv]
  have hvb : RHTower.Sieve.VanishesBelow (∏ q ∈ S, F q) (∏ q ∈ S, M q) := by
    induction S using Finset.induction_on with
    | empty =>
        intro n hn
        have hn0 : n = 0 := by simpa using hn
        subst hn0; simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact RHTower.Sieve.vanishesBelow_mul
          (hlow a (Finset.mem_insert_self a s))
          (ih (fun q hq => hM1 q (Finset.mem_insert_of_mem hq))
              (fun q hq => hMB q (Finset.mem_insert_of_mem hq))
              (fun q hq => hlow q (Finset.mem_insert_of_mem hq))
              (fun q hq => hhigh q (Finset.mem_insert_of_mem hq)))
  have hus : RHTower.Sieve.UpperSupported (∏ q ∈ S, F q) (∏ q ∈ S, B q) := by
    induction S using Finset.induction_on with
    | empty =>
        simpa using RHTower.Sieve.upperSupported_one
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (hhigh a (Finset.mem_insert_self a s)).mul
          (ih (fun q hq => hM1 q (Finset.mem_insert_of_mem hq))
              (fun q hq => hMB q (Finset.mem_insert_of_mem hq))
              (fun q hq => hlow q (Finset.mem_insert_of_mem hq))
              (fun q hq => hhigh q (Finset.mem_insert_of_mem hq)))
  have hsum_each : ∀ q ∈ S, ∀ z : ℂ,
      LSeriesSummable (RHTower.Sieve.complexCoeff (F q)) z := fun q hq z =>
    LSeriesSummable_of_support (s := Finset.Icc (M q) (B q))
      (hsupp_Icc (hM1 q hq) (hlow q hq) (hhigh q hq))
  refine ⟨hvb, hus,
    fun z => RHTower.Sieve.LSeriesSummable_complexCoeff_finsetProd S F z
      (fun q hq => hsum_each q hq z),
    fun z => ?_⟩
  rw [RHTower.Sieve.LSeries_complexCoeff_finsetProd S F z (fun q hq => hsum_each q hq z)]
  refine Finset.prod_congr rfl fun q hq =>
    hlseries_single (hM1 q hq) (hlow q hq) (hhigh q hq) z

lemma trivial_factor_dirSum_le_hb
    {F : ArithmeticFunction ℝ} {M : ℕ} (hM1 : 1 ≤ M)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hF_bd : ∀ d, |F d| ≤ L₀)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (τ : ℝ) :
    ‖∑ d ∈ Finset.Icc M (4 * M),
      ((F d : ℝ) : ℂ) *
        (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
    4 * L₀ * (M : ℝ) ^ (-2 * σ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  refine (norm_sum_le _ _).trans ?_
  calc (∑ d ∈ Finset.Icc M (4 * M),
          ‖((F d : ℝ) : ℂ) * (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖)
      ≤ ∑ _d ∈ Finset.Icc M (4 * M), (L₀ * (M : ℝ) ^ (-(1 + 2 * σ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_lo : M ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (le_trans hM1 hd_lo)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
        have hre : (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I).re = -(1 + 2 * σ) := by simp
        rw [hre]
        have hdr : (d : ℝ) ^ (-(1 + 2 * σ)) ≤ (M : ℝ) ^ (-(1 + 2 * σ)) := by
          rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hM_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _)
            (Real.rpow_le_rpow hM_pos.le (Nat.cast_le.mpr hd_lo) (by linarith))
        exact mul_le_mul (hF_bd d) hdr (Real.rpow_nonneg hd_pos.le _) hL₀
    _ = ((Finset.Icc M (4 * M)).card : ℝ) * (L₀ * (M : ℝ) ^ (-(1 + 2 * σ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (M : ℝ)) * (L₀ * (M : ℝ) ^ (-(1 + 2 * σ))) := by
        have hcard : (Finset.Icc M (4 * M)).card ≤ 4 * M := by
          rw [Nat.card_Icc]; omega
        have hcard_r : ((Finset.Icc M (4 * M)).card : ℝ) ≤ 4 * (M : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = 4 * L₀ * (M : ℝ) ^ (-2 * σ) := by
        have hpow : (M : ℝ) * (M : ℝ) ^ (-(1 + 2 * σ)) = (M : ℝ) ^ (-2 * σ) := by
          calc (M : ℝ) * (M : ℝ) ^ (-(1 + 2 * σ))
              = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 + 2 * σ)) := by rw [Real.rpow_one]
            _ = (M : ℝ) ^ ((1 : ℝ) + -(1 + 2 * σ)) := (Real.rpow_add hM_pos _ _).symm
            _ = (M : ℝ) ^ (-2 * σ) := by congr 1; ring
        calc (4 * (M : ℝ)) * (L₀ * (M : ℝ) ^ (-(1 + 2 * σ)))
            = 4 * L₀ * ((M : ℝ) * (M : ℝ) ^ (-(1 + 2 * σ))) := by ring
          _ = 4 * L₀ * (M : ℝ) ^ (-2 * σ) := by rw [hpow]

/-- Fixed-abscissa (`c = 1`) Mellin localization for any `U`-factor product `∏_{q ∈ U} F_q`
with each `F_q` supported on `[M_q, 4 M_q]` (`1 ≤ M_q`, `|F_q d| ≤ L₀`). -/
lemma mellin_trunc_finset_prod_le_hb (m_tail : ℕ) :
    ∃ C_mel C_tail : ℝ, 0 < C_mel ∧ 0 < C_tail ∧
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (M : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      (∀ q ∈ U, 1 ≤ M q) →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (M q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * M q)) →
      ∀ {L₀ : ℝ}, 0 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {X : ℕ}, 1 ≤ X →
      ∀ {T_P : ℝ}, 1 ≤ T_P →
      ∀ ω : ℝ,
        ∃ η_ω ∈ Set.Icc (-T_P) T_P,
          ‖∑ n ∈ Finset.Icc X (3 * X),
            (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
              ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ ≤
          C_mel * (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (M q) (4 * M q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η_ω : ℝ) : ℂ) * Complex.I)‖ +
          C_tail * (4 * L₀) ^ U.card * (∏ q ∈ U, (M q : ℝ) ^ (-2 * σ)) *
            (X : ℝ) / T_P ^ m_tail := by
  obtain ⟨C_t, hCt_pos, htail_bd⟩ := mellin_line_one_tail_le_hb m_tail
  set I_one : ℝ := ∫ η : ℝ, ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖
  have hI1_nn : 0 ≤ I_one := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨(I_one + 1) / (2 * Real.pi), C_t / (2 * Real.pi) + 1, by positivity, by positivity,
    fun {ι} _ U M F hM1 hlow hhigh {L₀} hL₀ hF_bd {σ} hσ0 {X} hX1 {T_P} hTP1 ω => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hMB : ∀ q ∈ U, M q ≤ 4 * M q := fun q _ => by omega
  obtain ⟨hvb_prod, hus_prod, _, hlseries_prod⟩ :=
    finset_prod_support_and_LSeries_hb U M (fun q => 4 * M q) F hM1 hMB hlow hhigh
  set N_lo : ℕ := ∏ q ∈ U, M q
  set N_hi : ℕ := ∏ q ∈ U, (4 * M q)
  have hNlo1 : 1 ≤ N_lo := by
    dsimp only [N_lo]
    have hpos : 0 < ∏ q ∈ U, M q := Finset.prod_pos fun q hq => by have := hM1 q hq; omega
    omega
  -- Extend `Finset.Icc X (3 * X)` to `Finset.Icc N_lo N_hi` using `smoothDyadicWindow = 0` outside `(X, 3 * X)`:
  obtain ⟨_, hw_le1, hw_ge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
  have hsum_ext :
      (∑ n ∈ Finset.Icc X (3 * X),
        (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
          ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Icc N_lo N_hi,
        (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
          ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) := by
    let term : ℕ → ℂ := fun n =>
      (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
        ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
    trans (∑ n ∈ Finset.Icc X (3 * X) ∩ Finset.Icc N_lo N_hi, term n)
    · symm
      refine Finset.sum_subset Finset.inter_subset_left fun n hnX hn_not => ?_
      have hnot_supp : n ∉ Finset.Icc N_lo N_hi := fun h =>
        hn_not (Finset.mem_inter.mpr ⟨hnX, h⟩)
      have hzero : (∏ q ∈ U, F q) n = 0 := by
        by_contra hne
        have hub := (Finset.mem_Icc.mp (hus_prod n hne)).2
        have hlb : N_lo ≤ n := by
          by_contra hlt; exact hne (hvb_prod n (not_le.mp hlt))
        exact hnot_supp (Finset.mem_Icc.mpr ⟨hlb, hub⟩)
      dsimp only [term]; rw [hzero, Complex.ofReal_zero, zero_mul, zero_mul]
    · refine Finset.sum_subset Finset.inter_subset_right fun n hnN hn_not => ?_
      have hnot_X : n ∉ Finset.Icc X (3 * X) := fun h =>
        hn_not (Finset.mem_inter.mpr ⟨h, hnN⟩)
      rw [Finset.mem_Icc, not_and_or] at hnot_X
      have hw0 : smoothDyadicWindow ((n : ℝ) / (X : ℝ)) = 0 := by
        rcases hnot_X with hlt | hgt
        · apply hw_le1
          rw [div_le_one hX_pos]
          exact Nat.cast_le.mpr (by omega)
        · apply hw_ge3
          rw [le_div_iff₀ hX_pos]
          have : 3 * X ≤ n := by omega
          exact_mod_cast this
      dsimp only [term]; rw [hw0, Complex.ofReal_zero, mul_zero, zero_mul]
  let P_prod : ℝ → ℂ := fun η =>
    ∏ q ∈ U, ∑ d ∈ Finset.Icc (M q) (4 * M q),
      ((F q d : ℝ) : ℂ) *
        (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η : ℝ) : ℂ) * Complex.I)
  have hP_cont : Continuous P_prod := by
    refine continuous_finset_prod U fun q _ =>
      continuous_finset_sum _ fun d hd => ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · exfalso; have := hM1 q ‹_›; have := (Finset.mem_Icc.mp hd).1; omega
    · have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have heq : (fun η : ℝ =>
          ((F q d : ℝ) : ℂ) *
            (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η : ℝ) : ℂ) * Complex.I)) =
          fun η : ℝ =>
            ((F q d : ℝ) : ℂ) *
              Complex.exp (Complex.log (d : ℂ) *
                (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η : ℝ) : ℂ) * Complex.I)) := by
        funext η
        rw [Complex.cpow_def_of_ne_zero hdc]
      rw [heq]
      fun_prop
  have hP_triv : ∀ η : ℝ,
      ‖P_prod η‖ ≤ (4 * L₀) ^ U.card * ∏ q ∈ U, (M q : ℝ) ^ (-2 * σ) := by
    intro η
    dsimp only [P_prod]
    rw [norm_prod]
    calc (∏ q ∈ U, ‖∑ d ∈ Finset.Icc (M q) (4 * M q),
            ((F q d : ℝ) : ℂ) *
              (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η : ℝ) : ℂ) * Complex.I)‖)
        ≤ ∏ q ∈ U, (4 * L₀ * (M q : ℝ) ^ (-2 * σ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q hq =>
            trivial_factor_dirSum_le_hb (hM1 q hq) hL₀ (hF_bd q hq) hσ0 (ω - η)
      _ = (4 * L₀) ^ U.card * ∏ q ∈ U, (M q : ℝ) ^ (-2 * σ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  -- Pointwise identity between the `N_lo..N_hi` sum at `1 + iη` and `P_prod η`:
  have hpt_lseries : ∀ η : ℝ,
      (∑ n ∈ Finset.Icc N_lo N_hi,
        (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
          (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) *
          (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
      P_prod η := by
    intro η
    set z_η : ℂ := ((1 + 2 * σ : ℝ) : ℂ) - ((ω - η : ℝ) : ℂ) * Complex.I
    have hneg_z : -z_η = -((1 + 2 * σ : ℝ) : ℂ) + ((ω - η : ℝ) : ℂ) * Complex.I := by
      dsimp only [z_η]; ring
    have hl := hlseries_prod z_η
    have hl_sum :
        LSeries (RHTower.Sieve.complexCoeff (∏ q ∈ U, F q)) z_η =
          ∑ n ∈ Finset.Icc N_lo N_hi,
            (((∏ q ∈ U, F q) n : ℝ) : ℂ) * (n : ℂ) ^ (-z_η) := by
      have hsupp : ∀ n : ℕ, RHTower.Sieve.complexCoeff (∏ q ∈ U, F q) n ≠ 0 →
          n ∈ Finset.Icc N_lo N_hi := by
        intro n hne
        have hGn : (∏ q ∈ U, F q) n ≠ 0 := fun h0 =>
          hne (by simp [RHTower.Sieve.complexCoeff_apply, h0])
        have hub := (Finset.mem_Icc.mp (hus_prod n hGn)).2
        have hlb : N_lo ≤ n := by
          by_contra hlt; exact hGn (hvb_prod n (not_le.mp hlt))
        exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
      rw [RHTower.Sieve.LSeries_eq_sum_term_of_support hsupp z_η]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hNlo1 (Finset.mem_Icc.mp hn).1
      have hn0 : n ≠ 0 := by omega
      rw [LSeries.term_def, if_neg hn0, RHTower.Sieve.complexCoeff_apply,
        Complex.cpow_neg, div_eq_mul_inv]
    rw [hl_sum, hneg_z] at hl
    dsimp only [P_prod]
    rw [← hl]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := le_trans hNlo1 (Finset.mem_Icc.mp hn).1
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_assoc]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hnc, Complex.cpow_def_of_ne_zero hnc,
      Complex.cpow_def_of_ne_zero hnc, ← Complex.exp_add]
    congr 1; push_cast; ring
  -- Expand `w₀(n / X)` by `smoothDyadicWindow_eq_mellin_integral` (`c = 1`) and exchange finite sum and integral:
  have hΦ_cont : Continuous (fun η : ℝ =>
      smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
    smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.1.continuous.comp (by fun_prop)
  have hint_sym : Integrable
      (fun η : ℝ => smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
    integrable_smoothDyadicMellinSymbol_line zero_lt_one
  let ig_n : ℕ → ℝ → ℂ := fun n η =>
    (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
      ((((∏ q ∈ U, F q) n : ℝ) : ℂ) *
        (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I)) *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I))
  have hint_ign : ∀ n ∈ Finset.Icc N_lo N_hi, Integrable (ig_n n) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hNlo1 (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnc_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcont_n : Continuous (ig_n n) := by
      dsimp only [ig_n]
      have hcX : Continuous (fun η : ℝ => (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)
      have hcn : Continuous (fun η : ℝ => (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hnc_ne)
      exact ((hcX.mul hΦ_cont).mul ((continuous_const.mul hcn).mul continuous_const))
    set C_n : ℝ := (X : ℝ) * (|(∏ q ∈ U, F q) n| * (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-2 * σ))
    refine Integrable.mono' (hint_sym.norm.const_mul C_n) hcont_n.aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    dsimp only [ig_n]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_natCast X, ← Complex.ofReal_natCast n,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hr1 : ((1 : ℂ) + (η : ℂ) * Complex.I).re = 1 := by simp
    have hr2 : (-((1 : ℂ) + (η : ℂ) * Complex.I)).re = -1 := by simp
    have hr3 : (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I).re = -2 * σ := by simp
    rw [hr1, hr2, hr3, Real.rpow_one]
    dsimp only [C_n]
    exact le_of_eq (by ring)
  let G_tot : ℝ → ℂ := fun η =>
    (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
      smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
      P_prod η
  have hsum_int_eq :
      (∑ n ∈ Finset.Icc N_lo N_hi,
        (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
          ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ η : ℝ, G_tot η := by
    have hstep1 :
        (∑ n ∈ Finset.Icc N_lo N_hi,
          (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ n ∈ Finset.Icc N_lo N_hi, ∫ η : ℝ, ig_n n η := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hNlo1 (Finset.mem_Icc.mp hn).1
      rw [smoothDyadicWindow_eq_mellin_integral hn1 hX1 (c := 1) zero_lt_one]
      have hpull :
          (((∏ q ∈ U, F q) n : ℝ) : ℂ) *
              (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ∫ η : ℝ,
                  (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
                    smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
                    (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I) =
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((((∏ q ∈ U, F q) n : ℝ) : ℂ) *
              (∫ η : ℝ,
                (X : ℂ) ^ ((1 : ℂ) + (η : ℂ) * Complex.I) *
                  smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I) *
                  (n : ℂ) ^ (-((1 : ℂ) + (η : ℂ) * Complex.I))) *
              (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)) := by ring
      rw [hpull, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
      congr 1
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only [ig_n]
      ring
    rw [hstep1, ← MeasureTheory.integral_finset_sum _ hint_ign]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only [G_tot, ig_n]
    rw [← Finset.mul_sum, hpt_lseries η]
  have hG_norm : ∀ η : ℝ,
      ‖G_tot η‖ =
        (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * ‖P_prod η‖ := by
    intro η
    dsimp only [G_tot]
    rw [norm_mul, norm_mul, ← Complex.ofReal_natCast X,
      Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hr1 : ((1 : ℂ) + (η : ℂ) * Complex.I).re = 1 := by simp
    rw [hr1, Real.rpow_one]
  set B_triv : ℝ := (4 * L₀) ^ U.card * ∏ q ∈ U, (M q : ℝ) ^ (-2 * σ)
  have hG_int : Integrable G_tot := by
    have hXc_ne : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG_cont : Continuous G_tot :=
      ((Continuous.const_cpow (by fun_prop) (Or.inl hXc_ne)).mul hΦ_cont).mul hP_cont
    refine Integrable.mono'
      (hint_sym.norm.const_mul ((X : ℝ) * B_triv))
      hG_cont.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [hG_norm η]
    calc (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * ‖P_prod η‖
        ≤ (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * B_triv :=
          mul_le_mul_of_nonneg_left (hP_triv η) (by positivity)
      _ = ((X : ℝ) * B_triv) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by
          ring
  obtain ⟨η_ω, hη_mem, hη_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith : -T_P ≤ T_P)) hP_cont.norm.continuousOn
  refine ⟨η_ω, hη_mem, ?_⟩
  rw [hsum_ext, hsum_int_eq, ← MeasureTheory.integral_add_compl measurableSet_Icc hG_int, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Core `[-T_P, T_P]`:
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcore_int :
        ‖∫ η in Set.Icc (-T_P) T_P, G_tot η‖ ≤ (X : ℝ) * ‖P_prod η_ω‖ * I_one := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hm := MeasureTheory.setIntegral_mono_on hG_int.norm.integrableOn
        ((hint_sym.norm.const_mul ((X : ℝ) * ‖P_prod η_ω‖)).integrableOn)
        measurableSet_Icc fun η hη => by
          rw [hG_norm η]
          have hmax_η : ‖P_prod η‖ ≤ ‖P_prod η_ω‖ := hη_max hη
          calc (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * ‖P_prod η‖
              ≤ (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ *
                  ‖P_prod η_ω‖ :=
                mul_le_mul_of_nonneg_left hmax_η (by positivity)
            _ = ((X : ℝ) * ‖P_prod η_ω‖) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
      refine hm.trans ?_
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact MeasureTheory.setIntegral_le_integral hint_sym.norm
        (Eventually.of_forall fun _ => norm_nonneg _)
    calc (1 / (2 * Real.pi)) * ‖∫ η in Set.Icc (-T_P) T_P, G_tot η‖
        ≤ (1 / (2 * Real.pi)) * ((X : ℝ) * ‖P_prod η_ω‖ * I_one) :=
          mul_le_mul_of_nonneg_left hcore_int (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ((X : ℝ) * ‖P_prod η_ω‖ * (I_one + 1)) := by
          have : 0 ≤ (1 / (2 * Real.pi)) * ((X : ℝ) * ‖P_prod η_ω‖) := by positivity
          nlinarith only [this]
      _ = ((I_one + 1) / (2 * Real.pi)) * (X : ℝ) * ‖P_prod η_ω‖ := by ring
  · -- Tail `|η| > T_P`:
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htail_int :
        ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, G_tot η‖ ≤ (X : ℝ) * B_triv * (C_t / T_P ^ m_tail) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hm := MeasureTheory.setIntegral_mono_on hG_int.norm.integrableOn
        ((hint_sym.norm.const_mul ((X : ℝ) * B_triv)).integrableOn)
        measurableSet_Icc.compl fun η _ => by
          rw [hG_norm η]
          calc (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * ‖P_prod η‖
              ≤ (X : ℝ) * ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ * B_triv :=
                mul_le_mul_of_nonneg_left (hP_triv η) (by positivity)
            _ = ((X : ℝ) * B_triv) *
                  ‖smoothDyadicMellinSymbol ((1 : ℂ) + (η : ℂ) * Complex.I)‖ := by ring
      refine hm.trans ?_
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htail_bd hTP1) (by dsimp only [B_triv]; positivity)
    have hB_nn : 0 ≤ B_triv * (X : ℝ) / T_P ^ m_tail := by dsimp only [B_triv]; positivity
    calc (1 / (2 * Real.pi)) * ‖∫ η in (Set.Icc (-T_P) T_P)ᶜ, G_tot η‖
        ≤ (1 / (2 * Real.pi)) * ((X : ℝ) * B_triv * (C_t / T_P ^ m_tail)) :=
          mul_le_mul_of_nonneg_left htail_int (by positivity)
      _ = (C_t / (2 * Real.pi)) * (B_triv * (X : ℝ) / T_P ^ m_tail) := by ring
      _ ≤ (C_t / (2 * Real.pi) + 1) * B_triv * (X : ℝ) / T_P ^ m_tail := by
          have h1 : (C_t / (2 * Real.pi)) * (B_triv * (X : ℝ) / T_P ^ m_tail) ≤
              (C_t / (2 * Real.pi) + 1) * (B_triv * (X : ℝ) / T_P ^ m_tail) :=
            mul_le_mul_of_nonneg_right (by linarith) hB_nn
          have h2 : (C_t / (2 * Real.pi) + 1) * (B_triv * (X : ℝ) / T_P ^ m_tail) =
              (C_t / (2 * Real.pi) + 1) * B_triv * (X : ℝ) / T_P ^ m_tail := by ring
          linarith

/-- Shifted-ordinate discrete Montgomery–Vaughan cardinality bound for any grouped factor `H`
supported on `[M_G, B_G]` (`1 ≤ M_G ≤ B_G`, `∑_{n = M_G}^{B_G} (H n)^2 ≤ E_G * M_G`). -/
lemma card_levelSet_groupedFactor_le_hb
    {σ : ℝ} (hσ0 : 0 ≤ σ) {M_G B_G : ℕ} (hM1 : 1 ≤ M_G) (hMB : M_G ≤ B_G)
    (H : ArithmeticFunction ℝ) {E_G : ℝ} (hE0 : 0 ≤ E_G)
    (hH_l2 : ∑ n ∈ Finset.Icc M_G B_G, (H n) ^ 2 ≤ E_G * (M_G : ℝ))
    (W' : Finset ℝ) (η_fn : ℝ → ℝ)
    {T_max U_low : ℝ} (hT1 : 1 ≤ T_max) (hU : 0 < U_low)
    (hsep' : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ |(x - η_fn x) - (y - η_fn y)|)
    (hT_bd : ∀ x ∈ W', |x - η_fn x| ≤ T_max)
    (hlow : ∀ x ∈ W',
      U_low ≤
        ‖∑ n ∈ Finset.Icc M_G B_G,
          ((H n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) :
    (W'.card : ℝ) ≤
      (2 * T_max + 1 + 4 * ((B_G + 1 : ℕ) : ℝ) * (1 + Real.log ((B_G + 1 : ℕ) : ℝ))) *
        (1 + 2 * Real.log ((B_G + 1 : ℕ) : ℝ)) *
        E_G * (M_G : ℝ) ^ (-1 - 4 * σ) / U_low ^ 2 := by
  classical
  set N_top : ℕ := B_G + 1
  have hNtop2 : 2 ≤ N_top := by dsimp only [N_top]; omega
  let vec_H : Fin N_top → ℂ := fun idx =>
    if (idx : ℕ) + 1 ∈ Finset.Icc M_G B_G then
      ((H ((idx : ℕ) + 1) * (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ)) : ℝ) : ℂ)
    else 0
  have hdir_eq : ∀ t : ℝ,
      _root_.RHTower.Sieve.dirPoly N_top vec_H t =
        ∑ n ∈ Finset.Icc M_G B_G,
          ((H n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold _root_.RHTower.Sieve.dirPoly vec_H
    trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin N_top => (idx : ℕ) + 1 ∈ Finset.Icc M_G B_G),
      ((H ((idx : ℕ) + 1) * (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ)) : ℝ) : ℂ) *
        Complex.exp (((t * Real.log (((idx : ℕ) : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun idx _ => ?_
      split_ifs <;> simp
    · refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
        (fun n => if h : n - 1 < N_top then ⟨n - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
      · intro n hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
        have hn1 : 1 ≤ n := le_trans hM1 hn_lo
        have hlt : n - 1 < N_top := by dsimp only [N_top]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; rw [dif_pos hlt]; dsimp only; rw [Nat.sub_add_cancel hn1]; exact hn
      · intro idx _
        have hlt : (idx : ℕ) + 1 - 1 < N_top := by have := idx.isLt; omega
        dsimp only; rw [dif_pos hlt]; ext; dsimp only; omega
      · intro n hn
        have hn1 : 1 ≤ n := le_trans hM1 (Finset.mem_Icc.mp hn).1
        have hlt : n - 1 < N_top := by dsimp only [N_top]; omega
        dsimp only; rw [dif_pos hlt]; dsimp only; exact Nat.sub_add_cancel hn1
      · intro idx _
        set b : ℕ := (idx : ℕ) + 1
        have hb1 : 1 ≤ b := Nat.succ_pos _
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
        have hbc_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast_b : ((idx : ℕ) : ℝ) + 1 = (b : ℝ) := by dsimp only [b]; push_cast; ring
        rw [hcast_b, Complex.ofReal_mul, mul_assoc]
        congr 1
        rw [Complex.cpow_def_of_ne_zero hbc_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hb_pos.le, Real.rpow_def_of_pos hb_pos,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
  have henergy :
      (∑ idx : Fin N_top, ‖vec_H idx‖ ^ 2) ≤ E_G * (M_G : ℝ) ^ (-1 - 4 * σ) := by
    have hMG_pos : (0 : ℝ) < (M_G : ℝ) := Nat.cast_pos.mpr hM1
    trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin N_top => (idx : ℕ) + 1 ∈ Finset.Icc M_G B_G),
      (H ((idx : ℕ) + 1)) ^ 2 * (M_G : ℝ) ^ (-2 - 4 * σ))
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun idx _ => ?_
      dsimp only [vec_H]
      by_cases hmem : (idx : ℕ) + 1 ∈ Finset.Icc M_G B_G
      · rw [if_pos hmem, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
        have hb_lo : M_G ≤ (idx : ℕ) + 1 := (Finset.mem_Icc.mp hmem).1
        have hb_pos : (0 : ℝ) < (((idx : ℕ) + 1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (le_trans hM1 hb_lo)
        rw [abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
        have hr_le :
            ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ))) ^ 2 ≤ (M_G : ℝ) ^ (-2 - 4 * σ) := by
          have h1 : (((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ)) ≤ (M_G : ℝ) ^ (-(1 + 2 * σ)) := by
            rw [Real.rpow_neg hb_pos.le, Real.rpow_neg hMG_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hMG_pos _)
              (Real.rpow_le_rpow hMG_pos.le (Nat.cast_le.mpr hb_lo) (by linarith))
          calc ((((idx : ℕ) + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ))) ^ 2
              ≤ ((M_G : ℝ) ^ (-(1 + 2 * σ))) ^ 2 :=
                pow_le_pow_left₀ (Real.rpow_nonneg hb_pos.le _) h1 2
            _ = (M_G : ℝ) ^ (-(1 + 2 * σ)) * (M_G : ℝ) ^ (-(1 + 2 * σ)) := sq _
            _ = (M_G : ℝ) ^ (-(1 + 2 * σ) + -(1 + 2 * σ)) := (Real.rpow_add hMG_pos _ _).symm
            _ = (M_G : ℝ) ^ (-2 - 4 * σ) := by congr 1; ring
        exact mul_le_mul_of_nonneg_left hr_le (sq_nonneg _)
      · rw [if_neg hmem, norm_zero, zero_pow two_ne_zero]; exact le_rfl
    · have hbij :
          (∑ idx ∈ Finset.univ.filter (fun idx : Fin N_top => (idx : ℕ) + 1 ∈ Finset.Icc M_G B_G),
            (H ((idx : ℕ) + 1)) ^ 2 * (M_G : ℝ) ^ (-2 - 4 * σ)) =
          (∑ n ∈ Finset.Icc M_G B_G, (H n) ^ 2) * (M_G : ℝ) ^ (-2 - 4 * σ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_nbij' (fun idx => (idx : ℕ) + 1)
          (fun n => if h : n - 1 < N_top then ⟨n - 1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro idx hidx; exact (Finset.mem_filter.mp hidx).2
        · intro n hn
          have hn1 : 1 ≤ n := le_trans hM1 (Finset.mem_Icc.mp hn).1
          have hlt : n - 1 < N_top := by dsimp only [N_top]; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only; rw [dif_pos hlt]; dsimp only; rw [Nat.sub_add_cancel hn1]; exact hn
        · intro idx _
          have hlt : (idx : ℕ) + 1 - 1 < N_top := by have := idx.isLt; omega
          dsimp only; rw [dif_pos hlt]; ext; dsimp only; omega
        · intro n hn
          have hn1 : 1 ≤ n := le_trans hM1 (Finset.mem_Icc.mp hn).1
          have hlt : n - 1 < N_top := by dsimp only [N_top]; omega
          dsimp only; rw [dif_pos hlt]; dsimp only; exact Nat.sub_add_cancel hn1
        · intro _ _; rfl
      rw [hbij]
      calc (∑ n ∈ Finset.Icc M_G B_G, (H n) ^ 2) * (M_G : ℝ) ^ (-2 - 4 * σ)
          ≤ (E_G * (M_G : ℝ)) * (M_G : ℝ) ^ (-2 - 4 * σ) :=
            mul_le_mul_of_nonneg_right hH_l2 (Real.rpow_nonneg hMG_pos.le _)
        _ = E_G * ((M_G : ℝ) ^ (1 : ℝ) * (M_G : ℝ) ^ (-2 - 4 * σ)) := by
            rw [Real.rpow_one]; ring
        _ = E_G * (M_G : ℝ) ^ (-1 - 4 * σ) := by
            rw [← Real.rpow_add hMG_pos]; congr 2; ring
  let sh : ℝ → ℝ := fun x => x - η_fn x
  have hinj : Set.InjOn sh (W' : Set ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep' x hx y hy hne
    change 1 ≤ |sh x - sh y| at h1
    rw [hxy, sub_self, abs_zero] at h1
    linarith
  let T_set : Finset ℝ := W'.image sh
  have hcard_eq : T_set.card = W'.card := Finset.card_image_of_injOn hinj
  have hT_sep : ∀ t₁ ∈ T_set, ∀ t₂ ∈ T_set, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
    exact hsep' x hx y hy (fun h => hne (congrArg sh h))
  have hT_diam : ∀ t₁ ∈ T_set, ∀ t₂ ∈ T_set, |t₁ - t₂| ≤ 2 * T_max := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht₂
    have h1 := hT_bd x hx
    have h2 := hT_bd y hy
    have htri := abs_sub (sh x) (sh y)
    linarith
  have hsum_low :
      (W'.card : ℝ) * U_low ^ 2 ≤
        ∑ t ∈ T_set, ‖_root_.RHTower.Sieve.dirPoly N_top vec_H t‖ ^ 2 := by
    rw [← hcard_eq]
    calc (T_set.card : ℝ) * U_low ^ 2
        = ∑ _t ∈ T_set, U_low ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T_set, ‖_root_.RHTower.Sieve.dirPoly N_top vec_H t‖ ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          rw [hdir_eq (sh x)]
          exact pow_le_pow_left₀ hU.le (hlow x hx) 2
  have hmv := _root_.RHTower.Sieve.sum_normSq_dirPoly_finset_le
    N_top hNtop2 vec_H (by positivity : 0 ≤ 2 * T_max) hT_sep hT_diam
  have hwin_nn :
      0 ≤ (2 * T_max + 1 + 4 * (N_top : ℝ) * (1 + Real.log (N_top : ℝ))) *
            (1 + 2 * Real.log (N_top : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (N_top : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    positivity
  have hprod_le :
      (W'.card : ℝ) * U_low ^ 2 ≤
        (2 * T_max + 1 + 4 * (N_top : ℝ) * (1 + Real.log (N_top : ℝ))) *
          (1 + 2 * Real.log (N_top : ℝ)) * E_G * (M_G : ℝ) ^ (-1 - 4 * σ) := by
    refine hsum_low.trans (hmv.trans ?_)
    calc _ ≤ (2 * T_max + 1 + 4 * (N_top : ℝ) * (1 + Real.log (N_top : ℝ))) *
              (1 + 2 * Real.log (N_top : ℝ)) * (E_G * (M_G : ℝ) ^ (-1 - 4 * σ)) :=
          mul_le_mul_of_nonneg_left henergy hwin_nn
      _ = _ := by ring
  exact (le_div_iff₀ (sq_pos_of_pos hU)).mpr hprod_le

lemma abs_finset_prod_le_divisors_mul_pow_hb
    {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (F : ι → ArithmeticFunction ℝ)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hF_bd : ∀ q ∈ G, ∀ n, |F q n| ≤ L₀) (n : ℕ) :
    |(∏ q ∈ G, F q) n| ≤ ((n.divisors.card : ℝ) * L₀) ^ G.card := by
  induction G using Finset.induction_on generalizing n with
  | empty =>
      by_cases hn : n = 1 <;> simp [hn]
  | @insert a u ha ih =>
      rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply]
      calc |∑ x ∈ n.divisorsAntidiagonal, F a x.1 * (∏ q ∈ u, F q) x.2|
          ≤ ∑ x ∈ n.divisorsAntidiagonal, |F a x.1 * (∏ q ∈ u, F q) x.2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, L₀ * (((n.divisors.card : ℝ) * L₀) ^ u.card) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hn0 : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2
            have hxn : x.2 ∣ n :=
              Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
            have hcard : (x.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
              exact_mod_cast RHTower.Sieve.card_divisors_mono_of_dvd hxn hn0
            have hbase : (x.2.divisors.card : ℝ) * L₀ ≤ (n.divisors.card : ℝ) * L₀ :=
              mul_le_mul_of_nonneg_right hcard hL₀
            rw [abs_mul]
            exact mul_le_mul (hF_bd a (Finset.mem_insert_self a u) x.1)
              ((ih (fun q hq => hF_bd q (Finset.mem_insert_of_mem hq)) x.2).trans
                (pow_le_pow_left₀ (by positivity) hbase u.card))
              (abs_nonneg _) hL₀
        _ = ((n.divisors.card : ℝ) * L₀) ^ (insert a u).card := by
            rw [Finset.sum_const, nsmul_eq_mul,
              RHTower.Sieve.card_divisorsAntidiagonal_eq_card_divisors,
              Finset.card_insert_of_notMem ha, pow_succ]
            ring

lemma card_oneSeparated_interval_le_hb
    (W : Finset ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hsub : ∀ x ∈ W, x ∈ Set.Icc (-B) B)
    (hsep : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ |x - y|) :
    (W.card : ℝ) ≤ 2 * B + 2 := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  · let e : Fin W.card ↪o ℝ := W.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin W.card, e i ∈ W := fun i => W.orderEmbOfFin_mem rfl i
    have he_step : ∀ (d : ℕ) (i j : Fin W.card), (j : ℕ) = (i : ℕ) + d →
        (d : ℝ) ≤ e j - e i := by
      intro d
      induction d with
      | zero =>
          intro i j hij
          have heq : i = j := Fin.ext (by omega)
          subst heq; simp
      | succ k ih =>
          intro i j hij
          let mid : Fin W.card := ⟨(i : ℕ) + k, by have := j.isLt; omega⟩
          have h1 : (k : ℝ) ≤ e mid - e i := ih i mid rfl
          have hlt_mj : mid < j := Fin.lt_def.mpr (by dsimp only [mid]; omega)
          have h2 : 1 ≤ |e j - e mid| :=
            hsep (e j) (he_mem j) (e mid) (he_mem mid) (e.injective.ne hlt_mj.ne')
          rw [abs_of_nonneg (sub_nonneg.mpr (e.monotone hlt_mj.le))] at h2
          push_cast; linarith
    have hpos : 0 < W.card := Finset.card_pos.mpr hne
    let i₀ : Fin W.card := ⟨0, hpos⟩
    let i₁ : Fin W.card := ⟨W.card - 1, Nat.sub_lt hpos zero_lt_one⟩
    have hstep := he_step (W.card - 1) i₀ i₁ (by dsimp only [i₀, i₁]; omega)
    have hlo := (hsub (e i₀) (he_mem i₀)).1
    have hhi := (hsub (e i₁) (he_mem i₁)).2
    have hsub_cast : ((W.card - 1 : ℕ) : ℝ) = (W.card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hsub_cast] at hstep
    linarith

/-- Single sub-bandwidth `U`-factor tuple level-set cardinality bound via `subbandwidth_simplex_binPacking_dominance`,
dyadic amplitude cell pigeonhole, `(2 X^δ + 2)`-thinning, and grouped discrete Montgomery–Vaughan. -/
private lemma card_subbandwidth_tuple_levelSet_le_hb
    {σ α θ : ℝ} (hσ0 : 0 < σ) (_hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {K : ℕ} (hK1 : 1 ≤ K) :
    let η_gap : ℝ := hbDominanceGap α θ
    let δ_sl : ℝ := hbDominanceSlack α θ
    let δ : ℝ := min (δ_sl / 8) (η_gap / 8)
    ∃ C_tup : ℝ, 0 < C_tup ∧
      ∀ {ι : Type*} [DecidableEq ι] (U : Finset ι) (M : ι → ℕ) (F : ι → ArithmeticFunction ℝ),
      U.card ≤ 2 * K →
      (∀ q ∈ U, 1 ≤ M q) →
      (∀ q ∈ U, RHTower.Sieve.VanishesBelow (F q) (M q)) →
      (∀ q ∈ U, RHTower.Sieve.UpperSupported (F q) (4 * M q)) →
      ∀ {X : ℕ}, 16 ≤ X →
      (∀ q ∈ U, (M q : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ_sl)) →
      (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (∏ q ∈ U, (M q : ℝ)) →
      (X : ℝ) ^ (1 - δ_sl) ≤ (∏ q ∈ U, (M q : ℝ)) →
      (∏ q ∈ U, (M q : ℝ)) ≤ 3 * (X : ℝ) →
      ∀ {L₀ : ℝ}, 1 ≤ L₀ → (∀ q ∈ U, ∀ d, |F q d| ≤ L₀) →
      ∀ (W_tup : Finset ℝ) (η_fn : ℝ → ℝ) {V_th : ℝ},
      0 < V_th → V_th ≤ 1 →
      (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) →
      (∀ x ∈ W_tup, x ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ)) →
      (∀ x ∈ W_tup, ∀ y ∈ W_tup, x ≠ y → 1 ≤ |x - y|) →
      (∀ x ∈ W_tup, |η_fn x| ≤ (X : ℝ) ^ δ) →
      (∀ x ∈ W_tup,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U, ∑ d ∈ Finset.Icc (M q) (4 * M q),
              ((F q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) →
      (W_tup.card : ℝ) ≤
        C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
          (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
  intro η_gap δ_sl δ
  have h1m2α : 0 < 1 - 2 * α := by linarith
  have hη_pos : 0 < η_gap := by
    dsimp only [η_gap, hbDominanceGap]
    exact mul_pos (by positivity) (lt_min (div_pos h1m2α (by linarith)) (sq_pos_of_pos h1m2α))
  have hδsl_pos : 0 < δ_sl := by
    dsimp only [δ_sl, hbDominanceSlack]
    exact mul_pos (div_pos (mul_pos h1m2α hθ0) (by linarith)) (lt_min zero_lt_one hθ0)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_η8 : δ ≤ η_gap / 8 := min_le_right _ _
  set ε_div : ℝ := δ / (8 * (K : ℝ))
  have hε_pos : 0 < ε_div := by
    dsimp only [ε_div]
    have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    positivity
  obtain ⟨C_d, hCd_pos, hCd_bd⟩ := RHTower.card_divisors_le_const_mul_rpow hε_pos
  set C_d1 : ℝ := max C_d 1
  have hCd1_ge1 : 1 ≤ C_d1 := le_max_right C_d 1
  set C_div_K : ℝ :=
    ((4 ^ (2 * K) : ℕ) : ℝ) *
      (C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)
  set C_win_K : ℝ := 512 * ((4 ^ (2 * K) : ℕ) : ℝ) * ((2 * K + 4 : ℕ) : ℝ) ^ 2
  set C_tup : ℝ :=
    (4 : ℝ) ^ (2 * K + 2) * Real.exp 2 * C_win_K * C_div_K + 1
  refine ⟨C_tup, by dsimp only [C_tup, C_win_K, C_div_K]; positivity,
    fun {ι} _ U M F hU_card hM1 hlow hhigh {X} hX16 hM_sub hM_prod_lo hM_prod_sl hM_prod_hi
      {L₀} hL₀1 hF_bd W_tup η_fn {V_th} hV_pos _hV_le1 hV_ratio hW_band hW_sep hη_bd hW_large => ?_⟩
  classical
  rcases W_tup.eq_empty_or_nonempty with rfl | hW_ne
  · simp; dsimp only [C_tup, C_win_K, C_div_K]; positivity
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      nlinarith only [hX16_r, he1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  -- Step 1: Apply `subbandwidth_simplex_binPacking_dominance` to `w_X q = log(M q) / log X`.
  let w_X : ι → ℝ := fun q => Real.log (M q : ℝ) / Real.log (X : ℝ)
  have hw_nn : ∀ q ∈ U, 0 ≤ w_X q := fun q hq =>
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hM1 q hq))) hlogX_pos.le
  have hw_hi : ∀ q ∈ U, w_X q ≤ θ + 2 * δ_sl := by
    intro q hq
    dsimp only [w_X]
    rw [div_le_iff₀ hlogX_pos]
    have hMq_pos : (0 : ℝ) < (M q : ℝ) := Nat.cast_pos.mpr (hM1 q hq)
    have hl := Real.log_le_log hMq_pos (hM_sub q hq)
    rwa [Real.log_rpow hX_pos] at hl
  have hw_tot : 1 - δ_sl ≤ ∑ q ∈ U, w_X q := by
    dsimp only [w_X]
    rw [← Finset.sum_div, le_div_iff₀ hlogX_pos]
    have hprod_pos : (0 : ℝ) < ∏ q ∈ U, (M q : ℝ) :=
      Finset.prod_pos fun q hq => Nat.cast_pos.mpr (hM1 q hq)
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hM_prod_sl
    rw [Real.log_rpow hX_pos,
      Real.log_prod (fun q hq => (Nat.cast_pos.mpr (hM1 q hq)).ne')] at hl
    exact hl
  obtain ⟨_, _, Q, hQ_ne, hQ_info, hQ_disj, _hQ_res, hQ_dom⟩ :=
    subbandwidth_simplex_binPacking_dominance hα0 hα12 hθ0 hθ1 U w_X hw_nn hw_hi hw_tot
  have hQ_sub_U : Q.biUnion id ⊆ U := by
    intro q hq
    obtain ⟨G, hGQ, hqG⟩ := Finset.mem_biUnion.mp hq
    exact (hQ_info G hGQ).2.1 hqG
  have hQ_card_le : Q.card ≤ 2 * K := by
    have h1 : Q.card ≤ (Q.biUnion id).card := by
      rw [Finset.card_biUnion hQ_disj]
      calc Q.card = ∑ _G ∈ Q, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ G ∈ Q, (id G).card :=
            Finset.sum_le_sum fun G hGQ => Finset.card_pos.mpr (hQ_info G hGQ).1
    exact h1.trans ((Finset.card_le_card hQ_sub_U).trans hU_card)
  -- Step 2: Factor `∏_{q ∈ U} P_q(τ) = (∏_{G ∈ Q} P_G(τ)) * (∏_{q ∈ G₀} P_q(τ))` and normalize.
  let P_single : ι → ℝ → ℂ := fun q τ =>
    ∑ d ∈ Finset.Icc (M q) (4 * M q),
      ((F q d : ℝ) : ℂ) *
        (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)
  let P_bin : Finset ι → ℝ → ℂ := fun G τ => ∏ q ∈ G, P_single q τ
  let M_bin : Finset ι → ℕ := fun G => ∏ q ∈ G, M q
  have hMbin1 : ∀ G ∈ Q, 1 ≤ M_bin G := fun G hGQ => by
    dsimp only [M_bin]
    have hpos : 0 < ∏ q ∈ G, M q :=
      Finset.prod_pos fun q hq => hM1 q ((hQ_info G hGQ).2.1 hq)
    omega
  let cap_bin : Finset ι → ℝ := fun G =>
    (4 * L₀) ^ G.card * (M_bin G : ℝ) ^ (-2 * σ)
  have hcap_pos : ∀ G ∈ Q, 0 < cap_bin G := fun G hGQ => by
    dsimp only [cap_bin]
    have hMG_pos : (0 : ℝ) < (M_bin G : ℝ) := Nat.cast_pos.mpr (hMbin1 G hGQ)
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
    positivity
  have hrpow_prod_nat : ∀ (S : Finset ι) (e : ℝ),
      ((∏ q ∈ S, M q : ℕ) : ℝ) ^ e = ∏ q ∈ S, (M q : ℝ) ^ e := by
    intro S e
    rw [Nat.cast_prod]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun q _ => Nat.cast_nonneg _), ih]
  have hPbin_le_cap : ∀ G ∈ Q, ∀ τ : ℝ, ‖P_bin G τ‖ ≤ cap_bin G := by
    intro G hGQ τ
    dsimp only [P_bin, cap_bin, M_bin]
    rw [norm_prod]
    calc (∏ q ∈ G, ‖P_single q τ‖)
        ≤ ∏ q ∈ G, (4 * L₀ * (M q : ℝ) ^ (-2 * σ)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q hq =>
            trivial_factor_dirSum_le_hb (hM1 q ((hQ_info G hGQ).2.1 hq))
              (by linarith) (hF_bd q ((hQ_info G hGQ).2.1 hq)) hσ0.le τ
      _ = (4 * L₀) ^ G.card * ∏ q ∈ G, (M q : ℝ) ^ (-2 * σ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (4 * L₀) ^ G.card * ((∏ q ∈ G, M q : ℕ) : ℝ) ^ (-2 * σ) := by
          rw [hrpow_prod_nat G (-2 * σ)]
  let G₀ : Finset ι := U \ Q.biUnion id
  have hU_split : Q.biUnion id ∪ G₀ = U := Finset.union_sdiff_of_subset hQ_sub_U
  have hdisj_UG₀ : Disjoint (Q.biUnion id) G₀ := Finset.disjoint_sdiff
  have hG₀_sub_U : G₀ ⊆ U := Finset.sdiff_subset
  have hprod_U_eq : ∀ τ : ℝ,
      (∏ q ∈ U, P_single q τ) = (∏ G ∈ Q, P_bin G τ) * (∏ q ∈ G₀, P_single q τ) := by
    intro τ
    conv_lhs => rw [← hU_split]
    rw [Finset.prod_union hdisj_UG₀, Finset.prod_biUnion hQ_disj]
    rfl
  have hcap_prod_le :
      (∏ G ∈ Q, cap_bin G) * ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ)) ≤
        ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ) := by
    have hcard_sum : (∑ G ∈ Q, G.card) + G₀.card = U.card := by
      have h1 : (Q.biUnion id).card + G₀.card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj_UG₀, hU_split]
      have h2 : (Q.biUnion id).card = ∑ G ∈ Q, G.card := Finset.card_biUnion hQ_disj
      omega
    have hcap_Q :
        (∏ G ∈ Q, cap_bin G) =
          (4 * L₀) ^ (∑ G ∈ Q, G.card) * ∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ) := by
      dsimp only [cap_bin, M_bin]
      rw [Finset.prod_mul_distrib]
      congr 1
      · induction Q using Finset.induction_on with
        | empty => simp
        | @insert A s hA ih_Q =>
            rw [Finset.prod_insert hA, Finset.sum_insert hA, pow_add, ih_Q]
      · rw [Finset.prod_biUnion hQ_disj]
        refine Finset.prod_congr rfl fun G _ => hrpow_prod_nat G (-2 * σ)
    have hM_tot :
        (∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) * (∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ)) =
          (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) := by
      rw [← Finset.prod_union hdisj_UG₀, hU_split, ← hrpow_prod_nat U (-2 * σ), Nat.cast_prod]
    have h4L_pow : (4 * L₀) ^ U.card ≤ (4 * L₀) ^ (2 * K) :=
      pow_le_pow_right₀ (by linarith) hU_card
    have hM_rpow_le :
        (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
      have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
      have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
      have hq_pos : 0 < (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) := div_pos hX_pos h4_pos
      calc (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ)
          ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos hq_pos hM_prod_lo (by linarith)
        _ = (X : ℝ) ^ (-2 * σ) / ((4 ^ (2 * K) : ℕ) : ℝ) ^ (-2 * σ) :=
            Real.div_rpow hX_pos.le h4_pos.le _
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
        _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith))
              (Real.rpow_nonneg hX_pos.le _)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
    rw [hcap_Q]
    calc ((4 * L₀) ^ (∑ G ∈ Q, G.card) * ∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) *
            ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))
        = ((4 * L₀) ^ (∑ G ∈ Q, G.card) * (4 * L₀) ^ G₀.card) *
            ((∏ q ∈ Q.biUnion id, (M q : ℝ) ^ (-2 * σ)) *
              (∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) := by ring
      _ = (4 * L₀) ^ U.card * (∏ q ∈ U, (M q : ℝ)) ^ (-2 * σ) := by
            rw [← pow_add, hcard_sum, hM_tot]
      _ ≤ (4 * L₀) ^ (2 * K) * (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) :=
            mul_le_mul h4L_pow hM_rpow_le (by positivity) (by positivity)
      _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ) := by ring
  let r_bin : Finset ι → ℝ → ℝ := fun G x => ‖P_bin G (x - η_fn x)‖ / cap_bin G
  set V'_th : ℝ := V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K))
  have hV'_pos : 0 < V'_th := by
    dsimp only [V'_th]
    have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
    positivity
  have hr_le1 : ∀ G ∈ Q, ∀ x : ℝ, 0 ≤ r_bin G x ∧ r_bin G x ≤ 1 := fun G hGQ x =>
    ⟨div_nonneg (norm_nonneg _) (hcap_pos G hGQ).le,
      (div_le_one (hcap_pos G hGQ)).mpr (hPbin_le_cap G hGQ (x - η_fn x))⟩
  have hr_prod_ge : ∀ x ∈ W_tup, V'_th * (X : ℝ) ^ (-α) ≤ ∏ G ∈ Q, r_bin G x := by
    intro x hx
    have hlarge_x := hW_large x hx
    rw [hprod_U_eq (x - η_fn x), norm_mul, norm_prod] at hlarge_x
    have hG₀_le :
        ‖∏ q ∈ G₀, P_single q (x - η_fn x)‖ ≤
          (4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ) := by
      rw [norm_prod]
      calc (∏ q ∈ G₀, ‖P_single q (x - η_fn x)‖)
          ≤ ∏ q ∈ G₀, (4 * L₀ * (M q : ℝ) ^ (-2 * σ)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q hq =>
              trivial_factor_dirSum_le_hb (hM1 q (hG₀_sub_U hq))
                (by linarith) (hF_bd q (hG₀_sub_U hq)) hσ0.le (x - η_fn x)
        _ = (4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hQ_eq :
        (∏ G ∈ Q, ‖P_bin G (x - η_fn x)‖) =
          (∏ G ∈ Q, cap_bin G) * (∏ G ∈ Q, r_bin G x) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun G hGQ => ?_
      dsimp only [r_bin]
      rw [mul_div_cancel₀ _ (hcap_pos G hGQ).ne']
    have hchain :
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) *
            (∏ G ∈ Q, r_bin G x) := by
      calc V_th * (X : ℝ) ^ (1 - 2 * σ - α)
          ≤ (X : ℝ) * ((∏ G ∈ Q, ‖P_bin G (x - η_fn x)‖) *
              ‖∏ q ∈ G₀, P_single q (x - η_fn x)‖) := hlarge_x
        _ ≤ (X : ℝ) * (((∏ G ∈ Q, cap_bin G) * (∏ G ∈ Q, r_bin G x)) *
              ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) := by
            rw [← hQ_eq]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hG₀_le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
              hX_pos.le
        _ = (X : ℝ) * ((∏ G ∈ Q, cap_bin G) *
              ((4 * L₀) ^ G₀.card * ∏ q ∈ G₀, (M q : ℝ) ^ (-2 * σ))) *
              (∏ G ∈ Q, r_bin G x) := by ring
        _ ≤ (X : ℝ) * (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-2 * σ)) *
              (∏ G ∈ Q, r_bin G x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcap_prod_le hX_pos.le)
              (Finset.prod_nonneg fun G hGQ => (hr_le1 G hGQ x).1)
        _ = (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * ((X : ℝ) * (X : ℝ) ^ (-2 * σ))) *
              (∏ G ∈ Q, r_bin G x) := by ring
        _ = (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) *
              (∏ G ∈ Q, r_bin G x) := by
            have hX1s : (X : ℝ) * (X : ℝ) ^ (-2 * σ) = (X : ℝ) ^ (1 - 2 * σ) := by
              calc (X : ℝ) * (X : ℝ) ^ (-2 * σ)
                  = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
                _ = (X : ℝ) ^ ((1 : ℝ) + -2 * σ) := (Real.rpow_add hX_pos _ _).symm
                _ = (X : ℝ) ^ (1 - 2 * σ) := by congr 1; ring
            rw [hX1s]
    have hden_pos :
        0 < ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ) := by
      have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
      positivity
    rw [show V'_th * (X : ℝ) ^ (-α) =
        (V_th * (X : ℝ) ^ (1 - 2 * σ - α)) /
          (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (1 - 2 * σ)) by
      dsimp only [V'_th]
      have hsplit_a : (X : ℝ) ^ (1 - 2 * σ - α) = (X : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (-α) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [hsplit_a]
      have hX_ne : (X : ℝ) ^ (1 - 2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      have h4_ne : ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) ≠ 0 := by
        have : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀1
        positivity
      field_simp [hX_ne, h4_ne]]
    exact (div_le_iff₀ hden_pos).mpr hchain
  have hr_single_ge : ∀ G ∈ Q, ∀ x ∈ W_tup, (X : ℝ) ^ (-1 : ℝ) ≤ r_bin G x := by
    intro G hGQ x hx
    have h1 : (X : ℝ) ^ (-1 : ℝ) ≤ V'_th * (X : ℝ) ^ (-α) := by
      have hδ_le1 : δ ≤ 1 := by
        have hη_le1 : η_gap ≤ 1 / 4 := by
          dsimp only [η_gap, hbDominanceGap]
          have hm : min ((1 - 2 * α) / (1 + 2 * α)) ((1 - 2 * α) ^ 2) ≤ 1 :=
            (min_le_right _ _).trans (by nlinarith only [hα0, hα12])
          nlinarith only [hm, hθ0, hθ1]
        linarith
      calc (X : ℝ) ^ (-1 : ℝ)
          ≤ (X : ℝ) ^ (-(δ * α / 4) + -α) :=
            Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by nlinarith only [hα0, hα12, hδ_pos, hδ_le1])
        _ = (X : ℝ) ^ (-(δ * α / 4)) * (X : ℝ) ^ (-α) := Real.rpow_add hX_pos _ _
        _ ≤ V'_th * (X : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right hV_ratio (Real.rpow_nonneg hX_pos.le _)
    have h2 : (∏ H ∈ Q, r_bin H x) ≤ r_bin G x := by
      rw [← Finset.mul_prod_erase Q (fun H => r_bin H x) hGQ]
      have her_le1 : (∏ H ∈ Q.erase G, r_bin H x) ≤ 1 := by
        calc (∏ H ∈ Q.erase G, r_bin H x)
            ≤ ∏ _H ∈ Q.erase G, (1 : ℝ) :=
              Finset.prod_le_prod (fun H hH => (hr_le1 H (Finset.mem_of_mem_erase hH) x).1)
                (fun H hH => (hr_le1 H (Finset.mem_of_mem_erase hH) x).2)
          _ = 1 := Finset.prod_const_one
      exact mul_le_of_le_one_right (hr_le1 G hGQ x).1 her_le1
    exact h1.trans ((hr_prod_ge x hx).trans h2)
  -- Step 3: Dyadic amplitude cell pigeonhole on `W_tup` (`J_X = ⌊log X⌋₊ + 1`).
  set J_X : ℕ := ⌊Real.log (X : ℝ)⌋₊ + 1
  have hJX_pos : 0 < J_X := Nat.succ_pos _
  have hJX_le : (J_X : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by
    dsimp only [J_X]
    push_cast
    have h1 : (⌊Real.log (X : ℝ)⌋₊ : ℝ) ≤ Real.log (X : ℝ) := Nat.floor_le hlogX_pos.le
    have h2 : Real.log (X : ℝ) ≤ Real.log (4 * (X : ℝ)) :=
      Real.log_le_log hX_pos (by linarith)
    linarith
  let cell_of : ℝ → (Q.attach → Fin J_X) := fun x ⟨G, _⟩ =>
    ⟨min (J_X - 1) ⌊-Real.log (r_bin G x)⌋₊, by omega⟩
  have hcells_ne : (Finset.univ : Finset (Q.attach → Fin J_X)).Nonempty :=
    ⟨fun _ => ⟨0, hJX_pos⟩, Finset.mem_univ _⟩
  obtain ⟨c_star, _, hc_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Q.attach → Fin J_X))
      (fun c => (W_tup.filter (fun x => cell_of x = c)).card) hcells_ne
  let W_cell : Finset ℝ := W_tup.filter (fun x => cell_of x = c_star)
  have hWcell_sub : W_cell ⊆ W_tup := Finset.filter_subset _ _
  have hW_card_le_cells :
      W_tup.card ≤ J_X ^ (2 * K) * W_cell.card := by
    have hfib :
        W_tup.card =
          ∑ c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)),
            (W_tup.filter (fun x => cell_of x = c)).card :=
      (Finset.card_eq_sum_card_fiberwise (f := cell_of)
        (s := W_tup) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hcard_univ :
        (Finset.univ : Finset (Q.attach → Fin J_X)).card ≤ J_X ^ (2 * K) := by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_attach]
      exact Nat.pow_le_pow_right hJX_pos hQ_card_le
    calc W_tup.card
        = ∑ c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)),
            (W_tup.filter (fun x => cell_of x = c)).card := hfib
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Q.attach → Fin J_X)), W_cell.card :=
          Finset.sum_le_sum fun c hc => hc_max c hc
      _ = (Finset.univ : Finset (Q.attach → Fin J_X)).card * W_cell.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ J_X ^ (2 * K) * W_cell.card := Nat.mul_le_mul_right _ hcard_univ
  have hWcell_ne : W_cell.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hzero : W_cell.card = 0 := by omega
    rw [hzero, mul_zero] at hW_card_le_cells
    have := Finset.card_pos.mpr hW_ne
    omega
  have hcell_bounds : ∀ x ∈ W_cell, ∀ (G : Finset ι) (hGQ : G ∈ Q),
      Real.exp (-(((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) + 1)) ≤ r_bin G x ∧
      r_bin G x ≤ Real.exp (-((c_star ⟨G, hGQ⟩ : ℕ) : ℝ)) := by
    intro x hx G hGQ
    obtain ⟨hx_tup, hc_eq⟩ := Finset.mem_filter.mp hx
    have hr_pos : 0 < r_bin G x :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) (hr_single_ge G hGQ x hx_tup)
    have hr_le : r_bin G x ≤ 1 := (hr_le1 G hGQ x).2
    have hneg_log_nn : 0 ≤ -Real.log (r_bin G x) :=
      neg_nonneg.mpr (Real.log_nonpos hr_pos.le hr_le)
    have hneg_log_hi : -Real.log (r_bin G x) ≤ Real.log (X : ℝ) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hX_pos (-1 : ℝ)) (hr_single_ge G hGQ x hx_tup)
      rw [Real.log_rpow hX_pos] at hl
      linarith
    have hfl_le_JX : ⌊-Real.log (r_bin G x)⌋₊ ≤ J_X - 1 := by
      dsimp only [J_X]
      rw [Nat.add_sub_cancel]
      exact Nat.floor_mono hneg_log_hi
    have hk_eq : (c_star ⟨G, hGQ⟩ : ℕ) = ⌊-Real.log (r_bin G x)⌋₊ := by
      have hcongr := congrArg (fun f : Q.attach → Fin J_X => (f ⟨G, hGQ⟩ : ℕ)) hc_eq
      dsimp only [cell_of] at hcongr
      rw [← hcongr, min_eq_right hfl_le_JX]
    have hlo_k : ((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) ≤ -Real.log (r_bin G x) := by
      rw [hk_eq]; exact Nat.floor_le hneg_log_nn
    have hhi_k : -Real.log (r_bin G x) < ((c_star ⟨G, hGQ⟩ : ℕ) : ℝ) + 1 := by
      rw [hk_eq]; exact Nat.lt_floor_add_one _
    rw [← Real.exp_log hr_pos]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  -- Step 4: Extract normalized deficiencies `a_norm` and select the winning bin `G_star ∈ Q`.
  let a_raw : Finset ι → ℝ := fun G =>
    if h : G ∈ Q then ((c_star ⟨G, h⟩ : ℕ) : ℝ) / Real.log (X : ℝ) else 0
  have ha_raw_nn : ∀ G ∈ Q, 0 ≤ a_raw G := fun G hGQ => by
    dsimp only [a_raw]; rw [dif_pos hGQ]; positivity
  set S_a : ℝ := ∑ G ∈ Q, a_raw G
  have hSa_le : S_a ≤ α * (1 + δ / 4) := by
    obtain ⟨x₀, hx₀⟩ := hWcell_ne
    have hx₀_tup : x₀ ∈ W_tup := hWcell_sub hx₀
    have hprod_le_exp :
        (∏ G ∈ Q, r_bin G x₀) ≤ (X : ℝ) ^ (-S_a) := by
      calc (∏ G ∈ Q, r_bin G x₀)
          = ∏ g ∈ Q.attach, r_bin g.1 x₀ := (Finset.prod_attach Q (fun G => r_bin G x₀)).symm
        _ ≤ ∏ g ∈ Q.attach, Real.exp (-((c_star g : ℕ) : ℝ)) :=
            Finset.prod_le_prod (fun g _ => (hr_le1 g.1 g.2 x₀).1)
              (fun g _ => (hcell_bounds x₀ hx₀ g.1 g.2).2)
        _ = Real.exp (∑ g ∈ Q.attach, (-((c_star g : ℕ) : ℝ))) := (Real.exp_sum _ _).symm
        _ = (X : ℝ) ^ (-S_a) := by
            rw [Real.rpow_def_of_pos hX_pos]
            congr 1
            have hsum_att :
                (∑ g ∈ Q.attach, (-((c_star g : ℕ) : ℝ))) = -(Real.log (X : ℝ) * S_a) := by
              dsimp only [S_a, a_raw]
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
                ← Finset.sum_attach Q (fun G => if h : G ∈ Q then
                  Real.log (X : ℝ) * (((c_star ⟨G, h⟩ : ℕ) : ℝ) / Real.log (X : ℝ)) else 0)]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [dif_pos g.2, mul_div_cancel₀ _ hlogX_pos.ne']
            rw [hsum_att]; ring
    have hchain_x :
        (X : ℝ) ^ (-(α * (1 + δ / 4))) ≤ (X : ℝ) ^ (-S_a) := by
      calc (X : ℝ) ^ (-(α * (1 + δ / 4)))
          = (X : ℝ) ^ (-(δ * α / 4) + -α) := by congr 1; ring
        _ = (X : ℝ) ^ (-(δ * α / 4)) * (X : ℝ) ^ (-α) := Real.rpow_add hX_pos _ _
        _ ≤ V'_th * (X : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right hV_ratio (Real.rpow_nonneg hX_pos.le _)
        _ ≤ ∏ G ∈ Q, r_bin G x₀ := hr_prod_ge x₀ hx₀_tup
        _ ≤ (X : ℝ) ^ (-S_a) := hprod_le_exp
    have hlog_cmp := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hchain_x
    rw [Real.log_rpow hX_pos, Real.log_rpow hX_pos] at hlog_cmp
    have hneg_le : -(α * (1 + δ / 4)) ≤ -S_a :=
      le_of_mul_le_mul_left hlog_cmp hlogX_pos
    linarith
  let a_norm : Finset ι → ℝ := fun G => (α / max α S_a) * a_raw G
  have hmax_pos : 0 < max α S_a := lt_of_lt_of_le hα0 (le_max_left α S_a)
  have ha_norm_nn : ∀ G ∈ Q, 0 ≤ a_norm G := fun G hGQ =>
    mul_nonneg (by positivity) (ha_raw_nn G hGQ)
  have ha_norm_sum : (∑ G ∈ Q, a_norm G) ≤ α := by
    dsimp only [a_norm]
    rw [← Finset.mul_sum]
    change (α / max α S_a) * S_a ≤ α
    by_cases hle : S_a ≤ α
    · rw [max_eq_left hle, div_self hα0.ne', one_mul]; exact hle
    · rw [max_eq_right (le_of_not_ge hle), div_mul_cancel₀ α hmax_pos.ne']
  obtain ⟨G_star, hGs_mem, hGs_dom⟩ := hQ_dom a_norm ha_norm_nn ha_norm_sum
  have ha_raw_le_norm : a_raw G_star ≤ a_norm G_star + δ / 8 := by
    have han_le_α : a_norm G_star ≤ α :=
      (Finset.single_le_sum (fun G hG => ha_norm_nn G hG) hGs_mem).trans ha_norm_sum
    have hmax_le : max α S_a ≤ α * (1 + δ / 4) :=
      max_le (by nlinarith only [hα0, hδ_pos]) hSa_le
    have hrel : a_raw G_star = (max α S_a / α) * a_norm G_star := by
      dsimp only [a_norm]
      field_simp [hα0.ne', hmax_pos.ne']
    have hquo : max α S_a / α ≤ 1 + δ / 4 := (div_le_iff₀ hα0).mpr (by linarith)
    calc a_raw G_star
        = (max α S_a / α) * a_norm G_star := hrel
      _ ≤ (1 + δ / 4) * a_norm G_star :=
          mul_le_mul_of_nonneg_right hquo (ha_norm_nn G_star hGs_mem)
      _ = a_norm G_star + (δ / 4) * a_norm G_star := by ring
      _ ≤ a_norm G_star + (δ / 4) * (1 / 2) := by
          nlinarith only [hδ_pos, han_le_α, hα12]
      _ = a_norm G_star + δ / 8 := by ring
  set γ_star : ℝ := ∑ q ∈ G_star, w_X q
  have hGs_raw_dom :
      max (2 * a_raw G_star) (θ - γ_star + 2 * a_raw G_star) ≤ θ - η_gap + δ / 4 := by
    obtain ⟨hd1, hd2⟩ := max_le_iff.mp hGs_dom
    exact max_le (by linarith) (by linarith)
  -- Step 5: Thin `W_cell` (`(2 X^δ + 2)`-thinning) and apply grouped discrete Montgomery–Vaughan on `G_star`.
  obtain ⟨W', hW'_sub, hWcell_card, hW'_sep⟩ :=
    exists_oneSeparated_shifted_subset_hb W_cell
      (fun x hx y hy => hW_sep x (hWcell_sub hx) y (hWcell_sub hy))
      η_fn (Real.rpow_nonneg hX_pos.le δ)
      (fun x hx => hη_bd x (hWcell_sub hx))
  set M_G : ℕ := M_bin G_star
  set B_G : ℕ := 4 ^ G_star.card * M_G
  let H_G : ArithmeticFunction ℝ := ∏ q ∈ G_star, F q
  have hGs_sub_U : G_star ⊆ U := (hQ_info G_star hGs_mem).2.1
  have hGs_card_le : G_star.card ≤ 2 * K := (Finset.card_le_card hGs_sub_U).trans hU_card
  have hMG1 : 1 ≤ M_G := hMbin1 G_star hGs_mem
  have hMG_pos : (0 : ℝ) < (M_G : ℝ) := Nat.cast_pos.mpr hMG1
  have hMB_G : M_G ≤ B_G := by
    dsimp only [B_G]
    have : 1 ≤ 4 ^ G_star.card := Nat.one_le_pow _ 4 (by norm_num)
    nlinarith
  have hMG_eq_Xpow : (M_G : ℝ) = (X : ℝ) ^ γ_star := by
    dsimp only [M_G, M_bin, γ_star, w_X]
    rw [Real.rpow_def_of_pos hX_pos, ← Finset.sum_div,
      mul_div_cancel₀ _ hlogX_pos.ne', Nat.cast_prod,
      ← Real.log_prod (fun q hq => (Nat.cast_pos.mpr (hM1 q (hGs_sub_U hq))).ne'),
      Real.exp_log (Finset.prod_pos fun q hq => Nat.cast_pos.mpr (hM1 q (hGs_sub_U hq)))]
  have hMG_le_3X : (M_G : ℝ) ≤ 3 * (X : ℝ) := by
    have hdiv : M_G ∣ ∏ q ∈ U, M q := Finset.prod_dvd_prod_of_subset G_star U M hGs_sub_U
    have hprod_pos : 0 < ∏ q ∈ U, M q := Finset.prod_pos fun q hq => hM1 q hq
    have hle_nat : M_G ≤ ∏ q ∈ U, M q := Nat.le_of_dvd hprod_pos hdiv
    have hle_r : (M_G : ℝ) ≤ ((∏ q ∈ U, M q : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
    rw [Nat.cast_prod] at hle_r
    exact hle_r.trans hM_prod_hi
  have hBG_le : (B_G : ℝ) ≤ ((4 ^ (2 * K) * 3 : ℕ) : ℝ) * (X : ℝ) := by
    dsimp only [B_G]
    push_cast
    have h4_le : (4 : ℝ) ^ G_star.card ≤ (4 : ℝ) ^ (2 * K) :=
      pow_le_pow_right₀ (by norm_num) hGs_card_le
    nlinarith only [h4_le, hMG_le_3X, hMG_pos]
  -- Identify `P_bin G_star τ` with the `Icc M_G B_G` Dirichlet sum of `H_G`:
  obtain ⟨_, _, _, hlseries_Gs⟩ :=
    finset_prod_support_and_LSeries_hb G_star M (fun q => 4 * M q) F
      (fun q hq => hM1 q (hGs_sub_U hq))
      (fun q _ => by omega)
      (fun q hq => hlow q (hGs_sub_U hq))
      (fun q hq => hhigh q (hGs_sub_U hq))
  obtain ⟨hvb_Gs, hus_Gs, _, _⟩ :=
    finset_prod_support_and_LSeries_hb G_star M (fun q => 4 * M q) F
      (fun q hq => hM1 q (hGs_sub_U hq))
      (fun q _ => by omega)
      (fun q hq => hlow q (hGs_sub_U hq))
      (fun q hq => hhigh q (hGs_sub_U hq))
  have hBG_eq_prod : ∏ q ∈ G_star, (4 * M q) = B_G := by
    dsimp only [B_G, M_G, M_bin]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hPbin_eq_HG : ∀ τ : ℝ,
      P_bin G_star τ =
        ∑ n ∈ Finset.Icc M_G B_G,
          ((H_G n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
    intro τ
    set z_τ : ℂ := ((1 + 2 * σ : ℝ) : ℂ) - (τ : ℂ) * Complex.I
    have hneg : -z_τ = -((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by dsimp only [z_τ]; ring
    have hl := hlseries_Gs z_τ
    have hsupp : ∀ n : ℕ, RHTower.Sieve.complexCoeff H_G n ≠ 0 → n ∈ Finset.Icc M_G B_G := by
      intro n hne
      have hGn : H_G n ≠ 0 := fun h0 => hne (by simp [RHTower.Sieve.complexCoeff_apply, h0])
      have hub : n ≤ B_G := by
        rw [← hBG_eq_prod]; exact (Finset.mem_Icc.mp (hus_Gs n hGn)).2
      have hlb : M_G ≤ n := by
        by_contra hlt; exact hGn (hvb_Gs n (not_le.mp hlt))
      exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
    rw [RHTower.Sieve.LSeries_eq_sum_term_of_support hsupp z_τ] at hl
    have hsum_eq :
        (∑ n ∈ Finset.Icc M_G B_G, LSeries.term (RHTower.Sieve.complexCoeff H_G) z_τ n) =
          ∑ n ∈ Finset.Icc M_G B_G, ((H_G n : ℝ) : ℂ) * (n : ℂ) ^ (-z_τ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hMG1 (Finset.mem_Icc.mp hn).1
      have hn0 : n ≠ 0 := by omega
      rw [LSeries.term_def, if_neg hn0, RHTower.Sieve.complexCoeff_apply,
        Complex.cpow_neg, div_eq_mul_inv]
    rw [hsum_eq, hneg] at hl
    dsimp only [P_bin, P_single]
    rw [← hneg]
    exact hl.symm
  -- Bound `∑_{n = M_G}^{B_G} (H_G n)^2 ≤ E_G * M_G`:
  set E_G : ℝ := C_div_K * L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2)
  have hEG_nn : 0 ≤ E_G := by dsimp only [E_G, C_div_K]; positivity
  have hHG_l2 : ∑ n ∈ Finset.Icc M_G B_G, (H_G n) ^ 2 ≤ E_G * (M_G : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc M_G B_G,
        (H_G n) ^ 2 ≤
          ((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
            L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := le_trans hMG1 hn_lo
      have hdiv_n : (n.divisors.card : ℝ) ≤
          C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div) * (X : ℝ) ^ ε_div := by
        have hd := hCd_bd n (by omega)
        have hn_r : (n : ℝ) ≤ ((4 ^ (2 * K) * 3 : ℕ) : ℝ) * (X : ℝ) :=
          (Nat.cast_le.mpr hn_hi).trans hBG_le
        calc (n.divisors.card : ℝ)
            ≤ C_d * (n : ℝ) ^ ε_div := hd
          _ ≤ C_d1 * ((((4 ^ (2 * K) * 3 : ℕ) : ℝ) * (X : ℝ)) ^ ε_div) :=
              mul_le_mul (le_max_left C_d 1)
                (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_r hε_pos.le)
                (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
          _ = C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div) * (X : ℝ) ^ ε_div := by
              rw [Real.mul_rpow (by positivity) hX_pos.le]; ring
      have hpt := abs_finset_prod_le_divisors_mul_pow_hb G_star F (by linarith)
        (fun q hq => hF_bd q (hGs_sub_U hq)) n
      change |H_G n| ≤ ((n.divisors.card : ℝ) * L₀) ^ G_star.card at hpt
      have hsq : (H_G n) ^ 2 ≤ (((n.divisors.card : ℝ) * L₀) ^ G_star.card) ^ 2 := by
        rw [← sq_abs (H_G n)]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      rw [← pow_mul, mul_comm G_star.card 2, mul_pow] at hsq
      have h2Gs_le : 2 * G_star.card ≤ 4 * K := by omega
      have hbase1 : 1 ≤ C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div) := by
        have h1 : (1 : ℝ) ≤ ((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div :=
          Real.one_le_rpow (Nat.one_le_cast.mpr (by positivity)) hε_pos.le
        nlinarith only [hCd1_ge1, h1]
      have hXε1 : 1 ≤ (X : ℝ) ^ ε_div := Real.one_le_rpow hX_gt1.le hε_pos.le
      have hdiv_pow :
          (n.divisors.card : ℝ) ^ (2 * G_star.card) ≤
            ((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) * (X : ℝ) ^ (δ / 2) := by
        calc (n.divisors.card : ℝ) ^ (2 * G_star.card)
            ≤ (C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div) * (X : ℝ) ^ ε_div) ^ (2 * G_star.card) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_n _
          _ ≤ (C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div) * (X : ℝ) ^ ε_div) ^ (4 * K) :=
              pow_le_pow_right₀ (by nlinarith only [hbase1, hXε1]) h2Gs_le
          _ = ((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
                ((X : ℝ) ^ ε_div) ^ (4 * K) := mul_pow _ _ _
          _ = ((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) * (X : ℝ) ^ (δ / 2) := by
              congr 1
              rw [← Real.rpow_natCast ((X : ℝ) ^ ε_div), ← Real.rpow_mul hX_pos.le]
              congr 1
              dsimp only [ε_div]
              have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              push_cast; field_simp [hK_ne] <;> ring
      calc (H_G n) ^ 2
          ≤ (n.divisors.card : ℝ) ^ (2 * G_star.card) * L₀ ^ (2 * G_star.card) := hsq
        _ ≤ (((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) * (X : ℝ) ^ (δ / 2)) *
              L₀ ^ (2 * G_star.card) :=
            mul_le_mul_of_nonneg_right hdiv_pow (by positivity)
        _ = ((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
              L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2) := by ring
    have hcard_icc : ((Finset.Icc M_G B_G).card : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) * (M_G : ℝ) := by
      have h1 : (Finset.Icc M_G B_G).card ≤ 4 ^ (2 * K) * M_G := by
        rw [Nat.card_Icc]
        dsimp only [B_G]
        have : 4 ^ G_star.card ≤ 4 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) hGs_card_le
        have : 4 ^ G_star.card * M_G ≤ 4 ^ (2 * K) * M_G := Nat.mul_le_mul_right M_G this
        omega
      exact_mod_cast h1
    calc (∑ n ∈ Finset.Icc M_G B_G, (H_G n) ^ 2)
        ≤ ∑ _n ∈ Finset.Icc M_G B_G,
            (((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
              L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc M_G B_G).card : ℝ) *
            (((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
              L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((4 ^ (2 * K) : ℕ) : ℝ) * (M_G : ℝ)) *
            (((C_d1 * (((4 ^ (2 * K) * 3 : ℕ) : ℝ) ^ ε_div)) ^ (4 * K)) *
              L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_right hcard_icc (by positivity)
      _ = E_G * (M_G : ℝ) := by dsimp only [E_G, C_div_K]; ring
  -- Lower bound on `‖P_bin G_star (x - η_fn x)‖` across `x ∈ W'`:
  set U_low : ℝ := Real.exp (-1) * cap_bin G_star * (X : ℝ) ^ (-a_raw G_star)
  have hU_pos : 0 < U_low :=
    mul_pos (mul_pos (Real.exp_pos _) (hcap_pos G_star hGs_mem)) (Real.rpow_pos_of_pos hX_pos _)
  have hW'_low : ∀ x ∈ W',
      U_low ≤
        ‖∑ n ∈ Finset.Icc M_G B_G,
          ((H_G n : ℝ) : ℂ) *
            (n : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖ := by
    intro x hx'
    have hx_cell : x ∈ W_cell := hW'_sub hx'
    rw [← hPbin_eq_HG (x - η_fn x)]
    have hcell_lo := (hcell_bounds x hx_cell G_star hGs_mem).1
    have hexp_split :
        Real.exp (-(((c_star ⟨G_star, hGs_mem⟩ : ℕ) : ℝ) + 1)) =
          Real.exp (-1) * (X : ℝ) ^ (-a_raw G_star) := by
      dsimp only [a_raw]
      rw [dif_pos hGs_mem, Real.rpow_def_of_pos hX_pos, ← Real.exp_add]
      congr 1
      field_simp [hlogX_pos.ne'] <;> ring
    rw [hexp_split] at hcell_lo
    dsimp only [r_bin] at hcell_lo
    have hmul := (le_div_iff₀ (hcap_pos G_star hGs_mem)).mp hcell_lo
    dsimp only [U_low]
    linarith
  set T_max : ℝ := 2 * (X : ℝ) ^ θ
  have hT1 : 1 ≤ T_max := by
    dsimp only [T_max]
    have : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_gt1.le hθ0.le
    linarith
  have hW'_Tbd : ∀ x ∈ W', |x - η_fn x| ≤ T_max := by
    intro x hx'
    have hx_tup : x ∈ W_tup := hWcell_sub (hW'_sub hx')
    have hx_abs : |x| ≤ (X : ℝ) ^ θ := abs_le.mpr (hW_band x hx_tup)
    have hη_x : |η_fn x| ≤ (X : ℝ) ^ δ := hη_bd x hx_tup
    have hδ_le_θ : (X : ℝ) ^ δ ≤ (X : ℝ) ^ θ := by
      refine Real.rpow_le_rpow_of_exponent_le hX_gt1.le ?_
      have hη_le_θ : η_gap ≤ θ := by
        dsimp only [η_gap, hbDominanceGap]
        have hm : min ((1 - 2 * α) / (1 + 2 * α)) ((1 - 2 * α) ^ 2) ≤ 1 :=
          (min_le_right _ _).trans (by nlinarith only [hα0, hα12])
        nlinarith only [hm, hθ0]
      linarith
    have htri := abs_sub x (η_fn x)
    dsimp only [T_max]
    linarith
  have hmv_card := card_levelSet_groupedFactor_le_hb hσ0.le hMG1 hMB_G H_G hEG_nn hHG_l2
    W' η_fn hT1 hU_pos hW'_sep hW'_Tbd hW'_low
  -- Simplify the Montgomery–Vaughan window factor and cancel `cap_bin G_star ^ 2`:
  have hwin_le :
      (2 * T_max + 1 + 4 * ((B_G + 1 : ℕ) : ℝ) * (1 + Real.log ((B_G + 1 : ℕ) : ℝ))) *
        (1 + 2 * Real.log ((B_G + 1 : ℕ) : ℝ)) ≤
      C_win_K * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_G : ℝ)) := by
    have hBG1_pos : (0 : ℝ) < ((B_G + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hBG1_le_pow : ((B_G + 1 : ℕ) : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * K + 2) := by
      have h1 : ((B_G + 1 : ℕ) : ℝ) ≤ 4 * ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) := by
        push_cast; linarith [hBG_le, hX_gt1]
      have h2 : 4 * ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ≤ (4 * (X : ℝ)) ^ (2 * K + 2) := by
        rw [mul_pow]
        have h4_eq : (4 : ℝ) ^ (2 * K + 2) = 16 * ((4 ^ (2 * K) : ℕ) : ℝ) := by
          rw [pow_add]; push_cast; norm_num; ring
        have hX_pow : (X : ℝ) ≤ (X : ℝ) ^ (2 * K + 2) :=
          le_self_pow₀ hX_gt1.le (by omega)
        rw [h4_eq]
        have h4K_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
        nlinarith only [hX_pow, h4K_pos, hX_pos]
      exact h1.trans h2
    have hlog_BG1 :
        Real.log ((B_G + 1 : ℕ) : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
      have hl := Real.log_le_log hBG1_pos hBG1_le_pow
      rwa [Real.log_pow] at hl
    have hlog_BG1_nn : 0 ≤ Real.log ((B_G + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos _))
    have hBG1_le_2 : ((B_G + 1 : ℕ) : ℝ) ≤ 2 * ((4 ^ (2 * K) : ℕ) : ℝ) * (M_G : ℝ) := by
      dsimp only [B_G]
      push_cast
      have h4_le : (4 : ℝ) ^ G_star.card ≤ (4 : ℝ) ^ (2 * K) :=
        pow_le_pow_right₀ (by norm_num) hGs_card_le
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * K) := one_le_pow₀ (by norm_num)
      have hMG_ge1 : (1 : ℝ) ≤ (M_G : ℝ) := Nat.one_le_cast.mpr hMG1
      nlinarith only [h4_le, h4_ge1, hMG_ge1]
    have h4K_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
    have hK_nn : (0 : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hXθ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX_gt1.le hθ0.le
    have hf1 :
        2 * T_max + 1 + 4 * ((B_G + 1 : ℕ) : ℝ) * (1 + Real.log ((B_G + 1 : ℕ) : ℝ)) ≤
          16 * ((4 ^ (2 * K) : ℕ) : ℝ) * ((2 * K + 4 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) ^ θ + (M_G : ℝ)) := by
      have hc24 : ((2 * K + 4 : ℕ) : ℝ) = ((2 * K + 2 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hc24]
      dsimp only [T_max]
      have hprod_log :
          ((B_G + 1 : ℕ) : ℝ) * (1 + Real.log ((B_G + 1 : ℕ) : ℝ)) ≤
            (2 * ((4 ^ (2 * K) : ℕ) : ℝ) * (M_G : ℝ)) *
              ((((2 * K + 2 : ℕ) : ℝ) + 2) * Real.log (4 * (X : ℝ))) :=
        mul_le_mul hBG1_le_2 (by linarith [hlog4X_ge2, hlog_BG1]) (by positivity) (by positivity)
      have haux :
          4 * (X : ℝ) ^ θ + 1 ≤
            8 * ((4 ^ (2 * K) : ℕ) : ℝ) * (((2 * K + 2 : ℕ) : ℝ) + 2) *
              Real.log (4 * (X : ℝ)) * (X : ℝ) ^ θ := by
        have hbig : (5 : ℝ) ≤
            8 * ((4 ^ (2 * K) : ℕ) : ℝ) * (((2 * K + 2 : ℕ) : ℝ) + 2) * Real.log (4 * (X : ℝ)) := by
          nlinarith only [h4K_ge1, hK_nn, hlog4X_ge2]
        nlinarith only [hbig, hXθ_ge1]
      nlinarith only [hprod_log, haux]
    have hf2 :
        1 + 2 * Real.log ((B_G + 1 : ℕ) : ℝ) ≤
          32 * ((2 * K + 4 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) := by
      have hc24 : ((2 * K + 4 : ℕ) : ℝ) = ((2 * K + 2 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hc24]
      nlinarith only [hlog4X_ge2, hlog_BG1, hK_nn]
    calc (2 * T_max + 1 + 4 * ((B_G + 1 : ℕ) : ℝ) * (1 + Real.log ((B_G + 1 : ℕ) : ℝ))) *
            (1 + 2 * Real.log ((B_G + 1 : ℕ) : ℝ))
        ≤ (16 * ((4 ^ (2 * K) : ℕ) : ℝ) * ((2 * K + 4 : ℕ) : ℝ) * Real.log (4 * (X : ℝ)) *
            ((X : ℝ) ^ θ + (M_G : ℝ))) *
            (32 * ((2 * K + 4 : ℕ) : ℝ) * Real.log (4 * (X : ℝ))) :=
          mul_le_mul hf1 hf2 (by positivity) (by positivity)
      _ = C_win_K * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_G : ℝ)) := by
          dsimp only [C_win_K]; ring
  have hW'_bound :
      (W'.card : ℝ) ≤
        2 * Real.exp 2 * C_win_K * C_div_K * L₀ ^ (4 * K) *
          (Real.log (4 * (X : ℝ))) ^ 2 *
          (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) := by
    have h1 :
        (W'.card : ℝ) ≤
          C_win_K * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_G : ℝ)) *
            E_G * (M_G : ℝ) ^ (-1 - 4 * σ) / U_low ^ 2 := by
      refine hmv_card.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_le hEG_nn)
          (Real.rpow_nonneg hMG_pos.le _))
        (sq_nonneg U_low)
    have hratio_eq :
        E_G * (M_G : ℝ) ^ (-1 - 4 * σ) / U_low ^ 2 =
          Real.exp 2 * C_div_K * ((1 / (4 : ℝ) ^ (2 * G_star.card))) *
            (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star) * (M_G : ℝ) ^ (-1 : ℝ) := by
      dsimp only [E_G, U_low, cap_bin]
      have hMG_4s : ((M_G : ℝ) ^ (-2 * σ)) ^ 2 = (M_G : ℝ) ^ (-4 * σ) := by
        rw [sq, ← Real.rpow_add hMG_pos]; congr 1; ring
      have hMG_split : (M_G : ℝ) ^ (-1 - 4 * σ) = (M_G : ℝ) ^ (-1 : ℝ) * (M_G : ℝ) ^ (-4 * σ) := by
        rw [← Real.rpow_add hMG_pos]; congr 1; ring
      have hXa_sq : ((X : ℝ) ^ (-a_raw G_star)) ^ 2 = (X : ℝ) ^ (-2 * a_raw G_star) := by
        rw [sq, ← Real.rpow_add hX_pos]; congr 1; ring
      have hXa_div :
          (X : ℝ) ^ (δ / 2) / (X : ℝ) ^ (-2 * a_raw G_star) =
            (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, neg_neg, ← Real.rpow_add hX_pos]
      have hexp_inv : (Real.exp (-1)) ^ 2 = (Real.exp 2)⁻¹ := by
        rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; norm_num
      have h4L_sq : ((4 * L₀) ^ G_star.card) ^ 2 =
          (4 : ℝ) ^ (2 * G_star.card) * L₀ ^ (2 * G_star.card) := by
        rw [← pow_mul, mul_comm G_star.card 2, mul_pow]
      have hL_ne : L₀ ^ (2 * G_star.card) ≠ 0 :=
        pow_ne_zero _ (lt_of_lt_of_le zero_lt_one hL₀1).ne'
      have hMG_ne : (M_G : ℝ) ^ (-4 * σ) ≠ 0 := (Real.rpow_pos_of_pos hMG_pos _).ne'
      have h4_ne : (4 : ℝ) ^ (2 * G_star.card) ≠ 0 := by positivity
      have he2_ne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
      calc C_div_K * L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2) * (M_G : ℝ) ^ (-1 - 4 * σ) /
              (Real.exp (-1) * ((4 * L₀) ^ G_star.card * (M_G : ℝ) ^ (-2 * σ)) *
                (X : ℝ) ^ (-a_raw G_star)) ^ 2
          = C_div_K * L₀ ^ (2 * G_star.card) * (X : ℝ) ^ (δ / 2) *
              ((M_G : ℝ) ^ (-1 : ℝ) * (M_G : ℝ) ^ (-4 * σ)) /
              ((Real.exp (-1)) ^ 2 * ((4 * L₀) ^ G_star.card) ^ 2 *
                ((M_G : ℝ) ^ (-2 * σ)) ^ 2 * ((X : ℝ) ^ (-a_raw G_star)) ^ 2) := by
            rw [hMG_split]; ring
        _ = C_div_K * L₀ ^ (2 * G_star.card) *
              ((X : ℝ) ^ (δ / 2) / (X : ℝ) ^ (-2 * a_raw G_star)) *
              ((M_G : ℝ) ^ (-1 : ℝ) * (M_G : ℝ) ^ (-4 * σ)) /
              ((Real.exp 2)⁻¹ * ((4 : ℝ) ^ (2 * G_star.card) * L₀ ^ (2 * G_star.card)) *
                (M_G : ℝ) ^ (-4 * σ)) := by
            rw [hMG_4s, hXa_sq, hexp_inv, h4L_sq]
            have hXa_ne : (X : ℝ) ^ (-2 * a_raw G_star) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
            field_simp [hXa_ne, he2_ne, h4_ne, hL_ne, hMG_ne]
        _ = Real.exp 2 * C_div_K * (1 / (4 : ℝ) ^ (2 * G_star.card)) *
              (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star) * (M_G : ℝ) ^ (-1 : ℝ) := by
            rw [hXa_div]
            field_simp [he2_ne, h4_ne, hL_ne, hMG_ne]
    have h1_4_le : 1 / (4 : ℝ) ^ (2 * G_star.card) ≤ L₀ ^ (4 * K) := by
      have h1 : 1 / (4 : ℝ) ^ (2 * G_star.card) ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      exact h1.trans (one_le_pow₀ hL₀1)
    have hdom_sum :
        ((X : ℝ) ^ θ + (M_G : ℝ)) * (M_G : ℝ) ^ (-1 : ℝ) *
          (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star) ≤
        2 * (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) := by
      have hdist :
          ((X : ℝ) ^ θ + (M_G : ℝ)) * (M_G : ℝ) ^ (-1 : ℝ) *
            (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star) =
          (X : ℝ) ^ (θ - γ_star + 2 * a_raw G_star + δ / 2) +
            (X : ℝ) ^ (2 * a_raw G_star + δ / 2) := by
        rw [add_mul, add_mul, Real.rpow_neg_one, mul_inv_cancel₀ hMG_pos.ne', one_mul]
        congr 1
        · rw [hMG_eq_Xpow, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos,
            ← Real.rpow_add hX_pos]
          congr 1; ring
        · congr 1; ring
      obtain ⟨hd_diag, hd_off⟩ := max_le_iff.mp hGs_raw_dom
      have hterm1 :
          (X : ℝ) ^ (θ - γ_star + 2 * a_raw G_star + δ / 2) ≤
            (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
      have hterm2 :
          (X : ℝ) ^ (2 * a_raw G_star + δ / 2) ≤
            (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
      rw [hdist]
      linarith
    calc (W'.card : ℝ)
        ≤ C_win_K * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_G : ℝ)) *
            E_G * (M_G : ℝ) ^ (-1 - 4 * σ) / U_low ^ 2 := h1
      _ = C_win_K * (Real.log (4 * (X : ℝ))) ^ 2 * ((X : ℝ) ^ θ + (M_G : ℝ)) *
            (E_G * (M_G : ℝ) ^ (-1 - 4 * σ) / U_low ^ 2) := by ring
      _ = Real.exp 2 * C_win_K * C_div_K * (1 / (4 : ℝ) ^ (2 * G_star.card)) *
            (Real.log (4 * (X : ℝ))) ^ 2 *
            (((X : ℝ) ^ θ + (M_G : ℝ)) * (M_G : ℝ) ^ (-1 : ℝ) *
              (X : ℝ) ^ (δ / 2 + 2 * a_raw G_star)) := by
          rw [hratio_eq]; ring
      _ ≤ Real.exp 2 * C_win_K * C_div_K * L₀ ^ (4 * K) *
            (Real.log (4 * (X : ℝ))) ^ 2 *
            (2 * (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ)) := by
          have hc_nn : 0 ≤ Real.exp 2 * C_win_K * C_div_K := by
            dsimp only [C_win_K, C_div_K]; positivity
          have hl_nn : 0 ≤ (Real.log (4 * (X : ℝ))) ^ 2 := sq_nonneg _
          have hm1 :
              Real.exp 2 * C_win_K * C_div_K * (1 / (4 : ℝ) ^ (2 * G_star.card)) *
                (Real.log (4 * (X : ℝ))) ^ 2 ≤
              Real.exp 2 * C_win_K * C_div_K * L₀ ^ (4 * K) *
                (Real.log (4 * (X : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_4_le hc_nn) hl_nn
          exact mul_le_mul hm1 hdom_sum (by positivity)
            (mul_nonneg (mul_nonneg hc_nn (by positivity)) hl_nn)
      _ = 2 * Real.exp 2 * C_win_K * C_div_K * L₀ ^ (4 * K) *
            (Real.log (4 * (X : ℝ))) ^ 2 *
            (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) := by ring
  -- Combine `W_tup.card ≤ J_X^(2 K) * W_cell.card`, `W_cell.card ≤ 4 X^δ * W'.card`, and `7/4 δ ≤ 5/16 η_gap`:
  have hthin_4 : 2 * (X : ℝ) ^ δ + 2 ≤ 4 * (X : ℝ) ^ δ := by
    have : (1 : ℝ) ≤ (X : ℝ) ^ δ := Real.one_le_rpow hX_gt1.le hδ_pos.le
    linarith
  have hJX_pow :
      ((J_X ^ (2 * K) : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
    rw [Nat.cast_pow, ← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg J_X) ?_ _
    linarith [hJX_le, hlog4X_ge2]
  have hexp_final :
      (X : ℝ) ^ δ * (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ) ≤
        (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith [hδ_le_η8, hη_pos])
  have hWtup_cast : (W_tup.card : ℝ) ≤ ((J_X ^ (2 * K) : ℕ) : ℝ) * (W_cell.card : ℝ) := by
    exact_mod_cast hW_card_le_cells
  calc (W_tup.card : ℝ)
      ≤ ((J_X ^ (2 * K) : ℕ) : ℝ) * (W_cell.card : ℝ) := hWtup_cast
    _ ≤ ((4 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
          ((4 * (X : ℝ) ^ δ) * (W'.card : ℝ)) := by
        refine mul_le_mul hJX_pow ?_ (Nat.cast_nonneg _) (by positivity)
        exact hWcell_card.trans (mul_le_mul_of_nonneg_right hthin_4 (Nat.cast_nonneg _))
    _ ≤ ((4 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
          ((4 * (X : ℝ) ^ δ) *
            (2 * Real.exp 2 * C_win_K * C_div_K * L₀ ^ (4 * K) *
              (Real.log (4 * (X : ℝ))) ^ 2 *
              (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hW'_bound (by positivity))
          (by positivity)
    _ = ((4 : ℝ) ^ (2 * K) * 8 * Real.exp 2 * C_win_K * C_div_K) * L₀ ^ (4 * K) *
          (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) *
          ((X : ℝ) ^ δ * (X : ℝ) ^ (θ - η_gap + (3 / 4 : ℝ) * δ)) := by
        rw [pow_add (Real.log (4 * (X : ℝ))) (2 * K) 2]; ring
    _ ≤ C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
          (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
        have hc_le :
            (4 : ℝ) ^ (2 * K) * 8 * Real.exp 2 * C_win_K * C_div_K ≤ C_tup := by
          dsimp only [C_tup]
          have h4_split : (4 : ℝ) ^ (2 * K + 2) = (4 : ℝ) ^ (2 * K) * 16 := by
            rw [pow_add]; norm_num
          rw [h4_split]
          have hnn : 0 ≤ (4 : ℝ) ^ (2 * K) * Real.exp 2 * C_win_K * C_div_K := by
            dsimp only [C_win_K, C_div_K]; positivity
          linarith
        have hlog_pow_le :
            (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have hm1 :
            ((4 : ℝ) ^ (2 * K) * 8 * Real.exp 2 * C_win_K * C_div_K) * L₀ ^ (4 * K) *
              (Real.log (4 * (X : ℝ))) ^ (2 * K + 2) ≤
            C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) := by
          have ha :
              ((4 : ℝ) ^ (2 * K) * 8 * Real.exp 2 * C_win_K * C_div_K) * L₀ ^ (4 * K) ≤
                C_tup * L₀ ^ (4 * K) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
          exact mul_le_mul ha hlog_pow_le (by positivity)
            (mul_nonneg (by dsimp only [C_tup, C_win_K, C_div_K]; positivity) (by positivity))
        exact mul_le_mul hm1 hexp_final (by positivity)
          (mul_nonneg (mul_nonneg (by dsimp only [C_tup, C_win_K, C_div_K]; positivity)
            (by positivity)) (by positivity))

/-- Finite index type for all `2(K - m)`-factor smoothed Heath-Brown dyadic tuples at scale `X`. -/
abbrev SmoothedHBTuple (K Z R : ℕ) : Type :=
  Σ m : Fin K,
    (Fin (K - (m : ℕ)) → Fin (Nat.log 2 Z + 1)) ×
      (Fin (K - (m : ℕ) - 1) → Fin (R + 1)) × Fin (R + 1)

def smoothedHBTupleExp {K Z R : ℕ} (t : SmoothedHBTuple K Z R) :
    RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ) → ℕ
  | .inl i => (t.2.1 i : ℕ)
  | .inr (.inl i) => (t.2.2.1 i : ℕ)
  | .inr (.inr _) => (t.2.2.2 : ℕ)

def smoothedHBTupleFactor {K Z R : ℕ} (t : SmoothedHBTuple K Z R) :
    RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ) → ArithmeticFunction ℝ
  | .inl i =>
      RHTower.Sieve.arithmeticDyadicBlock (RHTower.Sieve.truncatedMoebius Z) (t.2.1 i : ℕ)
  | .inr (.inl i) => smoothPartArithBlock 0 (t.2.2.1 i : ℕ)
  | .inr (.inr _) => smoothPartArithBlock 1 (t.2.2.2 : ℕ)

def smoothedHBTupleSign {K Z R : ℕ} (t : SmoothedHBTuple K Z R) : ℝ :=
  (-1 : ℝ) ^ ((t.1 : ℕ) + K + 1) * (K.choose (t.1 : ℕ) : ℝ)

lemma vonMangoldt_eq_sum_smoothedHBTuples
    {K X : ℕ} (hK1 : 1 ≤ K) (hX1 : 1 ≤ X) :
    let Z : ℕ := ⌊((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ))⌋₊ + 1
    let R : ℕ := Nat.log 2 (3 * X) + 1
    ∀ n ≤ 3 * X,
      ArithmeticFunction.vonMangoldt n =
        ∑ t : SmoothedHBTuple K Z R,
          smoothedHBTupleSign t *
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              smoothedHBTupleFactor t q) n := by
  intro Z R n hn3X
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have h3X_pos : (0 : ℝ) < ((3 * X : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3X_lt_Zpow : 3 * X < (Z + 1) ^ K := by
    have hlt_fl : ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)) < (Z : ℝ) := by
      dsimp only [Z]; push_cast; exact Nat.lt_floor_add_one _
    have hpow_lt :
        (((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ))) ^ K < ((Z + 1 : ℕ) : ℝ) ^ K := by
      refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
      push_cast; linarith
    rw [← Real.rpow_natCast (((3 * X : ℕ) : ℝ) ^ _), ← Real.rpow_mul h3X_pos.le,
      one_div_mul_cancel hK_pos.ne', Real.rpow_one] at hpow_lt
    exact Nat.cast_lt.mp (by simpa using hpow_lt)
  have h3X_le_2R1 : 3 * X ≤ 2 ^ (R + 1) := by
    dsimp only [R]
    have hlt : 3 * X < 2 ^ (Nat.log 2 (3 * X) + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two (3 * X)
    have hle : 2 ^ (Nat.log 2 (3 * X) + 1) ≤ 2 ^ (Nat.log 2 (3 * X) + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [RHTower.Sieve.heathBrown_finite_compressed_identity Z (3 * X) K n hn3X
    (lt_of_le_of_lt hn3X h3X_lt_Zpow),
    RHTower.Sieve.heathBrownFiniteCompressedPacket_eq_sum_terms,
    RHTower.Sieve.arithmeticFinsetSum_apply]
  have hMoeb_us : RHTower.Sieve.UpperSupported (RHTower.Sieve.truncatedMoebius Z) Z := by
    intro d hd
    have hd0 : d ≠ 0 := by intro h0; subst h0; exact hd (by simp)
    have hdZ : d ≤ Z := by
      by_contra hgt; exact hd (by rw [RHTower.Sieve.truncatedMoebius_apply, if_neg hgt])
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hd0, hdZ⟩
  have hMoeb_eq :
      RHTower.Sieve.truncatedMoebius Z =
        ∑ a : Fin (Nat.log 2 Z + 1),
          RHTower.Sieve.arithmeticDyadicBlock (RHTower.Sieve.truncatedMoebius Z) (a : ℕ) := by
    rw [RHTower.Sieve.eq_sum_arithmeticDyadicBlocks hMoeb_us, ← Fin.sum_univ_eq_sum_range]
  have hpow_fin : ∀ {α : Type*} [Fintype α] [DecidableEq α]
      (g : α → ArithmeticFunction ℝ) (d : ℕ),
      (∑ a : α, g a) ^ d = ∑ f : (Fin d → α), ∏ i : Fin d, g (f i) := by
    intro α _ _ g d
    have h := Finset.sum_pow' (Finset.univ : Finset α) g d
    have huniv :
        (Fintype.piFinset fun _ : Fin d => (Finset.univ : Finset α)) = Finset.univ := by
      ext f; simp
    rw [huniv] at h
    exact h
  have hterm_m : ∀ m : Fin K,
      RHTower.Sieve.heathBrownFiniteTerm Z (3 * X) K (m : ℕ) n =
        ∑ p : (Fin (K - (m : ℕ)) → Fin (Nat.log 2 Z + 1)) ×
            (Fin (K - (m : ℕ) - 1) → Fin (R + 1)) × Fin (R + 1),
          smoothedHBTupleSign ⟨m, p⟩ *
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (m : ℕ),
              smoothedHBTupleFactor ⟨m, p⟩ q) n := by
    intro m
    have hagree_core :
        RHTower.Sieve.AgreeUpTo
          ((RHTower.Sieve.truncatedMoebius Z) ^ (K - (m : ℕ)) *
            (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 0 r) ^ (K - (m : ℕ) - 1) *
            (∑ r ∈ Finset.range (R + 1), smoothPartArithBlock 1 r))
          (RHTower.Sieve.heathBrownFiniteCore Z (3 * X) (K - (m : ℕ))) (3 * X) := by
      unfold RHTower.Sieve.heathBrownFiniteCore
      exact ((RHTower.Sieve.agreeUpTo_refl _ (3 * X)).mul
        ((smoothPartArithBlock_agreeUpTo_zeta h3X_le_2R1).pow _)).mul
        (smoothPartArithBlock_agreeUpTo_log h3X_le_2R1)
    have hscalar_apply : ∀ (G : ArithmeticFunction ℝ),
        ((-1 : ArithmeticFunction ℝ) ^ ((m : ℕ) + K + 1) *
          (K.choose (m : ℕ) : ArithmeticFunction ℝ) * G) n =
        ((-1 : ℝ) ^ ((m : ℕ) + K + 1) * (K.choose (m : ℕ) : ℝ)) * G n := by
      intro G
      have hneg1 : ((-1 : ArithmeticFunction ℝ) ^ ((m : ℕ) + K + 1)) =
          (((-1 : ℤ) ^ ((m : ℕ) + K + 1) : ℤ) : ArithmeticFunction ℝ) := by
        push_cast; rfl
      have hsc :
          ((-1 : ArithmeticFunction ℝ) ^ ((m : ℕ) + K + 1) *
            (K.choose (m : ℕ) : ArithmeticFunction ℝ)) =
          ((((-1 : ℤ) ^ ((m : ℕ) + K + 1) * (K.choose (m : ℕ) : ℤ) : ℤ)) :
            ArithmeticFunction ℝ) := by
        rw [hneg1]; push_cast; rfl
      rw [hsc, ArithmeticFunction.mul_apply]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have h1_mem : ((1 : ℕ), n) ∈ n.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, hn0⟩
        rw [Finset.sum_eq_single (1, n)]
        · have hone_int : ∀ (z : ℤ), (z : ArithmeticFunction ℝ) 1 = (z : ℝ) := fun z => by
            rw [← zsmul_one z]
            change ((RHTower.Sieve.arithmeticEvalAddHom 1 (z • (1 : ArithmeticFunction ℝ)) : ℝ)) = _
            rw [map_zsmul]; simp
          rw [hone_int]
          push_cast; ring
        · intro x hx hne
          have hprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
          have hx1_ne1 : x.1 ≠ 1 := fun h1 => hne (Prod.ext h1 (by rw [h1, one_mul] at hprod; exact hprod))
          have hzero_int : ∀ (z : ℤ), (z : ArithmeticFunction ℝ) x.1 = 0 := fun z => by
            rw [← zsmul_one z]
            change ((RHTower.Sieve.arithmeticEvalAddHom x.1 (z • (1 : ArithmeticFunction ℝ)) : ℝ)) = 0
            rw [map_zsmul, RHTower.Sieve.arithmeticEvalAddHom_apply,
              ArithmeticFunction.one_apply_ne hx1_ne1, smul_zero]
          rw [hzero_int, zero_mul]
        · intro hnot; exact (hnot h1_mem).elim
    unfold RHTower.Sieve.heathBrownFiniteTerm
    rw [hscalar_apply, ← hagree_core n hn3X, hMoeb_eq,
      ← Fin.sum_univ_eq_sum_range (fun r => smoothPartArithBlock 0 r),
      ← Fin.sum_univ_eq_sum_range (fun r => smoothPartArithBlock 1 r),
      hpow_fin _ (K - (m : ℕ)), hpow_fin _ (K - (m : ℕ) - 1),
      Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [RHTower.Sieve.arithmeticFinsetSum_apply]
    simp_rw [RHTower.Sieve.arithmeticFinsetSum_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fa _ => Finset.sum_congr rfl fun fb _ =>
      Finset.sum_congr rfl fun fq _ => ?_
    dsimp only [smoothedHBTupleSign, smoothedHBTupleFactor]
    congr 1
    congr 1
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    rfl
  rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun m _ => hterm_m m

lemma tendsto_log_pow_div_rpow_hb (d : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun X : ℕ => (Real.log (4 * (X : ℝ))) ^ d / (X : ℝ) ^ η) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h := (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [pow_zero, one_div, Real.rpow_neg hX_pos.le]
  · have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have h4 : Tendsto (fun X : ℕ => 4 * (X : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    have h1 := (((isLittleO_log_rpow_atTop (by positivity : 0 < η / (d : ℝ))).tendsto_div_nhds_zero.comp
      h4).pow d).const_mul ((4 : ℝ) ^ η)
    rw [zero_pow hd_pos.ne', mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_pow, ← Real.rpow_natCast ((4 * (X : ℝ)) ^ (η / (d : ℝ))) d,
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ η hd_r.ne',
      Real.mul_rpow (by norm_num) hX_pos.le]
    have h4_ne : (4 : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) η).ne'
    field_simp [h4_ne, (Real.rpow_pos_of_pos hX_pos η).ne']

/-- **Unconditional (`ζ`-free) all-positive-bandwidth (`0 < θ ≤ 1`) smoothed dyadic sparse resonance:**
across **every** `0 < σ < 1 / 2`, **every** `0 < α < 1 / 2`, **every** `0 < θ ≤ 1` (including
`0 < θ ≤ α`), and **every** `K₀ > 0`, any `1`-separated large-value set `S(X) ⊆ [-X^θ, X^θ]` on
which `‖D_{Λ, sm}(2σ - iω, X) - S_sm(2σ - iω, X)‖ ≥ K₀ X^{1 - 2σ - α}` satisfies
`(S(X).card : ℝ) / X^{θ - (1 / 2) η_HB(α, θ)} → 0` and `(S(X).card : ℝ) / X^θ → 0` as `X → ∞`,
without invoking `riemannZeta`, `zeroReSup`, zero-density theorems, or the Prime Number Theorem. -/
theorem tendsto_zero_smoothedDyadic_largeValues_all_positive_bandwidth
    {σ α θ K₀ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK₀ : 0 < K₀)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ =>
      ((S X).card : ℝ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * hbDominanceGap α θ)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ θ) atTop (𝓝 0) := by
  classical
  have h1m2α : 0 < 1 - 2 * α := by linarith
  set η_gap : ℝ := hbDominanceGap α θ
  set δ_sl : ℝ := hbDominanceSlack α θ
  have hη_pos : 0 < η_gap := by
    dsimp only [η_gap, hbDominanceGap]
    exact mul_pos (by positivity) (lt_min (div_pos h1m2α (by linarith)) (sq_pos_of_pos h1m2α))
  have hη_le_θ4 : η_gap ≤ θ / 4 := by
    dsimp only [η_gap, hbDominanceGap]
    have hm : min ((1 - 2 * α) / (1 + 2 * α)) ((1 - 2 * α) ^ 2) ≤ 1 :=
      (min_le_right _ _).trans (by nlinarith only [hα0, hα12])
    nlinarith only [hm, hθ0]
  have hδsl_pos : 0 < δ_sl := by
    dsimp only [δ_sl, hbDominanceSlack]
    exact mul_pos (div_pos (mul_pos h1m2α hθ0) (by linarith)) (lt_min zero_lt_one hθ0)
  set δ : ℝ := min (δ_sl / 8) (η_gap / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_sl8 : δ ≤ δ_sl / 8 := min_le_left _ _
  have hδ_le_η8 : δ ≤ η_gap / 8 := min_le_right _ _
  -- Heath-Brown order `K = ⌈2 / θ⌉₊ + 2` (`1 / K < θ / 2`) and stationary-phase order `A_sp = 2 m_sp + 2`:
  set K : ℕ := ⌈2 / θ⌉₊ + 2
  have hK3 : 3 ≤ K := by dsimp only [K]; omega
  have hK1 : 1 ≤ K := by omega
  have hK_inv_lt : 1 / (K : ℝ) < θ / 2 := by
    have hK_gt : 2 / θ < (K : ℝ) := by
      dsimp only [K]; push_cast
      have := Nat.le_ceil (2 / θ)
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    rw [div_lt_div_iff₀ hK_pos zero_lt_two]
    have hm := (div_lt_iff₀ hθ0).mp hK_gt
    linarith
  set m_sp : ℕ := ⌈1 / δ⌉₊ + 1
  set A_sp : ℕ := 2 * m_sp + 2
  have hAsp_ge2 : 2 ≤ A_sp := by dsimp only [A_sp]; omega
  have hδ_Asp_ge2 : 2 ≤ δ * (A_sp : ℝ) := by
    have hm_ge : 1 / δ ≤ (m_sp : ℝ) := by
      dsimp only [m_sp]; push_cast; linarith [Nat.le_ceil (1 / δ)]
    have h1 : 1 ≤ δ * (m_sp : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hm_ge; linarith
    have hA_cast : (A_sp : ℝ) = 2 * (m_sp : ℝ) + 2 := by dsimp only [A_sp]; push_cast; ring
    rw [hA_cast]; nlinarith only [h1, hδ_pos]
  obtain ⟨C_sp0, hCsp0_pos, hsp0⟩ :=
    allOrder_stationaryPhase_smoothDyadicFactor_le m_sp (ℓ := 0) (by omega)
  obtain ⟨C_sp1, hCsp1_pos, hsp1⟩ :=
    allOrder_stationaryPhase_smoothDyadicFactor_le m_sp (ℓ := 1) (by omega)
  set C_sp : ℝ := C_sp0 + C_sp1 + 1
  obtain ⟨C_mel, C_tail, hCmel_pos, hCtail_pos, hmellin_tr⟩ :=
    mellin_trunc_finset_prod_le_hb A_sp
  obtain ⟨C_sm, hCsm_pos, hsm_decay⟩ :=
    exists_bound_smoothDyadicMellinSymbol_strip (A_sp - 1)
      (c₀ := 1 - 2 * σ) (c₁ := 1 - 2 * σ) (by linarith) le_rfl
  obtain ⟨C_tup, hCtup_pos, hcard_tup⟩ :=
    card_subbandwidth_tuple_levelSet_le_hb hσ0 hσ12 hα0 hα12 hθ0 hθ1 (K := K) hK1
  -- Main quantitative limit `(S X).card / X^{θ - (1 / 2) η_gap} → 0`:
  suffices hmain_lim :
      Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap)) atTop (𝓝 0) by
    refine ⟨hmain_lim, ?_⟩
    refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hmain_lim
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos hX_pos _)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith))
  -- Majorant converging to `0`:
  set C_maj_hi : ℝ :=
    (K : ℝ) * (4 : ℝ) ^ (2 * K) * C_tup * (3 : ℝ) ^ (4 * K)
  have hmaj_low :
      Tendsto (fun X : ℕ => (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap)) atTop (𝓝 0) := by
    have hexp_pos : 0 < (θ - (1 / 2 : ℝ) * η_gap) - δ := by
      linarith [hη_le_θ4, hδ_le_η8, hη_pos]
    have h := ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul 8
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, mul_assoc, ← Real.rpow_add hX_pos]
    congr 2; ring
  have hmaj_hi :
      Tendsto (fun X : ℕ =>
        C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (8 * K + 4) / (X : ℝ) ^ ((3 / 16 : ℝ) * η_gap)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (8 * K + 4) (by positivity : 0 < (3 / 16 : ℝ) * η_gap)).const_mul
        C_maj_hi
  have hmaj_tot :
      Tendsto (fun X : ℕ =>
        (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) +
          C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (8 * K + 4) / (X : ℝ) ^ ((3 / 16 : ℝ) * η_gap)))
        atTop (𝓝 0) := by
    simpa using hmaj_low.add hmaj_hi
  -- Asymptotic thresholds for `X`:
  have hlim_Xδ : Tendsto (fun X : ℕ => (X : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  have hlim_Xsl : Tendsto (fun X : ℕ => (X : ℝ) ^ δ_sl) atTop atTop :=
    (tendsto_rpow_atTop hδsl_pos).comp tendsto_natCast_atTop_atTop
  have hlim_Z : Tendsto (fun X : ℕ => (X : ℝ) ^ (θ - 1 / (K : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hlim_sm : Tendsto (fun X : ℕ => (X : ℝ) ^ (2 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  set C_abs_over : ℝ :=
    ((2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1)) *
      (2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)
  have hlim_over :
      Tendsto (fun X : ℕ =>
        C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (4 * K + 2) (by linarith : 0 < 2 - α)).const_mul C_abs_over
  set C_vratio : ℝ :=
    (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀ + 1) *
      ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)
  have hlim_vratio :
      Tendsto (fun X : ℕ =>
        C_vratio * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (δ * α / 4)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_pow_div_rpow_hb (4 * K + 2) (by positivity : 0 < δ * α / 4)).const_mul C_vratio
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hmaj_tot
  filter_upwards [eventually_ge_atTop 16,
      hS_band, hS_sep, hS_large,
      hlim_Xδ.eventually_ge_atTop 3,
      hlim_Xsl.eventually_ge_atTop (((4 ^ (2 * K) : ℕ) : ℝ)),
      hlim_Z.eventually_ge_atTop ((3 : ℝ) ^ (1 / (K : ℝ)) + 2),
      hlim_sm.eventually_ge_atTop (2 * C_sm / K₀ + 1),
      hlim_over.eventually (Iic_mem_nhds (by positivity : 0 < K₀ / 8)),
      hlim_vratio.eventually (Iic_mem_nhds zero_lt_one)]
    with X hX16 hband hsep hlarge hXδ3 hXsl_4K hXZ hXsm hXover hXvrat
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlog4X_ge2 : 2 ≤ Real.log (4 * (X : ℝ)) := by
    have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
    have he2 : Real.exp 2 ≤ 4 * (X : ℝ) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have he1 := Real.exp_one_lt_d9
      nlinarith only [hX16_r, he1, Real.exp_pos 1]
    have h := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at h
  -- Partition `S X` into `S_low` (`|ω| < 2 X^δ`) and `S_high` (`2 X^δ ≤ |ω|`):
  let S_low : Finset ℝ := (S X).filter (fun ω => |ω| < 2 * (X : ℝ) ^ δ)
  let S_high : Finset ℝ := (S X).filter (fun ω => 2 * (X : ℝ) ^ δ ≤ |ω|)
  have hcard_split : ((S X).card : ℝ) ≤ (S_low.card : ℝ) + (S_high.card : ℝ) := by
    have hcov : S X ⊆ S_low ∪ S_high := fun ω hω => by
      by_cases hlt : |ω| < 2 * (X : ℝ) ^ δ
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, not_lt.mp hlt⟩)
    have hnat : (S X).card ≤ S_low.card + S_high.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hSlow_card : (S_low.card : ℝ) ≤ 8 * (X : ℝ) ^ δ := by
    have h1 := card_oneSeparated_interval_le_hb S_low (by positivity : 0 ≤ 2 * (X : ℝ) ^ δ)
      (fun ω hω => abs_le.mp (le_of_lt (Finset.mem_filter.mp hω).2))
      (fun x hx y hy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    linarith [hXδ3]
  -- On `S_high`, `‖S_sm(2σ - iω, X)‖ ≤ (K₀ / 2) X^{1 - 2σ - α}`, so `‖D_{Λ, sm}‖ ≥ (K₀ / 2) X^{1 - 2σ - α}`:
  have hShigh_D_ge : ∀ ω ∈ S_high,
      (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖ := by
    intro ω hω
    obtain ⟨hωS, hω_ge⟩ := Finset.mem_filter.mp hω
    set s_ω : ℂ := ((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I
    have hsm_eq := smoothDyadicMellinSymbol_entire_real_pos_and_smoothMode.2.2 X hX1 s_ω
    have h1ms : 1 - s_ω = ((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by
      dsimp only [s_ω]; push_cast; ring
    have hsm_bd := hsm_decay (1 - 2 * σ) ⟨le_rfl, le_rfl⟩ ω
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A_sp)] at hsm_bd
    have hω_pow : (X : ℝ) ^ 2 ≤ (1 + |ω|) ^ A_sp := by
      calc (X : ℝ) ^ 2 = (X : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ (X : ℝ) ^ (δ * (A_sp : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
        _ = ((X : ℝ) ^ δ) ^ A_sp := by rw [Real.rpow_mul hX_pos.le, Real.rpow_natCast]
        _ ≤ (1 + |ω|) ^ A_sp := pow_le_pow_left₀ (by positivity) (by linarith [hω_ge, hXδ3]) _
    have hS_norm :
        ‖smoothedDyadicSmoothMode s_ω X‖ ≤ (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rw [hsm_eq, h1ms, norm_mul, ← Complex.ofReal_natCast X,
        Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I).re = 1 - 2 * σ := by simp
      rw [hre]
      have hsym_le :
          ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖ ≤
            (K₀ / 2) * (X : ℝ) ^ (-α) := by
        calc ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖
            ≤ C_sm / (1 + |ω|) ^ A_sp := hsm_bd
          _ ≤ C_sm / (X : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left hCsm_pos.le (by positivity) hω_pow
          _ = (C_sm / (X : ℝ) ^ (2 - α)) * (X : ℝ) ^ (-α) := by
              rw [← Real.rpow_two, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                ← Real.rpow_neg hX_pos.le, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
              congr 2; ring
          _ ≤ (K₀ / 2) * (X : ℝ) ^ (-α) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
              rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]
              have hm := (div_le_iff₀ hK₀).mp (by linarith [hXsm] : 2 * C_sm / K₀ ≤ (X : ℝ) ^ (2 - α))
              linarith
      calc (X : ℝ) ^ (1 - 2 * σ) *
              ‖smoothDyadicMellinSymbol (((1 - 2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)‖
          ≤ (X : ℝ) ^ (1 - 2 * σ) * ((K₀ / 2) * (X : ℝ) ^ (-α)) :=
            mul_le_mul_of_nonneg_left hsym_le (Real.rpow_nonneg hX_pos.le _)
        _ = (K₀ / 2) * ((X : ℝ) ^ (1 - 2 * σ) * (X : ℝ) ^ (-α)) := by ring
        _ = (K₀ / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
            rw [← Real.rpow_add hX_pos]; try (congr 2; ring)
    have htri := norm_sub_le
      (smoothedDyadicVonMangoldtMode s_ω X) (smoothedDyadicSmoothMode s_ω X)
    have hbig := hlarge ω hωS
    linarith
  -- Expand `D_{Λ, sm}` into smoothed Heath-Brown tuples:
  set Z : ℕ := ⌊((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ))⌋₊ + 1
  set R : ℕ := Nat.log 2 (3 * X) + 1
  have hZ_lt_Xθ : (Z : ℝ) ≤ (X : ℝ) ^ θ := by
    have h1 : (Z : ℝ) ≤ ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)) + 1 := by
      dsimp only [Z]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)))]
    have h2 : ((3 * X : ℕ) : ℝ) ^ (1 / (K : ℝ)) + 1 ≤
        ((3 : ℝ) ^ (1 / (K : ℝ)) + 2) * (X : ℝ) ^ (1 / (K : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hX_pos.le]
      have : (1 : ℝ) ≤ (X : ℝ) ^ (1 / (K : ℝ)) :=
        Real.one_le_rpow hX_gt1.le (by positivity)
      linarith
    calc (Z : ℝ)
        ≤ ((3 : ℝ) ^ (1 / (K : ℝ)) + 2) * (X : ℝ) ^ (1 / (K : ℝ)) := h1.trans h2
      _ ≤ (X : ℝ) ^ (θ - 1 / (K : ℝ)) * (X : ℝ) ^ (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hXZ (Real.rpow_nonneg hX_pos.le _)
      _ = (X : ℝ) ^ θ := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hZ_le_3X : Z ≤ 3 * X := by
    have hr : (Z : ℝ) ≤ ((3 * X : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ θ ≤ (X : ℝ) := by
        calc (X : ℝ) ^ θ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le hθ1
          _ = (X : ℝ) := Real.rpow_one _
      push_cast; linarith [hZ_lt_Xθ, h1]
    exact Nat.cast_le.mp hr
  have hR1_le : ((R + 1 : ℕ) : ℝ) ≤ 4 * Real.log (4 * (X : ℝ)) := by
    have hpow : 2 ^ (R - 1) ≤ 3 * X := by
      dsimp only [R]; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ (R - 1) ≤ 4 * (X : ℝ) := by
      have : ((2 ^ (R - 1) : ℕ) : ℝ) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hpow
      push_cast at this; linarith
    have hl := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hRm1 : ((R - 1 : ℕ) : ℝ) ≤ 2 * Real.log (4 * (X : ℝ)) := by
      have : (0 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hl, hlog2, this]
    have hR_ge1 : 1 ≤ R := by dsimp only [R]; omega
    rw [Nat.cast_sub hR_ge1, Nat.cast_one] at hRm1
    push_cast; linarith [hRm1, hlog4X_ge2]
  have hNtup_le :
      ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) ≤
        (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) := by
    have hlogZ_le : Nat.log 2 Z + 1 ≤ R + 1 :=
      Nat.add_le_add_right ((Nat.log_mono_right hZ_le_3X).trans (Nat.le_succ _)) 1
    have hcard_nat : Fintype.card (SmoothedHBTuple K Z R) ≤ K * (R + 1) ^ (2 * K) := by
      rw [Fintype.card_sigma]
      calc (∑ m : Fin K, Fintype.card
              ((Fin (K - (m : ℕ)) → Fin (Nat.log 2 Z + 1)) ×
                (Fin (K - (m : ℕ) - 1) → Fin (R + 1)) × Fin (R + 1)))
          ≤ ∑ _m : Fin K, (R + 1) ^ (2 * K) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hm_lt : (m : ℕ) < K := m.isLt
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
              Fintype.card_fin]
            have h1 : (Nat.log 2 Z + 1) ^ (K - (m : ℕ)) ≤ (R + 1) ^ (K - (m : ℕ)) :=
              Nat.pow_le_pow_left hlogZ_le _
            have h2 : (R + 1) ^ (K - (m : ℕ) - 1) * (R + 1) = (R + 1) ^ (K - (m : ℕ)) := by
              rw [← pow_succ, show K - (m : ℕ) - 1 + 1 = K - (m : ℕ) by omega]
            rw [mul_assoc, h2]
            calc (Nat.log 2 Z + 1) ^ (K - (m : ℕ)) * (R + 1) ^ (K - (m : ℕ))
                ≤ (R + 1) ^ (K - (m : ℕ)) * (R + 1) ^ (K - (m : ℕ)) :=
                  Nat.mul_le_mul_right _ h1
              _ = (R + 1) ^ (2 * (K - (m : ℕ))) := by rw [← pow_add]; congr 1; omega
              _ ≤ (R + 1) ^ (2 * K) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = K * (R + 1) ^ (2 * K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ)
        ≤ ((K * (R + 1) ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ = (K : ℝ) * (((R + 1 : ℕ) : ℝ) ^ (2 * K)) := by push_cast; ring
      _ ≤ (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR1_le _) (Nat.cast_nonneg K)
  -- Per-tuple mode, factor properties, and active/over/sub classification:
  set L₀ : ℝ := 3 * Real.log (4 * (X : ℝ))
  have hL₀1 : 1 ≤ L₀ := by dsimp only [L₀]; linarith
  let tupMode : SmoothedHBTuple K Z R → ℝ → ℂ := fun t ω =>
    ∑ n ∈ Finset.Icc X (3 * X),
      (((∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          smoothedHBTupleFactor t q) n : ℝ) : ℂ) *
        ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
  have hD_decomp : ∀ ω : ℝ,
      smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X =
        ∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω := by
    intro ω
    unfold smoothedDyadicVonMangoldtMode
    have hneg_s : -(((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) =
        -((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I := by ring
    simp_rw [hneg_s]
    trans (∑ n ∈ Finset.Icc X (3 * X),
      ∑ t : SmoothedHBTuple K Z R,
        ((smoothedHBTupleSign t : ℝ) : ℂ) *
          ((((∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              smoothedHBTupleFactor t q) n : ℝ) : ℂ) *
            ((smoothDyadicWindow ((n : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (-((2 * σ : ℝ) : ℂ) + (ω : ℂ) * Complex.I)))
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [vonMangoldt_eq_sum_smoothedHBTuples hK1 hX1 n (Finset.mem_Icc.mp hn).2]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have htup_fac_props : ∀ (t : SmoothedHBTuple K Z R)
      (q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)),
      1 ≤ 2 ^ smoothedHBTupleExp t q ∧
      RHTower.Sieve.VanishesBelow (smoothedHBTupleFactor t q) (2 ^ smoothedHBTupleExp t q) ∧
      RHTower.Sieve.UpperSupported (smoothedHBTupleFactor t q) (4 * 2 ^ smoothedHBTupleExp t q) ∧
      (∀ d : ℕ, |smoothedHBTupleFactor t q d| ≤ L₀) := by
    intro t q
    refine ⟨Nat.one_le_pow _ 2 (by norm_num), ?_, ?_, ?_⟩
    · rcases q with i | (i | _)
      · exact RHTower.Sieve.vanishesBelow_arithmeticDyadicBlock _ _
      · exact vanishesBelow_smoothPartArithBlock 0 _
      · exact vanishesBelow_smoothPartArithBlock 1 _
    · rcases q with i | (i | _)
      · intro d hd
        have hmem := RHTower.Sieve.upperSupported_arithmeticDyadicBlock
          (RHTower.Sieve.truncatedMoebius Z) (t.2.1 i : ℕ) d hd
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
        refine Finset.mem_Icc.mpr ⟨h1, h2.trans ?_⟩
        dsimp only [smoothedHBTupleExp]
        rw [pow_succ]; omega
      · exact upperSupported_smoothPartArithBlock 0 _
      · exact upperSupported_smoothPartArithBlock 1 _
    · intro d
      rcases q with i | (i | _)
      · have h1 := RHTower.Sieve.norm_arithmeticDyadicBlock_le_one
          (RHTower.Sieve.norm_truncatedMoebius_le_one Z) (t.2.1 i : ℕ) d
        rw [Real.norm_eq_abs] at h1
        exact h1.trans hL₀1
      · dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply]
        split_ifs with hd0
        · rw [abs_zero]; positivity
        · rw [pow_zero, one_mul, abs_of_nonneg (smoothPartWindow_nonneg_le_one _ _).1]
          exact (smoothPartWindow_nonneg_le_one _ _).2.trans hL₀1
      · dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply]
        split_ifs with hd0
        · rw [abs_zero]; positivity
        · by_cases hsupp : smoothPartArithBlock 1 (t.2.2.2 : ℕ) d = 0
          · simp only [smoothPartArithBlock_apply, if_neg hd0] at hsupp
            rw [hsupp, abs_zero]; positivity
          · have hd_le : d ≤ 4 * 2 ^ (t.2.2.2 : ℕ) :=
              (Finset.mem_Icc.mp (upperSupported_smoothPartArithBlock 1 (t.2.2.2 : ℕ) d hsupp)).2
            have h2_le : 2 ^ (t.2.2.2 : ℕ) ≤ 2 ^ R :=
              Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ t.2.2.2.isLt)
            have h2R_le : 2 ^ R ≤ 4 * (3 * X) := by
              dsimp only [R]
              have : 2 ^ Nat.log 2 (3 * X) ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
              rw [pow_succ]; omega
            have hd_pow3 : (d : ℝ) ≤ (4 * (X : ℝ)) ^ 3 := by
              have hdr : (d : ℝ) ≤ 48 * (X : ℝ) := by
                have : d ≤ 48 * X := by nlinarith [hd_le, h2_le, h2R_le]
                exact_mod_cast this
              have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
              nlinarith only [hdr, hX16_r]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
            have hlog_d : Real.log (d : ℝ) ≤ L₀ := by
              have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one hd1) hd_pow3
              rw [Real.log_pow] at hl
              dsimp only [L₀]; push_cast at hl; linarith
            rw [pow_one, abs_mul, abs_of_nonneg (Real.log_nonneg hd1),
              abs_of_nonneg (smoothPartWindow_nonneg_le_one _ _).1]
            calc Real.log (d : ℝ) * smoothPartWindow (t.2.2.2 : ℕ) (d : ℝ)
                ≤ L₀ * 1 := mul_le_mul hlog_d (smoothPartWindow_nonneg_le_one _ _).2
                  (smoothPartWindow_nonneg_le_one _ _).1 (by positivity)
              _ = L₀ := mul_one _
  let tupLower : SmoothedHBTuple K Z R → ℕ := fun t =>
    ∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ), 2 ^ smoothedHBTupleExp t q
  let ActiveTups : Finset (SmoothedHBTuple K Z R) :=
    Finset.univ.filter (fun t => X < 4 ^ (2 * K) * tupLower t ∧ tupLower t < 3 * X)
  have hinactive_zero : ∀ t ∉ ActiveTups, ∀ ω : ℝ, tupMode t ω = 0 := by
    intro t ht_not ω
    dsimp only [tupMode]
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨_, hw_le1, hw_ge3, _, _, _, _, _⟩ := smoothDyadicWindow_properties_and_totalVariation
    rcases eq_or_lt_of_le hn_lo with rfl | hn_gtX
    · rw [div_self hX_pos.ne', hw_le1 1 le_rfl, Complex.ofReal_zero, mul_zero, zero_mul]
    · rcases eq_or_lt_of_le hn_hi with h3X | hn_lt3X
      · rw [← h3X]
        have h3div : ((3 * X : ℕ) : ℝ) / (X : ℝ) = 3 := by push_cast; field_simp [hX_pos.ne']
        rw [h3div, hw_ge3 3 le_rfl, Complex.ofReal_zero, mul_zero, zero_mul]
      · obtain ⟨hvb_t, hus_t, _, _⟩ :=
          finset_prod_support_and_LSeries_hb
            (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
            (fun q => 2 ^ smoothedHBTupleExp t q)
            (fun q => 4 * 2 ^ smoothedHBTupleExp t q)
            (smoothedHBTupleFactor t)
            (fun q _ => (htup_fac_props t q).1)
            (fun _ _ => by omega)
            (fun q _ => (htup_fac_props t q).2.1)
            (fun q _ => (htup_fac_props t q).2.2.1)
        have hcard_t : Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤ 2 * K := by
          rw [RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]; omega
        have hup_le :
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              (4 * 2 ^ smoothedHBTupleExp t q)) ≤ 4 ^ (2 * K) * tupLower t := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard_t)
        have hzero :
            (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
              smoothedHBTupleFactor t q) n = 0 := by
          by_contra hne
          have hub : n ≤ 4 ^ (2 * K) * tupLower t :=
            (Finset.mem_Icc.mp (hus_t n hne)).2.trans hup_le
          have hlb : tupLower t ≤ n := by
            by_contra hlt; exact hne (hvb_t n (not_le.mp hlt))
          exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hn_gtX hub,
            lt_of_le_of_lt hlb hn_lt3X⟩)
        rw [hzero, Complex.ofReal_zero, zero_mul, zero_mul]
  let OverTups : Finset (SmoothedHBTuple K Z R) :=
    ActiveTups.filter (fun t =>
      ∃ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
        (X : ℝ) ^ (θ + 2 * δ) < ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ))
  let SubTups : Finset (SmoothedHBTuple K Z R) :=
    ActiveTups.filter (fun t =>
      ∀ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
        ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ≤ (X : ℝ) ^ (θ + 2 * δ))
  have hsign_le : ∀ t : SmoothedHBTuple K Z R, |smoothedHBTupleSign t| ≤ (2 ^ K : ℝ) := by
    intro t
    dsimp only [smoothedHBTupleSign]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.choose_le_two_pow K (t.1 : ℕ)
  -- Bound every `t ∈ OverTups` on `ω ∈ S_high` via `allOrder_stationaryPhase_smoothDyadicFactor_le`:
  have hover_single_le : ∀ t ∈ OverTups, ∀ ω ∈ S_high,
      ‖tupMode t ω‖ ≤
        (2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
    intro t ht_over ω hω_hi
    obtain ⟨ht_act, q_long, hq_long⟩ := Finset.mem_filter.mp ht_over
    obtain ⟨_, hact_lo, _⟩ := Finset.mem_filter.mp ht_act
    obtain ⟨hωS, hω_ge⟩ := Finset.mem_filter.mp hω_hi
    have hω_le : |ω| ≤ (X : ℝ) ^ θ := abs_le.mpr (hband ω hωS)
    obtain ⟨η_ω, hη_mem, hmel_bd⟩ :=
      hmellin_tr (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
        (fun q => 2 ^ smoothedHBTupleExp t q)
        (smoothedHBTupleFactor t)
        (fun q _ => (htup_fac_props t q).1)
        (fun q _ => (htup_fac_props t q).2.1)
        (fun q _ => (htup_fac_props t q).2.2.1)
        (by linarith : 0 ≤ L₀)
        (fun q _ => (htup_fac_props t q).2.2.2)
        hσ0.le hX1 (T_P := (X : ℝ) ^ δ) (by linarith [hXδ3]) ω
    have hη_abs : |η_ω| ≤ (X : ℝ) ^ δ := abs_le.mpr hη_mem
    set τ : ℝ := ω - η_ω
    have hτ_lo : (X : ℝ) ^ δ ≤ |τ| := by
      have htri := abs_add_le (ω - η_ω) η_ω
      rw [sub_add_cancel] at htri
      linarith
    have hτ_hi : 1 + |τ| ≤ (X : ℝ) ^ (θ + δ) := by
      have htri := abs_sub ω η_ω
      have hδ_le_θ : (X : ℝ) ^ δ ≤ (X : ℝ) ^ θ :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith [hη_le_θ4, hδ_le_η8, hη_pos])
      calc 1 + |τ| ≤ 1 + ((X : ℝ) ^ θ + (X : ℝ) ^ δ) := by dsimp only [τ]; linarith
        _ ≤ 3 * (X : ℝ) ^ θ := by linarith [hδ_le_θ, hXδ3]
        _ ≤ (X : ℝ) ^ δ * (X : ℝ) ^ θ :=
            mul_le_mul_of_nonneg_right hXδ3 (Real.rpow_nonneg hX_pos.le _)
        _ = (X : ℝ) ^ (θ + δ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    -- `q_long` cannot be a Möbius factor because `2^(t.2.1 i) ≤ Z ≤ X^θ < X^(θ + 2δ)`:
    set M_long : ℕ := 2 ^ smoothedHBTupleExp t q_long
    have hMlong2 : 2 ≤ M_long := by
      have hr : (2 : ℝ) < (M_long : ℝ) := by
        have h1 : (2 : ℝ) < (X : ℝ) ^ (θ + 2 * δ) := by
          calc (2 : ℝ) < 3 := by norm_num
            _ ≤ (X : ℝ) ^ δ := hXδ3
            _ ≤ (X : ℝ) ^ (θ + 2 * δ) :=
                Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        exact lt_trans h1 hq_long
      exact_mod_cast hr.le
    have hsp_q :
        ‖∑ d ∈ Finset.Icc M_long (4 * M_long),
          ((smoothedHBTupleFactor t q_long d : ℝ) : ℂ) *
            (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
      have hdecay_terms :
          (|τ| ^ A_sp)⁻¹ + ((1 + |τ|) / (M_long : ℝ)) ^ A_sp ≤ 2 * (X : ℝ) ^ (-2 : ℝ) := by
        have ht1 : (|τ| ^ A_sp)⁻¹ ≤ (X : ℝ) ^ (-2 : ℝ) := by
          have hp : (X : ℝ) ^ (2 : ℝ) ≤ |τ| ^ A_sp := by
            calc (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (δ * (A_sp : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
              _ = ((X : ℝ) ^ δ) ^ A_sp := by rw [Real.rpow_mul hX_pos.le, Real.rpow_natCast]
              _ ≤ |τ| ^ A_sp := pow_le_pow_left₀ (by positivity) hτ_lo _
          rw [Real.rpow_neg hX_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) hp
        have ht2 : ((1 + |τ|) / (M_long : ℝ)) ^ A_sp ≤ (X : ℝ) ^ (-2 : ℝ) := by
          have hM_pos : (0 : ℝ) < (M_long : ℝ) := Nat.cast_pos.mpr (by omega)
          have hquo : (1 + |τ|) / (M_long : ℝ) ≤ (X : ℝ) ^ (-δ) := by
            rw [div_le_iff₀ hM_pos]
            calc 1 + |τ| ≤ (X : ℝ) ^ (θ + δ) := hτ_hi
              _ = (X : ℝ) ^ (-δ) * (X : ℝ) ^ (θ + 2 * δ) := by
                  rw [← Real.rpow_add hX_pos]; congr 1; ring
              _ ≤ (X : ℝ) ^ (-δ) * (M_long : ℝ) :=
                  mul_le_mul_of_nonneg_left hq_long.le (Real.rpow_nonneg hX_pos.le _)
          calc ((1 + |τ|) / (M_long : ℝ)) ^ A_sp
              ≤ ((X : ℝ) ^ (-δ)) ^ A_sp := pow_le_pow_left₀ (by positivity) hquo _
            _ = (X : ℝ) ^ (-(δ * (A_sp : ℝ))) := by
                rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_pos.le]
                congr 1; ring
            _ ≤ (X : ℝ) ^ (-2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        linarith
      rcases q_long with i | (i | _)
      · exfalso
        have hi_le : (t.2.1 i : ℕ) ≤ Nat.log 2 Z := Nat.le_of_lt_succ (t.2.1 i).isLt
        have hpowZ : 2 ^ (t.2.1 i : ℕ) ≤ Z :=
          (Nat.pow_le_pow_right (by norm_num) hi_le).trans (Nat.pow_log_le_self 2 (by omega))
        have hZr : (M_long : ℝ) ≤ (X : ℝ) ^ θ :=
          (Nat.cast_le.mpr hpowZ).trans hZ_lt_Xθ
        have hθ_lt : (X : ℝ) ^ θ ≤ (X : ℝ) ^ (θ + 2 * δ) :=
          Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)
        linarith [hq_long]
      · -- Smooth `ζ` factor (`ℓ = 0`):
        set r_idx : ℕ := (t.2.2.1 i : ℕ)
        have hr_pos : 0 < r_idx := by
          rcases Nat.eq_zero_or_pos r_idx with h0 | hp
          · exfalso; dsimp only [M_long, smoothedHBTupleExp] at hMlong2; rw [h0] at hMlong2; omega
          · exact hp
        obtain ⟨k_r, hk_r⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        have heq_sum :
            (∑ d ∈ Finset.Icc M_long (4 * M_long),
              ((smoothedHBTupleFactor t (.inr (.inl i)) d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
            ∑ d ∈ Finset.Icc M_long (4 * M_long),
              (((Real.log (d : ℝ)) ^ 0 *
                smoothPartKernel ((d : ℝ) / (M_long : ℝ)) : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply, M_long, smoothedHBTupleExp]
          rw [if_neg hd0]
          change _ = _
          rw [hk_r]; dsimp only [smoothPartWindow]; rfl
        rw [heq_sum]
        have hb0 := hsp0 hσ0 hσ12 hMlong2 (by linarith [hXδ3, hτ_lo] : 1 ≤ |τ|)
        rw [pow_zero, mul_one] at hb0
        calc _ ≤ C_sp0 * (M_long : ℝ) ^ (-2 * σ) * (2 * (X : ℝ) ^ (-2 : ℝ)) :=
              hb0.trans (mul_le_mul_of_nonneg_left hdecay_terms (by positivity))
          _ ≤ 2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
              have h1 : C_sp0 ≤ C_sp * (4 * L₀) := by
                dsimp only [C_sp]; nlinarith only [hCsp0_pos, hCsp1_pos, hL₀1]
              have h2 : 0 ≤ 2 * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by positivity
              nlinarith only [h1, h2]
      · -- Smooth `log` factor (`ℓ = 1`):
        set r_idx : ℕ := (t.2.2.2 : ℕ)
        have hr_pos : 0 < r_idx := by
          rcases Nat.eq_zero_or_pos r_idx with h0 | hp
          · exfalso; dsimp only [M_long, smoothedHBTupleExp] at hMlong2; rw [h0] at hMlong2; omega
          · exact hp
        obtain ⟨k_r, hk_r⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        have heq_sum :
            (∑ d ∈ Finset.Icc M_long (4 * M_long),
              ((smoothedHBTupleFactor t (.inr (.inr ())) d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) =
            ∑ d ∈ Finset.Icc M_long (4 * M_long),
              (((Real.log (d : ℝ)) ^ 1 *
                smoothPartKernel ((d : ℝ) / (M_long : ℝ)) : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
          dsimp only [smoothedHBTupleFactor, smoothPartArithBlock_apply, M_long, smoothedHBTupleExp]
          rw [if_neg hd0]
          change _ = _
          rw [hk_r]; dsimp only [smoothPartWindow]; rfl
        rw [heq_sum]
        have hb1 := hsp1 hσ0 hσ12 hMlong2 (by linarith [hXδ3, hτ_lo] : 1 ≤ |τ|)
        rw [pow_one] at hb1
        have hlog4M_le : Real.log (4 * (M_long : ℝ)) ≤ 4 * L₀ := by
          have h2_le : M_long ≤ 2 ^ R :=
            Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt_succ t.2.2.2.isLt)
          have h2R_le : 2 ^ R ≤ 4 * (3 * X) := by
            dsimp only [R]
            have : 2 ^ Nat.log 2 (3 * X) ≤ 3 * X := Nat.pow_log_le_self 2 (by omega)
            rw [pow_succ]; omega
          have h4M_pow : 4 * (M_long : ℝ) ≤ (4 * (X : ℝ)) ^ 3 := by
            have hm_r : 4 * (M_long : ℝ) ≤ 48 * (X : ℝ) := by
              have : 4 * M_long ≤ 48 * X := by nlinarith [h2_le, h2R_le]
              exact_mod_cast this
            have hX16_r : (16 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hX16
            nlinarith only [hm_r, hX16_r]
          have hl := Real.log_le_log (by positivity) h4M_pow
          rw [Real.log_pow] at hl
          dsimp only [L₀]; push_cast at hl; linarith
        calc _ ≤ C_sp1 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (2 * (X : ℝ) ^ (-2 : ℝ)) := by
              refine hb1.trans ?_
              have hm1 : C_sp1 * Real.log (4 * (M_long : ℝ)) * (M_long : ℝ) ^ (-2 * σ) ≤
                  C_sp1 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4M_le hCsp1_pos.le)
                  (by positivity)
              exact mul_le_mul hm1 hdecay_terms (by positivity) (by positivity)
          _ ≤ 2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
              have h1 : C_sp1 ≤ C_sp := by dsimp only [C_sp]; linarith
              have h2 : 0 ≤ 2 * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ) := by
                positivity
              nlinarith only [h1, h2]
    -- Multiply `q_long` by trivial `L¹` bounds on `Finset.univ.erase q_long` and add Mellin tail:
    have hcard_u : Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤ 2 * K := by
      rw [RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]; omega
    have hprod_M_rpow :
        (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) ≤
        ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
      have hprod_eq :
          (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
          (tupLower t : ℝ) ^ (-2 * σ) := by
        dsimp only [tupLower]
        rw [Nat.cast_prod]
        symm
        induction (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)))
            using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
      rw [hprod_eq]
      have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
      have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
      have hlo_r : (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ (tupLower t : ℝ) := by
        rw [div_le_iff₀ h4_pos]
        have : (X : ℝ) ≤ ((4 ^ (2 * K) * tupLower t : ℕ) : ℝ) := Nat.cast_le.mpr hact_lo.le
        push_cast at this; linarith
      calc (tupLower t : ℝ) ^ (-2 * σ)
          ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hX_pos h4_pos) hlo_r (by linarith)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
            rw [Real.div_rpow hX_pos.le h4_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
        _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith))
              (Real.rpow_nonneg hX_pos.le _)
        _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
    have hcore_prod :
        ‖∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
          ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
            ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
              (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-2 - 2 * σ) := by
      rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q_long)]
      have her_le :
          (∏ q ∈ Finset.univ.erase q_long,
            ‖∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖) ≤
          (4 * L₀) ^ (Finset.univ.erase q_long).card *
            ∏ q ∈ Finset.univ.erase q_long, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ) := by
        calc _ ≤ ∏ q ∈ Finset.univ.erase q_long,
                (4 * L₀ * ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ =>
                trivial_factor_dirSum_le_hb (htup_fac_props t q).1 (by linarith)
                  (htup_fac_props t q).2.2.2 hσ0.le τ
          _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard_er : 1 + (Finset.univ.erase q_long).card =
          Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) := by
        rw [add_comm, Finset.card_erase_add_one (Finset.mem_univ q_long), Finset.card_univ]
      have h4L_le :
          (4 * L₀) * (4 * L₀) ^ (Finset.univ.erase q_long).card ≤ (4 * L₀) ^ (2 * K) := by
        rw [← pow_succ', hcard_er]
        exact pow_le_pow_right₀ (by linarith) hcard_u
      have hM_comb :
          (M_long : ℝ) ^ (-2 * σ) *
            (∏ q ∈ Finset.univ.erase q_long, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
          ∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ) :=
        Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q_long)
      calc _ ≤ (2 * C_sp * (4 * L₀) * (M_long : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ)) *
              ((4 * L₀) ^ (Finset.univ.erase q_long).card *
                ∏ q ∈ Finset.univ.erase q_long,
                  ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) :=
            mul_le_mul hsp_q her_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = 2 * C_sp * ((4 * L₀) * (4 * L₀) ^ (Finset.univ.erase q_long).card) *
              ((M_long : ℝ) ^ (-2 * σ) *
                ∏ q ∈ Finset.univ.erase q_long,
                  ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
              (X : ℝ) ^ (-2 : ℝ) := by ring
        _ ≤ 2 * C_sp * (4 * L₀) ^ (2 * K) *
              (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) ^ (-2 : ℝ) := by
            rw [hM_comb]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h4L_le (by dsimp only [C_sp]; positivity))
                hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity)
                (by dsimp only [C_sp]; positivity))
              (Real.rpow_nonneg hX_pos.le _)
        _ = 2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (-2 : ℝ)) := by ring
        _ = 2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              (X : ℝ) ^ (-2 - 2 * σ) := by
            rw [← Real.rpow_add hX_pos]; try (congr 2; ring)
    have htail_le :
        C_tail * (4 * L₀) ^ (Finset.univ : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ))).card *
          (∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
          (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
        C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ) := by
      rw [Finset.card_univ]
      have h4L_u : (4 * L₀) ^ Fintype.card (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) ≤
          (4 * L₀) ^ (2 * K) := pow_le_pow_right₀ (by linarith) hcard_u
      have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ ((X : ℝ) ^ δ) ^ A_sp := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ δ), ← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
      calc _ ≤ C_tail * (4 * L₀) ^ (2 * K) *
              (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) / (X : ℝ) ^ (2 : ℝ) := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hX_pos _) hTP_pow
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h4L_u hCtail_pos.le)
                hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
              hX_pos.le
        _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (1 : ℝ) * ((X : ℝ) ^ (2 : ℝ))⁻¹) := by
            rw [Real.rpow_one, div_eq_mul_inv]; ring
        _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ) := by
            rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            congr 2; ring
    refine hmel_bd.trans ?_
    have hcore_X :
        C_mel * (X : ℝ) * (2 * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-2 - 2 * σ)) =
        2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
      have : (X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ) = (X : ℝ) ^ (-1 - 2 * σ) := by
        calc (X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ)
            = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 - 2 * σ) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ (1 + (-2 - 2 * σ)) := (Real.rpow_add hX_pos _ _).symm
          _ = (X : ℝ) ^ (-1 - 2 * σ) := by congr 1; ring
      calc _ = 2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) * (X : ℝ) ^ (-2 - 2 * σ)) := by ring
        _ = _ := by rw [this]
    have hm_core :
        C_mel * (X : ℝ) *
          ‖∏ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
            ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        2 * C_mel * C_sp * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
          (X : ℝ) ^ (-1 - 2 * σ) := by
      rw [← hcore_X]
      exact mul_le_mul_of_nonneg_left hcore_prod (by positivity)
    linarith
  -- Sum over `SubTups` dominates `(K₀ / 4) X^{1 - 2σ - α}` on `S_high`:
  set N_cap : ℝ := (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) + 1
  have hNcap_pos : 0 < N_cap := by dsimp only [N_cap]; positivity
  have hSub_card_le : (SubTups.card : ℝ) ≤ N_cap := by
    have h1 : (SubTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ SubTups)
    dsimp only [N_cap]; linarith [h1, hNtup_le]
  have hOver_sum_le : ∀ ω ∈ S_high,
      ‖∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖ ≤
        (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
    intro ω hω
    have hOver_card : (OverTups.card : ℝ) ≤ N_cap := by
      have h1 : (OverTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ OverTups)
      dsimp only [N_cap]; linarith [h1, hNtup_le]
    refine (norm_sum_le _ _).trans ?_
    calc (∑ t ∈ OverTups, ‖((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖)
        ≤ ∑ _t ∈ OverTups,
            ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
              (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hsign_le t) (hover_single_le t ht ω hω) (norm_nonneg _) (by positivity)
      _ = (OverTups.card : ℝ) *
            ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
              (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N_cap * ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
            (4 * L₀) ^ (2 * K) * (X : ℝ) ^ (-1 - 2 * σ))) :=
          mul_le_mul_of_nonneg_right hOver_card (by dsimp only [C_sp]; positivity)
      _ ≤ (C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α))) *
            (X : ℝ) ^ (1 - 2 * σ - α) := by
          have hNcap_le :
              N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
            dsimp only [N_cap]
            rw [mul_pow, add_mul, one_mul]
            have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
              one_le_pow₀ (by linarith [hlog4X_ge2])
            linarith
          have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
            dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
          have hlog_4K2 :
              (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
                (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
            rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
            exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
          have hX_split :
              (X : ℝ) ^ (-1 - 2 * σ) = (X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
            congr 1; ring
          rw [h4L_eq, hX_split]
          have hc_le : 2 * C_mel * C_sp + C_tail ≤ 2 * C_mel * C_sp + C_tail + 1 := by linarith
          calc N_cap * ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α))))
              ≤ (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                  ((2 ^ K : ℝ) * ((2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                    ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                    ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)))) := by
                refine mul_le_mul hNcap_le ?_ (by dsimp only [C_sp]; positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hc_le (by positivity))
                      (by positivity))
                    (by positivity))
                  (by positivity)
            _ = C_abs_over *
                  (((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                    (X : ℝ) ^ (2 - α)) *
                  (X : ℝ) ^ (1 - 2 * σ - α) := by dsimp only [C_abs_over]; ring
            _ ≤ (C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α))) *
                  (X : ℝ) ^ (1 - 2 * σ - α) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hlog_4K2 (Real.rpow_nonneg hX_pos.le _))
                  (by dsimp only [C_abs_over, C_sp]; positivity)
      _ ≤ (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) :=
          mul_le_mul_of_nonneg_right (by linarith [hXover]) (Real.rpow_nonneg hX_pos.le _)
  -- Pigeonhole `S_high` across `t ∈ SubTups` and apply `card_subbandwidth_tuple_levelSet_le_hb`:
  set V_mode : ℝ := K₀ / (4 * (2 ^ K : ℝ) * N_cap)
  let W_sub : SmoothedHBTuple K Z R → Finset ℝ := fun t =>
    S_high.filter (fun ω => V_mode * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖tupMode t ω‖)
  have hShigh_cov : S_high ⊆ SubTups.biUnion W_sub := by
    intro ω hω
    have hD_ge := hShigh_D_ge ω hω
    rw [hD_decomp ω] at hD_ge
    -- Split `Finset.univ` into `ActiveTups` and `ActiveTupsᶜ`, then `ActiveTups` into `OverTups ∪ SubTups`:
    have huniv_eq :
        (∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) =
          (∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) +
            (∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) := by
      have h1 :
          (∑ t : SmoothedHBTuple K Z R, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω) =
            ∑ t ∈ ActiveTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht_not => ?_
        rw [hinactive_zero t ht_not ω, mul_zero]
      rw [h1]
      have hdisj : Disjoint OverTups SubTups := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨_, q, hq⟩ := Finset.mem_filter.mp ht1
        have hle := (Finset.mem_filter.mp ht2).2 q
        linarith
      have hun : OverTups ∪ SubTups = ActiveTups := by
        ext t
        simp only [OverTups, SubTups, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · intro ha
          by_cases hex :
              ∃ q : RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ),
                (X : ℝ) ^ (θ + 2 * δ) < ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)
          · exact Or.inl ⟨ha, hex⟩
          · push Not at hex; exact Or.inr ⟨ha, hex⟩
      rw [← Finset.sum_union hdisj, hun]
    rw [huniv_eq] at hD_ge
    have htri := norm_add_le
      (∑ t ∈ OverTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω)
      (∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω)
    have hover_bd := hOver_sum_le ω hω
    have hsub_ge :
        (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖ := by
      have h1 : (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          ‖∑ t ∈ SubTups, ((smoothedHBTupleSign t : ℝ) : ℂ) * tupMode t ω‖ := by linarith
      refine h1.trans ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hsign_le t) (norm_nonneg _)
    by_contra hnot_bi
    rw [Finset.mem_biUnion, not_exists] at hnot_bi
    have hall_lt : ∀ t ∈ SubTups, ‖tupMode t ω‖ < V_mode * (X : ℝ) ^ (1 - 2 * σ - α) := by
      intro t ht
      have hnot_t := hnot_bi t
      by_contra hge
      exact hnot_t ⟨ht, Finset.mem_filter.mpr ⟨hω, not_lt.mp hge⟩⟩
    have hsum_le :
        (∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖) < (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      rcases SubTups.eq_empty_or_nonempty with hse | hs_ne
      · rw [hse, Finset.sum_empty]; positivity
      · calc (∑ t ∈ SubTups, (2 ^ K : ℝ) * ‖tupMode t ω‖)
            < ∑ _t ∈ SubTups, ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) :=
              Finset.sum_lt_sum_of_nonempty hs_ne fun t ht =>
                mul_lt_mul_of_pos_left (hall_lt t ht) (by positivity)
          _ = (SubTups.card : ℝ) * ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N_cap * ((2 ^ K : ℝ) * (V_mode * (X : ℝ) ^ (1 - 2 * σ - α))) :=
              mul_le_mul_of_nonneg_right hSub_card_le (by dsimp only [V_mode]; positivity)
          _ = (K₀ / 4) * (X : ℝ) ^ (1 - 2 * σ - α) := by
              dsimp only [V_mode]
              have h2K_ne : (2 ^ K : ℝ) ≠ 0 := by positivity
              field_simp [h2K_ne, hNcap_pos.ne']
    linarith
  -- Bound `(W_sub t).card` for each `t ∈ SubTups`:
  have hWsub_card_le : ∀ t ∈ SubTups,
      ((W_sub t).card : ℝ) ≤
        C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
          (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
    intro t ht_sub
    obtain ⟨ht_act, hsub_scales⟩ := Finset.mem_filter.mp ht_sub
    obtain ⟨_, hact_lo, hact_hi⟩ := Finset.mem_filter.mp ht_act
    let U_t : Finset (RHTower.Sieve.HeathBrownBoxFactorIndex K (t.1 : ℕ)) := Finset.univ
    have hUt_card : U_t.card ≤ 2 * K := by
      dsimp only [U_t]; rw [Finset.card_univ, RHTower.Sieve.card_heathBrownBoxFactorIndex t.1.isLt]
      omega
    have hmel_all : ∀ ω : ℝ,
        ∃ η_ω ∈ Set.Icc (-((X : ℝ) ^ δ)) ((X : ℝ) ^ δ),
          ‖tupMode t ω‖ ≤
            C_mel * (X : ℝ) *
              ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
                ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                  (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((ω - η_ω : ℝ) : ℂ) * Complex.I)‖ +
            C_tail * (4 * L₀) ^ U_t.card *
              (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
              (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp :=
      fun ω => hmellin_tr U_t (fun q => 2 ^ smoothedHBTupleExp t q) (smoothedHBTupleFactor t)
        (fun q _ => (htup_fac_props t q).1)
        (fun q _ => (htup_fac_props t q).2.1)
        (fun q _ => (htup_fac_props t q).2.2.1)
        (by linarith) (fun q _ => (htup_fac_props t q).2.2.2)
        hσ0.le hX1 (by linarith [hXδ3]) ω
    let η_fn : ℝ → ℝ := fun ω => (hmel_all ω).choose
    have hη_bd : ∀ ω ∈ W_sub t, |η_fn ω| ≤ (X : ℝ) ^ δ := fun ω _ =>
      abs_le.mpr (hmel_all ω).choose_spec.1
    set V_th : ℝ := min 1 (V_mode / (2 * C_mel))
    have hVth_pos : 0 < V_th := by dsimp only [V_th, V_mode]; positivity
    have hVth_le1 : V_th ≤ 1 := min_le_left _ _
    have hM_prod_lo :
        (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) ≤ ∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hr : (X : ℝ) ≤ ((4 ^ (2 * K) * tupLower t : ℕ) : ℝ) := Nat.cast_le.mpr hact_lo.le
      dsimp only [tupLower, U_t] at hr ⊢
      push_cast at hr; linarith
    have hM_prod_sl :
        (X : ℝ) ^ (1 - δ_sl) ≤ ∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ (1 - δ_sl) ≤ (X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc (X : ℝ) ^ (1 - δ_sl) * ((4 ^ (2 * K) : ℕ) : ℝ)
            ≤ (X : ℝ) ^ (1 - δ_sl) * (X : ℝ) ^ δ_sl :=
              mul_le_mul_of_nonneg_left hXsl_4K (Real.rpow_nonneg hX_pos.le _)
          _ = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, show 1 - δ_sl + δ_sl = 1 by ring, Real.rpow_one]
      exact h1.trans hM_prod_lo
    have hM_prod_hi :
        (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ≤ 3 * (X : ℝ) := by
      have hr : (tupLower t : ℝ) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hact_hi.le
      dsimp only [tupLower, U_t] at hr ⊢
      push_cast at hr; exact hr
    -- Tail of `hmel_all` is `≤ (V_mode / 2) X^{1 - 2σ - α}`:
    have htail_half :
        C_tail * (4 * L₀) ^ U_t.card *
          (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
          (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
        (V_mode / 2) * (X : ℝ) ^ (1 - 2 * σ - α) := by
      have h4L_u : (4 * L₀) ^ U_t.card ≤ (4 * L₀) ^ (2 * K) :=
        pow_le_pow_right₀ (by linarith) hUt_card
      have hprod_M_rpow :
          (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) ≤
            ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by
        have hpeq :
            (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) =
              (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ^ (-2 * σ) := by
          symm
          induction U_t using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha,
                Real.mul_rpow (Nat.cast_nonneg _)
                  (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _), ih]
        rw [hpeq]
        have h4_pos : (0 : ℝ) < ((4 ^ (2 * K) : ℕ) : ℝ) := by positivity
        have h4_ge1 : (1 : ℝ) ≤ ((4 ^ (2 * K) : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.one_le_pow _ 4 (by norm_num))
        calc (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ)) ^ (-2 * σ)
            ≤ ((X : ℝ) / ((4 ^ (2 * K) : ℕ) : ℝ)) ^ (-2 * σ) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hX_pos h4_pos) hM_prod_lo (by linarith)
          _ = ((4 ^ (2 * K) : ℕ) : ℝ) ^ (2 * σ) * (X : ℝ) ^ (-2 * σ) := by
              rw [Real.div_rpow hX_pos.le h4_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg h4_pos.le, neg_neg, mul_comm]
          _ ≤ ((4 ^ (2 * K) : ℕ) : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-2 * σ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le h4_ge1 (by linarith))
                (Real.rpow_nonneg hX_pos.le _)
          _ = ((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ) := by rw [Real.rpow_one]
      have hTP_pow : (X : ℝ) ^ (2 : ℝ) ≤ ((X : ℝ) ^ δ) ^ A_sp := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ δ), ← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_gt1.le hδ_Asp_ge2
      have h1 :
          C_tail * (4 * L₀) ^ U_t.card *
            (∏ q ∈ U_t, ((2 ^ smoothedHBTupleExp t q : ℕ) : ℝ) ^ (-2 * σ)) *
            (X : ℝ) / ((X : ℝ) ^ δ) ^ A_sp ≤
          C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
            ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)) := by
        calc _ ≤ C_tail * (4 * L₀) ^ (2 * K) *
                (((4 ^ (2 * K) : ℕ) : ℝ) * (X : ℝ) ^ (-2 * σ)) * (X : ℝ) / (X : ℝ) ^ (2 : ℝ) := by
              refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hX_pos _) hTP_pow
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left h4L_u hCtail_pos.le)
                  hprod_M_rpow (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
                hX_pos.le
          _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) ^ (-2 * σ) * (X : ℝ) ^ (1 : ℝ) * ((X : ℝ) ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_one, div_eq_mul_inv]; ring
          _ = C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
                ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_neg hX_pos.le,
                ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              congr 2; ring
      refine h1.trans ?_
      rw [show V_mode / 2 = K₀ / (8 * (2 ^ K : ℝ) * N_cap) by dsimp only [V_mode]; ring]
      have hNcap_le :
          N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [N_cap]; rw [mul_pow, add_mul, one_mul]
        have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          one_le_pow₀ (by linarith [hlog4X_ge2])
        linarith
      have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
      have hlog_4K2 :
          (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
            (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
        rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
        exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
      have hcoef_le :
          (2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) /
            (X : ℝ) ^ (2 - α) ≤ K₀ / 8 := by
        refine (le_trans ?_ hXover)
        rw [h4L_eq]
        have hc : C_tail ≤ 2 * C_mel * C_sp + C_tail + 1 := by dsimp only [C_sp]; linarith
        calc (2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) / (X : ℝ) ^ (2 - α)
            ≤ (2 ^ K : ℝ) *
                (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) *
                (2 * C_mel * C_sp + C_tail + 1) * ((4 ^ (2 * K) : ℕ) : ℝ) *
                ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                (X : ℝ) ^ (2 - α) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hX_pos.le _)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hNcap_le (by positivity))
                    hc hCtail_pos.le (by positivity))
                  (by positivity))
                (by positivity)
          _ = C_abs_over *
                (((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) /
                  (X : ℝ) ^ (2 - α)) := by dsimp only [C_abs_over]; ring
          _ ≤ C_abs_over * ((Real.log (4 * (X : ℝ))) ^ (4 * K + 2) / (X : ℝ) ^ (2 - α)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hlog_4K2 (Real.rpow_nonneg hX_pos.le _))
                (by dsimp only [C_abs_over, C_sp]; positivity)
      have hdiv_coef :
          C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α) ≤
            K₀ / (8 * (2 ^ K : ℝ) * N_cap) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : (C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α)) *
            (8 * (2 ^ K : ℝ) * N_cap) =
            8 * ((2 ^ K : ℝ) * N_cap * C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) /
              (X : ℝ) ^ (2 - α)) := by ring
        linarith [hcoef_le, h1']
      calc C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) *
              ((X : ℝ) ^ (1 - 2 * σ - α) / (X : ℝ) ^ (2 - α))
          = (C_tail * ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) / (X : ℝ) ^ (2 - α)) *
              (X : ℝ) ^ (1 - 2 * σ - α) := by ring
        _ ≤ (K₀ / (8 * (2 ^ K : ℝ) * N_cap)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hdiv_coef (Real.rpow_nonneg hX_pos.le _)
    have hV_ratio :
        (X : ℝ) ^ (-(δ * α / 4)) ≤ V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) := by
      have h4L_eq : (4 * L₀) ^ (2 * K) = (12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [L₀]; rw [show 4 * (3 * Real.log (4 * (X : ℝ))) = 12 * Real.log (4 * (X : ℝ)) by ring, mul_pow]
      have hNcap_le :
          N_cap ≤ ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by
        dsimp only [N_cap]; rw [mul_pow, add_mul, one_mul]
        have : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (2 * K) :=
          one_le_pow₀ (by linarith [hlog4X_ge2])
        linarith
      have hVth_ge : (1 / (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2))) ≤
          V_th / (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) := by
        have hden_pos : 0 < ((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K) := by positivity
        rw [div_le_div_iff₀ (by dsimp only [C_vratio]; positivity) hden_pos, one_mul]
        have hlog_4K2 :
            (Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤
              (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) := by
          rw [← pow_add, show 2 * K + 2 * K = 4 * K by omega]
          exact pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
        have hlog_ge1 : (1 : ℝ) ≤ (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) :=
          one_le_pow₀ (by linarith [hlog4X_ge2])
        dsimp only [V_th]
        by_cases hmin1 : (1 : ℝ) ≤ V_mode / (2 * C_mel)
        · rw [min_eq_left hmin1, mul_one, h4L_eq]
          have hlog_2K_le : (Real.log (4 * (X : ℝ))) ^ (2 * K) ≤ (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) :=
            pow_le_pow_right₀ (by linarith [hlog4X_ge2]) (by omega)
          have h1_le_cv : ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) ≤ C_vratio := by
            dsimp only [C_vratio]
            have : 0 ≤ (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) := by positivity
            linarith
          calc ((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))
              = (((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)) * (Real.log (4 * (X : ℝ))) ^ (2 * K) := by ring
            _ ≤ C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2) :=
                mul_le_mul h1_le_cv hlog_2K_le (by positivity) (by dsimp only [C_vratio]; positivity)
        · rw [min_eq_right (le_of_not_ge hmin1)]
          have hinv_eq :
              (((4 ^ (2 * K) : ℕ) : ℝ) * (4 * L₀) ^ (2 * K)) ≤
                (V_mode / (2 * C_mel)) * (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2)) := by
            dsimp only [V_mode]
            rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            rw [h4L_eq]
            calc (((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) *
                    (4 * (2 ^ K : ℝ) * N_cap * (2 * C_mel))
                ≤ (((4 ^ (2 * K) : ℕ) : ℝ) * ((12 : ℝ) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) *
                    (4 * (2 ^ K : ℝ) * (((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) *
                      (Real.log (4 * (X : ℝ))) ^ (2 * K)) * (2 * C_mel)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hNcap_le (by positivity))
                      (by positivity))
                    (by positivity)
              _ = K₀ * ((8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                    ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)) *
                    ((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K)) := by
                  field_simp [hK₀.ne'] <;> ring
              _ ≤ K₀ * (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2)) := by
                  have hc : (8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                      ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) ≤ C_vratio := by
                    dsimp only [C_vratio]
                    have : 0 ≤ ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K) := by positivity
                    linarith
                  calc _ = K₀ * (((8 * (2 ^ K : ℝ) * ((K : ℝ) * (4 : ℝ) ^ (2 * K) + 1) * C_mel / K₀) *
                            ((4 ^ (2 * K) : ℕ) : ℝ) * (12 : ℝ) ^ (2 * K)) *
                            ((Real.log (4 * (X : ℝ))) ^ (2 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K))) := by
                          ring
                    _ ≤ K₀ * (C_vratio * (Real.log (4 * (X : ℝ))) ^ (4 * K + 2)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul hc hlog_4K2 (by positivity) (by dsimp only [C_vratio]; positivity))
                          hK₀.le
          exact hinv_eq
      refine le_trans ?_ hVth_ge
      rw [Real.rpow_neg hX_pos.le, one_div]
      refine inv_anti₀ (by dsimp only [C_vratio]; positivity) ?_
      have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos (δ * α / 4))).mp
        (by simpa only [mul_div_assoc] using hXvrat)
      linarith
    have hWsub_large : ∀ x ∈ W_sub t,
        V_th * (X : ℝ) ^ (1 - 2 * σ - α) ≤
          (X : ℝ) *
            ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
              ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖ := by
      intro x hx
      have hx_ge : V_mode * (X : ℝ) ^ (1 - 2 * σ - α) ≤ ‖tupMode t x‖ :=
        (Finset.mem_filter.mp hx).2
      have hm_spec := (hmel_all x).choose_spec.2
      change ‖tupMode t x‖ ≤ C_mel * ((X : ℝ) * _) + _ at hm_spec
      have hcore_ge :
          (V_mode / 2) * (X : ℝ) ^ (1 - 2 * σ - α) ≤
            C_mel * ((X : ℝ) *
              ‖∏ q ∈ U_t, ∑ d ∈ Finset.Icc (2 ^ smoothedHBTupleExp t q) (4 * 2 ^ smoothedHBTupleExp t q),
                ((smoothedHBTupleFactor t q d : ℝ) : ℂ) *
                  (d : ℂ) ^ (-((1 + 2 * σ : ℝ) : ℂ) + ((x - η_fn x : ℝ) : ℂ) * Complex.I)‖) := by
        linarith [hx_ge, hm_spec, htail_half]
      have hv_le : V_th ≤ V_mode / (2 * C_mel) := min_le_right _ _
      calc V_th * (X : ℝ) ^ (1 - 2 * σ - α)
          ≤ (V_mode / (2 * C_mel)) * (X : ℝ) ^ (1 - 2 * σ - α) :=
            mul_le_mul_of_nonneg_right hv_le (Real.rpow_nonneg hX_pos.le _)
        _ ≤ _ := by
            rw [div_mul_eq_div_div, div_le_iff₀ hCmel_pos]
            linarith [hcore_ge]
    exact hcard_tup U_t (fun q => 2 ^ smoothedHBTupleExp t q) (smoothedHBTupleFactor t)
      hUt_card
      (fun q _ => (htup_fac_props t q).1)
      (fun q _ => (htup_fac_props t q).2.1)
      (fun q _ => (htup_fac_props t q).2.2.1)
      hX16
      (fun q _ => (hsub_scales q).trans
        (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith [hδ_le_sl8, hδsl_pos])))
      hM_prod_lo hM_prod_sl hM_prod_hi
      hL₀1 (fun q _ => (htup_fac_props t q).2.2.2)
      (W_sub t) η_fn hVth_pos hVth_le1 hV_ratio
      (fun x hx => hband x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      (fun x hx y hy =>
        hsep x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
      hη_bd hWsub_large
  -- Sum `(W_sub t).card` over `SubTups` and combine with `S_low`:
  have hShigh_card :
      (S_high.card : ℝ) ≤
        C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (8 * K + 4) *
          (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
    have hbi_nat : S_high.card ≤ ∑ t ∈ SubTups, (W_sub t).card :=
      (Finset.card_le_card hShigh_cov).trans Finset.card_biUnion_le
    have hbi_r : (S_high.card : ℝ) ≤ ∑ t ∈ SubTups, ((W_sub t).card : ℝ) := by
      exact_mod_cast hbi_nat
    have hSub_le_Ntup : (SubTups.card : ℝ) ≤ (K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K) := by
      have h1 : (SubTups.card : ℝ) ≤ ((Fintype.card (SmoothedHBTuple K Z R) : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ SubTups)
      exact h1.trans hNtup_le
    calc (S_high.card : ℝ)
        ≤ ∑ t ∈ SubTups, ((W_sub t).card : ℝ) := hbi_r
      _ ≤ ∑ _t ∈ SubTups,
            (C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
              (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap)) :=
          Finset.sum_le_sum hWsub_card_le
      _ = (SubTups.card : ℝ) *
            (C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
              (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * (4 * Real.log (4 * (X : ℝ))) ^ (2 * K)) *
            (C_tup * L₀ ^ (4 * K) * (Real.log (4 * (X : ℝ))) ^ (2 * K + 4) *
              (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap)) :=
          mul_le_mul_of_nonneg_right hSub_le_Ntup (by positivity)
      _ = C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (8 * K + 4) *
            (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap) := by
          dsimp only [C_maj_hi, L₀]
          rw [mul_pow, mul_pow, ← pow_add, ← pow_add,
            show 2 * K + 4 * K + (2 * K + 4) = 8 * K + 4 by omega]
          ring
  have hdiv_hi :
      (C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (8 * K + 4) *
        (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap)) /
        (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) =
      C_maj_hi * ((Real.log (4 * (X : ℝ))) ^ (8 * K + 4) / (X : ℝ) ^ ((3 / 16 : ℝ) * η_gap)) := by
    rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]
    have hexp : (θ - (11 / 16 : ℝ) * η_gap) + -(θ - (1 / 2 : ℝ) * η_gap) = -((3 / 16 : ℝ) * η_gap) := by
      ring
    rw [hexp, Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, mul_div_assoc]
  calc ((S X).card : ℝ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap)
      ≤ ((S_low.card : ℝ) + (S_high.card : ℝ)) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) :=
        div_le_div_of_nonneg_right hcard_split (Real.rpow_pos_of_pos hX_pos _).le
    _ = (S_low.card : ℝ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) +
          (S_high.card : ℝ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) := add_div _ _ _
    _ ≤ (8 * (X : ℝ) ^ δ) / (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) +
          (C_maj_hi * (Real.log (4 * (X : ℝ))) ^ (8 * K + 4) *
            (X : ℝ) ^ (θ - (11 / 16 : ℝ) * η_gap)) /
            (X : ℝ) ^ (θ - (1 / 2 : ℝ) * η_gap) :=
        add_le_add
          (div_le_div_of_nonneg_right hSlow_card (Real.rpow_pos_of_pos hX_pos _).le)
          (div_le_div_of_nonneg_right hShigh_card (Real.rpow_pos_of_pos hX_pos _).le)
    _ = _ := by rw [hdiv_hi]

/-- **Unconditional (`ζ`-free) sub-wavepacket sparse resonance breaking the `c_K X^α` bilinear
wavepacket barrier of `exists_smoothedBox2_largeValues_wavepacket_barrier`:**
across every `0 < σ < 1 / 2`, `0 < α < 1 / 2`, `0 < θ ≤ 1` with
`θ < α + (1 / 2) * hbDominanceGap α α` (which strictly contains the super-`α` band
`α < θ < min 1 (α + (1 / 2) η_HB(α, α))` where coefficient-blind `L¹`/`L²` bilinear wavepackets
force `|W_X| ≥ c_K X^α`), any `1`-separated large-value set `S(X) ⊆ [-X^θ, X^θ]` of
`smoothedDyadicVonMangoldtMode - smoothedDyadicSmoothMode` at threshold `K₀ X^{1 - 2σ - α}`
satisfies `(S(X).card : ℝ) / X^α → 0` as `X → ∞`. -/
theorem tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_sub_wavepacket
    {σ α θ K₀ : ℝ} (hσ0 : 0 < σ) (hσ12 : σ < 1 / 2)
    (hα0 : 0 < α) (hα12 : α < 1 / 2)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθ_sub : θ < α + (1 / 2 : ℝ) * hbDominanceGap α α)
    (hK₀ : 0 < K₀)
    (S : ℕ → Finset ℝ)
    (hS_band : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X, ω ∈ Set.Icc (-((X : ℝ) ^ θ)) ((X : ℝ) ^ θ))
    (hS_sep : ∀ᶠ X : ℕ in atTop, ∀ x ∈ S X, ∀ y ∈ S X, x ≠ y → 1 ≤ |x - y|)
    (hS_large : ∀ᶠ X : ℕ in atTop, ∀ ω ∈ S X,
      K₀ * (X : ℝ) ^ (1 - 2 * σ - α) ≤
        ‖smoothedDyadicVonMangoldtMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X -
          smoothedDyadicSmoothMode (((2 * σ : ℝ) : ℂ) - (ω : ℂ) * Complex.I) X‖) :
    Tendsto (fun X : ℕ => ((S X).card : ℝ) / (X : ℝ) ^ α) atTop (𝓝 0) := by
  obtain ⟨hstrong, hweak⟩ :=
    tendsto_zero_smoothedDyadic_largeValues_all_positive_bandwidth
      hσ0 hσ12 hα0 hα12 hθ0 hθ1 hK₀ S hS_band hS_sep hS_large
  rcases le_or_gt θ α with hθ_le_α | hα_lt_θ
  · refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hweak
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos hX_pos _)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 hθ_le_α)
  · have hexp_le : θ - (1 / 2 : ℝ) * hbDominanceGap α θ ≤ α := by
      have hmono : hbDominanceGap α α ≤ hbDominanceGap α θ := by
        unfold hbDominanceGap
        have h1m2α : 0 < 1 - 2 * α := by linarith
        have hmin_nn : 0 ≤ min ((1 - 2 * α) / (1 + 2 * α)) ((1 - 2 * α) ^ 2) :=
          le_min (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hmin_nn
      linarith
    refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ hstrong
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos hX_pos _)
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le)

#print axioms dyadicPartitionWindow_telescoping_and_scaling
#print axioms allOrder_stationaryPhase_smoothDyadicFactor_le
#print axioms subbandwidth_simplex_binPacking_dominance
#print axioms tendsto_zero_smoothedDyadic_largeValues_all_positive_bandwidth
#print axioms tendsto_zero_smoothedDyadic_largeValues_div_rpow_alpha_sub_wavepacket

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan
