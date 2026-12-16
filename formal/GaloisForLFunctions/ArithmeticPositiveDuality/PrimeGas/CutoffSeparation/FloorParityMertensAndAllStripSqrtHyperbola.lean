import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.IntrinsicEulerEtaMobiusAndFloorQuotientPhaseTransition
import GaloisForLFunctions.RHTower.ChebyshevErrorExponentLaw
import GaloisForLFunctions.RHTower.CentralReciprocalMoments
import GaloisForLFunctions.RHTower.ZetaXiZeroCorrespondence

/-!
# Floor-Parity Mertens Identity, Parity-Corrected Square-Root Hyperbola Continuation Across `Re z > 0`, and the Left-Strip Bounded-vs.-`∞` Dichotomy

This module extracts the exact order-`1` Euler–Knopp boundary oscillation of
`alternatingHighDivisorTail D X z` and extends symmetric square-root (`D = ⌊√X⌋`) floor-quotient
Möbius asymptotics across the entire right half-plane `Re z > 0`:

1. **Exact floor-parity Mertens identity (`floorParityMoebiusSum`, `floorParityMoebiusSum_full_eq`,
   `floorParityMoebiusSum_eq_mertens_sub_quotients`)**:
   - For every `X ≥ 2`, `∑_{1 ≤ d ≤ X} μ(d) (-1)^{⌊X / d⌋} = (∑_{1 ≤ d ≤ X} μ(d)) + 2 = M(X) + 2`,
     and splitting at `D ≤ X` expresses `floorParityMoebiusSum D X` in terms of `M(X) + 2` minus
     constant-quotient Möbius blocks on `1 ≤ q ≤ ⌊X / (D + 1)⌋`.

2. **Order-`1` boundary-taper expansion and all-right-half-plane square-root hyperbola master bound
   (`parityCorrectedHighDivisorTail`, `norm_eulerEtaBoundaryTaper_one_sub_floorParity_le`,
   `norm_parityCorrectedHighDivisorTail_sub_mollifierDefect_le`,
   `norm_parityCorrectedHighDivisorTail_sqrt_sub_le`)**:
   - Subtracting `(1 / 2) · floorParityMoebiusSum D X · X^{-z}` from `alternatingHighDivisorTail D X z`
     cancels the `O(X^{1/2 - Re z})` boundary jump at `D = ⌊√X⌋` and yields across **all** `Re z > 0`
     (`z ≠ 1`, `X ≥ 2`):
     `‖parityCorrectedHighDivisorTail (Nat.sqrt X) X z - (1 - 2^{1 - z})(1 - Q_{⌊√X⌋, μ}(z) ζ(z))‖ ≤ ((3 / 4) ‖z‖ ‖z + 1‖ + (1 / 2) ‖z‖) X^{-Re z}`.

3. **All-strip critical-line and simultaneous quartet zero convergence at `D = ⌊√X⌋`
   (`tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero`,
   `simultaneous_quartet_parityCorrectedHighDivisorTail_of_zeta_eq_zero`)**:
   - At **every** strip zero `ζ(z) = 0` (`0 < Re z < 1`, including `Re z = 1 / 2` and
     `0 < Re z < 1 / 2`), `parityCorrectedHighDivisorTail (Nat.sqrt X) X z → 1 - 2^{1 - z} ≠ 0`,
     holding simultaneously across all four quartet points `{s, conj s, 1 - s, 1 - conj s}` at the
     single shared cutoff `D = ⌊√X⌋`.

4. **Unconditional left-strip unboundedness of `Q_{D, μ}(s)` and bounded-vs.-`∞` dichotomy
   (`not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_half`,
   `bddAbove_parityCorrectedHighDivisorTail_sq_iff_zeta_eq_zero`,
   `rh_iff_leftStrip_parityCorrectedHighDivisorTail_unbounded_sub_69993`)**:
   - For **every** `s ∈ ℂ` with `Re s < 1 / 2`, `sup_{D : ℕ} ‖dirichletSurgPoly D moebiusReal s‖ = +∞`.
   - Consequently, at every `s` with `0 < Re s < 1 / 2`,
     `BddAbove (Set.range (fun D : ℕ => ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖)) ↔ riemannZeta s = 0`,
     and `RiemannHypothesis` is unconditionally equivalent to unboundedness of
     `D ↦ ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖` at every `s` in
     `10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Set Metric MeasureTheory Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open scoped Topology ComplexConjugate BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Exact Floor-Parity Mertens Identity -/

/-- Pure arithmetic floor-parity Möbius sum `∑_{1 ≤ d ≤ D} μ(d) (-1)^{⌊X / d⌋}`. -/
def floorParityMoebiusSum (D X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, moebiusReal d * (-1 : ℝ) ^ (X / d)

/-- Real-valued Mertens partial sum `M(Y) = ∑_{1 ≤ d ≤ Y} μ(d)`. -/
def mertensRealSum (Y : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 Y, moebiusReal d

private lemma sum_moebiusReal_mul_floor_eq_one {Y : ℕ} (hY : 1 ≤ Y) :
    (∑ d ∈ Finset.Icc 1 Y, moebiusReal d * ((Y / d : ℕ) : ℝ)) = 1 := by
  have hexp :
      (∑ d ∈ Finset.Icc 1 Y, moebiusReal d * ((Y / d : ℕ) : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 Y).sigma (fun d => Finset.Icc 1 (Y / d)), moebiusReal p.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have hbij :
      (∑ p ∈ (Finset.Icc 1 Y).sigma (fun d => Finset.Icc 1 (Y / d)), moebiusReal p.1) =
        ∑ r ∈ (Finset.Icc 1 Y).sigma (fun n => n.divisors), moebiusReal r.2 := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun r => ⟨r.2, r.1 / r.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, q⟩ hp
      obtain ⟨hd, hq⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hq1, hqY⟩ := Finset.mem_Icc.mp hq
      have hdq_le : d * q ≤ Y := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hqY
      have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdq_pos, hdq_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right d q, Nat.ne_zero_of_lt hdq_pos⟩⟩
    · rintro ⟨n, d⟩ hr
      obtain ⟨hn, hd_div⟩ := Finset.mem_sigma.mp hr
      obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
      have hdY : d ≤ Y := (Nat.le_of_dvd hn1 hd_dvd).trans hnY
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdY⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd1, Nat.div_le_div_right hnY⟩⟩
    · rintro ⟨d, q⟩ hp
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hd1))
    · rintro ⟨n, d⟩ hr
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hr).2).1
      exact Sigma.ext (Nat.mul_div_cancel' hd_dvd) (heq_of_eq rfl)
    · rintro ⟨_, _⟩ _; rfl
  rw [hexp, hbij, Finset.sum_sigma]
  have h1_mem : 1 ∈ Finset.Icc 1 Y := Finset.mem_Icc.mpr ⟨le_rfl, hY⟩
  rw [Finset.sum_eq_single 1]
  · rw [Nat.divisors_one, Finset.sum_singleton]
    simp [moebiusReal]
  · intro n _ hne1
    unfold moebiusReal
    have hm_z : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply, if_neg hne1]
    have h : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
    rw [h, hm_z, Int.cast_zero]
  · intro hnot; exact absurd h1_mem hnot

private lemma neg_one_pow_nat_eq_floor (N : ℕ) :
    (-1 : ℝ) ^ N = 1 - 2 * (N : ℝ) + 4 * ((N / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · rw [Even.neg_one_pow ⟨k, by ring⟩, Nat.mul_div_right k two_pos]
    push_cast; ring
  · rw [pow_succ, Even.neg_one_pow ⟨k, by ring⟩,
      show (2 * k + 1) / 2 = k by omega]
    push_cast; ring

/-- **Exact full-range floor-parity Mertens identity:**
for every `X ≥ 2`, `∑_{1 ≤ d ≤ X} μ(d) (-1)^{⌊X / d⌋} = M(X) + 2`. -/
theorem floorParityMoebiusSum_full_eq {X : ℕ} (hX : 2 ≤ X) :
    floorParityMoebiusSum X X = mertensRealSum X + 2 := by
  unfold floorParityMoebiusSum mertensRealSum
  have hrew : ∀ d ∈ Finset.Icc 1 X,
      moebiusReal d * (-1 : ℝ) ^ (X / d) =
        moebiusReal d - 2 * (moebiusReal d * ((X / d : ℕ) : ℝ)) +
          4 * (moebiusReal d * (((X / 2) / d : ℕ) : ℝ)) := by
    intro d _
    rw [neg_one_pow_nat_eq_floor (X / d), Nat.div_div_eq_div_mul, mul_comm d 2,
      ← Nat.div_div_eq_div_mul]
    ring
  have htrim :
      (∑ d ∈ Finset.Icc 1 X, moebiusReal d * (((X / 2) / d : ℕ) : ℝ)) =
        ∑ d ∈ Finset.Icc 1 (X / 2), moebiusReal d * (((X / 2) / d : ℕ) : ℝ) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self X 2)) ?_).symm
    intro d hd hnot
    rw [Finset.mem_Icc] at hd hnot
    rw [Nat.div_eq_of_lt (by omega : X / 2 < d), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, htrim,
    sum_moebiusReal_mul_floor_eq_one (by omega),
    sum_moebiusReal_mul_floor_eq_one (by omega : 1 ≤ X / 2)]
  ring

/-- **Constant-quotient Mertens split of `floorParityMoebiusSum D X` (`2 ≤ X`, `D ≤ X`):**
`floorParityMoebiusSum D X` equals `M(X) + 2` minus the alternating constant-quotient Möbius blocks
over `1 ≤ q ≤ ⌊X / (D + 1)⌋`. -/
theorem floorParityMoebiusSum_eq_mertens_sub_quotients
    {D X : ℕ} (hX : 2 ≤ X) (hDX : D ≤ X) :
    floorParityMoebiusSum D X =
      mertensRealSum X + 2 -
        ∑ q ∈ Finset.Icc 1 (X / (D + 1)),
          (-1 : ℝ) ^ q *
            ∑ d ∈ Finset.Icc (max (D + 1) (X / (q + 1) + 1)) (X / q), moebiusReal d := by
  have hfull := floorParityMoebiusSum_full_eq hX
  unfold floorParityMoebiusSum at hfull ⊢
  have hunion : Finset.Icc 1 D ∪ Finset.Icc (D + 1) X = Finset.Icc 1 X := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) X) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have := (Finset.mem_Icc.mp hd1).2; have := (Finset.mem_Icc.mp hd2).1; omega
  rw [← hunion, Finset.sum_union hdisj] at hfull
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc (D + 1) X) (t := Finset.Icc 1 (X / (D + 1))) (g := fun d => X / d)
    (f := fun d => moebiusReal d * (-1 : ℝ) ^ (X / d))
    (fun d hd => by
      obtain ⟨hd_lo, hd_hi⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos hd_hi (by omega), Nat.div_le_div_left hd_lo (by omega)⟩)
  have hhigh :
      (∑ d ∈ Finset.Icc (D + 1) X, moebiusReal d * (-1 : ℝ) ^ (X / d)) =
        ∑ q ∈ Finset.Icc 1 (X / (D + 1)),
          (-1 : ℝ) ^ q *
            ∑ d ∈ Finset.Icc (max (D + 1) (X / (q + 1) + 1)) (X / q), moebiusReal d := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
    have hset :
        (Finset.Icc (D + 1) X).filter (fun d => X / d = q) =
          Finset.Icc (max (D + 1) (X / (q + 1) + 1)) (X / q) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
      constructor
      · rintro ⟨⟨hd_lo, _⟩, rfl⟩
        have hd_pos : 0 < d := by omega
        have hd_Xq : d ≤ X / (X / d) :=
          (Nat.le_div_iff_mul_le hq1).mpr (by rw [mul_comm]; exact Nat.div_mul_le_self X d)
        have hd_gt : X / (X / d + 1) < d := by
          by_contra hle
          have hmul : d * (X / d + 1) ≤ X :=
            (Nat.le_div_iff_mul_le (by omega)).mp (not_lt.mp hle)
          have hdiv := Nat.div_add_mod X d
          have hmod : X % d < d := Nat.mod_lt X hd_pos
          rw [Nat.mul_add, mul_one] at hmul
          omega
        exact ⟨⟨hd_lo, by omega⟩, hd_Xq⟩
      · rintro ⟨⟨hd_lo, hd_gt⟩, hd_Xq⟩
        have hd_pos : 0 < d := by omega
        have hdX : d ≤ X := hd_Xq.trans (Nat.div_le_self X q)
        have hq_le : q ≤ X / d :=
          (Nat.le_div_iff_mul_le hd_pos).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq1).mp hd_Xq)
        have hlt_succ : X / d < q + 1 := by
          by_contra hge
          have hmul : (q + 1) * d ≤ X :=
            (Nat.le_div_iff_mul_le hd_pos).mp (not_lt.mp hge)
          have hd_le_next : d ≤ X / (q + 1) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
          omega
        exact ⟨⟨hd_lo, hdX⟩, by omega⟩
    have hcongr :
        (∑ d ∈ (Finset.Icc (D + 1) X).filter (fun d => X / d = q),
            moebiusReal d * (-1 : ℝ) ^ (X / d)) =
          ∑ d ∈ (Finset.Icc (D + 1) X).filter (fun d => X / d = q),
            (-1 : ℝ) ^ q * moebiusReal d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2, mul_comm]
    rw [hcongr, hset, ← Finset.mul_sum]
  linarith [hfull, hhigh]

/-! ### Part 2: Order-`1` Boundary-Taper Expansion and All-Right-Half-Plane Square-Root Master Bound -/

/-- Parity-corrected alternating high-divisor tail
`H_D(X, z) - (1 / 2) · floorParityMoebiusSum D X · X^{-z}`. -/
def parityCorrectedHighDivisorTail (D X : ℕ) (z : ℂ) : ℂ :=
  alternatingHighDivisorTail D X z -
    (2 : ℂ)⁻¹ * (floorParityMoebiusSum D X : ℂ) * (X : ℂ) ^ (-z)

private lemma norm_neg_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(b : ℂ) ^ (-z) - (a : ℂ) ^ (-z)‖ ≤ ‖z‖ * (b - a) * a ^ (-z.re - 1) := by
  have hu_pos : ∀ u ∈ Set.uIcc a b, 0 < u := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu; linarith [hu.1]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-z)) ((-z) * (u : ℂ) ^ (-z - 1)) u := by
    intro u hu
    have h0 := hu_pos u hu
    have hd1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have harg : (u : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [h0]))
    have hout : HasDerivAt (fun w : ℂ => w ^ (-z)) ((-z) * (u : ℂ) ^ (-z - 1) * 1) (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).cpow_const harg
    have hcomp := hout.comp u hd1
    have hfun : (fun x : ℝ => (x : ℂ) ^ (-z)) = (fun w : ℂ => w ^ (-z)) ∘ Complex.ofReal := rfl
    rw [hfun]
    exact hcomp.congr_deriv (by ring)
  have hcont_d : ContinuousOn (fun u : ℝ => (-z) * (u : ℂ) ^ (-z - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn ?_)
    intro u hu
    exact Or.inl (by simp; linarith [hu.1])
  have hI : IntervalIntegrable (fun u : ℝ => (-z) * (u : ℂ) ^ (-z - 1)) volume a b :=
    hcont_d.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hI
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc a b,
      ‖(-z) * (u : ℂ) ^ (-z - 1)‖ ≤ ‖z‖ * a ^ (-z.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu0 : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)) (norm_nonneg z)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint
  linarith [hint, show ‖z‖ * a ^ (-z.re - 1) * (b - a) = ‖z‖ * (b - a) * a ^ (-z.re - 1) by ring]

/-- **Exact order-`1` boundary-taper expansion (`1 ≤ X`, `0 ≤ Re z`):**
`eulerEtaBoundaryTaper D 1 X z` equals `(1 / 2) · floorParityMoebiusSum D X · X^{-z}` within
`(‖z‖ / 4) · D (D + 1) · X^{-Re z - 1}`. -/
theorem norm_eulerEtaBoundaryTaper_one_sub_floorParity_le
    (D : ℕ) {X : ℕ} (hX : 1 ≤ X) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖eulerEtaBoundaryTaper D 1 X z -
        (2 : ℂ)⁻¹ * (floorParityMoebiusSum D X : ℂ) * (X : ℂ) ^ (-z)‖ ≤
      (‖z‖ / 4) * ((D : ℝ) * ((D : ℝ) + 1)) * (X : ℝ) ^ (-z.re - 1) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hsign1 : ∀ N : ℕ, eulerEtaSign N 1 (N + 1) = (1 / 2 : ℝ) * (-1 : ℝ) ^ N := by
    intro N
    unfold eulerEtaSign
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, pow_one]
    ring
  have hdiff1 : ∀ N : ℕ,
      eulerEtaPartialSum N 1 z - _root_.RHTower.DQPT.dqptAltPartialSum z N =
        (2 : ℂ)⁻¹ * (-1 : ℂ) ^ N * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
    intro N
    unfold eulerEtaPartialSum
    have hunion : Finset.Icc 1 N ∪ {N + 1} = Finset.Icc 1 (N + 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) {N + 1} := by
      simp [Finset.disjoint_singleton_right, Finset.mem_Icc]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hhead :
        (∑ n ∈ Finset.Icc 1 N, (eulerEtaSign N 1 n : ℂ) * (n : ℂ) ^ (-z)) =
          _root_.RHTower.DQPT.dqptAltPartialSum z N := by
      unfold _root_.RHTower.DQPT.dqptAltPartialSum _root_.RHTower.DQPT.dqptRp
      refine Finset.sum_nbij' (fun n => n - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega)
      · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n hn; have := (Finset.mem_Icc.mp hn).1; omega
      · intro _ _; omega
      · intro n hn
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        rw [(eulerEtaSign_properties N 1).1 n hn1 hnN]
        congr 1
        · push_cast; rfl
        · congr 1
          rw [Nat.cast_sub hn1]; push_cast; ring
    rw [hhead, add_sub_cancel_left, hsign1 N]
    push_cast; ring
  have hrew :
      eulerEtaBoundaryTaper D 1 X z -
          (2 : ℂ)⁻¹ * (floorParityMoebiusSum D X : ℂ) * (X : ℂ) ^ (-z) =
        ∑ d ∈ Finset.Icc 1 D,
          (2 : ℂ)⁻¹ * (moebiusReal d : ℂ) * (-1 : ℂ) ^ (X / d) *
            (((d * (X / d + 1) : ℕ) : ℂ) ^ (-z) - (X : ℂ) ^ (-z)) := by
    unfold eulerEtaBoundaryTaper floorParityMoebiusSum
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hdiff1 (X / d)]
    have hpow : (d : ℂ) ^ (-z) * ((X / d + 1 : ℕ) : ℂ) ^ (-z) =
        ((d : ℂ) * (((X / d : ℕ) : ℂ) + 1)) ^ (-z) := by
      have hm := (Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg d) (Nat.cast_nonneg (X / d + 1)) (-z)).symm
      simpa only [Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one,
        Nat.cast_add, Nat.cast_one] using hm
    linear_combination (2 : ℂ)⁻¹ * (moebiusReal d : ℂ) * (-1 : ℂ) ^ (X / d) * hpow
  rw [hrew]
  clear hrew
  have hsum_d : (∑ d ∈ Finset.Icc 1 D, (d : ℝ)) = (D : ℝ) * ((D : ℝ) + 1) / 2 := by
    induction D with
    | zero => simp
    | succ k ih =>
      have hu : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hu, Finset.sum_insert (by simp [Finset.mem_Icc]), ih]
      push_cast; ring
  refine (norm_sum_le _ _).trans ?_
  calc (∑ d ∈ Finset.Icc 1 D,
          ‖(2 : ℂ)⁻¹ * (moebiusReal d : ℂ) * (-1 : ℂ) ^ (X / d) *
            (((d * (X / d + 1) : ℕ) : ℂ) ^ (-z) - (X : ℂ) ^ (-z))‖)
      ≤ ∑ d ∈ Finset.Icc 1 D,
          (1 / 2 : ℝ) * (‖z‖ * (d : ℝ) * (X : ℝ) ^ (-z.re - 1)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hgt : X < d * (X / d + 1) := by
          have hdiv := Nat.div_add_mod X d
          have hmod : X % d < d := Nat.mod_lt X hd1
          rw [Nat.mul_add, mul_one]; omega
        have hle_add : d * (X / d + 1) ≤ X + d := by
          have hmul : d * (X / d) ≤ X := Nat.mul_div_le X d
          rw [Nat.mul_add, mul_one]; omega
        have hmvt := norm_neg_cpow_sub_le hX_pos
          (by exact_mod_cast hgt.le : (X : ℝ) ≤ ((d * (X / d + 1) : ℕ) : ℝ)) hz
        rw [show (((d * (X / d + 1) : ℕ) : ℝ) : ℂ) = ((d * (X / d + 1) : ℕ) : ℂ) by norm_cast,
          show ((X : ℝ) : ℂ) = (X : ℂ) by norm_cast] at hmvt
        have hdiff_d : ((d * (X / d + 1) : ℕ) : ℝ) - (X : ℝ) ≤ (d : ℝ) := by
          have hr : (((d * (X / d + 1) : ℕ) : ℝ)) ≤ (X : ℝ) + (d : ℝ) := by exact_mod_cast hle_add
          linarith
        have hcoef : ‖(2 : ℂ)⁻¹ * (moebiusReal d : ℂ) * (-1 : ℂ) ^ (X / d)‖ ≤ 1 / 2 := by
          rw [norm_mul, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num,
            norm_pow, norm_neg, norm_one, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          have hm1 : |moebiusReal d| ≤ 1 := by
            unfold moebiusReal
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          linarith
        rw [norm_mul]
        refine mul_le_mul hcoef (hmvt.trans ?_) (norm_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff_d (norm_nonneg z))
          (Real.rpow_nonneg hX_pos.le _)
    _ = (‖z‖ / 2) * (∑ d ∈ Finset.Icc 1 D, (d : ℝ)) * (X : ℝ) ^ (-z.re - 1) := by
        have hpull :
            (∑ d ∈ Finset.Icc 1 D, (1 / 2 : ℝ) * (‖z‖ * (d : ℝ) * (X : ℝ) ^ (-z.re - 1))) =
              ∑ d ∈ Finset.Icc 1 D, ((‖z‖ / 2) * (X : ℝ) ^ (-z.re - 1)) * (d : ℝ) :=
          Finset.sum_congr rfl fun d _ => by ring
        rw [hpull, ← Finset.mul_sum]
        ring
    _ = (‖z‖ / 4) * ((D : ℝ) * ((D : ℝ) + 1)) * (X : ℝ) ^ (-z.re - 1) := by
        rw [hsum_d]; ring

/-- **All-right-half-plane general-`D` master bound for `parityCorrectedHighDivisorTail`:**
for every `X ≥ 2`, `D ≤ X`, and `z ∈ ℂ` (`Re z > 0`, `z ≠ 1`),
`parityCorrectedHighDivisorTail D X z` approximates `(1 - 2^{1 - z})(1 - Q_{D, μ}(z) ζ(z))`
within `((3 / 4) ‖z‖ ‖z + 1‖ D^2 + (‖z‖ / 4) D (D + 1)) X^{-Re z - 1}`. -/
theorem norm_parityCorrectedHighDivisorTail_sub_mollifierDefect_le
    {D X : ℕ} (hX : 2 ≤ X) (hDX : D ≤ X) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖parityCorrectedHighDivisorTail D X z -
        (1 - (2 : ℂ) ^ (1 - z)) * (1 - dirichletSurgPoly D moebiusReal z * riemannZeta z)‖ ≤
      ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) * (D : ℝ) ^ (2 : ℕ) +
        (‖z‖ / 4) * ((D : ℝ) * ((D : ℝ) + 1))) * (X : ℝ) ^ (-z.re - 1) := by
  have h3 := convolvedEulerEta_eq_sub_highDivisor_add_taper hX hDX 1 z
  have hid :
      parityCorrectedHighDivisorTail D X z -
          (1 - (2 : ℂ) ^ (1 - z)) * (1 - dirichletSurgPoly D moebiusReal z * riemannZeta z) =
        ((1 - (2 : ℂ) ^ (1 - z)) * dirichletSurgPoly D moebiusReal z * riemannZeta z -
            convolvedEulerEta D moebiusReal 1 X z) +
          (eulerEtaBoundaryTaper D 1 X z -
            (2 : ℂ)⁻¹ * (floorParityMoebiusSum D X : ℂ) * (X : ℂ) ^ (-z)) := by
    unfold parityCorrectedHighDivisorTail
    linear_combination h3
  rw [hid]
  have habs_mob : ∀ d : ℕ, |moebiusReal d| ≤ 1 := fun d => by
    unfold moebiusReal
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have hthr1 :
      convolvedEulerEtaZeroThreshold D moebiusReal 1 X z ≤
        (3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) * (D : ℝ) ^ (2 : ℕ) * (X : ℝ) ^ (-z.re - 1) := by
    have hb := convolvedEulerEtaZeroThreshold_le_rpow D habs_mob le_rfl (X := X) (by omega) hz0
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hb
    simpa [show (3 / (2 : ℝ) ^ (1 + 1)) = 3 / 4 by norm_num] using hb
  have hb_ee := (norm_convolvedEulerEta_sub_eta_mul_le D moebiusReal le_rfl X hz0 hz1).trans hthr1
  have hb_tap := norm_eulerEtaBoundaryTaper_one_sub_floorParity_le D (X := X) (by omega) hz0.le
  exact (norm_add_le _ _).trans ((add_le_add hb_ee hb_tap).trans_eq (by ring))

/-- **Symmetric square-root (`D = ⌊√X⌋`) master bound across all `Re z > 0` (`z ≠ 1`, `X ≥ 2`):**
`parityCorrectedHighDivisorTail (Nat.sqrt X) X z` approximates
`(1 - 2^{1 - z})(1 - Q_{⌊√X⌋, μ}(z) ζ(z))` within `((3 / 4) ‖z‖ ‖z + 1‖ + (1 / 2) ‖z‖) X^{-Re z}`. -/
theorem norm_parityCorrectedHighDivisorTail_sqrt_sub_le
    {X : ℕ} (hX : 2 ≤ X) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z ≠ 1) :
    ‖parityCorrectedHighDivisorTail (Nat.sqrt X) X z -
        (1 - (2 : ℂ) ^ (1 - z)) *
          (1 - dirichletSurgPoly (Nat.sqrt X) moebiusReal z * riemannZeta z)‖ ≤
      ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) + (1 / 2 : ℝ) * ‖z‖) * (X : ℝ) ^ (-z.re) := by
  set D : ℕ := Nat.sqrt X
  have hD1 : 1 ≤ D := (Nat.le_sqrt).mpr (by omega)
  have hD_sq : D * D ≤ X := Nat.sqrt_le X
  have hDX : D ≤ X := (Nat.le_mul_self D).trans hD_sq
  have hD_sq_r : (D : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by
    rw [sq]; exact_mod_cast hD_sq
  have hD_add1_r : (D : ℝ) * ((D : ℝ) + 1) ≤ 2 * (X : ℝ) := by
    have hnat : D * (D + 1) ≤ 2 * X := by nlinarith
    exact_mod_cast hnat
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (norm_parityCorrectedHighDivisorTail_sub_mollifierDefect_le hX hDX hz0 hz1).trans ?_
  calc ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) * (D : ℝ) ^ (2 : ℕ) +
          (‖z‖ / 4) * ((D : ℝ) * ((D : ℝ) + 1))) * (X : ℝ) ^ (-z.re - 1)
      ≤ ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) * (X : ℝ) +
          (‖z‖ / 4) * (2 * (X : ℝ))) * (X : ℝ) ^ (-z.re - 1) := by
        refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.rpow_nonneg hX_pos.le _)
        · exact mul_le_mul_of_nonneg_left hD_sq_r (by positivity)
        · exact mul_le_mul_of_nonneg_left hD_add1_r (by positivity)
    _ = ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) + (1 / 2 : ℝ) * ‖z‖) *
          ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-z.re - 1)) := by
        rw [Real.rpow_one]; ring
    _ = ((3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) + (1 / 2 : ℝ) * ‖z‖) * (X : ℝ) ^ (-z.re) := by
        rw [← Real.rpow_add hX_pos]
        congr 2; ring

/-! ### Part 3: All-Strip Critical-Line and Simultaneous Quartet Zero Convergence at `D = ⌊√X⌋` -/

/-- **All-strip symmetric-square-root zero convergence (`0 < Re z < 1`, including `Re z = 1 / 2`
and `0 < Re z < 1 / 2`):**
at every strip zero `ζ(z) = 0`, `parityCorrectedHighDivisorTail (Nat.sqrt X) X z → 1 - 2^{1 - z} ≠ 0`
as `X → ∞`. -/
theorem tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (hζ : riemannZeta z = 0) :
    1 - (2 : ℂ) ^ (1 - z) ≠ 0 ∧
      Tendsto (fun X : ℕ => parityCorrectedHighDivisorTail (Nat.sqrt X) X z)
        atTop (𝓝 (1 - (2 : ℂ) ^ (1 - z))) := by
  have hz_ne1 : z ≠ 1 := fun h => hz1.ne (by rw [h, Complex.one_re])
  have h1_sub_ne : 1 - (2 : ℂ) ^ (1 - z) ≠ 0 := by
    have hnorm2 : ‖(2 : ℂ) ^ (1 - z)‖ = (2 : ℝ) ^ (1 - z.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re]
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - z.re) :=
      Real.one_lt_rpow one_lt_two (by linarith)
    intro h0
    have heq : (2 : ℂ) ^ (1 - z) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm2
    linarith
  set C_z : ℝ := (3 / 4 : ℝ) * (‖z‖ * ‖z + 1‖) + (1 / 2 : ℝ) * ‖z‖
  have hmaj : Tendsto (fun X : ℕ => C_z * (X : ℝ) ^ (-z.re)) atTop (𝓝 0) := by
    simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hz0).const_mul C_z
  refine ⟨h1_sub_ne, ?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop 2] with X hX2
  have hm := norm_parityCorrectedHighDivisorTail_sqrt_sub_le hX2 hz0 hz_ne1
  rwa [hζ, mul_zero, sub_zero, mul_one] at hm

/-- **Simultaneous four-point quartet zero convergence at the single shared symmetric cutoff
`D = ⌊√X⌋`:**
at any strip zero `ζ(s) = 0` (`0 < Re s < 1`), all four quartet points
`z ∈ {s, conj s, 1 - s, 1 - conj s}` satisfy `ζ(z) = 0` and
`parityCorrectedHighDivisorTail (Nat.sqrt X) X z → 1 - 2^{1 - z} ≠ 0` simultaneously as `X → ∞`. -/
theorem simultaneous_quartet_parityCorrectedHighDivisorTail_of_zeta_eq_zero
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hζ : riemannZeta s = 0) :
    ∀ z ∈ ({s, conj s, 1 - s, 1 - conj s} : Finset ℂ),
      riemannZeta z = 0 ∧
      1 - (2 : ℂ) ^ (1 - z) ≠ 0 ∧
      Tendsto (fun X : ℕ => parityCorrectedHighDivisorTail (Nat.sqrt X) X z)
        atTop (𝓝 (1 - (2 : ℂ) ^ (1 - z))) := by
  have hs_ne1 : s ≠ 1 := fun h => hs1.ne (by rw [h, Complex.one_re])
  have hxi_s : _root_.RHTower.xi s = 0 :=
    (_root_.RHTower.xi_eq_zero_iff hs0 hs_ne1).mpr hζ
  have hxi_1s : _root_.RHTower.xi (1 - s) = 0 := by
    rw [_root_.RHTower.xi_one_sub]; exact hxi_s
  have hζ_1s : riemannZeta (1 - s) = 0 :=
    (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp hxi_1s).1
  have hζ_cs : riemannZeta (conj s) = 0 := by
    have h := riemannZeta_conj s
    rw [h, hζ, map_zero]
  have hζ_1cs : riemannZeta (1 - conj s) = 0 := by
    have h1 : 1 - conj s = conj (1 - s) := by simp
    rw [h1, riemannZeta_conj, hζ_1s, map_zero]
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨hζ, tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero hs0 hs1 hζ⟩
  · exact ⟨hζ_cs, tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero
      (by simpa using hs0) (by simpa using hs1) hζ_cs⟩
  · exact ⟨hζ_1s, tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero
      (by simp; linarith) (by simp; linarith) hζ_1s⟩
  · exact ⟨hζ_1cs, tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero
      (by simp; linarith) (by simp; linarith) hζ_1cs⟩

/-! ### Part 4: Unconditional Left-Strip Unboundedness of `Q_{D, μ}(s)` and Bounded-vs.-`∞` Dichotomy -/

/-- **Unconditional unboundedness of `dirichletSurgPoly D moebiusReal s` across `Re s < 1 / 2`:**
for **every** `s ∈ ℂ` with `Re s < 1 / 2` (zero or non-zero of `ζ` alike, at arbitrary height),
`D ↦ ‖dirichletSurgPoly D moebiusReal s‖` is unbounded above. -/
theorem not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_half
    {s : ℂ} (hs : s.re < 1 / 2) :
    ¬ BddAbove (Set.range (fun D : ℕ => ‖dirichletSurgPoly D moebiusReal s‖)) := by
  rintro ⟨B, hB⟩
  set C : ℝ := max B 0
  have hsurg_eq : ∀ D : ℕ,
      dirichletSurgPoly D moebiusReal s =
        ∑ n ∈ Finset.range D,
          _root_.RHTower.moebiusShift n * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
    intro D
    unfold dirichletSurgPoly
    refine Finset.sum_nbij' (fun d => d - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega)
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
    · intro _ _; omega
    · intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hcast_d : (((d - 1 : ℕ) : ℝ) + 1 : ℝ) = (d : ℝ) := by
        rw [Nat.cast_sub hd1, Nat.cast_one]; ring
      rw [hcast_d]
      unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC moebiusReal
      rw [show d - 1 + 1 = d by omega]
      push_cast; rfl
  have hCb : ∀ D : ℕ,
      ‖∑ n ∈ Finset.range D,
          _root_.RHTower.moebiusShift n * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ C := by
    intro D
    rw [← hsurg_eq D]
    exact (hB (Set.mem_range_self D)).trans (le_max_left B 0)
  set σ_mid : ℝ := (s.re + 1 / 2) / 2
  have hre_diff : 0 < (((σ_mid : ℝ) : ℂ) - s).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  obtain ⟨L, hL⟩ :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_bounded hCb hre_diff
  have hconv_mid :
      GaloisForLFunctions.RHTower.DirichletConvergesAt
        _root_.RHTower.moebiusShift (σ_mid : ℂ) := by
    refine ⟨L, hL.congr fun D => Finset.sum_congr rfl fun n _ => ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [mul_assoc, ← Complex.cpow_add _ _ hne]
    congr 2; ring
  -- Pick a nontrivial zero of `ζ` in `1 / 2 ≤ Re ρ < 1` via `nonempty_xiZeroCopy` + reflection.
  haveI := _root_.RHTower.nonempty_xiZeroCopy
  obtain ⟨q⟩ := (inferInstance : Nonempty _root_.RHTower.XiZeroCopy)
  have hex_ρ : ∃ ρ : ℂ, 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 := by
    by_cases hq_re : (1 / 2 : ℝ) ≤ (q.1 : ℂ).re
    · have hstrip := _root_.RHTower.xi_divisor_support_re_mem_open_unit q.1
      have hζq := (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp
        (_root_.RHTower.xi_eq_zero_of_mem_divisor_support q.1)).1
      exact ⟨(q.1 : ℂ), hq_re, hstrip.2, hζq⟩
    · set p := _root_.RHTower.supportPartner q.1
      have hstrip := _root_.RHTower.xi_divisor_support_re_mem_open_unit p
      have hp_re : (1 / 2 : ℝ) ≤ (p : ℂ).re := by
        rw [_root_.RHTower.supportPartner_re]; linarith
      have hζp := (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp
        (_root_.RHTower.xi_eq_zero_of_mem_divisor_support p)).1
      exact ⟨(p : ℂ), hp_re, hstrip.2, hζp⟩
  obtain ⟨ρ, hρ_lo, hρ_hi, hζρ⟩ := hex_ρ
  have hρ_ne1 : ρ ≠ 1 := fun h => hρ_hi.ne (by rw [h, Complex.one_re])
  have hσ_lt_ρ : ((σ_mid : ℝ) : ℂ).re < ρ.re := by
    rw [Complex.ofReal_re]; dsimp only [σ_mid]; linarith
  have hmul_one :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.dirichletSum_mul_zeta_of_convergesAt
      hconv_mid hσ_lt_ρ hρ_ne1
  rw [hζρ, mul_zero] at hmul_one
  exact zero_ne_one hmul_one

/-- **Exact bounded-vs.-`∞` dichotomy of `parityCorrectedHighDivisorTail D (D ^ 2) s` across the
unreflected left strip `0 < Re s < 1 / 2`:**
for every `s ∈ ℂ` with `0 < Re s < 1 / 2`, `D ↦ ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖` is
bounded above if and only if `riemannZeta s = 0`. -/
theorem bddAbove_parityCorrectedHighDivisorTail_sq_iff_zeta_eq_zero
    {s : ℂ} (hs0 : 0 < s.re) (hs_half : s.re < 1 / 2) :
    BddAbove (Set.range (fun D : ℕ => ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖)) ↔
      riemannZeta s = 0 := by
  have hs1 : s.re < 1 := by linarith
  have hs_ne1 : s ≠ 1 := fun h => hs1.ne (by rw [h, Complex.one_re])
  constructor
  · intro hbdd
    by_contra hζ_ne
    obtain ⟨B_tail, hB_tail⟩ := hbdd
    have heta_pos : 0 < ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
      have hnorm2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re]
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
        Real.one_lt_rpow one_lt_two (by linarith)
      have htri := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) 1
      rw [norm_sub_rev, norm_one, hnorm2] at htri
      linarith
    have hζ_pos : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hζ_ne
    set C_s : ℝ := (3 / 4 : ℝ) * (‖s‖ * ‖s + 1‖) + (1 / 2 : ℝ) * ‖s‖
    set M_cap : ℝ := max (max B_tail 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖)
      (max ‖dirichletSurgPoly 0 moebiusReal s‖ ‖dirichletSurgPoly 1 moebiusReal s‖ *
        (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖))
    apply not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_half hs_half
    refine ⟨M_cap / (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖), ?_⟩
    rintro _ ⟨D, rfl⟩
    by_cases hD2 : 2 ≤ D
    · have hX2 : 2 ≤ D ^ (2 : ℕ) := by nlinarith
      have hsqrt : Nat.sqrt (D ^ (2 : ℕ)) = D := by
        rw [sq]; exact Nat.sqrt_eq D
      have hm := norm_parityCorrectedHighDivisorTail_sqrt_sub_le hX2 hs0 hs_ne1
      rw [hsqrt] at hm
      have hpow_le1 : ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (Nat.one_le_cast.mpr (by omega)) (by linarith)
      have herr_le : C_s * ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-s.re) ≤ C_s :=
        (mul_le_mul_of_nonneg_left hpow_le1 (by dsimp only [C_s]; positivity)).trans_eq (mul_one _)
      have htail_le : ‖parityCorrectedHighDivisorTail D (D ^ (2 : ℕ)) s‖ ≤ max B_tail 0 :=
        (hB_tail (Set.mem_range_self D)).trans (le_max_left _ _)
      have hdef_le :
          ‖(1 - (2 : ℂ) ^ (1 - s)) * (1 - dirichletSurgPoly D moebiusReal s * riemannZeta s)‖ ≤
            max B_tail 0 + C_s := by
        have htri := norm_sub_norm_le
          ((1 - (2 : ℂ) ^ (1 - s)) * (1 - dirichletSurgPoly D moebiusReal s * riemannZeta s))
          (parityCorrectedHighDivisorTail D (D ^ (2 : ℕ)) s)
        rw [norm_sub_rev] at htri
        dsimp only [C_s] at herr_le ⊢
        linarith [hm, herr_le, htail_le, htri]
      have hprod_le :
          ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ * ‖dirichletSurgPoly D moebiusReal s‖ ≤
            max B_tail 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
        rw [norm_mul] at hdef_le
        have htri := norm_sub_norm_le
          (dirichletSurgPoly D moebiusReal s * riemannZeta s) (1 : ℂ)
        rw [norm_sub_rev, norm_one, norm_mul] at htri
        have hmul_tri := mul_le_mul_of_nonneg_left htri (norm_nonneg (1 - (2 : ℂ) ^ (1 - s)))
        nlinarith [hdef_le, hmul_tri]
      rw [le_div_iff₀ (mul_pos heta_pos hζ_pos)]
      have hle_M : max B_tail 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ M_cap := le_max_left _ _
      nlinarith [hprod_le, hle_M]
    · have hD01 : D = 0 ∨ D = 1 := by omega
      rw [le_div_iff₀ (mul_pos heta_pos hζ_pos)]
      have hsmall :
          ‖dirichletSurgPoly D moebiusReal s‖ ≤
            max ‖dirichletSurgPoly 0 moebiusReal s‖ ‖dirichletSurgPoly 1 moebiusReal s‖ := by
        rcases hD01 with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans (le_max_right _ _)
  · intro hζ
    obtain ⟨_, hlim⟩ := tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero hs0 hs1 hζ
    have hcomp : Tendsto (fun D : ℕ => ‖parityCorrectedHighDivisorTail (Nat.sqrt (D ^ 2)) (D ^ 2) s‖)
        atTop (𝓝 ‖1 - (2 : ℂ) ^ (1 - s)‖) := by
      have hsq_top : Tendsto (fun D : ℕ => D ^ (2 : ℕ)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b; refine ⟨b, fun D hD => hD.trans (by rw [sq]; exact Nat.le_mul_self D)⟩
      exact (hlim.comp hsq_top).norm
    have heq : (fun D : ℕ => ‖parityCorrectedHighDivisorTail (Nat.sqrt (D ^ 2)) (D ^ 2) s‖) =
        fun D : ℕ => ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖ := by
      funext D
      rw [sq, Nat.sqrt_eq D]
    rw [heq] at hcomp
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      hcomp.cauchySeq.isBounded_range
    refine ⟨C, ?_⟩
    rintro _ ⟨D, rfl⟩
    have hm := hC (Set.mem_range_self D)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
    exact (le_abs_self _).trans hm

/-- **Unreflected left-strip `RiemannHypothesis` equivalence (`10007 / 80000 ≤ Re s < 1 / 2 ∧ 184 < |Im s|`):**
`RiemannHypothesis` holds if and only if `D ↦ ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖` is
unbounded above at every point `s` of the Stage-3 residual left strip. -/
theorem rh_iff_leftStrip_parityCorrectedHighDivisorTail_unbounded_sub_69993 :
    RiemannHypothesis ↔
      ∀ s : ℂ, 10007 / 80000 ≤ s.re → s.re < 1 / 2 → 184 < |s.im| →
        ¬ BddAbove (Set.range (fun D : ℕ => ‖parityCorrectedHighDivisorTail D (D ^ 2) s‖)) := by
  rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
  constructor
  · intro hRH s hlo hhi _
    have hs0 : 0 < s.re := by linarith
    rw [bddAbove_parityCorrectedHighDivisorTail_sq_iff_zeta_eq_zero hs0 hhi]
    intro hζs
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hhi; norm_num at hhi
    have hxi_s : _root_.RHTower.xi s = 0 := (_root_.RHTower.xi_eq_zero_iff hs0 hs_ne1).mpr hζs
    have hxi_w : _root_.RHTower.xi (1 - conj s) = 0 := by
      have h1 : _root_.RHTower.xi (1 - s) = 0 := by
        rw [_root_.RHTower.xi_one_sub]; exact hxi_s
      have hζ1 := (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp h1).1
      have hζw : riemannZeta (1 - conj s) = 0 := by
        rw [show 1 - conj s = conj (1 - s) by simp, riemannZeta_conj, hζ1, map_zero]
      exact (_root_.RHTower.xi_eq_zero_iff (by simp; linarith)
        (fun h => by have := congrArg Complex.re h; simp at this; linarith)).mpr hζw
    have hζw := (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp hxi_w).1
    exact hRH (1 - conj s) (by simp; linarith) (by simp; linarith) hζw
  · intro hunb w hw_lo hw_lt1 hζw
    by_cases hhi : (69993 / 80000 : ℝ) < w.re
    · exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        hhi hζw
    · by_cases him : |w.im| ≤ 184
      · exact (riemannZeta_ne_zero_of_strip_abs_im_le_oneHundredEightyFour
          (by linarith) hw_lt1 (by linarith) him).1 hζw
      · set s : ℂ := 1 - conj w
        have hs_lo : (10007 / 80000 : ℝ) ≤ s.re := by
          simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]
          linarith [not_lt.mp hhi]
        have hs_hi : s.re < 1 / 2 := by
          simp only [s, Complex.sub_re, Complex.one_re, Complex.conj_re]
          linarith
        have hs_im : 184 < |s.im| := by
          simp only [s, Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
          exact not_le.mp him
        have hζs : riemannZeta s = 0 := by
          have hw_ne1 : w ≠ 1 := fun h => hw_lt1.ne (by rw [h, Complex.one_re])
          have hxi_w : _root_.RHTower.xi w = 0 :=
            (_root_.RHTower.xi_eq_zero_iff (by linarith) hw_ne1).mpr hζw
          have hxi_1w : _root_.RHTower.xi (1 - w) = 0 := by
            rw [_root_.RHTower.xi_one_sub]; exact hxi_w
          have hζ1w := (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp hxi_1w).1
          dsimp only [s]
          rw [show 1 - conj w = conj (1 - w) by simp, riemannZeta_conj, hζ1w, map_zero]
        exact hunb s hs_lo hs_hi hs_im
          ((bddAbove_parityCorrectedHighDivisorTail_sq_iff_zeta_eq_zero
            (by linarith) hs_hi).mpr hζs)

#print axioms floorParityMoebiusSum_full_eq
#print axioms floorParityMoebiusSum_eq_mertens_sub_quotients
#print axioms norm_eulerEtaBoundaryTaper_one_sub_floorParity_le
#print axioms norm_parityCorrectedHighDivisorTail_sub_mollifierDefect_le
#print axioms norm_parityCorrectedHighDivisorTail_sqrt_sub_le
#print axioms tendsto_parityCorrectedHighDivisorTail_sqrt_of_zeta_eq_zero
#print axioms simultaneous_quartet_parityCorrectedHighDivisorTail_of_zeta_eq_zero
#print axioms not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_half
#print axioms bddAbove_parityCorrectedHighDivisorTail_sq_iff_zeta_eq_zero
#print axioms rh_iff_leftStrip_parityCorrectedHighDivisorTail_unbounded_sub_69993

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
