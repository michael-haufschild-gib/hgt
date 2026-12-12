import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.HarmonicClocks.Tomography.Spectators.ExactComplement
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.HarmonicClocks.Tomography.Spectators.Divisor
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ExactSubsystems.VisibilityThreshold.Global
import GaloisForLFunctions.RHTower.FractionalPartZeta
import GaloisForLFunctions.RHTower.ReflectionCocycleClass

/-!
# Exact-Complement Clock-Return Gauge Invariance, Finite-State Unit Factorization, and the Sharp `0`-vs.-`∞` Strip Complement-Visibility Dichotomy

This module resolves the subsystem-extraction and visibility-threshold structure of Route `GCR`
(`LaurentReadout.lean`, `ExactComplement.lean`, `VisibilityThreshold/Global.lean`):

1. **Entire holomorphic-unit factorization of arbitrary finite-state exact factors
   (`finiteStateSubsystem_analytic`, `finiteStateSubsystem_unit`,
   `finiteStateComplement_divisor`)**:
   every finite-state exact tensor factor `a : ι → ℕ+` (`[Fintype ι]`, `exactLabelProduct a b`)
   has an entire trace `subsystemTrace a` that is nonvanishing throughout `Re s > 0`, preserving
   `meromorphicOrderAt (complementPartition a) s = meromorphicOrderAt riemannZeta s` on `Re s > 0`
   without requiring a predeclared prime window.

2. **Exact-complement clock return and universal gauge invariance of the block/double-block
   Laurent excess (`continuedComplementReturn`, `continuedComplementReturn_trace`,
   `continuedComplementReturn_order_finitePrime`,
   `continuedComplementReturn_coefficient_finitePrime`,
   `complementReturnCoefficient_excess_finitePrime`,
   `complementReturnCoefficient_excess_finiteState`,
   `complementReturn_excess_normSq_ne_born_off_criticalLine`,
   `rh_iff_complementReturn_pole_born`)**:
   replacing `riemannZeta` by `complementPartition a` multiplies the leading Laurent coefficient
   at every `s` (`Re s > 0`) by `subsystemTrace a s ≠ 0` independently of the clock block `D`, so
   the block/double-block leading-coefficient excess `c(D) / c(D + D) - 1 = heat s (p^D)` is
   identically invariant under extracting any finite-prime or finite-state exact factor `a`.

3. **Gibbs supremum `1` and sharp `0`-vs.-`∞` strip zero-detection dichotomy for finite-complement
   visibilities (`complementVisibility`, `allComplementVisibilities`,
   `global_complementVisibility_above_one`,
   `allComplementVisibilities_eq_singleton_zero_of_zeta_eq_zero`,
   `not_bddAbove_allComplementVisibilities_of_zeta_ne_zero`,
   `bddAbove_allComplementVisibilities_iff_zeta_eq_zero`,
   `rh_iff_rightStrip_complementVisibility_unbounded`)**:
   across all finite exact subsystems, `complementVisibility a s` has least upper bound `1`
   throughout `Re s > 1`, whereas at every nonreal open-strip point `0 < Re s < 1`, `Im s ≠ 0`,
   `allComplementVisibilities s` collapses to `{0}` when `ζ(s) = 0` and is unbounded above
   (`sup = +∞`) when `ζ(s) ≠ 0`, yielding an unconditional `RiemannHypothesis` equivalence on
   `1 / 2 < Re s < 1`, `Im s ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ClockReturnReflection

open Complex Filter Topology Set
open GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.ZeroForcingCalculus
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.ShellMixing
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ExactSubsystems
open _root_.RHTower.PrimeCoShift
open scoped BigOperators

/-! ### Part 1: Finite-State Exact Factor Unit Theorem and Divisor Preservation Across `Re s > 0` -/

/-- For any finite index type `ι`, `subsystemTrace a` is entire across `ℂ`. -/
theorem finiteStateSubsystem_analytic {ι : Type*} [Fintype ι] (a : ι → ℕ+) (s : ℂ) :
    AnalyticAt ℂ (subsystemTrace a) s := by
  have he : subsystemTrace a = fun z : ℂ => ∑ i : ι, heat z (a i) :=
    funext fun _ => tsum_fintype _
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_id.neg.mul analyticAt_const).cexp

/-- Every finite-state exact tensor factor of the arithmetic gas is an entire holomorphic unit
throughout the open right half-plane `Re s > 0`. -/
theorem finiteStateSubsystem_unit {ι κ : Type*} [Fintype ι] {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (subsystemTrace a) s ∧ subsystemTrace a s ≠ 0 := by
  refine ⟨finiteStateSubsystem_analytic a s, ?_⟩
  rw [subsystemTrace, tsum_fintype]
  exact finiteSubsystem_zero_free h hs

/-- Deleting any finite-state exact tensor factor preserves meromorphy and the exact divisor order
of `riemannZeta` at every point of `Re s > 0`. -/
theorem finiteStateComplement_divisor {ι κ : Type*} [Fintype ι] {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) {s : ℂ} (hs : 0 < s.re) :
    MeromorphicAt (complementPartition a) s ∧
      meromorphicOrderAt (complementPartition a) s = meromorphicOrderAt riemannZeta s := by
  obtain ⟨han, hne⟩ := finiteStateSubsystem_unit h hs
  refine ⟨(HTGeometry.meromorphicAt_riemannZeta s).div han.meromorphicAt, ?_⟩
  rw [complementPartition, meromorphicOrderAt_div (HTGeometry.meromorphicAt_riemannZeta s) han.meromorphicAt,
    meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han hne, sub_zero]

/-! ### Part 2: Exact-Complement Clock Return and Universal Laurent Excess Gauge Invariance -/

/-- Meromorphically continued Gibbs clock return of the complementary subsystem obtained by
dividing out `subsystemTrace a` from `riemannZeta`. -/
def continuedComplementReturn {ι : Type*} (a : ι → ℕ+) (p : Nat.Primes) (D : ℕ+) (s : ℂ) : ℂ :=
  ((1 - heat s (primeRayLabel p D.val)) * complementPartition a s)⁻¹

theorem continuedComplementReturn_eq_mul {ι : Type*} (a : ι → ℕ+) (p : Nat.Primes) (D : ℕ+) :
    continuedComplementReturn a p D = subsystemTrace a * continuedClockReturn p D := by
  funext s
  unfold continuedComplementReturn complementPartition continuedClockReturn deletedPartition
  simp only [Pi.div_apply, Pi.mul_apply, Pi.inv_apply]
  rw [mul_div_assoc', inv_div, div_eq_mul_inv]

/-- On the Gibbs half-plane `1 < Re s`, `continuedComplementReturn a p D s` coincides with the
clock return formed directly from the complementary partition trace `subsystemTrace b s`. -/
theorem continuedComplementReturn_trace {ι κ : Type*} {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 1 < s.re) :
    continuedComplementReturn a p D s =
      ((1 - heat s (primeRayLabel p D.val)) * subsystemTrace b s)⁻¹ := by
  rw [continuedComplementReturn, complementPartition_trace h hs]

private lemma continuedComplementReturn_order_of_unit {ι : Type*} {a : ι → ℕ+}
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re)
    (han : AnalyticAt ℂ (subsystemTrace a) s) (hne : subsystemTrace a s ≠ 0) :
    MeromorphicAt (continuedComplementReturn a p D) s ∧
      meromorphicOrderAt (continuedComplementReturn a p D) s =
        -meromorphicOrderAt riemannZeta s := by
  rw [continuedComplementReturn_eq_mul]
  have hm_ret := continuedClockReturn_meromorphic p D s
  refine ⟨han.meromorphicAt.mul hm_ret, ?_⟩
  rw [meromorphicOrderAt_mul han.meromorphicAt hm_ret,
    meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero han hne, zero_add,
    continuedClockReturn_order p D hs]

private lemma continuedComplementReturn_coefficient_of_unit {ι : Type*} {a : ι → ℕ+}
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (_hs : 0 < s.re)
    (han : AnalyticAt ℂ (subsystemTrace a) s) (hne : subsystemTrace a s ≠ 0) :
    meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s =
      subsystemTrace a s * meromorphicTrailingCoeffAt (continuedClockReturn p D) s := by
  rw [continuedComplementReturn_eq_mul,
    han.meromorphicAt.meromorphicTrailingCoeffAt_mul (continuedClockReturn_meromorphic p D s),
    han.meromorphicTrailingCoeffAt_of_ne_zero hne]

/-- For every finite-prime exact factor `a`, `continuedComplementReturn a p D` has the exact same
meromorphic order `-meromorphicOrderAt riemannZeta s` as `continuedClockReturn p D` throughout
`Re s > 0`. -/
theorem continuedComplementReturn_order_finitePrime {ι κ : Type*} (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (ha : ∀ i, (a i).val ∈ Nat.factoredNumbers P)
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re) :
    MeromorphicAt (continuedComplementReturn a p D) s ∧
      meromorphicOrderAt (continuedComplementReturn a p D) s =
        -meromorphicOrderAt riemannZeta s := by
  obtain ⟨han, hne⟩ := finitePrimeSubsystem_unit P hP h ha hs
  exact continuedComplementReturn_order_of_unit p D hs han hne

/-- Leading Laurent coefficient of `continuedComplementReturn a p D` for any finite-prime exact
factor `a` across `Re s > 0`. -/
theorem continuedComplementReturn_coefficient_finitePrime {ι κ : Type*} (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (ha : ∀ i, (a i).val ∈ Nat.factoredNumbers P)
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re) :
    meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s =
      subsystemTrace a s *
        ((1 - heat s (primeRayLabel p D.val)) * meromorphicTrailingCoeffAt riemannZeta s)⁻¹ := by
  obtain ⟨han, hne⟩ := finitePrimeSubsystem_unit P hP h ha hs
  rw [continuedComplementReturn_coefficient_of_unit p D hs han hne,
    continuedClockReturn_coefficient p D hs]

/-- **Universal gauge invariance of the block/double-block Laurent excess under finite-prime
extraction:** across `Re s > 0`, `subsystemTrace a s ≠ 0` cancels identically between blocks `D`
and `D + D`, leaving `heat s (primeRayLabel p D.val)` unchanged at regular points and poles of
every multiplicity. -/
theorem complementReturnCoefficient_excess_finitePrime {ι κ : Type*} (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (ha : ∀ i, (a i).val ∈ Nat.factoredNumbers P)
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re) :
    meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s /
        meromorphicTrailingCoeffAt (continuedComplementReturn a p (D + D)) s - 1 =
      heat s (primeRayLabel p D.val) := by
  obtain ⟨han, hne⟩ := finitePrimeSubsystem_unit P hP h ha hs
  rw [continuedComplementReturn_coefficient_of_unit p D hs han hne,
    continuedComplementReturn_coefficient_of_unit p (D + D) hs han hne,
    mul_div_mul_left _ _ hne, returnCoefficient_excess p D hs]

/-- **Universal gauge invariance of the block/double-block Laurent excess under arbitrary
finite-state exact factor extraction (`[Fintype ι]`):** holds throughout `Re s > 0` with no prime
window restriction. -/
theorem complementReturnCoefficient_excess_finiteState {ι κ : Type*} [Fintype ι]
    {a : ι → ℕ+} {b : κ → ℕ+} (h : exactLabelProduct a b)
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re) :
    meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s /
        meromorphicTrailingCoeffAt (continuedComplementReturn a p (D + D)) s - 1 =
      heat s (primeRayLabel p D.val) := by
  obtain ⟨han, hne⟩ := finiteStateSubsystem_unit h hs
  rw [continuedComplementReturn_coefficient_of_unit p D hs han hne,
    continuedComplementReturn_coefficient_of_unit p (D + D) hs han hne,
    mul_div_mul_left _ _ hne, returnCoefficient_excess p D hs]

/-- **Off-line extraction obstruction (`Re s ≠ 1 / 2`):** at every point `s` with `0 < Re s` and
`Re s ≠ 1 / 2`, extracting any finite-prime exact factor `a` leaves the squared modulus of the
block/double-block Laurent excess equal to `(p^D)^{-2 Re s} ≠ (p^D)^{-1}`. -/
theorem complementReturn_excess_normSq_ne_born_off_criticalLine {ι κ : Type*} (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (ha : ∀ i, (a i).val ∈ Nat.factoredNumbers P)
    (p : Nat.Primes) (D : ℕ+) {s : ℂ} (hs : 0 < s.re) (hoff : s.re ≠ 1 / 2) :
    ‖meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s /
        meromorphicTrailingCoeffAt (continuedComplementReturn a p (D + D)) s - 1‖ ^ (2 : ℕ) =
      (((primeRayLabel p D.val).val : ℝ) ^ (-2 * s.re)) ∧
    ‖meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s /
        meromorphicTrailingCoeffAt (continuedComplementReturn a p (D + D)) s - 1‖ ^ (2 : ℕ) ≠
      (((primeRayLabel p D.val).val : ℝ)⁻¹) := by
  set N : ℝ := ((primeRayLabel p D.val).val : ℝ)
  have hp_gt1 : 1 < (p.val : ℕ) := p.property.one_lt
  have hN_gt1 : 1 < N := by
    dsimp only [N, primeRayLabel]
    have hnat : 1 < p.val ^ D.val := Nat.one_lt_pow D.ne_zero hp_gt1
    exact_mod_cast hnat
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt1
  have hval : ‖heat s (primeRayLabel p D.val)‖ ^ (2 : ℕ) = N ^ (-2 * s.re) := by
    rw [heat_eq_cpow]
    change ‖(N : ℂ) ^ (-s)‖ ^ (2 : ℕ) = N ^ (-2 * s.re)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re,
      ← Real.rpow_natCast (N ^ (-s.re)) 2, ← Real.rpow_mul hN_pos.le]
    congr 1; push_cast; ring
  rw [complementReturnCoefficient_excess_finitePrime P hP h ha p D hs, hval]
  refine ⟨rfl, fun heq => ?_⟩
  rw [← Real.rpow_neg_one N] at heq
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos] at hlog
  have hlog_pos : 0 < Real.log N := Real.log_pos hN_gt1
  have hexp_eq : -2 * s.re = -1 := mul_right_cancel₀ hlog_pos.ne' hlog
  exact hoff (by linarith)

/-- **Universal finite-prime-complement Born `RiemannHypothesis` equivalence:**
for every finite-prime exact factor `a`, every clock prime `p`, and every block size `D : ℕ+`,
`RiemannHypothesis` holds iff the block/double-block Laurent excess of
`continuedComplementReturn a p D` has squared modulus `(p^D)⁻¹` at all open-strip poles of
`continuedComplementReturn a p D`. -/
theorem rh_iff_complementReturn_pole_born {ι κ : Type*} (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) (ha : ∀ i, (a i).val ∈ Nat.factoredNumbers P)
    (p : Nat.Primes) (D : ℕ+) :
    RiemannHypothesis ↔
      ∀ s : OpenStrip, meromorphicOrderAt (continuedComplementReturn a p D) s.val < 0 →
        ‖meromorphicTrailingCoeffAt (continuedComplementReturn a p D) s.val /
            meromorphicTrailingCoeffAt (continuedComplementReturn a p (D + D)) s.val - 1‖ ^ (2 : ℕ) =
          (((primeRayLabel p D.val).val : ℝ)⁻¹) := by
  rw [rh_iff_pole_coefficient_born p D]
  refine forall_congr' fun s => ?_
  have hord : meromorphicOrderAt (continuedComplementReturn a p D) s.val =
      meromorphicOrderAt (continuedClockReturn p D) s.val := by
    rw [(continuedComplementReturn_order_finitePrime P hP h ha p D s.property.1).2,
      continuedClockReturn_order p D s.property.1]
  rw [hord, returnCoefficient_excess p D s.property.1,
    complementReturnCoefficient_excess_finitePrime P hP h ha p D s.property.1]

/-! ### Part 3: Finite-Complement Visibility Reciprocity and Sharp `0`-vs.-`∞` Strip Dichotomy -/

/-- Visibility of the complementary partition relative to its real-temperature normalization. -/
def complementVisibility {ι : Type*} (a : ι → ℕ+) (s : ℂ) : ℝ :=
  ‖complementPartition a s‖ / ‖complementPartition a (s.re : ℂ)‖

/-- Observable visibilities of all complementary partitions obtained by extracting any finite exact
factor of arbitrary finite prime support. -/
def allComplementVisibilities (s : ℂ) : Set ℝ :=
  {w : ℝ | ∃ (P : Finset Nat.Primes) (A : Finset ℕ+) (B : Set ℕ+),
    exactLabelProduct (fun i : A => i.val) (fun j : B => j.val) ∧
    (∀ i : A, i.val.val ∈ Nat.factoredNumbers (primeWindow P)) ∧
    w = complementVisibility (fun i : A => i.val) s}

private lemma allFiniteVisibilities_nonempty (s : ℂ) : (allFiniteVisibilities s).Nonempty :=
  ⟨_, ∅, visibility_mem ∅ (box_exact ∅ 1) (box_supported ∅ 1) s⟩

/-- **Exact reciprocity between finite-factor visibility and complement visibility across `Re s > 0`:**
`complementVisibility a s = partitionVisibility s / traceVisibility a s`, so
`allComplementVisibilities s` is the image of `allFiniteVisibilities s` under
`v ↦ partitionVisibility s / v`. -/
theorem complementVisibility_eq_div {ι κ : Type*} [Fintype ι] {a : ι → ℕ+} {b : κ → ℕ+}
    (h : exactLabelProduct a b) {s : ℂ} (hs : 0 < s.re) :
    complementVisibility a s = partitionVisibility s / traceVisibility a s := by
  have hsub_eq : ∀ z : ℂ, subsystemTrace a z = finiteHeatTrace a z := fun _ => tsum_fintype _
  have hne_s : finiteHeatTrace a s ≠ 0 := finiteSubsystem_zero_free h hs
  have hne_re : finiteHeatTrace a (s.re : ℂ) ≠ 0 :=
    finiteSubsystem_zero_free h (s := (s.re : ℂ)) (by simpa only [Complex.ofReal_re] using hs)
  unfold complementVisibility complementPartition partitionVisibility traceVisibility
  simp only [Pi.div_apply, hsub_eq, norm_div]
  have hn1 : ‖finiteHeatTrace a s‖ ≠ 0 := norm_ne_zero_iff.mpr hne_s
  have hn2 : ‖finiteHeatTrace a (s.re : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hne_re
  field_simp [hn1, hn2]

theorem allComplementVisibilities_eq_image {s : ℂ} (hs : 0 < s.re) :
    allComplementVisibilities s =
      (fun v : ℝ => partitionVisibility s / v) '' allFiniteVisibilities s := by
  ext w
  constructor
  · rintro ⟨P, A, B, h, ha, rfl⟩
    refine ⟨traceVisibility (fun i : A => i.val) s, ⟨P, A, B, h, ha, rfl⟩, ?_⟩
    exact (complementVisibility_eq_div h hs).symm
  · rintro ⟨v, ⟨P, A, B, h, ha, rfl⟩, rfl⟩
    exact ⟨P, A, B, h, ha, (complementVisibility_eq_div h hs).symm⟩

/-- **Gibbs half-plane supremum `1` (`1 < Re s`):** throughout `Re s > 1`, extracting arbitrarily
large prime windows drives the finite-factor visibility down to `partitionVisibility s > 0`, so
`IsLUB (allComplementVisibilities s) 1`. -/
theorem global_complementVisibility_above_one {s : ℂ} (hs : 1 < s.re) :
    IsLUB (allComplementVisibilities s) 1 := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hpv_pos : 0 < partitionVisibility s := by
    unfold partitionVisibility
    exact div_pos (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs))
      (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (s := (s.re : ℂ))
        (by simpa only [Complex.ofReal_re] using hs)))
  have hglb := global_visibility_above_one hs
  rw [allComplementVisibilities_eq_image hs0]
  constructor
  · rintro w ⟨v, hv, rfl⟩
    have hle : partitionVisibility s ≤ v := hglb.1 hv
    exact (div_le_one (hpv_pos.trans_le hle)).mpr hle
  · intro c hc
    by_contra hlt
    rw [not_le] at hlt
    set c' : ℝ := max c (1 / 2)
    have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hc'_lt1 : c' < 1 := max_lt hlt (by norm_num)
    have hnot_lb : ¬ (partitionVisibility s / c' ∈ lowerBounds (allFiniteVisibilities s)) := by
      intro hlb
      have hle := hglb.2 hlb
      have hgt : partitionVisibility s < partitionVisibility s / c' :=
        (lt_div_iff₀ hc'_pos).mpr (by nlinarith [hpv_pos, hc'_lt1])
      linarith
    rw [mem_lowerBounds, not_forall] at hnot_lb
    obtain ⟨v, hv⟩ := hnot_lb
    rw [_root_.not_imp, not_le] at hv
    obtain ⟨hv_mem, hv_lt⟩ := hv
    have hv_pos : 0 < v := finite_visibility_pos hs0 hv_mem
    have hw_le : partitionVisibility s / v ≤ c := hc ⟨v, hv_mem, rfl⟩
    have hw_gt : c' < partitionVisibility s / v := by
      rw [lt_div_iff₀ hv_pos]
      have := (lt_div_iff₀ hc'_pos).mp hv_lt
      linarith
    have hc_le : c ≤ c' := le_max_left _ _
    linarith

/-- At every zero `riemannZeta s = 0` in `Re s > 0`, `allComplementVisibilities s = {0}`. -/
theorem allComplementVisibilities_eq_singleton_zero_of_zeta_eq_zero
    {s : ℂ} (hs : 0 < s.re) (hζ : riemannZeta s = 0) :
    allComplementVisibilities s = {0} := by
  have hpv0 : partitionVisibility s = 0 := by
    unfold partitionVisibility; rw [hζ, norm_zero, zero_div]
  rw [allComplementVisibilities_eq_image hs, hpv0]
  ext w
  simp only [Set.mem_image, zero_div, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, h⟩; exact h.symm
  · rintro rfl
    obtain ⟨v, hv⟩ := allFiniteVisibilities_nonempty s
    exact ⟨v, hv, rfl⟩

/-- **Unbounded complement visibility at every non-zero nonreal open-strip point
(`0 < Re s < 1`, `Im s ≠ 0`, `ζ(s) ≠ 0`):** because `ζ(Re s) ≠ 0` on `(0, 1)` while finite-factor
visibilities have infimum `0`, `allComplementVisibilities s` is unbounded above (`sup = +∞`). -/
theorem not_bddAbove_allComplementVisibilities_of_zeta_ne_zero
    {s : ℂ} (hlo : 0 < s.re) (hhi : s.re < 1) (him : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    ¬ BddAbove (allComplementVisibilities s) := by
  rintro ⟨M, hM⟩
  have hζ_re : riemannZeta (s.re : ℂ) ≠ 0 :=
    _root_.RHTower.riemannZeta_ne_zero_of_ofReal_mem_Ioo hlo hhi
  have hpv_pos : 0 < partitionVisibility s := by
    unfold partitionVisibility
    exact div_pos (norm_pos_iff.mpr hζ) (norm_pos_iff.mpr hζ_re)
  have hs_tp : s = thermalPoint s.re s.im := by
    unfold thermalPoint
    apply Complex.ext <;> simp
  have hglb : IsGLB (allFiniteVisibilities s) 0 := by
    rw [hs_tp]
    exact global_visibility_at_or_below_one hlo hhi.le him
  set B : ℝ := max M 1 + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [le_max_right M 1]
  have hB_gt_M : M < B := by dsimp only [B]; linarith [le_max_left M 1]
  set δ : ℝ := partitionVisibility s / B
  have hδ_pos : 0 < δ := div_pos hpv_pos hB_pos
  have hnot_lb : ¬ (δ ∈ lowerBounds (allFiniteVisibilities s)) := fun hlb =>
    not_lt.mpr (hglb.2 hlb) hδ_pos
  rw [mem_lowerBounds, not_forall] at hnot_lb
  obtain ⟨v, hv⟩ := hnot_lb
  rw [_root_.not_imp, not_le] at hv
  obtain ⟨hv_mem, hv_lt⟩ := hv
  have hv_pos : 0 < v := finite_visibility_pos hlo hv_mem
  have hw_mem : partitionVisibility s / v ∈ allComplementVisibilities s := by
    rw [allComplementVisibilities_eq_image hlo]
    exact ⟨v, hv_mem, rfl⟩
  have hw_le : partitionVisibility s / v ≤ M := hM hw_mem
  have hw_gt : B < partitionVisibility s / v := by
    rw [lt_div_iff₀ hv_pos]
    have := (lt_div_iff₀ hB_pos).mp hv_lt
    linarith
  linarith

/-- **Sharp `0`-vs.-`∞` zero-detection dichotomy on the nonreal open critical strip:**
for every `s : ℂ` with `0 < Re s < 1` and `Im s ≠ 0`, `allComplementVisibilities s` is bounded
above if and only if `riemannZeta s = 0`. -/
theorem bddAbove_allComplementVisibilities_iff_zeta_eq_zero
    {s : ℂ} (hlo : 0 < s.re) (hhi : s.re < 1) (him : s.im ≠ 0) :
    BddAbove (allComplementVisibilities s) ↔ riemannZeta s = 0 := by
  constructor
  · intro hbdd
    by_contra hne
    exact not_bddAbove_allComplementVisibilities_of_zeta_ne_zero hlo hhi him hne hbdd
  · intro hζ
    rw [allComplementVisibilities_eq_singleton_zero_of_zeta_eq_zero hlo hζ]
    exact bddAbove_singleton

/-- **Unconditional `RiemannHypothesis` equivalence via right-strip complement-visibility
unboundedness:** `RiemannHypothesis` holds if and only if `allComplementVisibilities s` is
unbounded above at every nonreal point of the right critical strip `1 / 2 < Re s < 1`. -/
theorem rh_iff_rightStrip_complementVisibility_unbounded :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → s.im ≠ 0 →
        ¬ BddAbove (allComplementVisibilities s) := by
  rw [_root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
  constructor
  · intro hrh s hlo hhi him
    exact not_bddAbove_allComplementVisibilities_of_zeta_ne_zero
      (by linarith) hhi him (hrh s hlo hhi)
  · intro hunb s hlo hhi
    by_cases him0 : s.im = 0
    · have hs_real : s = (s.re : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re]
        · rw [him0, Complex.ofReal_im]
      rw [hs_real]
      exact _root_.RHTower.riemannZeta_ne_zero_of_ofReal_mem_Ioo (by linarith) hhi
    · intro hζ
      exact hunb s hlo hhi him0
        ((bddAbove_allComplementVisibilities_iff_zeta_eq_zero (by linarith) hhi him0).mpr hζ)

#print axioms finiteStateSubsystem_analytic
#print axioms finiteStateSubsystem_unit
#print axioms finiteStateComplement_divisor
#print axioms continuedComplementReturn_trace
#print axioms continuedComplementReturn_order_finitePrime
#print axioms continuedComplementReturn_coefficient_finitePrime
#print axioms complementReturnCoefficient_excess_finitePrime
#print axioms complementReturnCoefficient_excess_finiteState
#print axioms complementReturn_excess_normSq_ne_born_off_criticalLine
#print axioms rh_iff_complementReturn_pole_born
#print axioms complementVisibility_eq_div
#print axioms global_complementVisibility_above_one
#print axioms allComplementVisibilities_eq_singleton_zero_of_zeta_eq_zero
#print axioms not_bddAbove_allComplementVisibilities_of_zeta_ne_zero
#print axioms bddAbove_allComplementVisibilities_iff_zeta_eq_zero
#print axioms rh_iff_rightStrip_complementVisibility_unbounded

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ClockReturnReflection
