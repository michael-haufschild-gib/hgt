import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.CriticalLineAndCubicCoalescedCore
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.DegreeDCoherentTraceJetAndSub69993Propagation

/-!
# Full Right-Half-Plane (`1 / 2 ≤ Re s`) Coalesced-Node Eta-Jet Positivity, Quartet Reflection Floor, and Triple-Jet (`ζ, ζ', ζ''`) Isolation on `AdjacentEnergyFilter`

Bridges the pure-analytic coalesced-node positivity certificates of
`CriticalLineAndCubicCoalescedCore` into `AdjacentEnergyFilter.trace`, `oddPolyShiftSeries`, and
`RiemannGaussian.NontrivialZetaZero`:

1. **Parametric Coalesced-Node Taylor–Eta Trace Formula (`adjacentEnergy_trace_coalescedFilter_eq`):**
   for every `m, r : ℕ`, `a : ℝ`, and `s : AdjacentEnergyFilter.Positive`,
   `coalescedFilter m r a = (X + log 2)^m (1 - a (X + log 2))^r` annihilates all lower
   `pairedEtaCore` derivatives `0 ≤ j < m` (`ζ(s), ..., ζ^{(m-1)}(s)` channels) and expands as
   `trace (coalescedFilter m r a) s = ∑_{k=0}^r ((-1)^m C(r, k) a^k) η_2^{(m+k)}(s) + oddPolyShiftSeries (coalescedFilter m r a) s`.
2. **Full Critical-Half-Plane (`1 / 2 ≤ Re s`) Quadratic Coalesced-Node Positivity & Floor
   (`re_oddPolyShiftSeries_criticalLineCoalesced_gt_one_div_36`,
   `criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor`):**
   closes the entire `1 / 2 ≤ Re s < 3 / 4` gap left open by `dampedQuadraticFilter`, establishing
   `1 / 36 < (oddPolyShiftSeries criticalLineCoalescedFilter s).re` across **all** `1 / 2 ≤ s.re`
   (including the critical line `Re s = 1 / 2` and all of `1 / 2 ≤ Re s ≤ 69993 / 80000`) and
   arbitrary `Im s ∈ ℝ`, forcing an unconditional `ζ'(s)`-free higher-jet floor `> 1 / 36` on
   `(η_2''(s), ..., η_2^{(11)}(s))` whenever `(trace criticalLineCoalescedFilter s).re ≤ 0`.
3. **Strip-Wide Functional-Reflection Zero-Pair Higher-Jet Floor
   (`nontrivialZetaZero_pair_forces_higher_eta_jet_floor`):**
   for **every** `ρ : RiemannGaussian.NontrivialZetaZero` anywhere in `0 < Re ρ < 1` (with zero
   hypothesis on `Re ρ`, `Im ρ`, or `ζ'(ρ)`), the functional-equation pair
   `{ρ, NontrivialZetaZero.conjugatePartner ρ}` contains a zero `ρ₊` with `1 / 2 ≤ ρ₊.1.re` and
   `pairedEtaCore ρ₊.1 = 0` at which `(trace criticalLineCoalescedFilter ρ₊).re ≤ 0` forces the
   `> 1 / 36` `ζ'(ρ₊)`-free higher-jet floor.
4. **Triple-Jet (`ζ, ζ', ζ''`-Annihilating) Cubic Coalesced-Node Positivity & Floor on `3 / 4 ≤ Re s`
   (`re_oddPolyShiftSeries_cubicCoalesced_gt_one_div_45`,
   `cubicCoalesced_trace_nonpos_forces_third_eta_jet_floor`):**
   `cubicCoalescedFilter = (X + log 2)^3 (1 - (3 / 40)(X + log 2))^17` annihilates `η_2`, `η_2'`,
   and `η_2''` identically and satisfies `1 / 45 < (oddPolyShiftSeries cubicCoalescedFilter s).re`
   across all `3 / 4 ≤ s.re`, forcing a `> 1 / 45` floor purely on `j ∈ [3, 20]` whenever
   `(trace cubicCoalescedFilter s).re ≤ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

open Filter Finset Real
open scoped Topology BigOperators
open OccupationRefinement.NormalizedTrace

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-- `shiftedTaylorPoly (coalescedFilter m r a)` recovers `coalescedShiftedPoly m r a` identically. -/
theorem shiftedTaylorPoly_coalescedFilter (m r : ℕ) (a : ℝ) :
    shiftedTaylorPoly (coalescedFilter m r a) = coalescedShiftedPoly m r a := by
  unfold shiftedTaylorPoly
  exact coalescedFilter_comp_sub_log_two m r a

/-- `oddPolyShiftTerm (coalescedFilter m r a)` agrees termwise with `coreShiftedOddTerm`. -/
theorem oddPolyShiftTerm_coalescedFilter_eq (m r : ℕ) (a : ℝ) (s : ℂ) (k : ℕ) :
    oddPolyShiftTerm (coalescedFilter m r a) s k =
      coreShiftedOddTerm (coalescedShiftedPoly m r a) s k := by
  unfold oddPolyShiftTerm coreShiftedOddTerm
  rw [← shiftedTaylorPoly_eval, ← shiftedTaylorPoly_eval, shiftedTaylorPoly_coalescedFilter]

/-- `oddPolyShiftSeries (coalescedFilter m r a)` agrees with `coreShiftedOddSeries`. -/
theorem oddPolyShiftSeries_coalescedFilter_eq (m r : ℕ) (a : ℝ) (s : ℂ) :
    oddPolyShiftSeries (coalescedFilter m r a) s =
      coreShiftedOddSeries (coalescedShiftedPoly m r a) s := by
  unfold oddPolyShiftSeries coreShiftedOddSeries
  exact tsum_congr (oddPolyShiftTerm_coalescedFilter_eq m r a s)

/-- **Parametric Order-`m` Coalesced-Node Taylor–Eta Trace Formula
(`adjacentEnergy_trace_coalescedFilter_eq`):**
for every `m, r : ℕ`, `a : ℝ`, and `s : AdjacentEnergyFilter.Positive` (`0 < s.val.re`), all
derivative orders `0 ≤ j < m` vanish identically and
`trace (coalescedFilter m r a) s = ∑_{k=0}^r ((-1)^m C(r, k) a^k) η_2^{(m+k)}(s) + oddPolyShiftSeries (coalescedFilter m r a) s`. -/
theorem adjacentEnergy_trace_coalescedFilter_eq (m r : ℕ) (a : ℝ)
    (s : AdjacentEnergyFilter.Positive) :
    (∀ j < m, (shiftedTaylorPoly (coalescedFilter m r a)).coeff j = 0) ∧
      AdjacentEnergyFilter.trace (coalescedFilter m r a) s =
        (∑ k ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ m * ((Nat.choose r k : ℝ) : ℂ) * (a : ℂ) ^ k) *
            iteratedDeriv (m + k) RiemannGaussian.pairedEtaCore s.val) +
        oddPolyShiftSeries (coalescedFilter m r a) s.val := by
  have hvanish : ∀ j < m, (shiftedTaylorPoly (coalescedFilter m r a)).coeff j = 0 := by
    intro j hj
    rw [shiftedTaylorPoly_coalescedFilter, coalescedShiftedPoly_coeff, if_neg (by omega)]
  refine ⟨hvanish, ?_⟩
  have htr := (adjacentEnergy_trace_eq_taylor_pairedEtaCore_add_shift
    (coalescedFilter m r a) (coalescedFilter_natDegree_le m r a) s).2
  rw [htr]
  congr 1
  rw [show m + r + 1 = m + (r + 1) by omega, Finset.sum_range_add]
  have hlow : (∑ j ∈ Finset.range m,
      ((-1 : ℂ) ^ j * ((shiftedTaylorPoly (coalescedFilter m r a)).coeff j : ℂ)) *
        iteratedDeriv j RiemannGaussian.pairedEtaCore s.val) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hvanish j (Finset.mem_range.mp hj), Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ r := by have := Finset.mem_range.mp hk; omega
  rw [shiftedTaylorPoly_coalescedFilter, coalescedShiftedPoly_coeff,
    if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  congr 1
  push_cast
  rw [pow_add, mul_assoc ((-1 : ℂ) ^ m), mul_left_comm ((-1 : ℂ) ^ k), ← mul_assoc]
  congr 1
  rw [← mul_pow]
  congr 1
  ring

/-- Weighted order-`m` higher `pairedEtaCore` derivative norm sum
`∑_{k=0}^r C(r, k) a^k ‖η_2^{(m+k)}(s)‖`. -/
def coalescedHigherEtaJetNorm (m r : ℕ) (a : ℝ) (s : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1),
    (Nat.choose r k : ℝ) * a ^ k * ‖iteratedDeriv (m + k) RiemannGaussian.pairedEtaCore s‖

private theorem coalesced_trace_nonpos_forces_jet_floor_of_shift_gt
    {m r : ℕ} {a c₀ : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs_pos : 0 < s.re)
    (hshift : c₀ < (oddPolyShiftSeries (coalescedFilter m r a) s).re) :
    let s_pos : AdjacentEnergyFilter.Positive := ⟨s, hs_pos⟩
    ((AdjacentEnergyFilter.trace (coalescedFilter m r a) s_pos).re ≤ 0 →
      c₀ < coalescedHigherEtaJetNorm m r a s) ∧
    (coalescedHigherEtaJetNorm m r a s ≤ c₀ →
      0 < (AdjacentEnergyFilter.trace (coalescedFilter m r a) s_pos).re) := by
  intro s_pos
  have htr := (adjacentEnergy_trace_coalescedFilter_eq m r a s_pos).2
  set J : ℂ := ∑ k ∈ Finset.range (r + 1),
    ((-1 : ℂ) ^ m * ((Nat.choose r k : ℝ) : ℂ) * (a : ℂ) ^ k) *
      iteratedDeriv (m + k) RiemannGaussian.pairedEtaCore s
  have hJ_le : ‖J‖ ≤ coalescedHigherEtaJetNorm m r a s := by
    dsimp only [J, coalescedHigherEtaJetNorm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hchoose_nn : (0 : ℝ) ≤ (Nat.choose r k : ℝ) := Nat.cast_nonneg _
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hchoose_nn, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha]
  have hre_J : -‖J‖ ≤ J.re := neg_le_of_abs_le (Complex.abs_re_le_norm J)
  have hre_tr : (AdjacentEnergyFilter.trace (coalescedFilter m r a) s_pos).re =
      J.re + (oddPolyShiftSeries (coalescedFilter m r a) s).re := by
    rw [htr, Complex.add_re]
  exact ⟨fun hle => by linarith only [hle, hre_tr, hre_J, hJ_le, hshift],
    fun hsmall => by linarith only [hsmall, hre_tr, hre_J, hJ_le, hshift]⟩

/-- **Full Right-Half-Plane (`1 / 2 ≤ Re s`) Strict Positivity of `oddPolyShiftSeries` for
`criticalLineCoalescedFilter` (`re_oddPolyShiftSeries_criticalLineCoalesced_gt_one_div_36`):**
across **all** `s : ℂ` with `1 / 2 ≤ s.re` (including `Re s = 1 / 2`) and **all** `s.im ∈ ℝ`,
`oddPolyShiftTerm criticalLineCoalescedFilter s` is norm-summable and
`1 / 36 < (oddPolyShiftSeries criticalLineCoalescedFilter s).re`. -/
theorem re_oddPolyShiftSeries_criticalLineCoalesced_gt_one_div_36
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    Summable (fun k : ℕ => ‖oddPolyShiftTerm criticalLineCoalescedFilter s k‖) ∧
      (1 / 36 : ℝ) < (oddPolyShiftSeries criticalLineCoalescedFilter s).re := by
  obtain ⟨hsum, hgt⟩ := re_coreShiftedOddSeries_criticalLineCoalesced_gt_one_div_36 hs
  refine ⟨?_, ?_⟩
  · refine hsum.congr fun k => ?_
    unfold criticalLineCoalescedFilter criticalLineCoalescedShiftedPoly
    rw [oddPolyShiftTerm_coalescedFilter_eq]
  · unfold criticalLineCoalescedFilter
    rw [oddPolyShiftSeries_coalescedFilter_eq]
    exact hgt

/-- **Unconditional `ζ'(s)`-Free Higher-Eta-Jet Floor Across All `1 / 2 ≤ Re s`
(`criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor`):**
for every `s : ℂ` with `1 / 2 ≤ s.re` (including the critical line `Re s = 1 / 2` and the entire
residual right-half critical strip `1 / 2 ≤ Re s ≤ 69993 / 80000`), both `j = 0` (`pairedEtaCore`)
and `j = 1` (`deriv pairedEtaCore`) coefficients of `criticalLineCoalescedFilter` vanish
identically, and `(trace criticalLineCoalescedFilter ⟨s, _⟩).re ≤ 0` forces
`1 / 36 < ∑_{k=0}^9 C(9, k) (3 / 40)^k ‖η_2^{(2+k)}(s)‖`. -/
theorem criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    let s_pos : AdjacentEnergyFilter.Positive := ⟨s, by linarith only [hs]⟩
    (shiftedTaylorPoly criticalLineCoalescedFilter).coeff 0 = 0 ∧
    (shiftedTaylorPoly criticalLineCoalescedFilter).coeff 1 = 0 ∧
    ((AdjacentEnergyFilter.trace criticalLineCoalescedFilter s_pos).re ≤ 0 →
      (1 / 36 : ℝ) < coalescedHigherEtaJetNorm 2 9 (3 / 40) s) ∧
    (coalescedHigherEtaJetNorm 2 9 (3 / 40) s ≤ 1 / 36 →
      0 < (AdjacentEnergyFilter.trace criticalLineCoalescedFilter s_pos).re) := by
  intro s_pos
  have hvan := (adjacentEnergy_trace_coalescedFilter_eq 2 9 (3 / 40) s_pos).1
  have hfl := coalesced_trace_nonpos_forces_jet_floor_of_shift_gt
    (m := 2) (r := 9) (a := 3 / 40) (c₀ := 1 / 36) (by norm_num) (by linarith only [hs])
    (re_oddPolyShiftSeries_criticalLineCoalesced_gt_one_div_36 hs).2
  exact ⟨hvan 0 (by omega), hvan 1 (by omega), hfl.1, hfl.2⟩

/-- **Strip-Wide Functional-Reflection Zero-Pair Higher-Jet Floor
(`nontrivialZetaZero_pair_forces_higher_eta_jet_floor`):**
for **every** nontrivial zero `ρ : RiemannGaussian.NontrivialZetaZero` anywhere in the full open
critical strip `0 < Re ρ < 1` (with **no** hypothesis on `Re ρ`, `Im ρ`, or `ζ'(ρ)`), there exists
`ρ_plus` in the functional-equation pair `{ρ, NontrivialZetaZero.conjugatePartner ρ}` satisfying
`1 / 2 ≤ ρ_plus.1.re` and `pairedEtaCore ρ_plus.1 = 0` at which
`(trace criticalLineCoalescedFilter ρ_plus).re ≤ 0` unconditionally forces
`1 / 36 < ∑_{k=0}^9 C(9, k) (3 / 40)^k ‖η_2^{(2+k)}(ρ_plus.1)‖` (with zero `η_2'(ρ_plus.1)`
contribution). -/
theorem nontrivialZetaZero_pair_forces_higher_eta_jet_floor
    (ρ : RiemannGaussian.NontrivialZetaZero) :
    ∃ ρ_plus : RiemannGaussian.NontrivialZetaZero,
      (ρ_plus = ρ ∨ ρ_plus = RiemannGaussian.NontrivialZetaZero.conjugatePartner ρ) ∧
      (1 / 2 : ℝ) ≤ ρ_plus.1.re ∧
      RiemannGaussian.pairedEtaCore ρ_plus.1 = 0 ∧
      let s_pos : AdjacentEnergyFilter.Positive :=
        ⟨ρ_plus.1, RiemannGaussian.NontrivialZetaZero.zero_lt_re ρ_plus⟩
      ((AdjacentEnergyFilter.trace criticalLineCoalescedFilter s_pos).re ≤ 0 →
        (1 / 36 : ℝ) < coalescedHigherEtaJetNorm 2 9 (3 / 40) ρ_plus.1) ∧
      (coalescedHigherEtaJetNorm 2 9 (3 / 40) ρ_plus.1 ≤ 1 / 36 →
        0 < (AdjacentEnergyFilter.trace criticalLineCoalescedFilter s_pos).re) := by
  have hzero : ∀ z : RiemannGaussian.NontrivialZetaZero,
      RiemannGaussian.pairedEtaCore z.1 = 0 := fun z => by
    simpa only [iteratedDeriv_zero] using
      RiemannGaussian.iteratedDeriv_pairedEtaCore_eq_zero_of_lt_multiplicity z
        (RiemannGaussian.analyticZetaZeroMultiplicity_positive z)
  by_cases hge : (1 / 2 : ℝ) ≤ ρ.1.re
  · have hfl := criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor hge
    exact ⟨ρ, Or.inl rfl, hge, hzero ρ, hfl.2.2.1, hfl.2.2.2⟩
  · set ρ' := RiemannGaussian.NontrivialZetaZero.conjugatePartner ρ
    have hre' : ρ'.1.re = 1 - ρ.1.re := by
      dsimp only [ρ']
      rw [RiemannGaussian.NontrivialZetaZero.conjugatePartner_coe]
      simp
    have hge' : (1 / 2 : ℝ) ≤ ρ'.1.re := by linarith [not_le.mp hge, hre']
    have hfl' := criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor hge'
    exact ⟨ρ', Or.inr rfl, hge', hzero ρ', hfl'.2.2.1, hfl'.2.2.2⟩

/-- **Triple-Jet (`ζ, ζ', ζ''`-Annihilating) Strict Positivity of `oddPolyShiftSeries` Across All
`3 / 4 ≤ Re s` (`re_oddPolyShiftSeries_cubicCoalesced_gt_one_div_45`):**
for every `s : ℂ` with `3 / 4 ≤ s.re` and every `s.im ∈ ℝ`,
`oddPolyShiftTerm cubicCoalescedFilter s` is norm-summable and
`1 / 45 < (oddPolyShiftSeries cubicCoalescedFilter s).re`. -/
theorem re_oddPolyShiftSeries_cubicCoalesced_gt_one_div_45
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    Summable (fun k : ℕ => ‖oddPolyShiftTerm cubicCoalescedFilter s k‖) ∧
      (1 / 45 : ℝ) < (oddPolyShiftSeries cubicCoalescedFilter s).re := by
  obtain ⟨hsum, hgt⟩ := re_coreShiftedOddSeries_cubicCoalesced_gt_one_div_45 hs
  refine ⟨?_, ?_⟩
  · refine hsum.congr fun k => ?_
    unfold cubicCoalescedFilter cubicCoalescedShiftedPoly
    rw [oddPolyShiftTerm_coalescedFilter_eq]
  · unfold cubicCoalescedFilter
    rw [oddPolyShiftSeries_coalescedFilter_eq]
    exact hgt

/-- **Unconditional `ζ, ζ', ζ''`-Free Third-and-Higher Eta-Jet Floor Across All `3 / 4 ≤ Re s`
(`cubicCoalesced_trace_nonpos_forces_third_eta_jet_floor`):**
for every `s : ℂ` with `3 / 4 ≤ s.re` (including all `3 / 4 ≤ Re s ≤ 69993 / 80000`), all three
lower jet coefficients `j ∈ {0, 1, 2}` (`η_2`, `η_2'`, `η_2''`) of `cubicCoalescedFilter` vanish
identically, and `(trace cubicCoalescedFilter ⟨s, _⟩).re ≤ 0` forces
`1 / 45 < ∑_{k=0}^{17} C(17, k) (3 / 40)^k ‖η_2^{(3+k)}(s)‖`. -/
theorem cubicCoalesced_trace_nonpos_forces_third_eta_jet_floor
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    let s_pos : AdjacentEnergyFilter.Positive := ⟨s, by linarith only [hs]⟩
    (shiftedTaylorPoly cubicCoalescedFilter).coeff 0 = 0 ∧
    (shiftedTaylorPoly cubicCoalescedFilter).coeff 1 = 0 ∧
    (shiftedTaylorPoly cubicCoalescedFilter).coeff 2 = 0 ∧
    ((AdjacentEnergyFilter.trace cubicCoalescedFilter s_pos).re ≤ 0 →
      (1 / 45 : ℝ) < coalescedHigherEtaJetNorm 3 17 (3 / 40) s) ∧
    (coalescedHigherEtaJetNorm 3 17 (3 / 40) s ≤ 1 / 45 →
      0 < (AdjacentEnergyFilter.trace cubicCoalescedFilter s_pos).re) := by
  intro s_pos
  have hvan := (adjacentEnergy_trace_coalescedFilter_eq 3 17 (3 / 40) s_pos).1
  have hfl := coalesced_trace_nonpos_forces_jet_floor_of_shift_gt
    (m := 3) (r := 17) (a := 3 / 40) (c₀ := 1 / 45) (by norm_num) (by linarith only [hs])
    (re_oddPolyShiftSeries_cubicCoalesced_gt_one_div_45 hs).2
  exact ⟨hvan 0 (by omega), hvan 1 (by omega), hvan 2 (by omega), hfl.1, hfl.2⟩

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet

#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.antitone_and_nonneg_polySum_mul_exp
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.adjacentEnergy_trace_coalescedFilter_eq
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.re_oddPolyShiftSeries_criticalLineCoalesced_gt_one_div_36
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.criticalLineCoalesced_trace_nonpos_forces_higher_eta_jet_floor
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.nontrivialZetaZero_pair_forces_higher_eta_jet_floor
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.re_oddPolyShiftSeries_cubicCoalesced_gt_one_div_45
#print axioms GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CoalescedEtaJet.cubicCoalesced_trace_nonpos_forces_third_eta_jet_floor

end
