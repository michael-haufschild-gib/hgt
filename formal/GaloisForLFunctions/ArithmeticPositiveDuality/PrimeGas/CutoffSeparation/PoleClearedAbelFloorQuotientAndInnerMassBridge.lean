import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.SelbergJordanMollifierAndL2VsLinearDichotomy
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ReflectedVaughan.JetClearedBarbanVehovVaughanDecoupling
import GaloisForLFunctions.ArithmeticInnerFunctionTheory.MollifiedLogDilationBridge
import GaloisForLFunctions.ArithmeticInnerFunctionTheory.TheInnerMassIsAMollifierInfimum
import GaloisForLFunctions.RHTower.BalazardSaiasYorMollifierClass

/-!
# Pole-Cleared Poisson–Abel vs. Diagonal Bohr-`L²` Phase Transition, Discrete Floor-Quotient Inner-Mass Identity, and the Pure Floor-Quotient `RiemannHypothesis` Equivalence

This module connects `ArithmeticInnerFunctionTheory` (`innerField`, `integral_dirichletPoly_norm_sq_poisson`,
`dirichletGram_eq_abel_squares`), `RHTower` (`fractGram`, `BalazardSaiasYorMollifierClass`), Cycle 26's
Selberg–Jordan real-axis mollifiers (`selbergJordanWeight`), and Cycle 24's two-octave jet-cleared
Barban–Vehov Möbius weights (`jetClearedMoebius`):

1. **General-exponent Selberg–Jordan evaluation and the `s = 1` hyperplane phase transition between
   Poisson–Abel `L²(P₁)` and diagonal Bohr-`L²`
   (`sum_selbergJordanWeight_any_rpow_eq`, `selbergJordanWeight_two_poleSum_pos`,
   `tendsto_poissonAbelEnergy_atTop_of_poleSum_ne_zero`,
   `tendsto_poissonAbelEnergy_of_poleSum_eq_zero`,
   `bddAbove_poissonAbelEnergy_iff_poleSum_eq_zero`)**:
   - For every `σ > 1 / 2`, `D ≥ 1`, and `α ∈ ℝ`,
     `∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-α} = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} μ(r) J_{2σ - α}(r) / J_{2σ}(r)`.
     At `D = 2`, `σ = 1 / 2 + δ` (`δ > 0`), `∑_{d=1}^2 λ_{2, 1/2 + δ}(d) / d > 0`.
   - Across the entire critical line and right critical strip `δ ∈ [0, 1 / 2]` (`σ = 1 / 2 + δ ∈ [1 / 2, 1]`),
     the finite-prefix Poisson–Hardy energy `poissonAbelEnergy D M δ c` of `(1 * c)` diverges to `+∞`
     as `M → ∞` whenever `∑_{1 ≤ d ≤ D} c(d) / d ≠ 0` (including `λ_{2, 1/2 + δ}`, despite its
     uniformly bounded diagonal Bohr-`L²` energy), and converges across **all** `δ ≥ 0` whenever
     `∑_{1 ≤ d ≤ D} c(d) / d = 0`.

2. **Exact collapse of the critical-line `ζ`-mollified mean square and `fractGram` to the pure integer
   floor-quotient series (`poleCleared_criticalLine_meanSquare_eq_floorSeries`)**:
   - Whenever `∑_{1 ≤ d ≤ D} c(d) / d = 0`, `∑_{1 ≤ d ≤ D} c(d) {x / d}` vanishes identically on
     `(0, 1)` and is piecewise constant (`= -∑_{1 ≤ d ≤ D} c(d) ⌊k / d⌋`) on every integer interval
     `[k, k + 1)` (`k ≥ 1`), collapsing `∫_ℝ ‖ζ(1/2 + iτ) ∑_{d=1}^D c(d) d^{-(1/2 + iτ)}‖² P₁(τ) dτ`
     and `∑_{m, n ≤ D} c(m) c(n) fractGram m n` identically to the integer floor-quotient series
     `∑'_{k : ℕ} (1 / ((k + 1)(k + 2))) (∑_{1 ≤ d ≤ D} c(d) ⌊(k + 1) / d⌋)²`.

3. **Full-multiplicity log-derivative inner-mass floor `exp(2 · innerField 1)` and sub-horizon `[1, V]`
   Möbius telescoping (`exp_two_innerField_mul_sq_le_poleClearedFloorSeries`,
   `poleClearedFloorSeries_eq_head_add_tail_of_moebius_prefix`,
   `exp_two_innerField_sub_one_le_jetClearedMoebius_tail`)**:
   - On the pole-cleared hyperplane `∑_{1 ≤ d ≤ D} c(d) / d = 0`, Poisson–Jensen on `bdMollifier`
     combined with `integral_log_zeta_poisson_eq` yields the full-multiplicity lower bound
     `(∑_{1 ≤ d ≤ D} c(d) (log d) / d)² exp(2 · innerField 1) ≤ poleClearedFloorSeries D c`.
   - Whenever `c(d) = μ(d)` on `1 ≤ d ≤ V`, the head `1 ≤ k ≤ V` telescopes identically to
     `1 - 1 / (V + 1)`, isolating `exp(2 · innerField 1) - 1` inside the `k > V` floor-quotient tail
     of `jetClearedMoebius V`.

4. **Bypassing the `49 / 48` Dirichlet-polynomial Gram barrier and the pure integer floor-quotient
   `RiemannHypothesis` equivalence (`riemannHypothesis_iff_poleClearedFloorSeries_lt`,
   `riemannHypothesis_iff_isGLB_poleClearedFloorValueSet_one`)**:
   - Unlike un-cleared Dirichlet polynomials (`fractGram_form_ge`: ratio `≥ 49 / 48`), pole-and-slope-cleared
     finite real Dirichlet weights (`∑_{d=1}^D c(d) / d = 0`, `-∑_{d=1}^D c(d) (log d) / d = 1`) have
     floor-quotient series infimum equal to `1` if and only if `RiemannHypothesis` holds.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Finset MeasureTheory Real Set
open scoped BigOperators Topology

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Definitions and Basic Identities -/

/-- Divisor convolution `(1 * c_{≤ D})(m) = ∑_{1 ≤ d ≤ D, d ∣ m} c(d)` of a finite weight `c` on `[1, D]`. -/
def convolvedWeight (D : ℕ) (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), c d

/-- Shifted Abel prefix sum `S_k(c, δ) = ∑_{1 ≤ m ≤ k} (1 * c_{≤ D})(m) m^{-δ}`. -/
def abelPrefixSum (D : ℕ) (c : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, convolvedWeight D c m * (m : ℝ) ^ (-δ)

/-- Unweighted integer floor-quotient prefix `S_k(c) = ∑_{1 ≤ d ≤ D} c(d) ⌊k / d⌋`. -/
def floorQuotientPrefix (D : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 D, c d * ((k / d : ℕ) : ℝ)

/-- Finite-prefix Poisson–Hardy `L²(P₁)` energy of `(1 * c_{≤ D})` on `Re s = 1 / 2 + δ`. -/
def poissonAbelEnergy (D M : ℕ) (δ : ℝ) (c : ℕ → ℝ) : ℝ :=
  ∫ τ : ℝ,
    ‖GaloisForLFunctions.ArithmeticInnerFunctionTheory.realDirichletPoly M (convolvedWeight D c)
        (1 / 2 + (δ : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 *
      _root_.RHTower.halfPlanePoissonKernel 1 τ

/-- Infinite discrete integer floor-quotient series
`∑'_{k : ℕ} (1 / (k + 1) - 1 / (k + 2)) (∑_{1 ≤ d ≤ D} c(d) ⌊(k + 1) / d⌋)²`. -/
def poleClearedFloorSeries (D : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2

/-- Value set of `poleClearedFloorSeries D c` across all pole-and-slope-cleared finite real weights
(`∑_{1 ≤ d ≤ D} c(d) / d = 0` and `-∑_{1 ≤ d ≤ D} c(d) (log d) / d = 1`). -/
def poleClearedFloorValueSet : Set ℝ :=
  {v : ℝ | ∃ (D : ℕ) (c : ℕ → ℝ),
    1 ≤ D ∧
    (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 ∧
    -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1 ∧
    v = poleClearedFloorSeries D c}

/-- Exact divisor-grouping identity `abelPrefixSum D c δ k = ∑_{1 ≤ d ≤ D} c(d) d^{-δ} ∑_{1 ≤ q ≤ ⌊k / d⌋} q^{-δ}`. -/
lemma abelPrefixSum_eq_sum_quotients (D : ℕ) (c : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    abelPrefixSum D c δ k =
      ∑ d ∈ Finset.Icc 1 D, c d * (d : ℝ) ^ (-δ) *
        ∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ) := by
  unfold abelPrefixSum convolvedWeight
  have hlhs :
      (∑ m ∈ Finset.Icc 1 k,
          (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), c d) * (m : ℝ) ^ (-δ)) =
        ∑ p ∈ (Finset.Icc 1 k).sigma (fun m => (Finset.Icc 1 D).filter (fun d => d ∣ m)),
          c p.2 * (p.1 : ℝ) ^ (-δ) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
  have hrhs :
      (∑ d ∈ Finset.Icc 1 D, c d * (d : ℝ) ^ (-δ) *
          ∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ)) =
        ∑ r ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (k / d)),
          c r.1 * ((r.1 * r.2 : ℕ) : ℝ) ^ (-δ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg q)]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun r => ⟨r.1 * r.2, r.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hp
    obtain ⟨hm, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hd_icc, hd_m⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd_icc
    exact Finset.mem_sigma.mpr ⟨hd_icc,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm1 hd_m) hd1, Nat.div_le_div_right hmk⟩⟩
  · rintro ⟨d, q⟩ hr
    obtain ⟨hd_icc, hq⟩ := Finset.mem_sigma.mp hr
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd_icc
    obtain ⟨hq1, hq_hi⟩ := Finset.mem_Icc.mp hq
    have hdq_le : d * q ≤ k := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hq_hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1, hdq_le⟩,
      Finset.mem_filter.mpr ⟨hd_icc, dvd_mul_right d q⟩⟩
  · rintro ⟨m, d⟩ hp
    obtain ⟨_, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hd_m⟩ := Finset.mem_filter.mp hd
    exact Sigma.ext (Nat.mul_div_cancel' hd_m) (heq_of_eq rfl)
  · rintro ⟨d, q⟩ hr
    obtain ⟨hd_icc, _⟩ := Finset.mem_sigma.mp hr
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd_icc
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hd1))
  · rintro ⟨m, d⟩ hp
    obtain ⟨_, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hd_m⟩ := Finset.mem_filter.mp hd
    dsimp only
    rw [Nat.mul_div_cancel' hd_m]

/-- At `δ = 0`, `abelPrefixSum D c 0 k = floorQuotientPrefix D c k`. -/
lemma abelPrefixSum_zero_eq_floorQuotientPrefix (D : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    abelPrefixSum D c 0 k = floorQuotientPrefix D c k := by
  rw [abelPrefixSum_eq_sum_quotients]
  unfold floorQuotientPrefix
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [neg_zero, Real.rpow_zero, mul_one, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]

/-- Exact Abel square decomposition of `poissonAbelEnergy D M δ c` (`M ≥ 1`). -/
lemma poissonAbelEnergy_eq_abel_squares {M : ℕ} (hM : 1 ≤ M) (D : ℕ) (δ : ℝ) (c : ℕ → ℝ) :
    poissonAbelEnergy D M δ c =
      (abelPrefixSum D c δ M) ^ 2 / (M : ℝ) +
        ∑ k ∈ Finset.Icc 1 (M - 1),
          (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (abelPrefixSum D c δ k) ^ 2) := by
  unfold poissonAbelEnergy
  rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.integral_dirichletPoly_norm_sq_poisson,
    GaloisForLFunctions.ArithmeticInnerFunctionTheory.dirichletGram_eq_abel_squares hM
      (fun m => convolvedWeight D c m * (m : ℝ) ^ (-δ))]
  rfl

/-! ### Part 2: General-Exponent Selberg–Jordan Evaluation and the `s = 1` Hyperplane Phase Transition -/

private lemma jordanRpow_eq_sum_divisors (a : ℝ) (r : ℕ) :
    jordanRpow a r =
      ∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) * (d : ℝ) ^ a := by
  unfold jordanRpow
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_left_divisors, Finset.sum_map]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
  dsimp only [powAF]
  change (ArithmeticFunction.moebius (r / d) : ℝ) * (if d = 0 then 0 else (d : ℝ) ^ a) = _
  rw [if_neg hd0]

/-- **General-exponent finite Jordan–Selberg identity (`D ≥ 1`, `σ > 0`, `α ∈ ℝ`):**
`∑_{1 ≤ d ≤ D} λ_{D, σ}(d) d^{-α} = G_D(2σ)⁻¹ ∑_{1 ≤ r ≤ D} μ(r) J_{2σ - α}(r) / J_{2σ}(r)`. -/
theorem sum_selbergJordanWeight_any_rpow_eq
    {D : ℕ} (_hD : 1 ≤ D) {σ : ℝ} (_hσ : 0 < σ) (α : ℝ) :
    (∑ d ∈ Finset.Icc 1 D, selbergJordanWeight D σ d * (d : ℝ) ^ (-α)) =
      (1 / selbergJordanMass D σ) *
        ∑ r ∈ Finset.Icc 1 D,
          (ArithmeticFunction.moebius r : ℝ) * jordanRpow (2 * σ - α) r / jordanRpow (2 * σ) r := by
  have hc_d : ∀ d ∈ Finset.Icc 1 D,
      selbergJordanWeight D σ d * (d : ℝ) ^ (-α) =
        (1 / selbergJordanMass D σ) *
          ∑ k ∈ Finset.Icc 1 (D / d),
            (d : ℝ) ^ (2 * σ - α) * (ArithmeticFunction.moebius k : ℝ) *
              ((ArithmeticFunction.moebius (d * k) : ℝ) / jordanRpow (2 * σ) (d * k)) := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    unfold selbergJordanWeight
    rw [if_pos ⟨hd1, hdD⟩]
    have hpow : (d : ℝ) ^ (2 * σ) * (d : ℝ) ^ (-α) = (d : ℝ) ^ (2 * σ - α) := by
      rw [← Real.rpow_add hd_pos, ← sub_eq_add_neg]
    calc ((d : ℝ) ^ (2 * σ) / selbergJordanMass D σ) *
            (∑ k ∈ Finset.Icc 1 (D / d),
              ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d * k) : ℝ)) /
                jordanRpow (2 * σ) (d * k)) * (d : ℝ) ^ (-α)
        = (1 / selbergJordanMass D σ) *
            (((d : ℝ) ^ (2 * σ) * (d : ℝ) ^ (-α)) *
              ∑ k ∈ Finset.Icc 1 (D / d),
                ((ArithmeticFunction.moebius k : ℝ) * (ArithmeticFunction.moebius (d * k) : ℝ)) /
                  jordanRpow (2 * σ) (d * k)) := by ring
      _ = _ := by
          rw [hpow, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hc_d, ← Finset.mul_sum]
  congr 1
  have hlhs :
      (∑ d ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 (D / d),
          (d : ℝ) ^ (2 * σ - α) * (ArithmeticFunction.moebius k : ℝ) *
            ((ArithmeticFunction.moebius (d * k) : ℝ) / jordanRpow (2 * σ) (d * k))) =
        ∑ p ∈ (Finset.Icc 1 D).sigma (fun d => Finset.Icc 1 (D / d)),
          (p.1 : ℝ) ^ (2 * σ - α) * (ArithmeticFunction.moebius p.2 : ℝ) *
            ((ArithmeticFunction.moebius (p.1 * p.2) : ℝ) / jordanRpow (2 * σ) (p.1 * p.2)) := by
    rw [Finset.sum_sigma]
  have hrhs :
      (∑ r ∈ Finset.Icc 1 D,
          (ArithmeticFunction.moebius r : ℝ) * jordanRpow (2 * σ - α) r / jordanRpow (2 * σ) r) =
        ∑ q ∈ (Finset.Icc 1 D).sigma (fun r => r.divisors),
          (q.2 : ℝ) ^ (2 * σ - α) * (ArithmeticFunction.moebius (q.1 / q.2) : ℝ) *
            ((ArithmeticFunction.moebius q.1 : ℝ) / jordanRpow (2 * σ) q.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [jordanRpow_eq_sum_divisors (2 * σ - α) r, mul_div_assoc,
      mul_comm (ArithmeticFunction.moebius r : ℝ), div_mul_eq_mul_div,
      mul_div_assoc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hp
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
    have hdk_D : d * k ≤ D := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hk_hi
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hk1, hdk_D⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d k, Nat.ne_zero_of_lt (Nat.mul_pos hd1 hk1)⟩⟩
  · rintro ⟨r, d⟩ hq
    obtain ⟨hr, hd_div⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hr1, hrD⟩ := Finset.mem_Icc.mp hr
    obtain ⟨hd_r, _⟩ := Nat.mem_divisors.mp hd_div
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_r hr1
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hr1 hd_r).trans hrD⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr1 hd_r) hd1, Nat.div_le_div_right hrD⟩⟩
  · rintro ⟨d, k⟩ hp
    obtain ⟨hd, _⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right k hd1))
  · rintro ⟨r, d⟩ hq
    obtain ⟨_, hd_div⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hd_r, _⟩ := Nat.mem_divisors.mp hd_div
    exact Sigma.ext (Nat.mul_div_cancel' hd_r) (heq_of_eq rfl)
  · rintro ⟨d, k⟩ hp
    obtain ⟨hd, _⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    dsimp only
    rw [Nat.mul_div_right k hd1]

/-- **Strict positivity of the `s = 1` pole sum for `selbergJordanWeight 2 (1 / 2 + δ)` (`δ > 0`):**
`∑_{d=1}^2 λ_{2, 1/2 + δ}(d) / d = 2^{2δ} / ((2^{1 + 2δ} - 1) G_2(1 + 2δ)) > 0`. -/
theorem selbergJordanWeight_two_poleSum_pos {δ : ℝ} (hδ : 0 < δ) :
    (∑ d ∈ Finset.Icc 1 2, selbergJordanWeight 2 (1 / 2 + δ) d / (d : ℝ)) =
      (2 : ℝ) ^ (2 * δ) / (((2 : ℝ) ^ (1 + 2 * δ) - 1) * selbergJordanMass 2 (1 / 2 + δ)) ∧
    0 < ∑ d ∈ Finset.Icc 1 2, selbergJordanWeight 2 (1 / 2 + δ) d / (d : ℝ) := by
  have hconv : (∑ d ∈ Finset.Icc 1 2, selbergJordanWeight 2 (1 / 2 + δ) d / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 2, selbergJordanWeight 2 (1 / 2 + δ) d * (d : ℝ) ^ (-(1 : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hid := sum_selbergJordanWeight_any_rpow_eq (by decide : 1 ≤ 2) (by linarith : 0 < 1 / 2 + δ) 1
  rw [hconv, hid]
  have hexp1 : 2 * (1 / 2 + δ) - 1 = 2 * δ := by ring
  have hexp2 : 2 * (1 / 2 + δ) = 1 + 2 * δ := by ring
  rw [hexp1, hexp2]
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hJ1 : ∀ a : ℝ, jordanRpow a 1 = 1 := fun a => by
    rw [jordanRpow_eq_sum_divisors]; simp
  have hJ2 : ∀ a : ℝ, jordanRpow a 2 = (2 : ℝ) ^ a - 1 := fun a => by
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [jordanRpow_eq_sum_divisors, hdiv2, Finset.sum_pair (by decide),
      show 2 / 1 = 2 by decide, show 2 / 2 = 1 by decide,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      ArithmeticFunction.moebius_apply_one]
    push_cast; rw [Real.one_rpow]; ring
  have hG_pos : 0 < selbergJordanMass 2 (1 / 2 + δ) := by
    unfold selbergJordanMass
    rw [hexp2, h12, Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, hJ1, hJ2]
    have : (1 : ℝ) < (2 : ℝ) ^ (1 + 2 * δ) := Real.one_lt_rpow one_lt_two (by linarith)
    push_cast
    positivity
  have h2_gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 + 2 * δ) := Real.one_lt_rpow one_lt_two (by linarith)
  have hden_ne : (2 : ℝ) ^ (1 + 2 * δ) - 1 ≠ 0 := by linarith
  have heval :
      (1 / selbergJordanMass 2 (1 / 2 + δ)) *
        (∑ r ∈ Finset.Icc 1 2,
          (ArithmeticFunction.moebius r : ℝ) * jordanRpow (2 * δ) r / jordanRpow (1 + 2 * δ) r) =
      (2 : ℝ) ^ (2 * δ) / (((2 : ℝ) ^ (1 + 2 * δ) - 1) * selbergJordanMass 2 (1 / 2 + δ)) := by
    have h2_split : (2 : ℝ) ^ (1 + 2 * δ) = 2 * (2 : ℝ) ^ (2 * δ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [h12, Finset.sum_pair (by decide), ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, hJ1, hJ1, hJ2, hJ2]
    push_cast
    field_simp [hden_ne, hG_pos.ne']
    rw [h2_split]; ring
  rw [heval]
  refine ⟨rfl, ?_⟩
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * δ) := Real.rpow_pos_of_pos zero_lt_two _
  have hden_pos : 0 < ((2 : ℝ) ^ (1 + 2 * δ) - 1) * selbergJordanMass 2 (1 / 2 + δ) :=
    mul_pos (by linarith) hG_pos
  exact div_pos hnum_pos hden_pos

/-- Elementary `p`-power partial-sum comparison on `δ ∈ [0, 1 / 2]`: for every `N ≥ 1`,
`|∑_{1 ≤ q ≤ N} q^{-δ} - N^{1 - δ} / (1 - δ)| ≤ 2`. -/
private lemma abs_sum_rpow_neg_sub_le_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) :
    |(∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-δ)) - (N : ℝ) ^ (1 - δ) / (1 - δ)| ≤ 2 := by
  have h1δ_ge : 1 / 2 ≤ 1 - δ := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  -- Upper bound: `∑_{1 ≤ q ≤ N} q^{-δ} ≤ 1 + ∫_1^N u^{-δ} du`.
  have hint_id : (∫ u in (1 : ℝ)..(N : ℝ), u ^ (-δ)) = ((N : ℝ) ^ (1 - δ) - 1) / (1 - δ) := by
    have hcont : IntervalIntegrable (fun u : ℝ => u ^ ((1 - δ) - 1)) volume (1 : ℝ) (N : ℝ) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hN_ge1
    have hd : ∀ u ∈ Set.uIcc (1 : ℝ) (N : ℝ),
        HasDerivAt (fun y : ℝ => y ^ (1 - δ) / (1 - δ)) (u ^ ((1 - δ) - 1)) u := by
      intro u hu; rw [Set.uIcc_of_le hN_ge1] at hu
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      exact ((Real.hasDerivAt_rpow_const (p := 1 - δ) (Or.inl hu0.ne')).div_const
        (1 - δ)).congr_deriv (mul_div_cancel_left₀ _ h1δ_pos.ne')
    rw [show (-δ : ℝ) = (1 - δ) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont,
      Real.one_rpow]
    ring
  -- Adjacent interval sum `∑_{q ∈ Ico 1 N} ∫_q^{q+1} u^{-δ} du = ∫_1^N u^{-δ} du`.
  have hadj : ∀ m : ℕ, 1 ≤ m →
      (∑ q ∈ Finset.Ico 1 m, ∫ u in (q : ℝ)..((q + 1 : ℕ) : ℝ), u ^ (-δ)) =
        ∫ u in (1 : ℝ)..(m : ℝ), u ^ (-δ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-δ)) volume (1 : ℝ) (m : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith [hu.1] : u ≠ 0)).intervalIntegrable_of_Icc (Nat.one_le_cast.mpr hm)
      have h2 : IntervalIntegrable (fun u : ℝ => u ^ (-δ)) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
            linarith [hm1, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc
          (Nat.cast_le.mpr (Nat.le_succ m))
      exact intervalIntegral.integral_add_adjacent_intervals (μ := volume) h1 h2
  -- Upper bound via `(q + 1)^{-δ} ≤ ∫_q^{q+1} u^{-δ} du` for `q ∈ Ico 1 N`.
  have hup : (∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-δ)) ≤ 1 + (∫ u in (1 : ℝ)..(N : ℝ), u ^ (-δ)) := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow, ← hadj N hN]
    refine add_le_add le_rfl ?_
    have hbij : (∑ q ∈ Finset.Icc 2 N, (q : ℝ) ^ (-δ)) =
        ∑ r ∈ Finset.Ico 1 N, ((r + 1 : ℕ) : ℝ) ^ (-δ) := by
      refine Finset.sum_nbij' (fun q => q - 1) (fun r => r + 1) ?_ ?_ ?_ ?_ ?_
      · intro q hq; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hq; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro r hr; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro q hq; have := (Finset.mem_Icc.mp hq).1; omega
      · intro _ _; omega
      · intro q hq; have := (Finset.mem_Icc.mp hq).1; rw [Nat.sub_add_cancel (by omega)]
    rw [hbij]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Ico.mp hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hle_r : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ r)
    have hci : IntervalIntegrable (fun u : ℝ => u ^ (-δ)) volume (r : ℝ) ((r + 1 : ℕ) : ℝ) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith [hr_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_r
    have hm := intervalIntegral.integral_mono_on (μ := volume) hle_r intervalIntegrable_const hci fun u hu =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hr_pos hu.1) hu.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 by push_cast; ring, one_mul] at hm
    exact hm
  -- Lower bound via `∫_q^{q+1} u^{-δ} du ≤ q^{-δ}` on `Ico 1 N`, plus `N^{-δ} ≥ 0`.
  have hlo : (∫ u in (1 : ℝ)..(N : ℝ), u ^ (-δ)) ≤ ∑ q ∈ Finset.Icc 1 N, (q : ℝ) ^ (-δ) := by
    rw [← hadj N hN]
    have hsub : Finset.Ico 1 N ⊆ Finset.Icc 1 N := Finset.Ico_subset_Icc_self
    refine (Finset.sum_le_sum fun r hr => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) _)
    obtain ⟨hr1, _⟩ := Finset.mem_Ico.mp hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hle_r : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ r)
    have hci : IntervalIntegrable (fun u : ℝ => u ^ (-δ)) volume (r : ℝ) ((r + 1 : ℕ) : ℝ) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
        Or.inl (by linarith [hr_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hle_r
    have hm := intervalIntegral.integral_mono_on (μ := volume) hle_r hci intervalIntegrable_const fun u hu =>
      Real.rpow_le_rpow_of_nonpos hr_pos hu.1 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 by push_cast; ring, one_mul] at hm
    exact hm
  rw [hint_id] at hup hlo
  have hdiv_le2 : 1 / (1 - δ) ≤ 2 := by rw [div_le_iff₀ h1δ_pos]; linarith
  have hsplit_div : ((N : ℝ) ^ (1 - δ) - 1) / (1 - δ) =
      (N : ℝ) ^ (1 - δ) / (1 - δ) - 1 / (1 - δ) := sub_div _ _ _
  rw [hsplit_div] at hup hlo
  rw [abs_le]
  have hdiv_ge1 : 1 ≤ 1 / (1 - δ) := (one_le_div h1δ_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Critical-strip Poisson–Abel divergence off the pole-cleared hyperplane (`δ ∈ [0, 1 / 2]`):**
for every `D ≥ 1`, every `c : ℕ → ℝ` with `∑_{1 ≤ d ≤ D} c(d) / d ≠ 0`, and every
`δ ∈ [0, 1 / 2]` (`σ = 1 / 2 + δ ∈ [1 / 2, 1]`), `M ↦ poissonAbelEnergy D M δ c` diverges to `+∞`. -/
theorem tendsto_poissonAbelEnergy_atTop_of_poleSum_ne_zero
    {D : ℕ} (hD : 1 ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2) :
    Tendsto (fun M : ℕ => poissonAbelEnergy D M δ c) atTop atTop := by
  set A₁ : ℝ := ∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)
  have hA_pos : 0 < |A₁| := abs_pos.mpr hpole
  have h1δ_pos : 0 < 1 - δ := by linarith
  set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
  have hBc_nn : 0 ≤ B_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Show `|abelPrefixSum D c δ k - (A₁ / (1 - δ)) * k^{1 - δ}| ≤ 4 * B_c` for all `k ≥ D`.
  have hSk_approx : ∀ k : ℕ, D ≤ k →
      |abelPrefixSum D c δ k - (A₁ / (1 - δ)) * (k : ℝ) ^ (1 - δ)| ≤ 4 * B_c := by
    intro k hkD
    have hk1 : 1 ≤ k := le_trans hD hkD
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [abelPrefixSum_eq_sum_quotients]
    have hA_expand : (A₁ / (1 - δ)) * (k : ℝ) ^ (1 - δ) =
        ∑ d ∈ Finset.Icc 1 D, c d * (d : ℝ) ^ (-δ) * (((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ)) := by
      dsimp only [A₁]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      rw [Real.div_rpow hk_pos.le hd_pos.le]
      have hd_comb : (d : ℝ) ^ (-δ) / (d : ℝ) ^ (1 - δ) = 1 / (d : ℝ) := by
        have : (d : ℝ) ^ (1 - δ) = (d : ℝ) ^ (-δ) * (d : ℝ) := by
          rw [show (1 : ℝ) - δ = -δ + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
        rw [this, div_mul_eq_div_div, div_self (Real.rpow_pos_of_pos hd_pos _).ne']
      calc c d / (d : ℝ) / (1 - δ) * (k : ℝ) ^ (1 - δ)
          = c d * (1 / (d : ℝ)) * ((k : ℝ) ^ (1 - δ) / (1 - δ)) := by ring
        _ = c d * ((d : ℝ) ^ (-δ) / (d : ℝ) ^ (1 - δ)) * ((k : ℝ) ^ (1 - δ) / (1 - δ)) := by
            rw [hd_comb]
        _ = c d * (d : ℝ) ^ (-δ) * ((k : ℝ) ^ (1 - δ) / (d : ℝ) ^ (1 - δ) / (1 - δ)) := by ring
    rw [hA_expand, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 D, (c d * (d : ℝ) ^ (-δ) * (∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ)) -
            c d * (d : ℝ) ^ (-δ) * (((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ)))|
        ≤ ∑ d ∈ Finset.Icc 1 D, |c d| * 4 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hqd1 : 1 ≤ k / d := Nat.div_pos (le_trans hdD hkD) hd1
          rw [← mul_sub, abs_mul, abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]
          have hd_le1 : (d : ℝ) ^ (-δ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hd1) (by linarith)
          have herr1 := abs_sum_rpow_neg_sub_le_two hδ0 hδ_half hqd1
          -- Bound `|((k / d : ℕ) : ℝ)^{1 - δ} - (k / d : ℝ)^{1 - δ}| / (1 - δ) ≤ 2`.
          have hfl_le : ((k / d : ℕ) : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
            Nat.cast_div_le
          have hfl_gt : (k : ℝ) / (d : ℝ) ≤ ((k / d : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hd_pos]
            have hlt : k < d * (k / d + 1) := by
              have hdiv := Nat.div_add_mod k d
              have hmod := Nat.mod_lt k hd1
              rw [mul_add, mul_one]; omega
            have hcast : (k : ℝ) ≤ (d : ℝ) * (((k / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
            linarith
          -- Concavity / subadditivity on `u ≥ 1`, `1 - δ ∈ (0, 1]`: `(u + 1)^{1 - δ} - u^{1 - δ} ≤ 1`.
          have hrpow_gap : ((k : ℝ) / (d : ℝ)) ^ (1 - δ) - ((k / d : ℕ) : ℝ) ^ (1 - δ) ≤ 1 := by
            set u : ℝ := ((k / d : ℕ) : ℝ)
            have hu1 : 1 ≤ u := Nat.one_le_cast.mpr hqd1
            have hle_u1 : ((k : ℝ) / (d : ℝ)) ^ (1 - δ) ≤ (u + 1) ^ (1 - δ) :=
              Real.rpow_le_rpow (div_nonneg hk_pos.le hd_pos.le) hfl_gt h1δ_pos.le
            -- Mean value on `y ↦ y^{1 - δ}` over `[u, u + 1]`.
            have hci : IntervalIntegrable (fun y : ℝ => (1 - δ) * y ^ (-δ)) volume u (u + 1) :=
              (continuousOn_const.mul (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id)
                fun y hy => Or.inl (by linarith [hu1, hy.1] : y ≠ 0))).intervalIntegrable_of_Icc
                (by linarith)
            have hd_y : ∀ y ∈ Set.uIcc u (u + 1),
                HasDerivAt (fun z : ℝ => z ^ (1 - δ)) ((1 - δ) * y ^ (-δ)) y := by
              intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
              have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (hu1.trans hy.1)
              simpa [show (1 - δ) - 1 = -δ by ring] using
                Real.hasDerivAt_rpow_const (x := y) (p := 1 - δ) (Or.inl hy0.ne')
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_y hci
            have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u + 1)
              hci (intervalIntegrable_const (c := (1 : ℝ))) fun y hy => by
                have hy1 : 1 ≤ y := hu1.trans hy.1
                have hy_pow : y ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)
                nlinarith
            rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_one] at hm
            linarith
          have hrpow_nn : 0 ≤ ((k : ℝ) / (d : ℝ)) ^ (1 - δ) - ((k / d : ℕ) : ℝ) ^ (1 - δ) :=
            sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le h1δ_pos.le)
          have herr2 : |((k / d : ℕ) : ℝ) ^ (1 - δ) / (1 - δ) -
              ((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ)| ≤ 2 := by
            rw [← sub_div, abs_div, abs_of_pos h1δ_pos, abs_sub_comm, abs_of_nonneg hrpow_nn,
              div_le_iff₀ h1δ_pos]
            linarith
          have htot4 : |(∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ)) -
              ((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ)| ≤ 4 :=
            (abs_sub_le (∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ))
              (((k / d : ℕ) : ℝ) ^ (1 - δ) / (1 - δ))
              (((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ))).trans (by linarith)
          calc |c d| * (d : ℝ) ^ (-δ) *
                |(∑ q ∈ Finset.Icc 1 (k / d), (q : ℝ) ^ (-δ)) -
                  ((k : ℝ) / (d : ℝ)) ^ (1 - δ) / (1 - δ)|
              ≤ |c d| * 1 * 4 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hd_le1 (abs_nonneg _)) htot4
                  (abs_nonneg _) (by positivity)
            _ = |c d| * 4 := by ring
      _ = 4 * B_c := by dsimp only [B_c]; rw [← Finset.sum_mul]; ring
  -- Choose `K₀ ≥ D` where `(|A₁| / (2 * (1 - δ))) * k^{1 - δ} ≥ 4 * B_c` for all `k ≥ K₀`.
  have hlim_k : Tendsto (fun k : ℕ => (|A₁| / (2 * (1 - δ))) * (k : ℝ) ^ (1 - δ)) atTop atTop :=
    ((tendsto_rpow_atTop h1δ_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop D).and (hlim_k.eventually_ge_atTop (4 * B_c)))
  set c_pos : ℝ := (|A₁| / (2 * (1 - δ))) ^ 2 / 2
  have hc_pos : 0 < c_pos := by dsimp only [c_pos]; positivity
  -- Lower-bound each term `(((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * S_k²) ≥ c_pos / k` for `k ≥ K₀`.
  have hterm_ge : ∀ k : ℕ, K₀ ≤ k →
      c_pos * (1 / (k : ℝ)) ≤
        (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (abelPrefixSum D c δ k) ^ 2) := by
    intro k hkK
    obtain ⟨hkD, hk_large⟩ := hK₀ k hkK
    have hk1 : 1 ≤ k := le_trans hD hkD
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSk_ge : (|A₁| / (2 * (1 - δ))) * (k : ℝ) ^ (1 - δ) ≤ |abelPrefixSum D c δ k| := by
      have h1 := hSk_approx k hkD
      have h2 : |A₁ / (1 - δ) * (k : ℝ) ^ (1 - δ)| =
          (|A₁| / (1 - δ)) * (k : ℝ) ^ (1 - δ) := by
        rw [abs_mul, abs_div, abs_of_pos h1δ_pos,
          abs_of_pos (Real.rpow_pos_of_pos hk_pos _)]
      have h3 := abs_sub_abs_le_abs_sub ((A₁ / (1 - δ)) * (k : ℝ) ^ (1 - δ)) (abelPrefixSum D c δ k)
      rw [abs_sub_comm, h2] at h3
      have hsplit2 : (|A₁| / (1 - δ)) * (k : ℝ) ^ (1 - δ) =
          2 * ((|A₁| / (2 * (1 - δ))) * (k : ℝ) ^ (1 - δ)) := by
        field_simp [h1δ_pos.ne']
      linarith
    have hsq_ge : ((|A₁| / (2 * (1 - δ))) ^ 2) * (k : ℝ) ^ (2 - 2 * δ) ≤
        (abelPrefixSum D c δ k) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hSk_ge 2
      rw [sq_abs, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 - δ)) 2,
        ← Real.rpow_mul hk_pos.le, show (1 - δ) * (2 : ℕ) = 2 - 2 * δ by push_cast; ring] at hsq
      exact hsq
    have hinv_diff : (1 : ℝ) / (2 * (k : ℝ) ^ 2) ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have hdiff_eq : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hk_pos.ne', hk1_pos.ne']
        try (push_cast; ring)
      rw [hdiff_eq]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
        push_cast; linarith
      nlinarith
    have hrpow_ge_k : (k : ℝ) ≤ (k : ℝ) ^ (2 - 2 * δ) := by
      conv_lhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk1) (by linarith)
    calc c_pos * (1 / (k : ℝ))
        = ((|A₁| / (2 * (1 - δ))) ^ 2) * (k : ℝ) * (1 / (2 * (k : ℝ) ^ 2)) := by
            dsimp only [c_pos]; field_simp [hk_pos.ne']
      _ ≤ ((|A₁| / (2 * (1 - δ))) ^ 2) * (k : ℝ) ^ (2 - 2 * δ) *
            ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow_ge_k (sq_nonneg _)) hinv_diff
            (by positivity) (by positivity)
      _ ≤ (abelPrefixSum D c δ k) ^ 2 * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hsq_ge (sub_nonneg.mpr (inv_anti₀ hk_pos (by exact_mod_cast (Nat.le_succ k))))
      _ = _ := mul_comm _ _
  -- Harmonic divergence `∑_{k ∈ Icc K₀ (M - 1)} 1 / k → +∞` as `M → ∞`.
  have hharm_top : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc K₀ (M - 1), (1 / (k : ℝ))) atTop atTop := by
    have hnot_sum : ¬ Summable (fun k : ℕ => (1 / (k : ℝ))) := Real.not_summable_one_div_natCast
    rw [Filter.tendsto_atTop]
    intro B
    have hex : ∃ N : ℕ, B + ∑ k ∈ Finset.range K₀, (1 / (k : ℝ)) <
        ∑ k ∈ Finset.range N, (1 / (k : ℝ)) := by
      by_contra hle; push Not at hle
      exact hnot_sum (summable_of_sum_range_le (fun _ => by positivity) hle)
    obtain ⟨N, hN⟩ := hex
    filter_upwards [eventually_ge_atTop (max N K₀ + 1)] with M hM
    have hNM : N + 1 ≤ M := le_trans (Nat.add_le_add_right (le_max_left N K₀) 1) hM
    have hsub : Finset.range N ⊆ Finset.range K₀ ∪ Finset.Icc K₀ (M - 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      by_cases hlt : k < K₀
      · exact Or.inl hlt
      · exact Or.inr ⟨Nat.not_lt.mp hlt, by omega⟩
    have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 / (k : ℝ)))
      hsub fun _ _ _ => by positivity
    have hdisj_u : Disjoint (Finset.range K₀) (Finset.Icc K₀ (M - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Icc] at hk2
      omega
    rw [Finset.sum_union hdisj_u] at hle_u
    linarith
  refine tendsto_atTop_mono' atTop ?_ (hharm_top.const_mul_atTop hc_pos)
  filter_upwards [eventually_ge_atTop (max K₀ 1 + 1)] with M hM
  have hM1 : 1 ≤ M := by omega
  rw [poissonAbelEnergy_eq_abel_squares hM1, Finset.mul_sum]
  have hsub_icc : Finset.Icc K₀ (M - 1) ⊆ Finset.Icc 1 (M - 1) := by
    intro k hk
    obtain ⟨hkK, hkM⟩ := Finset.mem_Icc.mp hk
    have hkD : D ≤ k := (hK₀ k hkK).1
    exact Finset.mem_Icc.mpr ⟨le_trans hD hkD, hkM⟩
  have hsum_ge :
      (∑ k ∈ Finset.Icc K₀ (M - 1), c_pos * (1 / (k : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 (M - 1), (((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) * (abelPrefixSum D c δ k) ^ 2) :=
    (Finset.sum_le_sum fun k hk => hterm_ge k (Finset.mem_Icc.mp hk).1).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc fun k hk _ => by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hk_pos (by exact_mod_cast (Nat.le_succ k))))
          (sq_nonneg _))
  have htop_nn : 0 ≤ (abelPrefixSum D c δ M) ^ 2 / (M : ℝ) := by positivity
  linarith

/-- Uniform prefix bound on the pole-cleared hyperplane: if `∑_{1 ≤ d ≤ D} c(d) / d = 0`, then
`|abelPrefixSum D c δ k| ≤ ∑_{1 ≤ d ≤ D} |c(d)|` uniformly across **all** `k ≥ 1` and **all** `δ ≥ 0`. -/
lemma abs_abelPrefixSum_le_of_poleSum_eq_zero
    (D : ℕ) {c : ℕ → ℝ} (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    (∀ k : ℕ, floorQuotientPrefix D c k = -(∑ d ∈ Finset.Icc 1 D, c d * Int.fract ((k : ℝ) / (d : ℝ)))) ∧
    (∀ (δ : ℝ), 0 ≤ δ → ∀ (k : ℕ), |abelPrefixSum D c δ k| ≤ ∑ d ∈ Finset.Icc 1 D, |c d|) := by
  have hfract_id : ∀ k : ℕ,
      floorQuotientPrefix D c k = -(∑ d ∈ Finset.Icc 1 D, c d * Int.fract ((k : ℝ) / (d : ℝ))) := by
    intro k
    unfold floorQuotientPrefix
    have hpt : ∀ d ∈ Finset.Icc 1 D,
        c d * ((k / d : ℕ) : ℝ) = c d * ((k : ℝ) / (d : ℝ)) - c d * Int.fract ((k : ℝ) / (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hfl_eq : (⌊(k : ℝ) / (d : ℝ)⌋ : ℝ) = ((k / d : ℕ) : ℝ) := by
        have h1 : ⌊(k : ℝ) / (d : ℝ)⌋ = ((k / d : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [Int.cast_natCast]; exact Nat.cast_div_le
          · rw [Int.cast_natCast, div_lt_iff₀ hd_pos]
            have hlt : k < d * (k / d + 1) := by
              have hdiv := Nat.div_add_mod k d
              have hmod := Nat.mod_lt k hd1
              rw [mul_add, mul_one]; omega
            have hcast : (k : ℝ) < (d : ℝ) * (((k / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            linarith
        rw [h1, Int.cast_natCast]
      unfold Int.fract
      rw [hfl_eq]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    have hlin0 : (∑ d ∈ Finset.Icc 1 D, c d * ((k : ℝ) / (d : ℝ))) = 0 := by
      have hc : ∀ d ∈ Finset.Icc 1 D, c d * ((k : ℝ) / (d : ℝ)) = (k : ℝ) * (c d / (d : ℝ)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hpole, mul_zero]
    rw [hlin0, zero_sub]
  refine ⟨hfract_id, fun δ hδ0 k => ?_⟩
  set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
  have hBc_nn : 0 ≤ B_c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0_le : ∀ j : ℕ, |abelPrefixSum D c 0 j| ≤ B_c := by
    intro j
    rw [abelPrefixSum_zero_eq_floorQuotientPrefix, hfract_id j, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg ((j : ℝ) / (d : ℝ)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [abelPrefixSum, hBc_nn]
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  -- Summation by parts on `abelPrefixSum D c δ k` from `S_j = abelPrefixSum D c 0 j`.
  have hsbp : ∀ m : ℕ, 1 ≤ m →
      abelPrefixSum D c δ m =
        abelPrefixSum D c 0 m * (m : ℝ) ^ (-δ) +
          ∑ j ∈ Finset.Icc 1 (m - 1),
            abelPrefixSum D c 0 j * ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h10 : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [h10, Finset.sum_empty, add_zero]
      unfold abelPrefixSum
      simp
    | succ m hm ih =>
      have hsplit_m : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_m : m + 1 ∉ Finset.Icc 1 m := by simp
      have hS_step : abelPrefixSum D c δ (m + 1) =
          abelPrefixSum D c δ m + convolvedWeight D c (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (-δ) := by
        unfold abelPrefixSum
        rw [hsplit_m, Finset.sum_insert hnot_m, add_comm]
      have hS0_step : convolvedWeight D c (m + 1) =
          abelPrefixSum D c 0 (m + 1) - abelPrefixSum D c 0 m := by
        unfold abelPrefixSum
        rw [hsplit_m, Finset.sum_insert hnot_m]
        simp
      have hsplit_j : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_j : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [show m + 1 - 1 = m by omega, hS_step, ih, hS0_step, hsplit_j, Finset.sum_insert hnot_j]
      ring
  rw [hsbp k hk1]
  -- Telescoping sum `(k : ℝ) ^ (-δ) + ∑_{j=1}^{k-1} (j^{-δ} - (j + 1)^{-δ}) = 1`.
  have htel : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (-δ) + (∑ j ∈ Finset.Icc 1 (m - 1), ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ))) = 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h10 : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [h10, Finset.sum_empty, add_zero, Nat.cast_one, Real.one_rpow]
    | succ m hm ih =>
      have hsplit_j : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_j : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [show m + 1 - 1 = m by omega, hsplit_j, Finset.sum_insert hnot_j]
      linarith
  have htri := abs_add_le (abelPrefixSum D c 0 k * (k : ℝ) ^ (-δ))
    (∑ j ∈ Finset.Icc 1 (k - 1),
      abelPrefixSum D c 0 j * ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ)))
  have h1 : |abelPrefixSum D c 0 k * (k : ℝ) ^ (-δ)| ≤ B_c * (k : ℝ) ^ (-δ) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    exact mul_le_mul_of_nonneg_right (hS0_le k) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have h2 : |∑ j ∈ Finset.Icc 1 (k - 1),
      abelPrefixSum D c 0 j * ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ))| ≤
      B_c * ∑ j ∈ Finset.Icc 1 (k - 1), ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hdiff_nn : 0 ≤ (j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ) :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hj_pos (by exact_mod_cast (Nat.le_succ j)) (by linarith))
    rw [abs_mul, abs_of_nonneg hdiff_nn]
    exact mul_le_mul_of_nonneg_right (hS0_le j) hdiff_nn
  calc |abelPrefixSum D c 0 k * (k : ℝ) ^ (-δ) +
        ∑ j ∈ Finset.Icc 1 (k - 1),
          abelPrefixSum D c 0 j * ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ))|
      ≤ B_c * ((k : ℝ) ^ (-δ) + ∑ j ∈ Finset.Icc 1 (k - 1), ((j : ℝ) ^ (-δ) - ((j + 1 : ℕ) : ℝ) ^ (-δ))) := by
        linarith
    _ = B_c := by rw [htel k hk1, mul_one]

/-- **Uniform all-shift Poisson–Abel convergence on the pole-cleared hyperplane (`δ ≥ 0`):**
whenever `∑_{1 ≤ d ≤ D} c(d) / d = 0`, `M ↦ poissonAbelEnergy D M δ c` converges across **every**
`δ ≥ 0` to `∑'_{k : ℕ} (((k + 1)⁻¹ - (k + 2)⁻¹) * (abelPrefixSum D c δ (k + 1))²) ≤ (∑_{d=1}^D |c(d)|)²`. -/
theorem tendsto_poissonAbelEnergy_of_poleSum_eq_zero
    (D : ℕ) {c : ℕ → ℝ} (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (abelPrefixSum D c δ (k + 1)) ^ 2) ∧
    Tendsto (fun M : ℕ => poissonAbelEnergy D M δ c) atTop
      (𝓝 (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
        (abelPrefixSum D c δ (k + 1)) ^ 2)) ∧
    (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
        (abelPrefixSum D c δ (k + 1)) ^ 2) ≤
      (∑ d ∈ Finset.Icc 1 D, |c d|) ^ 2 := by
  set B_c : ℝ := ∑ d ∈ Finset.Icc 1 D, |c d|
  have hS_le := (abs_abelPrefixSum_le_of_poleSum_eq_zero D hpole).2 δ hδ0
  let f : ℕ → ℝ := fun k =>
    (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (abelPrefixSum D c δ (k + 1)) ^ 2
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k => by
    dsimp only [f]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hk_pos (by exact_mod_cast (Nat.le_succ _)))) (sq_nonneg _)
  -- Telescoping majorant `∑_{k < N} f k ≤ B_c ^ 2`.
  have htel_inv : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) =
        1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hpartial_le : ∀ N : ℕ, (∑ k ∈ Finset.range N, f k) ≤ B_c ^ 2 := fun N => by
    calc ∑ k ∈ Finset.range N, f k
        ≤ ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * B_c ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
          have hsq : (abelPrefixSum D c δ (k + 1)) ^ 2 ≤ B_c ^ 2 := by
            rw [← sq_abs (abelPrefixSum D c δ (k + 1))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hS_le (k + 1)) 2
          exact mul_le_mul_of_nonneg_left hsq
            (sub_nonneg.mpr (inv_anti₀ hk_pos (by exact_mod_cast (Nat.le_succ _))))
      _ = (1 - ((N + 1 : ℕ) : ℝ)⁻¹) * B_c ^ 2 := by rw [← Finset.sum_mul, htel_inv N]
      _ ≤ 1 * B_c ^ 2 := mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (sq_nonneg _)
      _ = B_c ^ 2 := one_mul _
  have hsum : Summable f := summable_of_sum_range_le hf_nn hpartial_le
  have htsum_le : (∑' k : ℕ, f k) ≤ B_c ^ 2 :=
    Real.tsum_le_of_sum_range_le hf_nn hpartial_le
  -- Show `poissonAbelEnergy D M δ c → ∑' k, f k` as `M → ∞`.
  have htop_zero : Tendsto (fun M : ℕ => (abelPrefixSum D c δ M) ^ 2 / (M : ℝ)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun M : ℕ => B_c ^ 2 / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ hmaj
    filter_upwards [eventually_ge_atTop 1] with M hM
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
    rw [← sq_abs (abelPrefixSum D c δ M)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hS_le M) 2
  have hrange_lim : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M - 1), f k) atTop (𝓝 (∑' k : ℕ, f k)) := by
    have hsub1 : Tendsto (fun M : ℕ => M - 1) atTop atTop :=
      Filter.tendsto_atTop.mpr fun N => by
        filter_upwards [eventually_ge_atTop (N + 1)] with M hM; omega
    exact hsum.hasSum.tendsto_sum_nat.comp hsub1
  have hcomb := (htop_zero.add hrange_lim)
  rw [zero_add] at hcomb
  refine ⟨hsum, hcomb.congr' ?_, htsum_le⟩
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [poissonAbelEnergy_eq_abel_squares hM]
  congr 1
  refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
  · intro _ _; omega
  · intro j hj; have := (Finset.mem_Icc.mp hj).1; omega
  · intro _ _; rfl

/-- **Sharp `s = 1` hyperplane dichotomy for `poissonAbelEnergy` across `δ ∈ [0, 1 / 2]`:**
for every `D ≥ 1`, `c : ℕ → ℝ`, and `δ ∈ [0, 1 / 2]`, `M ↦ poissonAbelEnergy D M δ c` is bounded
above if and only if `∑_{1 ≤ d ≤ D} c(d) / d = 0`. -/
theorem bddAbove_poissonAbelEnergy_iff_poleSum_eq_zero
    {D : ℕ} (hD : 1 ≤ D) (c : ℕ → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2) :
    BddAbove (Set.range (fun M : ℕ => poissonAbelEnergy D M δ c)) ↔
      (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 := by
  refine ⟨fun ⟨B, hB⟩ => ?_, fun hpole => ?_⟩
  · by_contra hne
    have htop := tendsto_poissonAbelEnergy_atTop_of_poleSum_ne_zero hD hne hδ0 hδ_half
    obtain ⟨M, hgt⟩ := (htop.eventually_gt_atTop B).exists
    have hle_B : poissonAbelEnergy D M δ c ≤ B :=
      hB (Set.mem_range_self (f := fun M : ℕ => poissonAbelEnergy D M δ c) M)
    linarith
  · obtain ⟨_, hlim, _⟩ := tendsto_poissonAbelEnergy_of_poleSum_eq_zero D hpole hδ0
    exact hlim.bddAbove_range

/-! ### Part 3: Exact Collapse of the Critical-Line `ζ`-Mollified Mean Square and `fractGram` to `poleClearedFloorSeries` -/

/-- **Exact collapse of the critical-line `ζ`-mollified mean square and `fractGram` to the pure
integer floor-quotient series (`D ≥ 1`, `∑_{1 ≤ d ≤ D} c(d) / d = 0`):**
on the pole-cleared hyperplane, the critical-line Poisson second moment
`∫_ℝ ‖ζ(1/2 + iτ) ∑_{1 ≤ d ≤ D} c(d) d^{-(1/2 + iτ)}‖² P₁(τ) dτ`, the fractional-part Gram form
`∑_{1 ≤ m, n ≤ D} c(m) c(n) fractGram m n`, the `M → ∞` limit of `poissonAbelEnergy D M 0 c`, and
`poleClearedFloorSeries D c` are all identically equal. -/
theorem poleCleared_criticalLine_meanSquare_eq_floorSeries
    {D : ℕ} (hD : 1 ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    (∫ τ : ℝ,
        ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
          _root_.RHTower.halfPlanePoissonKernel 1 τ) =
      poleClearedFloorSeries D c ∧
    (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, c m * c n * _root_.RHTower.fractGram m n) =
      poleClearedFloorSeries D c ∧
    Tendsto (fun M : ℕ => poissonAbelEnergy D M 0 c) atTop (𝓝 (poleClearedFloorSeries D c)) := by
  have hS : ∀ n ∈ Finset.Icc 1 D, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
  obtain ⟨hint_fg, hval_fg⟩ := _root_.RHTower.integrable_and_meanSquare_eq_fractGram hS c
  -- Identify the `P₁`-weighted integral with `(2 * π)⁻¹ * ∫ ... / (1 / 4 + τ ^ 2)`.
  have hint_P1_eq :
      (∫ τ : ℝ,
          ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
            _root_.RHTower.halfPlanePoissonKernel 1 τ) =
        ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, c m * c n * _root_.RHTower.fractGram m n := by
    have hpt : ∀ τ : ℝ,
        ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
          _root_.RHTower.halfPlanePoissonKernel 1 τ =
        (2 * Real.pi)⁻¹ *
          (‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 /
            (1 / 4 + τ ^ 2)) := fun τ => by
      rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, hval_fg]
  -- Evaluate `∑_{m, n} c m * c n * fractGram m n = ∫_{x > 0} g(x) dx = poleClearedFloorSeries D c`.
  let g : ℝ → ℝ := fun x => (∑ d ∈ Finset.Icc 1 D, c d * Int.fract (x / (d : ℝ))) ^ 2 / x ^ 2
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hpt : ∀ x : ℝ, g x =
        ∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D,
          c m * c n * (Int.fract (x / (m : ℝ)) * Int.fract (x / (n : ℝ)) / x ^ 2) := fun x => by
      dsimp only [g]
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [show g = _ from funext hpt]
    exact integrable_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn =>
      (_root_.RHTower.integrableOn_fract_mul_fract_div_sq (hS m hm) (hS n hn)).const_mul _
  -- Split `Ioi 0 = Ioo 0 1 ∪ Ici 1`.
  have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hx => lt_or_ge x 1 |>.imp_left (fun h => ⟨hx, h⟩),
      fun h => h.elim (fun h1 => h1.1) (fun h2 => lt_of_lt_of_le zero_lt_one h2)⟩
  have hdisj_01 : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, show (1 : ℝ) ≤ x from hx2]
  -- On `(0, 1)`, `g x = 0` identically since `∑ c(d) / d = 0`.
  have h01_zero : (∫ x in Set.Ioo (0 : ℝ) 1, g x) = 0 := by
    have hpt0 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = 0 := by
      intro x hx
      dsimp only [g]
      have hsum0 : (∑ d ∈ Finset.Icc 1 D, c d * Int.fract (x / (d : ℝ))) = 0 := by
        have hc : ∀ d ∈ Finset.Icc 1 D, c d * Int.fract (x / (d : ℝ)) = x * (c d / (d : ℝ)) := by
          intro d hd
          have hd1 := (Finset.mem_Icc.mp hd).1
          have h1d : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
          rw [_root_.RHTower.fract_div_nat_eq_self_div hd1 hx.1.le (lt_of_lt_of_le hx.2 h1d)]
          ring
        rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hpole, mul_zero]
      rw [hsum0, zero_pow two_ne_zero, zero_div]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpt0, MeasureTheory.integral_zero]
  -- Partition `Ici 1 = ⋃ k : ℕ, Ico (k + 1) (k + 2)`.
  let s_k : ℕ → Set ℝ := fun k => Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)
  have hUnion_eq : (⋃ k : ℕ, s_k k) = Set.Ici (1 : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, s_k, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk1, _⟩
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      linarith
    · intro hx1
      refine ⟨⌊x⌋₊ - 1, ?_, ?_⟩
      · have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1 : ((1 : ℕ) : ℝ) ≤ x)
        rw [Nat.sub_add_cancel hfl1]
        exact Nat.floor_le (by linarith)
      · have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1 : ((1 : ℕ) : ℝ) ≤ x)
        rw [show ⌊x⌋₊ - 1 + 2 = ⌊x⌋₊ + 1 by omega]
        exact_mod_cast Nat.lt_floor_add_one x
  have hdisj_k : Pairwise (Function.onFun Disjoint s_k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    dsimp only [s_k] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show i + 2 ≤ j + 1 by omega)
      linarith [hxi.2, hxj.1]
    · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 2 ≤ i + 1 by omega)
      linarith [hxj.2, hxi.1]
  -- On each `s_k k = [k + 1, k + 2)`, `∑ c d * {x / d} = -floorQuotientPrefix D c (k + 1)`.
  have hblock_eval : ∀ k : ℕ,
      (∫ x in s_k k, g x) =
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2 := by
    intro k
    have hconst_on : ∀ x ∈ s_k k,
        g x = (floorQuotientPrefix D c (k + 1)) ^ 2 * x ^ (-2 : ℝ) := by
      intro x hx
      dsimp only [s_k] at hx
      dsimp only [g]
      have hx_pos : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos k)) hx.1
      have hsum_eq : (∑ d ∈ Finset.Icc 1 D, c d * Int.fract (x / (d : ℝ))) =
          -floorQuotientPrefix D c (k + 1) := by
        unfold floorQuotientPrefix
        have hpt : ∀ d ∈ Finset.Icc 1 D,
            c d * Int.fract (x / (d : ℝ)) =
              x * (c d / (d : ℝ)) - c d * (((k + 1) / d : ℕ) : ℝ) := by
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hfl_x : ⌊x / (d : ℝ)⌋ = (((k + 1) / d : ℕ) : ℤ) := by
            rw [Int.floor_eq_iff]
            set q : ℕ := (k + 1) / d
            set r : ℕ := (k + 1) % d
            have hdiv_mod : d * q + r = k + 1 := Nat.div_add_mod (k + 1) d
            have hr_lt : r < d := Nat.mod_lt (k + 1) hd1
            constructor
            · rw [Int.cast_natCast, le_div_iff₀ hd_pos]
              have h1 : (d : ℝ) * (q : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
                have : d * q ≤ k + 1 := by omega
                exact_mod_cast this
              linarith [hx.1]
            · rw [Int.cast_natCast, div_lt_iff₀ hd_pos]
              have h2 : ((k + 2 : ℕ) : ℝ) ≤ (d : ℝ) * ((q : ℝ) + 1) := by
                have : k + 2 ≤ d * q + d := by omega
                rw [mul_add, mul_one]
                exact_mod_cast this
              linarith [hx.2]
          unfold Int.fract
          rw [hfl_x, Int.cast_natCast]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hpole,
          mul_zero, zero_sub]
      rw [hsum_eq, neg_sq, Real.rpow_neg hx_pos.le, Real.rpow_two, div_eq_mul_inv]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hconst_on]
    change (∫ x in Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
        (floorQuotientPrefix D c (k + 1)) ^ 2 * x ^ (-2 : ℝ)) = _
    have hle_k : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_k,
      intervalIntegral.integral_const_mul]
    have hci : IntervalIntegrable (fun x : ℝ => x ^ ((-1 : ℝ) - 1)) volume
        ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun x hx =>
        Or.inl (by linarith [hk1_pos, hx.1] : x ≠ 0)).intervalIntegrable_of_Icc hle_k
    have hd_x : ∀ x ∈ Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
        HasDerivAt (fun y : ℝ => -(y⁻¹)) (x ^ ((-1 : ℝ) - 1)) x := by
      intro x hx; rw [Set.uIcc_of_le hle_k] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hk1_pos hx.1
      have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := -1) (Or.inl hx0.ne')).neg
      refine h1.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [eventually_gt_nhds hx0] with y _hy
        simp only [Pi.neg_apply, Real.rpow_neg_one]
      · ring
    rw [show (-2 : ℝ) = (-1 : ℝ) - 1 by norm_num,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_x hci]
    ring
  have hfg_eq_floor :
      (∑ m ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Icc 1 D, c m * c n * _root_.RHTower.fractGram m n) =
        poleClearedFloorSeries D c := by
    rw [_root_.RHTower.sum_fractGram_eq_integral hS c]
    change (∫ x in Set.Ioi (0 : ℝ), g x) = poleClearedFloorSeries D c
    have hg_01 : IntegrableOn g (Set.Ioo 0 1) :=
      hg_int.mono_set fun x hx => by rw [hsplit_Ioi]; exact Or.inl hx
    have hg_1inf : IntegrableOn g (Set.Ici 1) :=
      hg_int.mono_set fun x hx => by rw [hsplit_Ioi]; exact Or.inr hx
    rw [hsplit_Ioi, MeasureTheory.setIntegral_union hdisj_01 measurableSet_Ici hg_01 hg_1inf,
      h01_zero, zero_add]
    have hhas : HasSum (fun k => ∫ x in s_k k, g x) (∫ x in ⋃ k, s_k k, g x) :=
      MeasureTheory.hasSum_integral_iUnion (fun k => measurableSet_Ico) hdisj_k
        (by rwa [hUnion_eq])
    rw [← hUnion_eq, ← hhas.tsum_eq]
    exact tsum_congr hblock_eval
  -- Finally identify `lim_{M → ∞} poissonAbelEnergy D M 0 c = poleClearedFloorSeries D c`.
  obtain ⟨_, hlim0, _⟩ := tendsto_poissonAbelEnergy_of_poleSum_eq_zero D hpole le_rfl
  have htsum_eq :
      (∑' k : ℕ, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) *
          (abelPrefixSum D c 0 (k + 1)) ^ 2) =
        poleClearedFloorSeries D c := by
    unfold poleClearedFloorSeries
    exact tsum_congr fun k => by rw [abelPrefixSum_zero_eq_floorQuotientPrefix]
  rw [htsum_eq] at hlim0
  exact ⟨hint_P1_eq.trans hfg_eq_floor, hfg_eq_floor, hlim0⟩

/-! ### Part 4: Full-Multiplicity Log-Derivative Inner-Mass Floor and Sub-Horizon `[1, V]` Möbius Telescoping -/

/-- **Full-multiplicity log-derivative inner-mass lower bound (`D ≥ 1`, `∑_{1 ≤ d ≤ D} c(d) / d = 0`):**
on the pole-cleared hyperplane,
`(∑_{1 ≤ d ≤ D} c(d) (log d) / d)² · exp(2 · innerField 1) ≤ poleClearedFloorSeries D c`. -/
theorem exp_two_innerField_mul_sq_le_poleClearedFloorSeries
    {D : ℕ} (hD : 1 ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0) :
    (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) ^ 2 *
        Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) ≤
      poleClearedFloorSeries D c := by
  have hseries_nn : 0 ≤ poleClearedFloorSeries D c :=
    tsum_nonneg fun k =>
      mul_nonneg
        (sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr (Nat.succ_pos k))
          (by exact_mod_cast (Nat.le_succ _))))
        (sq_nonneg _)
  set L : ℝ := ∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)
  by_cases hL0 : L = 0
  · rw [hL0, zero_pow two_ne_zero, zero_mul]; exact hseries_nn
  set S : Finset ℕ := Finset.Icc 1 D
  have hS : ∀ n ∈ S, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
  -- When `∑_{d ∈ S} c(d) / d = 0`, `bdMollPoly S c = realDirichletPoly S c`.
  have hbd_eq_real : ∀ s : ℂ,
      _root_.RHTower.bdMollPoly S c s = _root_.RHTower.realDirichletPoly S c s := by
    intro s
    unfold _root_.RHTower.bdMollPoly _root_.RHTower.realDirichletPoly
    have hc : ∀ d ∈ S, (c d : ℂ) * ((d : ℂ) ^ (-s) - (d : ℂ)⁻¹) =
        (c d : ℂ) * (d : ℂ) ^ (-s) - ((c d / (d : ℝ) : ℝ) : ℂ) := fun d _ => by
      push_cast; rw [div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib, ← Complex.ofReal_sum, hpole,
      Complex.ofReal_zero, sub_zero]
  set M_fn : ℂ → ℂ := _root_.RHTower.bdMollifier S c
  have hM_diff : Differentiable ℂ M_fn := _root_.RHTower.differentiable_bdMollifier hS c
  obtain ⟨B, hB⟩ := _root_.RHTower.exists_bound_bdMollifier hS c
  have hM1_eq : M_fn 1 = (L : ℂ) := by
    dsimp only [M_fn, L]
    rw [_root_.RHTower.bdMollifier_one hS c]
    congr 1
    exact Finset.sum_congr rfl fun d _ => by ring
  have hM1_ne : M_fn 1 ≠ 0 := by rw [hM1_eq]; exact Complex.ofReal_ne_zero.mpr hL0
  have hB_pos : 0 < B := lt_of_lt_of_le (norm_pos_iff.mpr hM1_ne) (hB 1 (by norm_num))
  -- Apply disc Jensen (`U = ∅`) to `Ψ(w) = M_fn (halfPlaneOfDisc w)`.
  let Ψ : ℂ → ℂ := fun w => M_fn (_root_.RHTower.halfPlaneOfDisc w)
  have hΨ_diff : DifferentiableOn ℂ Ψ {1}ᶜ := by
    intro w hw
    have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have h1 : DifferentiableWithinAt ℂ _root_.RHTower.halfPlaneOfDisc {1}ᶜ w :=
      (((differentiableAt_const _).sub differentiableAt_id).inv hne).differentiableWithinAt
    exact (hM_diff _).comp_differentiableWithinAt w h1
  have hΨ_meas : Measurable Ψ :=
    hM_diff.continuous.measurable.comp ((measurable_const.sub measurable_id).inv)
  have hΨ0 : Ψ 0 = M_fn 1 := by simp [Ψ, _root_.RHTower.halfPlaneOfDisc]
  have hΨ_up : ∃ A : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → w ≠ 1 →
      Real.log ‖Ψ w‖ ≤ A - 2 * Real.log ‖1 - w‖ := by
    refine ⟨|Real.log B| + 2 * Real.log 2, fun w hw hw1 => ?_⟩
    have hne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    have hn0 : 0 < ‖1 - w‖ := norm_pos_iff.mpr hne
    have hn2 : ‖1 - w‖ ≤ 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have hlog2 : Real.log ‖1 - w‖ ≤ Real.log 2 := Real.log_le_log hn0 hn2
    have habs := le_abs_self (Real.log B)
    have habs0 := abs_nonneg (Real.log B)
    rcases eq_or_ne (Ψ w) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero]; linarith
    · have hle_B : ‖Ψ w‖ ≤ B := hB _ (_root_.RHTower.re_halfPlaneOfDisc_ge hw hw1)
      have := Real.log_le_log (norm_pos_iff.mpr h0) hle_B
      linarith
  obtain ⟨hΨ_ci, hΨ_jensen⟩ := _root_.RHTower.circleIntegrable_and_sum_log_add_le_circleAverage
    hΨ_diff hΨ_meas (by rw [hΨ0]; exact hM1_ne) hΨ_up (U := ∅) (by simp)
  rw [Finset.sum_empty, zero_add, hΨ0,
    _root_.RHTower.circleAverage_eq_integral_criticalLine] at hΨ_jensen
  have hΨ_line : ∀ t : ℝ, Ψ (circleMap 0 1 (_root_.RHTower.criticalLineAngle t)) =
      M_fn (1 / 2 + (t : ℂ) * Complex.I) := fun t => by
    dsimp only [Ψ]; rw [_root_.RHTower.halfPlaneOfDisc_circleMap_criticalLineAngle]
  simp_rw [hΨ_line] at hΨ_jensen
  have hM_log_int : Integrable (fun t : ℝ =>
      Real.log ‖M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2)) := by
    have h1 := (_root_.RHTower.circleIntegrable_iff_integrable_criticalLine
      (fun w => Real.log ‖Ψ w‖)).mp hΨ_ci
    simpa only [hΨ_line] using h1
  -- Combine with `innerField 1 = (2 * π)⁻¹ * ∫ log ‖ζ(1/2 + it)‖ / (1/4 + t²)`.
  have hζ_log_int :=
    (_root_.RHTower.integrable_and_sum_log_le_integral_log_norm_zeta (Z := ∅) (by simp)).1
  have hinner_eq : GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1 =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2) :=
    GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField_one
  have hF_ae : ∀ᵐ t : ℝ, riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
      M_fn (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 :=
    _root_.RHTower.ae_riemannZeta_mul_ne_zero hM_diff hM1_ne
  have hlog_prod_ae : ∀ᵐ t : ℝ,
      (Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2) +
        Real.log ‖M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2)) =
      Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
        M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2) := by
    filter_upwards [hF_ae] with t ht
    have hz0 : riemannZeta (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := left_ne_zero_of_mul ht
    have hm0 : M_fn (1 / 2 + (t : ℂ) * Complex.I) ≠ 0 := right_ne_zero_of_mul ht
    rw [← add_div, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hm0)]
  have hprod_log_int : Integrable (fun t : ℝ =>
      Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
        M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2)) :=
    (hζ_log_int.add hM_log_int).congr hlog_prod_ae
  -- Mean-square integrability and equality with `poleClearedFloorSeries D c`.
  have hnorm_line : ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) * M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ =
        ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
          _root_.RHTower.realDirichletPoly S c (1 / 2 + (t : ℂ) * Complex.I)‖ := fun t => by
    dsimp only [M_fn]
    rw [_root_.RHTower.norm_riemannZeta_mul_bdMollifier_line, hbd_eq_real]
  obtain ⟨hint_sq_real, _⟩ := _root_.RHTower.integrable_and_meanSquare_eq_fractGram hS c
  have hint_sq_M : Integrable (fun t : ℝ =>
      ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
        M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) :=
    hint_sq_real.congr (Eventually.of_forall fun t => by dsimp only; rw [← hnorm_line])
  have hconc := _root_.RHTower.integral_log_norm_le_half_log_integral_sq hF_ae hprod_log_int hint_sq_M
  have hsum_int :
      (2 * Real.pi)⁻¹ * (∫ t : ℝ,
          Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2)) =
        GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1 +
          (2 * Real.pi)⁻¹ * ∫ t : ℝ,
            Real.log ‖M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ / (1 / 4 + t ^ 2) := by
    rw [← MeasureTheory.integral_congr_ae hlog_prod_ae,
      MeasureTheory.integral_add hζ_log_int hM_log_int, mul_add, ← hinner_eq]
  have hmean_eq_floor :
      (2 * Real.pi)⁻¹ * (∫ t : ℝ,
          ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            M_fn (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 / (1 / 4 + t ^ 2)) =
        poleClearedFloorSeries D c := by
    simp_rw [hnorm_line]
    have hpt : ∀ t : ℝ,
        (2 * Real.pi)⁻¹ *
          (‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly S c (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 /
            (1 / 4 + t ^ 2)) =
        ‖riemannZeta (1 / 2 + (t : ℂ) * Complex.I) *
            _root_.RHTower.realDirichletPoly S c (1 / 2 + (t : ℂ) * Complex.I)‖ ^ 2 *
          _root_.RHTower.halfPlanePoissonKernel 1 t := fun t => by
      rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
    rw [← MeasureTheory.integral_const_mul]
    simp_rw [hpt]
    exact (poleCleared_criticalLine_meanSquare_eq_floorSeries hD hpole).1
  have hpos_floor : 0 < poleClearedFloorSeries D c := by
    rw [← hmean_eq_floor]
    exact mul_pos (by positivity) (_root_.RHTower.integral_sq_criticalLine_pos hF_ae hint_sq_M)
  rw [hsum_int, hmean_eq_floor] at hconc
  have hlog_ineq : 2 * Real.log ‖M_fn 1‖ +
      2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1 ≤
      Real.log (poleClearedFloorSeries D c) := by linarith
  have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_add, Real.exp_log hpos_floor] at hexp_ineq
  have hexp_M1 : Real.exp (2 * Real.log ‖M_fn 1‖) = L ^ 2 := by
    have hM1_pos : 0 < ‖M_fn 1‖ := norm_pos_iff.mpr hM1_ne
    rw [show 2 * Real.log ‖M_fn 1‖ = Real.log (‖M_fn 1‖ ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hM1_pos 2), hM1_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [hexp_M1] at hexp_ineq

/-- **Sub-horizon `[1, V]` Möbius telescoping (`1 ≤ V ≤ D`):**
if `∑_{1 ≤ d ≤ D} c(d) / d = 0` and `c(d) = μ(d)` for all `1 ≤ d ≤ V`, then
`floorQuotientPrefix D c k = 1` for every `1 ≤ k ≤ V`, and `poleClearedFloorSeries D c` splits
identically into `(1 - 1 / (V + 1))` plus its `k > V` integer floor-quotient tail. -/
theorem poleClearedFloorSeries_eq_head_add_tail_of_moebius_prefix
    {V D : ℕ} (_hV : 1 ≤ V) (hVD : V ≤ D) {c : ℕ → ℝ}
    (hpole : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0)
    (hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V → c d = (ArithmeticFunction.moebius d : ℝ)) :
    (∀ k : ℕ, 1 ≤ k → k ≤ V → floorQuotientPrefix D c k = 1) ∧
    poleClearedFloorSeries D c =
      (1 - ((V + 1 : ℕ) : ℝ)⁻¹) +
        ∑' r : ℕ,
          (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
            (floorQuotientPrefix D c (V + r + 1)) ^ 2 := by
  have hSk_one : ∀ k : ℕ, 1 ≤ k → k ≤ V → floorQuotientPrefix D c k = 1 := by
    intro k hk1 hkV
    rw [← abelPrefixSum_zero_eq_floorQuotientPrefix]
    unfold abelPrefixSum convolvedWeight
    have hterm_m : ∀ m ∈ Finset.Icc 1 k,
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ m), c d) * (m : ℝ) ^ (-(0 : ℝ)) =
          if m = 1 then 1 else 0 := by
      intro m hm
      obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
      rw [neg_zero, Real.rpow_zero, mul_one]
      have hmV : m ≤ V := le_trans hmk hkV
      have hset : (Finset.Icc 1 D).filter (fun d => d ∣ m) = m.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd_m⟩ => ⟨hd_m, by omega⟩,
          fun ⟨hd_m, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd_m hm1,
            (Nat.le_of_dvd hm1 hd_m).trans (le_trans hmV hVD)⟩, hd_m⟩⟩
      rw [hset]
      have hcongr : ∀ d ∈ m.divisors, c d = (ArithmeticFunction.moebius d : ℝ) := by
        intro d hd
        obtain ⟨hd_m, _⟩ := Nat.mem_divisors.mp hd
        exact hmoeb d (Nat.pos_of_dvd_of_pos hd_m hm1) ((Nat.le_of_dvd hm1 hd_m).trans hmV)
      rw [Finset.sum_congr rfl hcongr]
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        simp
      · rw [if_neg hm_eq1]
        have hm_int : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
          rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
            ArithmeticFunction.one_apply, if_neg hm_eq1]
        have hcast : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
            ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, hm_int, Int.cast_zero]
    rw [Finset.sum_congr rfl hterm_m, Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)]
  refine ⟨hSk_one, ?_⟩
  -- Split `poleClearedFloorSeries D c` at index `V` via `Summable.sum_add_tsum_nat_add`.
  obtain ⟨hsum0, _, _⟩ := tendsto_poissonAbelEnergy_of_poleSum_eq_zero D hpole le_rfl
  have hsum_fl : Summable (fun k : ℕ =>
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2) :=
    hsum0.congr fun k => by rw [abelPrefixSum_zero_eq_floorQuotientPrefix]
  unfold poleClearedFloorSeries
  rw [← hsum_fl.sum_add_tsum_nat_add V]
  have hhead : (∑ k ∈ Finset.range V,
      (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2) =
      1 - ((V + 1 : ℕ) : ℝ)⁻¹ := by
    have hc : ∀ k ∈ Finset.range V,
        (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) * (floorQuotientPrefix D c (k + 1)) ^ 2 =
          ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := by
      intro k hk
      have hk_lt : k < V := Finset.mem_range.mp hk
      rw [hSk_one (k + 1) (Nat.succ_pos k) (by omega), one_pow, mul_one]
    rw [Finset.sum_congr rfl hc]
    have htel : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹)) =
          1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
      intro N
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    exact htel V
  rw [hhead]
  congr 1
  exact tsum_congr fun r => by rw [show r + V + 1 = V + r + 1 by omega, show r + V + 2 = V + r + 2 by omega]

/-- **Explicit `k > V` floor-quotient upper bound on `exp(2 · innerField 1) - 1` via
`jetClearedMoebius V` (`V ≥ 1`):**
for every `V ≥ 1`, `jetClearedMoebius V` lies in `poleClearedFloorValueSet` (`D = 32 V`) and bounds
`exp(2 · innerField 1) - 1` above by its `k > V` integer floor-quotient tail minus `1 / (V + 1)`. -/
theorem exp_two_innerField_sub_one_le_jetClearedMoebius_tail {V : ℕ} (hV : 1 ≤ V) :
    poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) ∈ poleClearedFloorValueSet ∧
    Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) - 1 ≤
      (∑' r : ℕ,
        (((V + r + 1 : ℕ) : ℝ)⁻¹ - ((V + r + 2 : ℕ) : ℝ)⁻¹) *
          (floorQuotientPrefix (32 * V) (ReflectedVaughan.jetClearedMoebius V) (V + r + 1)) ^ 2) -
        ((V + 1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨hpole, hslope⟩ := ReflectedVaughan.jetClearedMoebius_doubleJet_annihilation hV
  have hmem : poleClearedFloorSeries (32 * V) (ReflectedVaughan.jetClearedMoebius V) ∈
      poleClearedFloorValueSet :=
    ⟨32 * V, ReflectedVaughan.jetClearedMoebius V, by omega, hpole, hslope, rfl⟩
  have hmoeb : ∀ d : ℕ, 1 ≤ d → d ≤ V →
      ReflectedVaughan.jetClearedMoebius V d = (ArithmeticFunction.moebius d : ℝ) := by
    intro d hd1 hdV
    change (if d = 0 then 0 else if d ≤ V then (ArithmeticFunction.moebius d : ℝ) else _) = _
    rw [if_neg (by omega), if_pos hdV]
  have hfloor := exp_two_innerField_mul_sq_le_poleClearedFloorSeries (D := 32 * V) (by omega) hpole
  have hL_sq : (∑ d ∈ Finset.Icc 1 (32 * V),
      ReflectedVaughan.jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) ^ 2 = 1 := by
    have : (∑ d ∈ Finset.Icc 1 (32 * V),
        ReflectedVaughan.jetClearedMoebius V d * Real.log (d : ℝ) / (d : ℝ)) = -1 := by
      linarith [hslope]
    rw [this]; norm_num
  rw [hL_sq, one_mul,
    (poleClearedFloorSeries_eq_head_add_tail_of_moebius_prefix hV (by omega) hpole hmoeb).2] at hfloor
  exact ⟨hmem, by linarith⟩

/-! ### Part 5: Bypassing the `49 / 48` Dirichlet-Polynomial Barrier and the Pure Integer Floor-Quotient `RiemannHypothesis` Equivalence -/

/-- **Pure integer floor-quotient `RiemannHypothesis` equivalence (`< 1 + ε` form):**
`RiemannHypothesis` holds if and only if for every `ε > 0` there exist `D ≥ 1` and `c : ℕ → ℝ`
with `∑_{1 ≤ d ≤ D} c(d) / d = 0`, `-∑_{1 ≤ d ≤ D} c(d) (log d) / d = 1`, and
`poleClearedFloorSeries D c < 1 + ε` (in particular descending strictly below the `49 / 48` barrier
of `BalazardSaiasYorMollifierClass.fractGram_form_ge` on un-cleared Dirichlet polynomials). -/
theorem riemannHypothesis_iff_poleClearedFloorSeries_lt :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (D : ℕ) (c : ℕ → ℝ),
          1 ≤ D ∧
          (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 ∧
          -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1 ∧
          poleClearedFloorSeries D c < 1 + ε := by
  have hI_nn := GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField_nonneg
    (w := 1) (by norm_num) GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero
  rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.riemannHypothesis_iff_innerField_eq_zero
    (w := 1) (by norm_num) GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero]
  constructor
  · intro hI0 ε hε
    have hRH : RiemannHypothesis :=
      (GaloisForLFunctions.ArithmeticInnerFunctionTheory.riemannHypothesis_iff_innerField_eq_zero
        (w := 1) (by norm_num)
        GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero).mpr hI0
    set η : ℝ := min (ε / 2) 1 / 20
    have hη0 : 0 < η := by dsimp only [η]; positivity
    have hη_le : η ≤ 1 / 20 := by
      dsimp only [η]; have := min_le_right (ε / 2) 1; linarith
    obtain ⟨N, δ, _, _, hlt⟩ := _root_.RHTower.exists_bdRiesz_norm_lt_of_rh hRH hη0
    set D : ℕ := max N 1
    have hD1 : 1 ≤ D := le_max_right N 1
    -- Extend `bdRieszCoeff N δ` by `0` on `(N, D]` (note `D = N` whenever `N ≥ 1`, and `N = 0` cannot satisfy `‖R‖ < 1 / 20`).
    let a : ℕ → ℝ := fun n => if n ≤ N then _root_.RHTower.bdRieszCoeff N δ n else 0
    have hS_sub : Finset.Icc 1 N ⊆ Finset.Icc 1 D :=
      Finset.Icc_subset_Icc_right (le_max_left N 1)
    have ha_zero_out : ∀ n ∈ Finset.Icc 1 D, n ∉ Finset.Icc 1 N → a n = 0 := by
      intro n hn hnot
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hgt : N < n := by
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hle⟩)
      dsimp only [a]; rw [if_neg (not_le.mpr hgt)]
    have hS_D : ∀ n ∈ Finset.Icc 1 D, 1 ≤ n := fun _ hn => (Finset.mem_Icc.mp hn).1
    -- Relate `bdResidual` and `bdMollifier` on `Icc 1 D` with `a` to `Icc 1 N` with `bdRieszCoeff N δ`.
    have hsum_bdGen :
        (∑ n ∈ Finset.Icc 1 D, (a n : ℂ) • _root_.RHTower.bdGen ((n : ℝ)⁻¹)) =
          ∑ n ∈ Finset.Icc 1 N,
            (_root_.RHTower.bdRieszCoeff N δ n : ℂ) • _root_.RHTower.bdGen ((n : ℝ)⁻¹) := by
      rw [← Finset.sum_subset hS_sub (fun n hn hnot => by
        rw [ha_zero_out n hn hnot, Complex.ofReal_zero, zero_smul])]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [a]; rw [if_pos (Finset.mem_Icc.mp hn).2]
    set d_norm : ℝ := ‖_root_.RHTower.bdTarget -
      ∑ n ∈ Finset.Icc 1 D, (a n : ℂ) • _root_.RHTower.bdGen ((n : ℝ)⁻¹)‖
    have hd_lt : d_norm < η := by dsimp only [d_norm]; rwa [hsum_bdGen]
    have hd_nn : 0 ≤ d_norm := norm_nonneg _
    -- Extract `L_a = ∑_{n=1}^D a(n) (log n) / n` and show `1 - η < L_a`.
    set L_a : ℝ := ∑ n ∈ Finset.Icc 1 D, a n * (Real.log (n : ℝ) / (n : ℝ))
    have hM1_eq : _root_.RHTower.bdMollifier (Finset.Icc 1 D) a 1 = (L_a : ℂ) :=
      _root_.RHTower.bdMollifier_one hS_D a
    have hM1_dist : |1 - L_a| ≤ d_norm := by
      have h1 : ‖(1 : ℂ) - _root_.RHTower.bdMollifier (Finset.Icc 1 D) a 1‖ ≤ d_norm := by
        rw [← _root_.RHTower.inner_bdTarget_residual hS_D a]
        refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
        rw [_root_.RHTower.norm_bdTarget, one_mul]
      rw [hM1_eq, show (1 : ℂ) - (L_a : ℂ) = ((1 - L_a : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have hLa_pos : 0 < L_a := by
      have := (abs_le.mp hM1_dist).2
      linarith
    have hLa_ge : 1 - η ≤ L_a := by
      have := (abs_le.mp hM1_dist).2
      linarith
    -- Define the normalized pole-and-slope-cleared Dirichlet weight `c` on `[1, D]`.
    let c : ℕ → ℝ := fun d =>
      if d = 1 then (1 / L_a) * ∑ n ∈ Finset.Icc 2 D, a n / (n : ℝ)
      else if 2 ≤ d ∧ d ≤ D then -(a d / L_a)
      else 0
    have hsplit_1D : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_1 : (1 : ℕ) ∉ Finset.Icc 2 D := by simp
    have hpole_c : (∑ d ∈ Finset.Icc 1 D, c d / (d : ℝ)) = 0 := by
      rw [hsplit_1D, Finset.sum_insert hnot_1, Nat.cast_one, div_one]
      have hc1 : c 1 = (1 / L_a) * ∑ n ∈ Finset.Icc 2 D, a n / (n : ℝ) := if_pos rfl
      have hc2 : ∀ d ∈ Finset.Icc 2 D, c d / (d : ℝ) = -(1 / L_a) * (a d / (d : ℝ)) := by
        intro d hd
        obtain ⟨hd2, hdD⟩ := Finset.mem_Icc.mp hd
        dsimp only [c]; rw [if_neg (by omega), if_pos ⟨hd2, hdD⟩]; ring
      rw [hc1, Finset.sum_congr rfl hc2, ← Finset.mul_sum]; ring
    have hslope_c : -(∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = 1 := by
      have hLa_split : L_a = ∑ d ∈ Finset.Icc 2 D, a d * (Real.log (d : ℝ) / (d : ℝ)) := by
        dsimp only [L_a]
        rw [hsplit_1D, Finset.sum_insert hnot_1, Nat.cast_one, Real.log_one, zero_div,
          mul_zero, zero_add]
      rw [hsplit_1D, Finset.sum_insert hnot_1, Nat.cast_one, Real.log_one, mul_zero,
        zero_div, zero_add]
      have hc2 : ∀ d ∈ Finset.Icc 2 D,
          c d * Real.log (d : ℝ) / (d : ℝ) = -(1 / L_a) * (a d * (Real.log (d : ℝ) / (d : ℝ))) := by
        intro d hd
        obtain ⟨hd2, hdD⟩ := Finset.mem_Icc.mp hd
        dsimp only [c]; rw [if_neg (by omega), if_pos ⟨hd2, hdD⟩]; ring
      rw [Finset.sum_congr rfl hc2, ← Finset.mul_sum, ← hLa_split]
      field_simp [hLa_pos.ne']
    -- Identify `realDirichletPoly (Icc 1 D) c s = -(1 / L_a) * bdMollPoly (Icc 1 D) a s`.
    have hpoly_eq : ∀ s : ℂ,
        _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c s =
          -((1 / L_a : ℝ) : ℂ) * _root_.RHTower.bdMollPoly (Finset.Icc 1 D) a s := by
      intro s
      unfold _root_.RHTower.realDirichletPoly _root_.RHTower.bdMollPoly
      rw [hsplit_1D, Finset.sum_insert hnot_1, Finset.sum_insert hnot_1,
        Nat.cast_one, Complex.one_cpow, inv_one, sub_self, mul_zero, zero_add, mul_one]
      have hc1 : (c 1 : ℂ) = ((1 / L_a : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 2 D, ((a n / (n : ℝ) : ℝ) : ℂ) := by
        have : c 1 = (1 / L_a) * ∑ n ∈ Finset.Icc 2 D, a n / (n : ℝ) := if_pos rfl
        rw [this]; push_cast; rfl
      have hc2 : ∀ d ∈ Finset.Icc 2 D,
          (c d : ℂ) * (d : ℂ) ^ (-s) = -((1 / L_a : ℝ) : ℂ) * ((a d : ℂ) * (d : ℂ) ^ (-s)) := by
        intro d hd
        obtain ⟨hd2, hdD⟩ := Finset.mem_Icc.mp hd
        have : c d = -(a d / L_a) := by dsimp only [c]; rw [if_neg (by omega), if_pos ⟨hd2, hdD⟩]
        rw [this]; push_cast; ring
      rw [hc1, Finset.mul_sum, Finset.sum_congr rfl hc2, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; rw [div_eq_mul_inv]; ring
    -- Bound `poleClearedFloorSeries D c < 1 + ε` via `integrable_and_norm_sq_bdTarget_sub_sum_bdGen`.
    obtain ⟨hint_res, heq_res⟩ :=
      _root_.RHTower.integrable_and_norm_sq_bdTarget_sub_sum_bdGen hS_D a
    obtain ⟨hw_int, hw_val⟩ := _root_.RHTower.integrable_and_integral_criticalLine_weight
    have hfloor_eq := (poleCleared_criticalLine_meanSquare_eq_floorSeries hD1 hpole_c).1.symm
    have hfloor_le : poleClearedFloorSeries D c ≤ (1 + 3 * η) / L_a ^ 2 := by
      rw [hfloor_eq]
      set F : ℝ → ℝ := fun τ =>
        ‖1 + riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
          _root_.RHTower.bdMollPoly (Finset.Icc 1 D) a (1 / 2 + (τ : ℂ) * Complex.I)‖
      set w : ℝ → ℝ := fun τ => 1 / (1 / 4 + τ ^ 2)
      have hpt_le : ∀ τ : ℝ,
          ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
            _root_.RHTower.halfPlanePoissonKernel 1 τ ≤
          (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ *
            ((1 + η) * w τ + (1 / η + 1) * (F τ ^ 2 / (1 / 4 + τ ^ 2))) := by
        intro τ
        rw [hpoly_eq, GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]
        set z : ℂ := riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
          _root_.RHTower.bdMollPoly (Finset.Icc 1 D) a (1 / 2 + (τ : ℂ) * Complex.I)
        have hnorm_rw :
            ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
                (-((1 / L_a : ℝ) : ℂ) *
                  _root_.RHTower.bdMollPoly (Finset.Icc 1 D) a (1 / 2 + (τ : ℂ) * Complex.I))‖ ^ 2 =
              (1 / L_a ^ 2) * ‖z‖ ^ 2 := by
          have h1 : riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
              (-((1 / L_a : ℝ) : ℂ) *
                _root_.RHTower.bdMollPoly (Finset.Icc 1 D) a (1 / 2 + (τ : ℂ) * Complex.I)) =
              -((1 / L_a : ℝ) : ℂ) * z := by dsimp only [z]; ring
          rw [h1, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, one_div_pow]
        rw [hnorm_rw]
        have hz_le : ‖z‖ ≤ 1 + F τ := by
          have : z = (1 + z) - 1 := by ring
          calc ‖z‖ = ‖(1 + z) - 1‖ := by rw [← this]
            _ ≤ ‖1 + z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + F τ := by rw [norm_one]; dsimp only [F]; ring
        have hsq_z : ‖z‖ ^ 2 ≤ (1 + η) + (1 / η + 1) * F τ ^ 2 := by
          have h1 : ‖z‖ ^ 2 ≤ (1 + F τ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le 2
          have h2 : 2 * F τ ≤ F τ ^ 2 / η + η := by
            rw [div_add' _ _ _ hη0.ne', le_div_iff₀ hη0]; nlinarith [sq_nonneg (F τ - η)]
          have h3 : F τ ^ 2 / η = (1 / η) * F τ ^ 2 := by ring
          nlinarith [norm_nonneg (1 + z)]
        dsimp only [w]
        have hrhs_eq :
            (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ *
              ((1 + η) * (1 / (1 / 4 + τ ^ 2)) + (1 / η + 1) * (F τ ^ 2 / (1 / 4 + τ ^ 2))) =
            (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ * (1 / (1 / 4 + τ ^ 2)) *
              ((1 + η) + (1 / η + 1) * F τ ^ 2) := by ring
        have hlhs_eq :
            (1 / L_a ^ 2) * ‖z‖ ^ 2 * ((2 * Real.pi)⁻¹ * (1 / (1 / 4 + τ ^ 2))) =
            (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ * (1 / (1 / 4 + τ ^ 2)) * ‖z‖ ^ 2 := by ring
        rw [hlhs_eq, hrhs_eq]
        exact mul_le_mul_of_nonneg_left hsq_z (by positivity)
      obtain ⟨hint_lhs_raw, _⟩ := _root_.RHTower.integrable_and_meanSquare_eq_fractGram hS_D c
      have hint_lhs : Integrable (fun τ : ℝ =>
          ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
              _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
            _root_.RHTower.halfPlanePoissonKernel 1 τ) := by
        refine (hint_lhs_raw.const_mul (2 * Real.pi)⁻¹).congr (Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [GaloisForLFunctions.ArithmeticInnerFunctionTheory.halfPlanePoissonKernel_one]; ring
      have hint_rhs : Integrable (fun τ : ℝ =>
          (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ *
            ((1 + η) * w τ + (1 / η + 1) * (F τ ^ 2 / (1 / 4 + τ ^ 2)))) :=
        ((hw_int.const_mul (1 + η)).add (hint_res.const_mul (1 / η + 1))).const_mul _
      have hm := MeasureTheory.integral_mono hint_lhs hint_rhs hpt_le
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hw_int.const_mul _) (hint_res.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hw_val] at hm
      have hd_sq : (2 * Real.pi)⁻¹ * (∫ τ : ℝ, F τ ^ 2 / (1 / 4 + τ ^ 2)) = d_norm ^ 2 :=
        heq_res.symm
      have hd_le_η : d_norm ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ hd_nn hd_lt.le 2
      have halg :
          (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ *
            ((1 + η) * (2 * Real.pi) + (1 / η + 1) * (∫ τ : ℝ, F τ ^ 2 / (1 / 4 + τ ^ 2))) =
          (1 / L_a ^ 2) * ((1 + η) + (1 / η + 1) * ((2 * Real.pi)⁻¹ *
            (∫ τ : ℝ, F τ ^ 2 / (1 / 4 + τ ^ 2)))) := by
        have hπ_ne : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
        calc (1 / L_a ^ 2) * (2 * Real.pi)⁻¹ *
                ((1 + η) * (2 * Real.pi) + (1 / η + 1) * (∫ τ : ℝ, F τ ^ 2 / (1 / 4 + τ ^ 2)))
            = (1 / L_a ^ 2) * ((1 + η) * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) +
                (1 / η + 1) * ((2 * Real.pi)⁻¹ * (∫ τ : ℝ, F τ ^ 2 / (1 / 4 + τ ^ 2)))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hπ_ne, mul_one]
      rw [halg, hd_sq] at hm
      calc ∫ τ : ℝ,
            ‖riemannZeta (1 / 2 + (τ : ℂ) * Complex.I) *
                _root_.RHTower.realDirichletPoly (Finset.Icc 1 D) c (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 *
              _root_.RHTower.halfPlanePoissonKernel 1 τ
          ≤ (1 / L_a ^ 2) * ((1 + η) + (1 / η + 1) * d_norm ^ 2) := hm
        _ ≤ (1 / L_a ^ 2) * ((1 + η) + (1 / η + 1) * η ^ 2) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_le_η (by positivity)))
              (by positivity)
        _ = (1 + 2 * η + η ^ 2) / L_a ^ 2 := by field_simp [hη0.ne', hLa_pos.ne']; try ring
        _ ≤ (1 + 3 * η) / L_a ^ 2 :=
            div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
    -- Show `(1 + 3 * η) / L_a ^ 2 ≤ 1 + ε / 2 < 1 + ε`.
    have hratio_lt : (1 + 3 * η) / L_a ^ 2 < 1 + ε := by
      have hLa_sq : (1 - η) ^ 2 ≤ L_a ^ 2 := pow_le_pow_left₀ (by linarith) hLa_ge 2
      have h5η : 20 * η ≤ ε / 2 := by
        dsimp only [η]; have := min_le_left (ε / 2) 1; linarith
      have h1 : 1 + 3 * η ≤ (1 + ε / 2) * (1 - η) ^ 2 := by
        nlinarith [sq_nonneg η, mul_nonneg hε.le (sq_nonneg η)]
      have h2 : (1 + 3 * η) / L_a ^ 2 ≤ 1 + ε / 2 := by
        rw [div_le_iff₀ (pow_pos hLa_pos 2)]
        exact h1.trans (mul_le_mul_of_nonneg_left hLa_sq (by linarith))
      linarith
    exact ⟨D, c, hD1, hpole_c, hslope_c, hfloor_le.trans_lt hratio_lt⟩
  · intro hall
    apply le_antisymm _ hI_nn
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hexp_gt : 0 < Real.exp (2 * ε) - 1 := by
      have := Real.add_one_lt_exp (show (2 * ε : ℝ) ≠ 0 by positivity)
      linarith
    obtain ⟨D, c, hD1, hpole, hslope, hlt⟩ := hall (Real.exp (2 * ε) - 1) hexp_gt
    have hfloor := exp_two_innerField_mul_sq_le_poleClearedFloorSeries hD1 hpole
    have hL_sq : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) ^ 2 = 1 := by
      have : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = -1 := by linarith
      rw [this]; norm_num
    rw [hL_sq, one_mul] at hfloor
    have hexp_le : Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) <
        Real.exp (2 * ε) := by linarith
    have := Real.exp_lt_exp.mp hexp_le
    linarith

/-- **Exact `IsGLB` integer floor-quotient `RiemannHypothesis` equivalence:**
`poleClearedFloorValueSet` is nonempty and bounded below by `exp(2 · innerField 1) ≥ 1`, and its
greatest lower bound equals `1` if and only if `RiemannHypothesis` holds. -/
theorem riemannHypothesis_iff_isGLB_poleClearedFloorValueSet_one :
    poleClearedFloorValueSet.Nonempty ∧
    (∀ v ∈ poleClearedFloorValueSet,
      Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) ≤ v) ∧
    (RiemannHypothesis ↔ IsGLB poleClearedFloorValueSet 1) := by
  have hne : poleClearedFloorValueSet.Nonempty :=
    ⟨_, (exp_two_innerField_sub_one_le_jetClearedMoebius_tail le_rfl).1⟩
  have hlb_exp : ∀ v ∈ poleClearedFloorValueSet,
      Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) ≤ v := by
    rintro _ ⟨D, c, hD1, hpole, hslope, rfl⟩
    have h := exp_two_innerField_mul_sq_le_poleClearedFloorSeries hD1 hpole
    have hL_sq : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) ^ 2 = 1 := by
      have : (∑ d ∈ Finset.Icc 1 D, c d * Real.log (d : ℝ) / (d : ℝ)) = -1 := by linarith
      rw [this]; norm_num
    rwa [hL_sq, one_mul] at h
  have hI_nn := GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField_nonneg
    (w := 1) (by norm_num) GaloisForLFunctions.ArithmeticInnerFunctionTheory.zetaEntire_one_ne_zero
  have h1_le_exp : 1 ≤ Real.exp (2 * GaloisForLFunctions.ArithmeticInnerFunctionTheory.innerField 1) :=
    Real.one_le_exp (by linarith)
  refine ⟨hne, hlb_exp, ?_⟩
  rw [riemannHypothesis_iff_poleClearedFloorSeries_lt]
  constructor
  · intro hall
    refine ⟨fun v hv => h1_le_exp.trans (hlb_exp v hv), fun b hb => ?_⟩
    by_contra hgt
    replace hgt : 1 < b := not_le.mp hgt
    obtain ⟨D, c, hD1, hpole, hslope, hlt⟩ := hall (b - 1) (sub_pos.mpr hgt)
    have hmem : poleClearedFloorSeries D c ∈ poleClearedFloorValueSet :=
      ⟨D, c, hD1, hpole, hslope, rfl⟩
    linarith [hb hmem]
  · intro hglb ε hε
    obtain ⟨v, ⟨D, c, hD1, hpole, hslope, rfl⟩, hlt⟩ :=
      (isGLB_lt_iff hglb).mp (lt_add_of_pos_right 1 hε)
    exact ⟨D, c, hD1, hpole, hslope, hlt⟩

#print axioms sum_selbergJordanWeight_any_rpow_eq
#print axioms selbergJordanWeight_two_poleSum_pos
#print axioms tendsto_poissonAbelEnergy_atTop_of_poleSum_ne_zero
#print axioms abs_abelPrefixSum_le_of_poleSum_eq_zero
#print axioms tendsto_poissonAbelEnergy_of_poleSum_eq_zero
#print axioms bddAbove_poissonAbelEnergy_iff_poleSum_eq_zero
#print axioms poleCleared_criticalLine_meanSquare_eq_floorSeries
#print axioms exp_two_innerField_mul_sq_le_poleClearedFloorSeries
#print axioms poleClearedFloorSeries_eq_head_add_tail_of_moebius_prefix
#print axioms exp_two_innerField_sub_one_le_jetClearedMoebius_tail
#print axioms riemannHypothesis_iff_poleClearedFloorSeries_lt
#print axioms riemannHypothesis_iff_isGLB_poleClearedFloorValueSet_one

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
