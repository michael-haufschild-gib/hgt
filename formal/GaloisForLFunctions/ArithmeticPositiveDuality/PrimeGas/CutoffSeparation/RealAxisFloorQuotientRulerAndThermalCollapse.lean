import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation.FloorParityMertensAndAllStripSqrtHyperbola

/-!
# Real-Axis Collapse of Route `IMT`, Global Abscissa Dichotomy of Truncated Möbius Polynomials, and the Thermal Floor-Quotient `IsRuler`

This module collapses the two-dimensional complex strip criterion of Route `IMT` onto a purely real,
zero-phase 1D thermal interval `σ ∈ (1 / 2, 69993 / 80000]`:

1. **Exact global abscissa dichotomy of `dirichletSurgPoly D moebiusReal s`
   (`not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_zeroReSup`,
   `bddAbove_norm_dirichletSurgPoly_moebius_of_zeroReSup_lt_re`)**:
   - At **every** `s ∈ ℂ` with `Re s < zeroReSup` (at arbitrary height `Im s ∈ ℝ`, including real
     `σ < zeroReSup`), `D ↦ ‖dirichletSurgPoly D moebiusReal s‖` is unbounded above (`¬ BddAbove`).
   - At **every** `s ∈ ℂ` with `zeroReSup < Re s`, `D ↦ dirichletSurgPoly D moebiusReal s` converges
     and is bounded above.

2. **Real-axis thermal dichotomy of `realThermalFloorQuotient` and `realParityCorrectedFloorQuotient`
   (`ofReal_realThermalFloorQuotient_eq`,
   `not_bddAbove_realThermalFloorQuotient_of_lt_zeroReSup`,
   `tendsto_realThermalFloorQuotient_zero_of_zeroReSup_lt`)**:
   - Because `riemannZeta (σ : ℂ) ≠ 0` unconditionally across the real strip `0 < σ < 1`, real-anchor
     evaluation never masks `Q_{D, μ}(σ)` unboundedness: `D ↦ |realParityCorrectedFloorQuotient D (D^2) σ|`
     is unbounded for every `0 < σ < zeroReSup`, `D ↦ |realThermalFloorQuotient D (D^2) σ|` is
     unbounded for every `1 / 2 < σ < zeroReSup`, and both converge to `0` along `(Nat.sqrt X, X)`
     for every `zeroReSup < σ < 1`.

3. **Exact `IsRuler` rigidity and four-way purely real `RiemannHypothesis` equivalence
   (`isRuler_realThermalFloorQuotientVanishing`,
   `isRuler_realThermalFloorQuotientBounded`,
   `realThermalFloorQuotient_sub_69993_seed`,
   `rh_iff_realAxis_thermal_floorQuotient_sub_69993`)**:
   - Both vanishing and boundedness of `realThermalFloorQuotient` on `(1 / 2 + β, 1)` are exact
     `IsRuler` readings for `zetaZeroWidth` on `[0, 1 / 2)`, unconditionally satisfied at
     `β = 29993 / 80000`, and reducing `RiemannHypothesis` to boundedness (or vanishing) of a
     purely real finite sum on `1 / 2 < σ ≤ 69993 / 80000` with zero oscillatory heights `t ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

open Complex Filter Set Metric Finset
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.SquareRootThreshold (zetaZeroWidth riemannHypothesis_iff_zetaZeroWidth_eq_zero)
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Part 1: Purely Real Thermal Floor-Quotient Sums and Exact Complex Embedding -/

/-- Purely real zero-phase alternating floor-quotient incomplete Möbius sum
`∑_{1 ≤ q ≤ ⌊X / (D + 1)⌋} (-1)^{q - 1} q^{-σ} ∑_{D < d ≤ ⌊X / q⌋} μ(d) d^{-σ}`. -/
def realThermalFloorQuotient (D X : ℕ) (σ : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (X / (D + 1)),
    (-1 : ℝ) ^ (q - 1) * (q : ℝ) ^ (-σ) *
      ∑ d ∈ Finset.Icc (D + 1) (X / q), moebiusReal d * (d : ℝ) ^ (-σ)

/-- Real parity-corrected thermal floor-quotient sum
`H_ℝ(D, X, σ) - (1 / 2) · floorParityMoebiusSum D X · X^{-σ}`. -/
def realParityCorrectedFloorQuotient (D X : ℕ) (σ : ℝ) : ℝ :=
  realThermalFloorQuotient D X σ - (1 / 2 : ℝ) * floorParityMoebiusSum D X * (X : ℝ) ^ (-σ)

/-- Real-axis vanishing width reading on `(1 / 2 + β, 1)`. -/
def RealThermalFloorQuotientVanishingReading (β : ℝ) : Prop :=
  ∀ σ : ℝ, 1 / 2 + β < σ → σ < 1 →
    Tendsto (fun X : ℕ => realThermalFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0)

/-- Real-axis square-grid boundedness width reading on `(1 / 2 + β, 1)`. -/
def RealThermalFloorQuotientBoundedReading (β : ℝ) : Prop :=
  ∀ σ : ℝ, 1 / 2 + β < σ → σ < 1 →
    BddAbove (Set.range (fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ|))

private lemma ofReal_nat_rpow_neg {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (((n : ℝ) ^ (-σ) : ℝ) : ℂ) = (n : ℂ) ^ (-(σ : ℂ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Complex.ofReal_cpow hpos.le, Complex.ofReal_neg, Complex.ofReal_natCast]

/-- **Exact complex embedding (`D ≤ X`, `X ≥ 1`):**
at real parameter `w = (σ : ℂ)`, `realThermalFloorQuotient D X σ` and
`realParityCorrectedFloorQuotient D X σ` embed identically into `alternatingHighDivisorTail D X (σ : ℂ)`
and `parityCorrectedHighDivisorTail D X (σ : ℂ)`. -/
theorem ofReal_realThermalFloorQuotient_eq
    {D X : ℕ} (hX : 1 ≤ X) (hDX : D ≤ X) (σ : ℝ) :
    (realThermalFloorQuotient D X σ : ℂ) = alternatingHighDivisorTail D X (σ : ℂ) ∧
    (realParityCorrectedFloorQuotient D X σ : ℂ) = parityCorrectedHighDivisorTail D X (σ : ℂ) := by
  have h1 : (realThermalFloorQuotient D X σ : ℂ) = alternatingHighDivisorTail D X (σ : ℂ) := by
    rw [(alternatingHighDivisorTail_eq_quotient_prefix_and_blocks hDX (σ : ℂ)).1]
    unfold realThermalFloorQuotient
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [ofReal_nat_rpow_neg hq1 σ]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [ofReal_nat_rpow_neg hd1 σ]
  refine ⟨h1, ?_⟩
  unfold realParityCorrectedFloorQuotient parityCorrectedHighDivisorTail
  push_cast
  rw [h1, ofReal_nat_rpow_neg hX σ]
  ring

/-! ### Part 2: Exact Global Abscissa Dichotomy of `dirichletSurgPoly D moebiusReal s` -/

private lemma zeroReSup_eq_half_add_zetaZeroWidth :
    _root_.RHTower.zeroReSup = 1 / 2 + zetaZeroWidth := by
  have hw_nn : 0 ≤ zetaZeroWidth := GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
  have h1 : _root_.RHTower.zeroReSup ≤ 1 / 2 + zetaZeroWidth := by
    rw [GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith),
      ← GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hw_nn]
  have hhalf : (1 / 2 : ℝ) ≤ _root_.RHTower.zeroReSup := _root_.RHTower.half_le_zeroReSup
  have h2 : zetaZeroWidth ≤ _root_.RHTower.zeroReSup - 1 / 2 := by
    rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
      (by linarith),
      show (1 / 2 : ℝ) + (_root_.RHTower.zeroReSup - 1 / 2) = _root_.RHTower.zeroReSup by ring,
      ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hhalf]
  linarith

/-- **Unconditional unboundedness of `dirichletSurgPoly D moebiusReal s` across `Re s < zeroReSup`:**
for **every** `s ∈ ℂ` with `Re s < zeroReSup` (at arbitrary height `Im s ∈ ℝ`, including real
`σ < zeroReSup`), `D ↦ ‖dirichletSurgPoly D moebiusReal s‖` is unbounded above. -/
theorem not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_zeroReSup
    {s : ℂ} (hs : s.re < _root_.RHTower.zeroReSup) :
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
  set σ₁ : ℝ := (s.re + _root_.RHTower.zeroReSup) / 2
  set σ₂ : ℝ := (σ₁ + _root_.RHTower.zeroReSup) / 2
  have hre_diff : 0 < (((σ₁ : ℝ) : ℂ) - s).re := by
    rw [Complex.sub_re, Complex.ofReal_re]; dsimp only [σ₁]; linarith
  obtain ⟨L, hL⟩ :=
    GaloisForLFunctions.RHTower.tendsto_dirichlet_partialSum_of_bounded hCb hre_diff
  have hconv₁ :
      GaloisForLFunctions.RHTower.DirichletConvergesAt
        _root_.RHTower.moebiusShift (σ₁ : ℂ) := by
    refine ⟨L, hL.congr fun D => Finset.sum_congr rfl fun n _ => ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [mul_assoc, ← Complex.cpow_add _ _ hne]
    congr 2; ring
  haveI := _root_.RHTower.nonempty_xiZeroCopy
  have hσ₂_lt : σ₂ < _root_.RHTower.zeroReSup := by dsimp only [σ₂, σ₁]; linarith
  obtain ⟨q, hq_gt⟩ := _root_.RHTower.exists_re_gt_of_lt_zeroReSup hσ₂_lt
  have hstrip := _root_.RHTower.xi_divisor_support_re_mem_open_unit q.1
  have hζq : riemannZeta (q.1 : ℂ) = 0 :=
    (_root_.RHTower.xi_eq_zero_iff_riemannZeta_eq_zero_and_nontrivial.mp
      (_root_.RHTower.xi_eq_zero_of_mem_divisor_support q.1)).1
  have hq_ne1 : (q.1 : ℂ) ≠ 1 := fun h => hstrip.2.ne (by rw [h, Complex.one_re])
  have hσ₁_lt_q : ((σ₁ : ℝ) : ℂ).re < (q.1 : ℂ).re := by
    rw [Complex.ofReal_re]; dsimp only [σ₂, σ₁] at hq_gt ⊢; linarith
  have hmul_one :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.dirichletSum_mul_zeta_of_convergesAt
      hconv₁ hσ₁_lt_q hq_ne1
  rw [hζq, mul_zero] at hmul_one
  exact zero_ne_one hmul_one

/-- **Unconditional convergence and boundedness of `dirichletSurgPoly D moebiusReal s` across
`zeroReSup < Re s`:**
whenever `zeroReSup < Re s`, `D ↦ dirichletSurgPoly D moebiusReal s` converges in `ℂ` and
`D ↦ ‖dirichletSurgPoly D moebiusReal s‖` is bounded above. -/
theorem bddAbove_norm_dirichletSurgPoly_moebius_of_zeroReSup_lt_re
    {s : ℂ} (hs : _root_.RHTower.zeroReSup < s.re) :
    (∃ L : ℂ, Tendsto (fun D : ℕ => dirichletSurgPoly D moebiusReal s) atTop (𝓝 L)) ∧
      BddAbove (Set.range (fun D : ℕ => ‖dirichletSurgPoly D moebiusReal s‖)) := by
  have habsc : 1 / 2 + zetaZeroWidth < s.re := by
    rwa [← zeroReSup_eq_half_add_zetaZeroWidth]
  obtain ⟨L, hL⟩ :=
    GaloisForLFunctions.MultiscaleMollifiedZetaField.moebius_convergesAt_of_abscissa_lt habsc
  have hsurg_eq : ∀ D : ℕ,
      dirichletSurgPoly D moebiusReal s =
        GaloisForLFunctions.RHTower.dirichletPartialSum _root_.RHTower.moebiusShift D s := by
    intro D
    unfold dirichletSurgPoly GaloisForLFunctions.RHTower.dirichletPartialSum
    refine Finset.sum_nbij' (fun d => d - 1) (fun n => n + 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; exact Finset.mem_range.mpr (by omega)
    · intro n hn; have := Finset.mem_range.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro d hd; have := (Finset.mem_Icc.mp hd).1; omega
    · intro _ _; omega
    · intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_cast : ((((d - 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) = (d : ℂ) := by
        rw [Nat.cast_sub hd1]; push_cast; ring
      unfold _root_.RHTower.moebiusShift _root_.RHTower.moebiusCoeffC moebiusReal
      rw [Nat.sub_add_cancel hd1, hd_cast]
      push_cast; rfl
  have hlim : Tendsto (fun D : ℕ => dirichletSurgPoly D moebiusReal s) atTop (𝓝 L) :=
    hL.congr fun D => (hsurg_eq D).symm
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    hlim.norm.cauchySeq.isBounded_range
  refine ⟨⟨L, hlim⟩, ⟨C, ?_⟩⟩
  rintro _ ⟨D, rfl⟩
  have hm := hC (Set.mem_range_self D)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
  exact (le_abs_self _).trans hm

/-! ### Part 3: Real-Axis Thermal Dichotomy of `H_ℝ` and `H̃_ℝ` -/

private lemma abs_floorParityMoebiusSum_le (D X : ℕ) :
    |floorParityMoebiusSum D X| ≤ (D : ℝ) := by
  unfold floorParityMoebiusSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ d ∈ Finset.Icc 1 D, |moebiusReal d * (-1 : ℝ) ^ (X / d)|)
      ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        unfold moebiusReal
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = (D : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

private lemma abs_realThermal_sub_parityCorrected_sq_le_half
    {σ : ℝ} (hσ : 1 / 2 ≤ σ) (D : ℕ) :
    |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ -
        realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ| ≤ 1 / 2 := by
  rcases eq_or_ne D 0 with rfl | hD0
  · simp [realParityCorrectedFloorQuotient, floorParityMoebiusSum]
  · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
    have hdiff :
        realThermalFloorQuotient D (D ^ (2 : ℕ)) σ -
          realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ =
          (1 / 2 : ℝ) * floorParityMoebiusSum D (D ^ (2 : ℕ)) *
            ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-σ) := by
      unfold realParityCorrectedFloorQuotient; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) (-σ))]
    have hpow : ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-σ) = (D : ℝ) ^ (-(2 * σ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_mul hD_pos.le]
      congr 1; push_cast; ring
    rw [hpow]
    have hprod_le1 : (D : ℝ) * (D : ℝ) ^ (-(2 * σ)) ≤ 1 := by
      nth_rw 1 [← Real.rpow_one (D : ℝ)]
      rw [← Real.rpow_add hD_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hD_ge1 (by linarith)
    calc (1 / 2 : ℝ) * |floorParityMoebiusSum D (D ^ (2 : ℕ))| * (D : ℝ) ^ (-(2 * σ))
        ≤ (1 / 2 : ℝ) * (D : ℝ) * (D : ℝ) ^ (-(2 * σ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_floorParityMoebiusSum_le D _) (by norm_num))
            (Real.rpow_nonneg hD_pos.le _)
      _ = (1 / 2 : ℝ) * ((D : ℝ) * (D : ℝ) ^ (-(2 * σ))) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
      _ = 1 / 2 := mul_one _

/-- **Unconditional real-axis unboundedness below `zeroReSup`:**
1. for **every** real `0 < σ < zeroReSup`, `D ↦ |realParityCorrectedFloorQuotient D (D ^ 2) σ|`
   is unbounded above;
2. for **every** real `1 / 2 < σ < zeroReSup`, both `D ↦ |realThermalFloorQuotient D (D ^ 2) σ|`
   and `X ↦ |realThermalFloorQuotient (Nat.sqrt X) X σ|` are unbounded above. -/
theorem not_bddAbove_realThermalFloorQuotient_of_lt_zeroReSup :
    (∀ {σ : ℝ}, 0 < σ → σ < _root_.RHTower.zeroReSup →
      ¬ BddAbove (Set.range (fun D : ℕ => |realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ|))) ∧
    (∀ {σ : ℝ}, 1 / 2 < σ → σ < _root_.RHTower.zeroReSup →
      ¬ BddAbove (Set.range (fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ|)) ∧
      ¬ BddAbove (Set.range (fun X : ℕ => |realThermalFloorQuotient (Nat.sqrt X) X σ|))) := by
  have hpart1 : ∀ {σ : ℝ}, 0 < σ → σ < _root_.RHTower.zeroReSup →
      ¬ BddAbove (Set.range (fun D : ℕ => |realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ|)) := by
    intro σ hσ0 hσ_sup ⟨B, hB⟩
    have hΘ1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
    have hσ1 : σ < 1 := hσ_sup.trans_le hΘ1
    set s : ℂ := (σ : ℂ)
    have hs_re : s.re = σ := Complex.ofReal_re σ
    have hs0 : 0 < s.re := by rw [hs_re]; exact hσ0
    have hs_ne1 : s ≠ 1 := fun h => hσ1.ne (by have := congrArg Complex.re h; simpa [s] using this)
    have hζ_ne : riemannZeta s ≠ 0 := _root_.RHTower.riemannZeta_real_strip_ne_zero hσ0 hσ1
    have hζ_pos : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hζ_ne
    have heta_pos : 0 < ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
      have hnorm2 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - σ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two, Complex.sub_re, Complex.one_re, hs_re]
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 - σ) := Real.one_lt_rpow one_lt_two (by linarith)
      have htri := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) 1
      rw [norm_sub_rev, norm_one, hnorm2] at htri
      linarith
    set C_s : ℝ := (3 / 4 : ℝ) * (‖s‖ * ‖s + 1‖) + (1 / 2 : ℝ) * ‖s‖
    set M_cap : ℝ := max (max B 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖)
      (max ‖dirichletSurgPoly 0 moebiusReal s‖ ‖dirichletSurgPoly 1 moebiusReal s‖ *
        (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖))
    apply not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_zeroReSup (s := s)
      (by rwa [hs_re])
    refine ⟨M_cap / (‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖), ?_⟩
    rintro _ ⟨D, rfl⟩
    by_cases hD2 : 2 ≤ D
    · have hX2 : 2 ≤ D ^ (2 : ℕ) := by nlinarith
      have hDX : D ≤ D ^ (2 : ℕ) := by rw [sq]; exact Nat.le_mul_self D
      have hsqrt : Nat.sqrt (D ^ (2 : ℕ)) = D := by rw [sq]; exact Nat.sqrt_eq D
      have hm := norm_parityCorrectedHighDivisorTail_sqrt_sub_le hX2 hs0 hs_ne1
      rw [hsqrt] at hm
      have hemb := (ofReal_realThermalFloorQuotient_eq (by omega : 1 ≤ D ^ (2 : ℕ)) hDX σ).2
      have htail_norm :
          ‖parityCorrectedHighDivisorTail D (D ^ (2 : ℕ)) s‖ =
            |realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ| := by
        dsimp only [s]
        rw [← hemb, Complex.norm_real, Real.norm_eq_abs]
      have hpow_le1 : ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (Nat.one_le_cast.mpr (by omega)) (by linarith)
      have herr_le : C_s * ((D ^ (2 : ℕ) : ℕ) : ℝ) ^ (-s.re) ≤ C_s :=
        (mul_le_mul_of_nonneg_left hpow_le1 (by dsimp only [C_s]; positivity)).trans_eq (mul_one _)
      have htail_le : ‖parityCorrectedHighDivisorTail D (D ^ (2 : ℕ)) s‖ ≤ max B 0 := by
        rw [htail_norm]
        exact (hB (Set.mem_range_self D)).trans (le_max_left _ _)
      have hdef_le :
          ‖(1 - (2 : ℂ) ^ (1 - s)) * (1 - dirichletSurgPoly D moebiusReal s * riemannZeta s)‖ ≤
            max B 0 + C_s := by
        have htri := norm_sub_norm_le
          ((1 - (2 : ℂ) ^ (1 - s)) * (1 - dirichletSurgPoly D moebiusReal s * riemannZeta s))
          (parityCorrectedHighDivisorTail D (D ^ (2 : ℕ)) s)
        rw [norm_sub_rev] at htri
        dsimp only [C_s] at herr_le ⊢
        linarith [hm, herr_le, htail_le, htri]
      have hprod_le :
          ‖1 - (2 : ℂ) ^ (1 - s)‖ * ‖riemannZeta s‖ * ‖dirichletSurgPoly D moebiusReal s‖ ≤
            max B 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
        rw [norm_mul] at hdef_le
        have htri := norm_sub_norm_le
          (dirichletSurgPoly D moebiusReal s * riemannZeta s) (1 : ℂ)
        rw [norm_sub_rev, norm_one, norm_mul] at htri
        have hmul_tri := mul_le_mul_of_nonneg_left htri (norm_nonneg (1 - (2 : ℂ) ^ (1 - s)))
        nlinarith [hdef_le, hmul_tri]
      rw [le_div_iff₀ (mul_pos heta_pos hζ_pos)]
      have hle_M : max B 0 + C_s + ‖1 - (2 : ℂ) ^ (1 - s)‖ ≤ M_cap := le_max_left _ _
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
  refine ⟨hpart1, fun {σ} hσ_half hσ_sup => ?_⟩
  have hunb_sq :
      ¬ BddAbove (Set.range (fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ|)) := by
    rintro ⟨B, hB⟩
    apply hpart1 (by linarith) hσ_sup
    refine ⟨B + 1 / 2, ?_⟩
    rintro _ ⟨D, rfl⟩
    have h1 := hB (Set.mem_range_self D)
    have h2 := abs_realThermal_sub_parityCorrected_sq_le_half hσ_half.le D
    have htri := abs_sub_abs_le_abs_sub
      (realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ)
      (realThermalFloorQuotient D (D ^ (2 : ℕ)) σ)
    rw [abs_sub_comm] at htri
    linarith
  refine ⟨hunb_sq, ?_⟩
  rintro ⟨B, hB⟩
  apply hunb_sq
  refine ⟨B, ?_⟩
  rintro _ ⟨D, rfl⟩
  have hmem : |realThermalFloorQuotient (Nat.sqrt (D ^ (2 : ℕ))) (D ^ (2 : ℕ)) σ| ∈
      Set.range (fun X : ℕ => |realThermalFloorQuotient (Nat.sqrt X) X σ|) := ⟨D ^ (2 : ℕ), rfl⟩
  have hsq : Nat.sqrt (D ^ (2 : ℕ)) = D := by rw [sq]; exact Nat.sqrt_eq D
  rw [hsq] at hmem
  exact hB hmem

/-- **Real-axis vanishing above `zeroReSup` (`zeroReSup < σ < 1`):**
for every real `zeroReSup < σ < 1`, both `realThermalFloorQuotient (Nat.sqrt X) X σ` and
`realParityCorrectedFloorQuotient (Nat.sqrt X) X σ` converge to `0` as `X → ∞`. -/
theorem tendsto_realThermalFloorQuotient_zero_of_zeroReSup_lt
    {σ : ℝ} (hσ_lo : _root_.RHTower.zeroReSup < σ) (hσ_hi : σ < 1) :
    Tendsto (fun X : ℕ => realThermalFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0) ∧
    Tendsto (fun X : ℕ => realParityCorrectedFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0) := by
  have hhalf : (1 / 2 : ℝ) < σ := lt_of_le_of_lt _root_.RHTower.half_le_zeroReSup hσ_lo
  have habsc : 1 / 2 + zetaZeroWidth < ((σ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re, ← zeroReSup_eq_half_add_zetaZeroWidth]
    exact hσ_lo
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b * b, fun X hX => (Nat.le_sqrt).mpr hX⟩
  have hsqrt_pow : ∀ᶠ X : ℕ in atTop, (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with X _
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have hlim_c := tendsto_alternatingHighDivisorTail_zero_of_abscissa_lt
    (w := (σ : ℂ)) habsc (by simpa using hσ_hi) hsqrt_top (by simpa using hhalf) hsqrt_pow
  have hlim_re : Tendsto (fun X : ℕ => (alternatingHighDivisorTail (Nat.sqrt X) X (σ : ℂ)).re)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp hlim_c
  have hlim1 : Tendsto (fun X : ℕ => realThermalFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0) := by
    refine hlim_re.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX1
    have hDX : Nat.sqrt X ≤ X := (Nat.le_mul_self _).trans (Nat.sqrt_le X)
    rw [← (ofReal_realThermalFloorQuotient_eq hX1 hDX σ).1, Complex.ofReal_re]
  have hcorr_zero : Tendsto (fun X : ℕ =>
      (1 / 2 : ℝ) * floorParityMoebiusSum (Nat.sqrt X) X * (X : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have hgap : 0 < σ - 1 / 2 := by linarith
    have hmaj : Tendsto (fun X : ℕ => (1 / 2 : ℝ) * (X : ℝ) ^ (-(σ - 1 / 2))) atTop (𝓝 0) := by
      simpa using (GaloisForLFunctions.RHTower.tendsto_rpow_neg_nat_atTop hgap).const_mul (1 / 2 : ℝ)
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop 1, hsqrt_pow] with X hX1 hsq
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos hX_pos (-σ))]
    calc (1 / 2 : ℝ) * |floorParityMoebiusSum (Nat.sqrt X) X| * (X : ℝ) ^ (-σ)
        ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((abs_floorParityMoebiusSum_le _ _).trans hsq) (by norm_num))
            (Real.rpow_nonneg hX_pos.le _)
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-σ)) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (-(σ - 1 / 2)) := by
          rw [← Real.rpow_add hX_pos]
          congr 2; ring
  have hlim2 : Tendsto (fun X : ℕ => realParityCorrectedFloorQuotient (Nat.sqrt X) X σ)
      atTop (𝓝 0) := by
    simpa [realParityCorrectedFloorQuotient] using hlim1.sub hcorr_zero
  exact ⟨hlim1, hlim2⟩

/-! ### Part 4: Exact `IsRuler` Rigidity and Four-Way Purely Real `RiemannHypothesis` Equivalence -/

private lemma bounded_of_vanishing_reading {β : ℝ}
    (h : RealThermalFloorQuotientVanishingReading β) :
    RealThermalFloorQuotientBoundedReading β := by
  intro σ hlo hhi
  have hlim := h σ hlo hhi
  have hsq_top : Tendsto (fun D : ℕ => D ^ (2 : ℕ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun D hD => hD.trans (by rw [sq]; exact Nat.le_mul_self D)⟩
  have hcomp : Tendsto (fun D : ℕ => |realThermalFloorQuotient (Nat.sqrt (D ^ 2)) (D ^ 2) σ|)
      atTop (𝓝 0) := by
    simpa using (hlim.comp hsq_top).abs
  have heq : (fun D : ℕ => |realThermalFloorQuotient (Nat.sqrt (D ^ 2)) (D ^ 2) σ|) =
      fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ| := by
    funext D; rw [sq, Nat.sqrt_eq D]
  rw [heq] at hcomp
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    hcomp.cauchySeq.isBounded_range
  refine ⟨C, ?_⟩
  rintro _ ⟨D, rfl⟩
  have hm := hC (Set.mem_range_self D)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
  exact (le_abs_self _).trans hm

/-- **`RealThermalFloorQuotientVanishingReading` is an exact `IsRuler` for `zetaZeroWidth` on
`[0, 1 / 2)`.** -/
theorem isRuler_realThermalFloorQuotientVanishing :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) RealThermalFloorQuotientVanishingReading := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le (by linarith)]
  constructor
  · intro hsup σ hlo hhi
    exact (tendsto_realThermalFloorQuotient_zero_of_zeroReSup_lt (hsup.trans_lt hlo) hhi).1
  · intro hvan
    have hbdd := bounded_of_vanishing_reading hvan
    by_contra hnot
    have hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hnot
    have hΘ1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
    set σ_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
    exact (not_bddAbove_realThermalFloorQuotient_of_lt_zeroReSup.2
      (σ := σ_mid) (by dsimp only [σ_mid]; linarith) (by dsimp only [σ_mid]; linarith)).1
      (hbdd σ_mid (by dsimp only [σ_mid]; linarith) (by dsimp only [σ_mid]; linarith))

/-- **`RealThermalFloorQuotientBoundedReading` is an exact `IsRuler` for `zetaZeroWidth` on
`[0, 1 / 2)`.** -/
theorem isRuler_realThermalFloorQuotientBounded :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      zetaZeroWidth (Set.Ico 0 (1 / 2)) RealThermalFloorQuotientBoundedReading := by
  intro β hβ
  rw [isRuler_realThermalFloorQuotientVanishing β hβ]
  constructor
  · exact bounded_of_vanishing_reading
  · intro hbdd
    have hβ0 : 0 ≤ β := hβ.1
    have hsup : _root_.RHTower.zeroReSup ≤ 1 / 2 + β := by
      by_contra hnot
      have hgt : 1 / 2 + β < _root_.RHTower.zeroReSup := not_le.mp hnot
      have hΘ1 : _root_.RHTower.zeroReSup ≤ 1 := _root_.RHTower.zeroReSup_le_one
      set σ_mid : ℝ := ((1 / 2 + β) + _root_.RHTower.zeroReSup) / 2
      exact (not_bddAbove_realThermalFloorQuotient_of_lt_zeroReSup.2
        (σ := σ_mid) (by dsimp only [σ_mid]; linarith) (by dsimp only [σ_mid]; linarith)).1
        (hbdd σ_mid (by dsimp only [σ_mid]; linarith) (by dsimp only [σ_mid]; linarith))
    intro σ hlo hhi
    exact (tendsto_realThermalFloorQuotient_zero_of_zeroReSup_lt (hsup.trans_lt hlo) hhi).1

/-- **Unconditional Stage-3 real-axis thermal seed (`β = 29993 / 80000`, i.e. `69993 / 80000 < σ < 1`):**
both real-axis floor-quotient readings hold unconditionally at `β = 29993 / 80000`. -/
theorem realThermalFloorQuotient_sub_69993_seed :
    RealThermalFloorQuotientVanishingReading (29993 / 80000) ∧
    RealThermalFloorQuotientBoundedReading (29993 / 80000) := by
  have hw_le : zetaZeroWidth ≤ 29993 / 80000 := by
    have h : _root_.RHTower.zeroReSup ≤ 69993 / 80000 := by
      refine _root_.RHTower.zeroReSup_le_of_forall_re_le fun z => ?_
      by_contra hgt
      exact GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_69993_div_80000_lt_re
        (not_le.mp hgt) (_root_.RHTower.riemannZeta_eq_zero_of_xiZeroCopy z)
    rw [zeroReSup_eq_half_add_zetaZeroWidth] at h
    linarith
  exact ⟨(isRuler_realThermalFloorQuotientVanishing (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le,
    (isRuler_realThermalFloorQuotientBounded (29993 / 80000) ⟨by norm_num, by norm_num⟩).mp hw_le⟩

/-- **Four-way purely real 1D `RiemannHypothesis` equivalence (`1 / 2 < σ ≤ 69993 / 80000`, zero
oscillatory heights `t ≠ 0`):**
`RiemannHypothesis` is unconditionally equivalent to each of:
1. asymptotic vanishing `realThermalFloorQuotient (Nat.sqrt X) X σ → 0` for every real
   `σ ∈ (1 / 2, 69993 / 80000]`;
2. boundedness of `D ↦ |realThermalFloorQuotient D (D ^ 2) σ|` for every real
   `σ ∈ (1 / 2, 69993 / 80000]`;
3. boundedness of `D ↦ |realParityCorrectedFloorQuotient D (D ^ 2) σ|` for every real
   `σ ∈ (1 / 2, 69993 / 80000]`. -/
theorem rh_iff_realAxis_thermal_floorQuotient_sub_69993 :
    (RiemannHypothesis ↔
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
        Tendsto (fun X : ℕ => realThermalFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0)) ∧
    (RiemannHypothesis ↔
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
        BddAbove (Set.range (fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ|))) ∧
    (RiemannHypothesis ↔
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
        BddAbove (Set.range (fun D : ℕ => |realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ|))) := by
  have hrh_w0 : RiemannHypothesis ↔ zetaZeroWidth ≤ 0 := by
    rw [riemannHypothesis_iff_zetaZeroWidth_eq_zero]
    exact ⟨fun h => by linarith, fun h => le_antisymm h GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg⟩
  obtain ⟨hseed_van, hseed_bdd⟩ := realThermalFloorQuotient_sub_69993_seed
  have hiff1 :
      RiemannHypothesis ↔
        ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
          Tendsto (fun X : ℕ => realThermalFloorQuotient (Nat.sqrt X) X σ) atTop (𝓝 0) := by
    rw [hrh_w0, isRuler_realThermalFloorQuotientVanishing 0 ⟨le_rfl, by norm_num⟩]
    constructor
    · intro h σ hlo hhi
      exact h σ (by linarith) (by linarith)
    · intro h σ hlo hhi
      by_cases hle : σ ≤ 69993 / 80000
      · exact h σ (by linarith) hle
      · exact hseed_van σ (by linarith) hhi
  have hiff2 :
      RiemannHypothesis ↔
        ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 69993 / 80000 →
          BddAbove (Set.range (fun D : ℕ => |realThermalFloorQuotient D (D ^ (2 : ℕ)) σ|)) := by
    rw [hrh_w0, isRuler_realThermalFloorQuotientBounded 0 ⟨le_rfl, by norm_num⟩]
    constructor
    · intro h σ hlo hhi
      exact h σ (by linarith) (by linarith)
    · intro h σ hlo hhi
      by_cases hle : σ ≤ 69993 / 80000
      · exact h σ (by linarith) hle
      · exact hseed_bdd σ (by linarith) hhi
  refine ⟨hiff1, hiff2, hiff2.trans ?_⟩
  refine forall_congr' fun σ => imp_congr_right fun hlo => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1 / 2, ?_⟩
    rintro _ ⟨D, rfl⟩
    have h1 := hB (Set.mem_range_self D)
    have h2 := abs_realThermal_sub_parityCorrected_sq_le_half hlo.le D
    have htri := abs_sub_abs_le_abs_sub
      (realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ)
      (realThermalFloorQuotient D (D ^ (2 : ℕ)) σ)
    rw [abs_sub_comm] at htri
    linarith
  · rintro ⟨B, hB⟩
    refine ⟨B + 1 / 2, ?_⟩
    rintro _ ⟨D, rfl⟩
    have h1 := hB (Set.mem_range_self D)
    have h2 := abs_realThermal_sub_parityCorrected_sq_le_half hlo.le D
    have htri := abs_sub_abs_le_abs_sub
      (realThermalFloorQuotient D (D ^ (2 : ℕ)) σ)
      (realParityCorrectedFloorQuotient D (D ^ (2 : ℕ)) σ)
    linarith

#print axioms ofReal_realThermalFloorQuotient_eq
#print axioms not_bddAbove_norm_dirichletSurgPoly_moebius_of_re_lt_zeroReSup
#print axioms bddAbove_norm_dirichletSurgPoly_moebius_of_zeroReSup_lt_re
#print axioms not_bddAbove_realThermalFloorQuotient_of_lt_zeroReSup
#print axioms tendsto_realThermalFloorQuotient_zero_of_zeroReSup_lt
#print axioms isRuler_realThermalFloorQuotientVanishing
#print axioms isRuler_realThermalFloorQuotientBounded
#print axioms realThermalFloorQuotient_sub_69993_seed
#print axioms rh_iff_realAxis_thermal_floorQuotient_sub_69993

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CutoffSeparation

end
