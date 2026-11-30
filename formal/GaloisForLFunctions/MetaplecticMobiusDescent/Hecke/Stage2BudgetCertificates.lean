import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage1TrueVertexBudgetAndFarkasBarrier

/-!
# Three-Stage Decoupled Complete-Factor Certificates and Sub-Farkas-Barrier Vertex `139987 / 160000`

Iterating hit-shift-invariant complete-factor selection across `ν ∈ [2/5, 3/4]` in three decoupled
stages (`ν₁ = 4/9`, `ν₂ = 21/50`, `ν₃ = 2/5`) replaces the single-stage inverse-marked line
`269/500 - (69/125) r` on `[69/100, 19/26]` with three steeper inverse-marked lines:

* **Stage 1 (`stageSpec1`):** `g₁(r) = 54113/100000 - (89/160) r` on `[67/100, 457/625]`,
  `d ∈ [8/25, 5/6]`, `ν ∈ [4/9, 3/4]`, `(c_w, c_z) = (9/40, 1/4)`.
* **Stage 2 (`stageSpec2`):** `g₂(r) = 11257/20000 - (469/800) r` on `[86/125, 181/250]`,
  `d ∈ [2/5, 5/6]`, `ν ∈ [21/50, 3/4]`, `(c_w, c_z) = (9/40, 2/15)`.
* **Stage 3 (`stageSpec3`):** `g₃(r) = 727687/1250000 - (2453/4000) r` on `[351/500, 1787/2500]`,
  `d ∈ [1/2, 5/6]`, `ν ∈ [2/5, 3/4]`, `(c_w, c_z) = (9/40, 3/25)`.

Combining `g₁`, `g₂`, `g₃` across the nested critical boxes
`B₃ = [9/25, 971/2500] × [1999/4000, 1/2] ⊂ B₂ = [17/50, 203/500] × [49/100, 1/2] ⊂
B₁ = [33/100, 207/500] × [47/100, 1/2]` strictly lowers the balanced row-count exponent on all
three Stage-1 Farkas pinch bins `{40/103, 127/327, 87/224}` and yields an unconditional
Gram-admissible certificate strictly below the unconstrained `ℝ³` Stage-1 Farkas barrier
`14925581 / 17059187`:

* **Sub-Farkas-barrier Stage-2 vertex (`endpoint_certificate_stage2_vertex`).**
  At `(lx, ly, ℓ) = (3513/10000, 11561/24000, 20039/120000)` (`M = 99961/120000 > 4/5`,
  `1 + 3ℓ = 60039/40000 ≤ 99961/60000 = 2M`, Gram gap `2 lx - ly - ℓ = 6509/120000 > 0`),
  `lowBoundary = lowBoundaryGen = 139987/160000 < 14925581/17059187 < 139989/160000` and
  `1 - 139987/160000 = 20013/160000 > 2133606/17059187 > 20011/160000`, with
  `endpointExponent ≤ -1/200000` across all `[0, 5/6] × [0, 1/2]`.
-/

namespace GaloisForLFunctions.FamilyContinuationTheory.Budget

open scoped BigOperators Classical

noncomputable section

/-! ### Part 1: Degree-`4` univariate Bernstein helper and `[2/5, 3/4]` witness widths -/

/-- Degree-`4` univariate Bernstein polynomial on `[0, 1]`. -/
def bernstein4 (w c0 c1 c2 c3 c4 : ℝ) : ℝ :=
  c0 * (1 - w) ^ 4 + 4 * c1 * w * (1 - w) ^ 3 + 6 * c2 * w ^ 2 * (1 - w) ^ 2 +
    4 * c3 * w ^ 3 * (1 - w) + c4 * w ^ 4

theorem bernstein4_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (c0 c1 c2 c3 c4 : ℝ)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    0 ≤ bernstein4 w c0 c1 c2 c3 c4 := by
  have hw' : 0 ≤ 1 - w := by linarith
  unfold bernstein4
  positivity

/-- Across `ν ∈ [2/5, 3/4]` and `x ∈ [0, 1/2]`, both the Stage-0 inverse witness width
`(1 - stage1Crossing ν x) / 2` and the Stage-0 plain witness width
`(1 - 2 ((1 + ν rowP x / (2 rowJ ν x)) - stage1Crossing ν x)) · (2/9)` are nonnegative. -/
theorem stage0_witness_widths_nonneg_25_34 {ν x : ℝ}
    (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - stage1Crossing ν x) / 2 ∧
      0 ≤ (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  set u := (ν - 2 / 5) / (3 / 4 - 2 / 5)
  set v := x / (1 / 2)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 4 - 2 / 5)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg hx0 (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith)
  constructor
  · have hpos := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 13 / 10) (c01 := 1729 / 1620) (c02 := 1261 / 1458) (c03 := 3367 / 4860)
      (c10 := 31 / 40) (c11 := 4123 / 6480) (c12 := 3007 / 5832) (c13 := 8029 / 19440)
      (c20 := 1 / 4) (c21 := 133 / 648) (c22 := 485 / 2916) (c23 := 259 / 1944)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
        bernstein23 u v (13 / 10) (1729 / 1620) (1261 / 1458) (3367 / 4860)
          (31 / 40) (4123 / 6480) (3007 / 5832) (8029 / 19440)
          (1 / 4) (133 / 648) (485 / 2916) (259 / 1944) := by
      dsimp [u, v]; unfold stage1Crossing; field_simp [hD0.ne', hJ0.ne']
      unfold bernstein23 rowJ rowD rowP; ring
    nlinarith
  · have hpos := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 26 / 45) (c01 := 1534 / 3645) (c02 := 143 / 486) (c03 := 481 / 2430)
      (c10 := 31 / 90) (c11 := 1829 / 7290) (c12 := 341 / 1944) (c13 := 1147 / 9720)
      (c20 := 1 / 9) (c21 := 59 / 729) (c22 := 55 / 972) (c23 := 37 / 972)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) *
          (2 * rowD x * rowJ ν x) =
        bernstein23 u v (26 / 45) (1534 / 3645) (143 / 486) (481 / 2430)
          (31 / 90) (1829 / 7290) (341 / 1944) (1147 / 9720)
          (1 / 9) (59 / 729) (55 / 972) (37 / 972) := by
      dsimp [u, v]; unfold stage1Crossing; field_simp [hD0.ne', hJ0.ne']
      unfold bernstein23 rowJ rowD rowP; ring
    nlinarith

/-! ### Part 2: `StageStepSpec`, `StageStepValid`, and uniform stage consequences -/

/-- Parameter specification for one stage of complete-factor dual-row selection. -/
structure StageStepSpec where
  is_higher : Bool
  g0_prev : ℝ
  g1_prev : ℝ
  r_prev_lo : ℝ
  d_prev_lo : ℝ
  r_lo : ℝ
  r_top : ℝ
  d_lo : ℝ
  nu_lo : ℝ
  cw : ℝ
  cz : ℝ
  envPrev : ℝ → ℝ

namespace StageStepSpec

def g0 (S : StageStepSpec) : ℝ := S.g0_prev + S.cz * S.cw * S.r_top
def g1 (S : StageStepSpec) : ℝ := S.g1_prev + S.cz * S.cw
def line (S : StageStepSpec) (r : ℝ) : ℝ := S.g0 - S.g1 * r
def prevLine (S : StageStepSpec) (r : ℝ) : ℝ := S.g0_prev - S.g1_prev * r
def width (S : StageStepSpec) (r : ℝ) : ℝ := S.cw * (S.r_top - r)
def dualScale (S : StageStepSpec) (r : ℝ) : ℝ := 1 - 6 * S.width r
def remWidth (S : StageStepSpec) (r : ℝ) : ℝ := S.line r - S.width r
def cJ (S : StageStepSpec) : ℝ := 1 / S.nu_lo - 4 / 3
def jCap (S : StageStepSpec) (r : ℝ) : ℝ := S.cJ * S.width r
def envNext (S : StageStepSpec) (r : ℝ) : ℝ := max (S.line r) (S.envPrev r)

end StageStepSpec

/-- Stage-1 complete-factor parameters (`ν₁ = 4/9`, `[67/100, 457/625]`, `d ∈ [8/25, 5/6]`). -/
def stageSpec1 : StageStepSpec where
  is_higher := false
  g0_prev := 1 / 2
  g1_prev := 1 / 2
  r_prev_lo := 457 / 625
  d_prev_lo := 8 / 25
  r_lo := 67 / 100
  r_top := 457 / 625
  d_lo := 8 / 25
  nu_lo := 4 / 9
  cw := 9 / 40
  cz := 1 / 4
  envPrev := fun r => (1 - r) / 2

/-- Stage-2 complete-factor parameters (`ν₂ = 21/50`, `[86/125, 181/250]`, `d ∈ [2/5, 5/6]`). -/
def stageSpec2 : StageStepSpec where
  is_higher := true
  g0_prev := 54113 / 100000
  g1_prev := 89 / 160
  r_prev_lo := 67 / 100
  d_prev_lo := 8 / 25
  r_lo := 86 / 125
  r_top := 181 / 250
  d_lo := 2 / 5
  nu_lo := 21 / 50
  cw := 9 / 40
  cz := 2 / 15
  envPrev := stageSpec1.envNext

/-- Stage-3 complete-factor parameters (`ν₃ = 2/5`, `[351/500, 1787/2500]`, `d ∈ [1/2, 5/6]`). -/
def stageSpec3 : StageStepSpec where
  is_higher := true
  g0_prev := 11257 / 20000
  g1_prev := 469 / 800
  r_prev_lo := 86 / 125
  d_prev_lo := 2 / 5
  r_lo := 351 / 500
  r_top := 1787 / 2500
  d_lo := 1 / 2
  nu_lo := 2 / 5
  cw := 9 / 40
  cz := 3 / 25
  envPrev := stageSpec2.envNext

@[simp] theorem stageSpec1_g0 : stageSpec1.g0 = 54113 / 100000 := by
  unfold StageStepSpec.g0 stageSpec1; norm_num
@[simp] theorem stageSpec1_g1 : stageSpec1.g1 = 89 / 160 := by
  unfold StageStepSpec.g1 stageSpec1; norm_num
@[simp] theorem stageSpec2_g0 : stageSpec2.g0 = 11257 / 20000 := by
  unfold StageStepSpec.g0 stageSpec2; norm_num
@[simp] theorem stageSpec2_g1 : stageSpec2.g1 = 469 / 800 := by
  unfold StageStepSpec.g1 stageSpec2; norm_num
@[simp] theorem stageSpec3_g0 : stageSpec3.g0 = 727687 / 1250000 := by
  unfold StageStepSpec.g0 stageSpec3; norm_num
@[simp] theorem stageSpec3_g1 : stageSpec3.g1 = 2453 / 4000 := by
  unfold StageStepSpec.g1 stageSpec3; norm_num

/-- Proved certificate bundle for a `StageStepSpec`, encapsulating all large-value, slot-supply,
hit-shift, non-tiny cube margin, low/small-`H` endpoint, and Case-2 slot-keeping obligations. -/
structure StageStepValid (S : StageStepSpec) : Prop where
  d_lo_bounds : 8 / 25 ≤ S.d_lo ∧ S.d_lo ≤ 1 / 2
  r_bounds : 67 / 100 ≤ S.r_lo ∧ S.r_lo < S.r_top ∧ S.r_top ≤ 457 / 625
  nu_bounds : 2 / 5 ≤ S.nu_lo ∧ S.nu_lo ≤ 1 / 2
  cw_cz_bounds : 0 < S.cw ∧ S.cw ≤ 1 / 4 ∧ 0 < S.cz ∧ S.cz ≤ 1 / 4
  g_bounds : 1 / 2 ≤ S.g0_prev ∧ S.g0_prev ≤ 3 / 5 ∧
    1 / 2 ≤ S.g1_prev ∧ S.g1_prev ≤ 3 / 5 ∧ S.g1_prev < 1 - S.cz ∧ S.g1 ≤ 7 / 10
  prev_above_s0 : ∀ r, S.r_lo ≤ r → r ≤ S.r_top →
    (1 - r) / 2 ≤ S.prevLine r ∧ S.prevLine r ≤ (1 - r) / 2 + 1 / 400
  prev_at_lo : S.prevLine S.r_lo ≤ 33 / 200
  prev_at_457 : S.prevLine (457 / 625) ≤ 84 / 625
  base_stage_prev : S.is_higher = false → S.g0_prev = 1 / 2 ∧ S.g1_prev = 1 / 2
  higher_d_step : S.is_higher = true →
    8 / 25 ≤ S.d_prev_lo ∧ S.d_prev_lo ≤ (4 / 5) * S.d_lo ∧
      67 / 100 ≤ S.r_prev_lo ∧ S.r_prev_lo ≤ S.r_lo ∧
      S.prevLine S.r_lo ≤ (1 - S.r_prev_lo) / 2
  env_prev_bounds : S.is_higher = true →
    ∀ r, S.r_prev_lo ≤ r → r ≤ 457 / 625 →
      S.prevLine r ≤ S.envPrev r ∧ 0 ≤ S.prevLine r ∧ S.envPrev r ≤ 1 / 5
  excess_lo_bound : 2 * S.line S.r_lo + S.r_lo - 1 ≤ 71 / 10000
  interval_bounds : ∀ {r : ℝ}, S.r_lo ≤ r → r ≤ S.r_top →
    0 ≤ S.width r ∧ S.width r ≤ 3 / 200 ∧ 0 ≤ S.remWidth r ∧ S.line r ≤ 1 / 5 ∧
      r + S.line r - 1 + 4 * S.width r ≤ -(1 / 10)
  large_value_th0 : ∀ {r ν x : ℝ}, S.r_lo ≤ r → r ≤ S.r_top →
    S.nu_lo ≤ ν → ν ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
    rowCount ν x + ν * r + 2 * x * ν * S.prevLine r ≤ 1 - 1 / 3000
  large_value_th1 : ∀ {r ν x : ℝ}, S.r_lo ≤ r → r ≤ S.r_top →
    S.nu_lo ≤ ν → ν ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
    S.dualScale r * rowCount ν x + ν * r + 2 * x * ν * S.remWidth r ≤
      S.dualScale r + S.width r - 1 / 3000
  slot_supply_th1 : ∀ {r ell ν x : ℝ}, S.r_lo ≤ r → r ≤ S.r_top →
    0 ≤ ell → ell ≤ 1 / 125 → S.nu_lo ≤ ν → ν ≤ 3 / 4 → 0 ≤ x → x ≤ 1 / 2 →
    (S.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤
      S.remWidth r - S.jCap r - ell ∧
    (S.dualScale r - 6 * ell) *
        (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤
      S.remWidth r - S.jCap r - ell
  case2_prev_coeff : 6 * S.g0_prev - 1 + S.cz ≤ 1 / S.nu_lo

section DerivedStageConsequences

variable {S : StageStepSpec}

/-- Right-envelope monotonicity on `[S.r_lo, 457 / 625]`. -/
theorem StageStepValid.envNext_bounds (hS : StageStepValid S) {r : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ 457 / 625)
    (hprev_lo : (1 - r) / 2 ≤ S.envPrev r) (hprev_hi : S.envPrev r ≤ 1 / 5) :
    S.line r ≤ S.envNext r ∧ 0 ≤ S.envNext r ∧
      (1 - r) / 2 ≤ S.envNext r ∧ S.envNext r ≤ 1 / 5 := by
  have hr_b := hS.r_bounds
  have hcw := hS.cw_cz_bounds
  have hg := hS.g_bounds
  have hl_hi : S.line r ≤ S.line S.r_lo := by
    unfold StageStepSpec.line StageStepSpec.g1
    have hg1_pos : 0 ≤ S.g1_prev + S.cz * S.cw := by nlinarith
    nlinarith
  have hl_15 : S.line S.r_lo ≤ 1 / 5 :=
    (hS.interval_bounds le_rfl hr_b.2.1.le).2.2.2.1
  unfold StageStepSpec.envNext
  refine ⟨le_max_left _ _, ?_, hprev_lo.trans (le_max_right _ _), max_le (hl_hi.trans hl_15) hprev_hi⟩
  linarith [hprev_lo.trans (le_max_right (S.line r) (S.envPrev r))]

/-- Non-tiny cube-bin margin: across `[S.r_lo, S.r_top]`, `2 * S.line r + r - 1 ≤ 71 / 10000`. -/
theorem StageStepValid.excess_bound_on_interval (hS : StageStepValid S) {r : ℝ}
    (hr0 : S.r_lo ≤ r) (_hr1 : r ≤ S.r_top) :
    2 * S.line r + r - 1 ≤ 71 / 10000 := by
  have hex := hS.excess_lo_bound
  have hg := hS.g_bounds
  have hcw := hS.cw_cz_bounds
  have hslope : 1 / 2 < S.g1 := by
    unfold StageStepSpec.g1; nlinarith [hg.2.2.1, hcw.1, hcw.2.2.1]
  have hdiff : (2 * S.line r + r - 1) - (2 * S.line S.r_lo + S.r_lo - 1) =
      (1 - 2 * S.g1) * (r - S.r_lo) := by
    unfold StageStepSpec.line; ring
  nlinarith

/-- Convex-interpolated large-value bound with `ell`, `x₆`, `V₀`, `z_Jv`, `z_J`, `z_coll`. -/
theorem StageStepValid.convex_large_value_with_ell (hS : StageStepValid S)
    {r θ ell z_Jv x6 V₀ z_J z_coll ν x : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ S.r_top)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hell0 : 0 ≤ ell) (_hJv0 : 0 ≤ z_Jv) (hJv : z_Jv ≤ ell)
    (hx6 : 0 ≤ x6) (hV0 : 0 ≤ V₀) (hzJ0 : 0 ≤ z_J) (hzc0 : 0 ≤ z_coll)
    (hν0 : S.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    3 * ell + 5 * (θ * S.width r) + x6 +
      ((1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6) * rowCount ν x +
      ν * (r - V₀ - 3 * ell + z_Jv - z_coll) +
      2 * x * ν * (((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll) ≤
      1 - 1 / 3000 := by
  have hnu_b := hS.nu_bounds
  have hν_nn : 0 ≤ ν := by linarith only [hnu_b.1, hν0]
  have h0 := hS.large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  have h1 := hS.large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  have h1' : 5 * S.width r + S.dualScale r * rowCount ν x + ν * r + 2 * x * ν * S.remWidth r ≤
      1 - 1 / 3000 := by
    have hd : S.dualScale r + S.width r = 1 - 5 * S.width r := by
      unfold StageStepSpec.dualScale; ring
    linarith only [h1, hd]
  let H_th := (1 - θ) * 1 + θ * S.dualScale r
  have hconv : 5 * (θ * S.width r) + H_th * rowCount ν x + ν * r +
      2 * x * ν * ((1 - θ) * S.prevLine r + θ * S.remWidth r) ≤ 1 - 1 / 3000 := by
    have hid : 5 * (θ * S.width r) + H_th * rowCount ν x + ν * r +
        2 * x * ν * ((1 - θ) * S.prevLine r + θ * S.remWidth r) =
        (1 - θ) * (rowCount ν x + ν * r + 2 * x * ν * S.prevLine r) +
        θ * (5 * S.width r + S.dualScale r * rowCount ν x + ν * r + 2 * x * ν * S.remWidth r) := by
      dsimp only [H_th]; ring
    rw [hid]
    have h1θ : 0 ≤ 1 - θ := by linarith only [hθ1]
    have hc0 := mul_le_mul_of_nonneg_left h0 h1θ
    have hc1 := mul_le_mul_of_nonneg_left h1' hθ0
    linarith only [hc0, hc1, hθ1]
  have hrc0 : 1 - ν ≤ rowCount ν x := by
    have hP0 : 0 ≤ rowP x := by unfold rowP; exact mul_nonneg (by linarith) (by linarith)
    have hJ := rowJ_pos (δ := ν) (x := x) hν_nn (by linarith only [hν1]) hx1
    unfold rowCount
    have hq : 0 ≤ (5 / 6 - ν) * ν * rowP x / (2 * rowJ ν x) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hν1]) hν_nn) hP0) (by linarith only [hJ])
    linarith only [hq]
  have hsave_ell : 3 * ell + (H_th - 6 * ell) * rowCount ν x - ν * (3 * ell - z_Jv) -
      2 * x * ν * z_Jv ≤ H_th * rowCount ν x := by
    have h1x : 0 ≤ 1 - 2 * x := by linarith only [hx1]
    have hJv_save : z_Jv * ν * (1 - 2 * x) ≤ ell * ν * (1 - 2 * x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJv hν_nn) h1x
    have h2xν : 0 ≤ 2 * x * ν := by positivity
    have hcoef : 3 - 6 * rowCount ν x - 3 * ν + ν * (1 - 2 * x) ≤ 0 := by
      have hid : 3 - 6 * rowCount ν x - 3 * ν + ν * (1 - 2 * x) =
          3 - 6 * rowCount ν x - 2 * ν - 2 * x * ν := by ring
      linarith only [hid, hrc0, hν1, h2xν]
    have h2 : ell * (3 - 6 * rowCount ν x - 3 * ν + ν * (1 - 2 * x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hell0 hcoef
    have hid2 : 3 * ell + (H_th - 6 * ell) * rowCount ν x - ν * (3 * ell - z_Jv) -
        2 * x * ν * z_Jv - H_th * rowCount ν x =
        ell * (3 - 6 * rowCount ν x - 3 * ν + ν * (1 - 2 * x)) +
          (z_Jv * ν * (1 - 2 * x) - ell * ν * (1 - 2 * x)) := by ring
    linarith only [hid2, h2, hJv_save]
  have hm_x6 := stage1_sixth_power_monotonicity (H₀ := H_th - 6 * ell) hx6 hν_nn hν1 hx1
  have hsave_x6 : x6 + (H_th - 6 * ell - 6 * x6) * rowCount ν x ≤
      (H_th - 6 * ell) * rowCount ν x := by
    linarith only [hm_x6, hx6]
  have hdrop : 0 ≤ ν * V₀ + ν * z_coll + 2 * x * ν * (z_J + z_coll) := by positivity
  have hfinal_id : 3 * ell + 5 * (θ * S.width r) + x6 +
      (H_th - 6 * ell - 6 * x6) * rowCount ν x +
      ν * (r - V₀ - 3 * ell + z_Jv - z_coll) +
      2 * x * ν * (((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll) =
      (5 * (θ * S.width r) + H_th * rowCount ν x + ν * r +
        2 * x * ν * ((1 - θ) * S.prevLine r + θ * S.remWidth r)) +
      (x6 + (H_th - 6 * ell - 6 * x6) * rowCount ν x - (H_th - 6 * ell) * rowCount ν x) +
      (3 * ell + (H_th - 6 * ell) * rowCount ν x - ν * (3 * ell - z_Jv) -
        2 * x * ν * z_Jv - H_th * rowCount ν x) -
      (ν * V₀ + ν * z_coll + 2 * x * ν * (z_J + z_coll)) := by ring
  dsimp only [H_th] at hfinal_id hconv hsave_ell hsave_x6
  linarith only [hfinal_id, hconv, hsave_ell, hsave_x6, hdrop]

/-- Convex-interpolated slot-supply certificate with `ell ∈ [0, 1 / 125]`, `x₆ ≥ 0`, and
`z_J + z_coll ≤ θ · S.jCap r`. -/
theorem StageStepValid.convex_slot_supply_with_ell (hS : StageStepValid S)
    {r θ ell z_Jv x6 ν x z_J z_coll : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ S.r_top)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125) (hJv : z_Jv ≤ ell) (hx6 : 0 ≤ x6)
    (hν0 : S.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hzJ_cap : z_J + z_coll ≤ θ * S.jCap r) :
    ((1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6) * (1 - stage1Crossing ν x) / 2 +
        1 / 10000 ≤ ((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll ∧
      ((1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6) *
          (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) +
          1 / 10000 ≤ ((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll := by
  have hnu_b := hS.nu_bounds
  have hr_b := hS.r_bounds
  have hW_nn := stage0_witness_widths_nonneg_25_34 (hnu_b.1.trans hν0) hν1 hx0 hx1
  have h_th1 := hS.slot_supply_th1 hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1
  have h_top := hS.slot_supply_th1 hr_b.2.1.le le_rfl hell0 hell1 hν0 hν1 hx0 hx1
  have htop_simps : S.dualScale S.r_top = 1 ∧ S.jCap S.r_top = 0 ∧
      S.remWidth S.r_top = S.prevLine S.r_top := by
    unfold StageStepSpec.dualScale StageStepSpec.jCap StageStepSpec.remWidth
      StageStepSpec.line StageStepSpec.prevLine StageStepSpec.width
      StageStepSpec.g0 StageStepSpec.g1
    exact ⟨by ring, by ring, by ring⟩
  have hprev_mono : S.prevLine S.r_top ≤ S.prevLine r := by
    unfold StageStepSpec.prevLine
    have hg1_nn : 0 ≤ S.g1_prev := by linarith only [hS.g_bounds.2.2.1]
    have hrdiff : 0 ≤ S.r_top - r := by linarith only [hr1]
    have hm := mul_nonneg hg1_nn hrdiff
    linarith only [hm]
  have h_th0_1 : (1 - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤ S.prevLine r - ell := by
    have h1 := h_top.1
    rw [htop_simps.1, htop_simps.2.1, htop_simps.2.2, sub_zero] at h1
    linarith only [h1, hprev_mono]
  have h_th0_2 : (1 - 6 * ell) *
      (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤
      S.prevLine r - ell := by
    have h2 := h_top.2
    rw [htop_simps.1, htop_simps.2.1, htop_simps.2.2, sub_zero] at h2
    linarith only [h2, hprev_mono]
  have h1θ : 0 ≤ 1 - θ := by linarith only [hθ1]
  have hzT_lo : (1 - θ) * (S.prevLine r - ell) + θ * (S.remWidth r - S.jCap r - ell) ≤
      ((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll := by
    have hid : (1 - θ) * (S.prevLine r - ell) + θ * (S.remWidth r - S.jCap r - ell) =
        ((1 - θ) * S.prevLine r + θ * S.remWidth r) - ell - θ * S.jCap r := by ring
    linarith only [hid, hJv, hzJ_cap]
  generalize hC1 : 1 - stage1Crossing ν x = C₁ at hW_nn h_th0_1 h_th1 ⊢
  generalize hC2 : 1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x) = C₂
    at hW_nn h_th0_2 h_th1 ⊢
  have hC1_nn : 0 ≤ C₁ := by linarith only [hW_nn.1]
  have hC2_nn : 0 ≤ C₂ := by linarith only [hW_nn.2]
  constructor
  · have hx6_nn : 0 ≤ 6 * x6 * C₁ / 2 := by positivity
    have hc0 := mul_le_mul_of_nonneg_left h_th0_1 h1θ
    have hc1 := mul_le_mul_of_nonneg_left h_th1.1 hθ0
    have hid : ((1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6) * C₁ / 2 + 1 / 10000 =
        (1 - θ) * ((1 - 6 * ell) * C₁ / 2 + 1 / 10000) +
        θ * ((S.dualScale r - 6 * ell) * C₁ / 2 + 1 / 10000) - 6 * x6 * C₁ / 2 := by ring
    linarith only [hid, hc0, hc1, hx6_nn, hzT_lo]
  · have hx6_nn : 0 ≤ 6 * x6 * C₂ * (2 / 9) := by positivity
    have hc0 := mul_le_mul_of_nonneg_left h_th0_2 h1θ
    have hc1 := mul_le_mul_of_nonneg_left h_th1.2 hθ0
    have hid : ((1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6) * C₂ * (2 / 9) + 1 / 10000 =
        (1 - θ) * ((1 - 6 * ell) * C₂ * (2 / 9) + 1 / 10000) +
        θ * ((S.dualScale r - 6 * ell) * C₂ * (2 / 9) + 1 / 10000) -
        6 * x6 * C₂ * (2 / 9) := by ring
    linarith only [hid, hc0, hc1, hx6_nn, hzT_lo]

/-- Greedy subset selection: for `w ≥ 0` with `w i ≤ δ` and `cap < ∑ i ∈ S₀, w i` (`0 ≤ cap`),
there exists `U ⊆ S₀` with `cap - δ ≤ ∑ i ∈ U, w i ≤ cap`. -/
lemma exists_subset_sum_between {α : Type*} (S₀ : Finset α) (w : α → ℝ) {cap δ : ℝ}
    (hw0 : ∀ i ∈ S₀, 0 ≤ w i) (hw_hi : ∀ i ∈ S₀, w i ≤ δ)
    (hcap0 : 0 ≤ cap) (hgt : cap < ∑ i ∈ S₀, w i) :
    ∃ U ⊆ S₀, cap - δ ≤ ∑ i ∈ U, w i ∧ (∑ i ∈ U, w i) ≤ cap := by
  induction S₀ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at hgt
    exact absurd hcap0 (not_le_of_gt hgt)
  | @insert a s ha ih =>
    have hw0_s : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
    have hwhi_s : ∀ i ∈ s, w i ≤ δ := fun i hi => hw_hi i (Finset.mem_insert_of_mem hi)
    have hwa_hi : w a ≤ δ := hw_hi a (Finset.mem_insert_self a s)
    by_cases hle : (∑ i ∈ s, w i) ≤ cap
    · rw [Finset.sum_insert ha] at hgt
      exact ⟨s, Finset.subset_insert a s, by linarith only [hgt, hwa_hi], hle⟩
    · obtain ⟨U, hUs, hU_lo, hU_hi⟩ := ih hw0_s hwhi_s (not_le.mp hle)
      exact ⟨U, hUs.trans (Finset.subset_insert a s), hU_lo, hU_hi⟩

/-- Slot-peeling lemma for arbitrary `S : StageStepSpec` (`StageStepValid S`). -/
theorem StageStepValid.peel_slots (hS : StageStepValid S)
    {α : Type*} (S₀ : Finset α) (w : α → ℝ)
    {t_dual r_param pad_init : ℝ}
    (ht0 : 0 ≤ t_dual)
    (hw0 : ∀ i ∈ S₀, 0 ≤ w i)
    (hw_mesh : ∀ i ∈ S₀, w i ≤ 2 * t_dual)
    (hr0 : S.r_lo ≤ r_param) (hr1 : r_param ≤ S.r_top)
    (hpad0 : 0 ≤ pad_init)
    (hsum : (∑ i ∈ S₀, w i) ≤ S.line r_param + pad_init) :
    ∃ (U_cand : Finset α) (θ_s : ℝ),
      U_cand ⊆ S₀ ∧ 0 ≤ θ_s ∧ θ_s ≤ 1 ∧
      (∑ i ∈ U_cand, w i) = θ_s * S.width r_param ∧
      (∑ i ∈ S₀ \ U_cand, w i) ≤
        ((1 - θ_s) * S.prevLine r_param + θ_s * S.remWidth r_param) +
          (pad_init + (5 / 2 : ℝ) * t_dual) := by
  have hu_nonneg : 0 ≤ S.width r_param := (hS.interval_bounds hr0 hr1).1
  have hcz_b := hS.cw_cz_bounds
  have hrem_id : ∀ θ : ℝ,
      ((1 - θ) * S.prevLine r_param + θ * S.remWidth r_param) =
        S.line r_param - θ * S.width r_param - S.cz * ((1 - θ) * S.width r_param) := by
    intro θ
    unfold StageStepSpec.remWidth StageStepSpec.line StageStepSpec.prevLine
      StageStepSpec.width StageStepSpec.g0 StageStepSpec.g1
    ring
  rcases eq_or_lt_of_le hu_nonneg with hu_zero | hu_pos
  · refine ⟨∅, 0, Finset.empty_subset _, le_rfl, zero_le_one, ?_, ?_⟩
    · simp [← hu_zero]
    · rw [Finset.sdiff_empty, hrem_id 0, ← hu_zero]
      linarith only [hsum, ht0]
  · by_cases hle_all : (∑ i ∈ S₀, w i) ≤ S.width r_param
    · let θ_s : ℝ := (∑ i ∈ S₀, w i) / S.width r_param
      have hθ0 : 0 ≤ θ_s := div_nonneg (Finset.sum_nonneg hw0) hu_pos.le
      have hθ1 : θ_s ≤ 1 := (div_le_one hu_pos).mpr hle_all
      have hmul_eq : θ_s * S.width r_param = ∑ i ∈ S₀, w i := div_mul_cancel₀ _ hu_pos.ne'
      have hrem_nn : 0 ≤ (1 - θ_s) * S.prevLine r_param + θ_s * S.remWidth r_param := by
        have hrem_pos : 0 ≤ S.remWidth r_param := (hS.interval_bounds hr0 hr1).2.2.1
        have hprev_pos : 0 ≤ S.prevLine r_param := by
          have hr_b := hS.r_bounds
          have hs0 := (hS.prev_above_s0 r_param hr0 hr1).1
          have hr_hi := hr1.trans hr_b.2.2
          linarith only [hs0, hr_hi]
        exact add_nonneg (mul_nonneg (by linarith only [hθ1]) hprev_pos) (mul_nonneg hθ0 hrem_pos)
      refine ⟨S₀, θ_s, Finset.Subset.rfl, hθ0, hθ1, hmul_eq.symm, ?_⟩
      rw [Finset.sdiff_self, Finset.sum_empty]
      linarith only [hrem_nn, hpad0, ht0]
    · have hgt : S.width r_param < ∑ i ∈ S₀, w i := not_le.mp hle_all
      obtain ⟨U_cand, hU_sub, hU_lo, hU_le⟩ :=
        exists_subset_sum_between S₀ w hw0 hw_mesh hu_pos.le hgt
      have hpart : (∑ i ∈ S₀ \ U_cand, w i) + (∑ i ∈ U_cand, w i) = ∑ i ∈ S₀, w i :=
        Finset.sum_sdiff hU_sub
      let θ_s : ℝ := (∑ i ∈ U_cand, w i) / S.width r_param
      have hθ0 : 0 ≤ θ_s :=
        div_nonneg (Finset.sum_nonneg (fun i hi => hw0 i (hU_sub hi))) hu_pos.le
      have hθ1 : θ_s ≤ 1 := (div_le_one hu_pos).mpr hU_le
      have hmul_eq : θ_s * S.width r_param = ∑ i ∈ U_cand, w i := div_mul_cancel₀ _ hu_pos.ne'
      have hgap_u : (1 - θ_s) * S.width r_param ≤ 2 * t_dual := by
        have h1 : (1 - θ_s) * S.width r_param = S.width r_param - ∑ i ∈ U_cand, w i := by
          rw [sub_mul, one_mul, hmul_eq]
        linarith only [h1, hU_lo]
      have hgap_nn : 0 ≤ (1 - θ_s) * S.width r_param :=
        mul_nonneg (by linarith only [hθ1]) hu_pos.le
      have hcz_loss : S.cz * ((1 - θ_s) * S.width r_param) ≤ (1 / 2) * t_dual := by
        have h1 : S.cz * ((1 - θ_s) * S.width r_param) ≤ (1 / 4) * ((1 - θ_s) * S.width r_param) :=
          mul_le_mul_of_nonneg_right hcz_b.2.2.2 hgap_nn
        linarith only [h1, hgap_u]
      refine ⟨U_cand, θ_s, hU_sub, hθ0, hθ1, hmul_eq.symm, ?_⟩
      rw [hrem_id θ_s, hmul_eq]
      linarith only [hpart, hsum, hcz_loss, ht0]

/-- Exact hit-shift invariance for `S : StageStepSpec` (`StageStepValid S`). -/
theorem StageStepValid.hit_shift_bounds (hS : StageStepValid S)
    {r_param θ_s z_hit z_Jv ell_in z_after pad_0 F_p η : ℝ}
    (hr0 : S.r_lo ≤ r_param) (hr1 : r_param ≤ S.r_top)
    (_hθ0 : 0 ≤ θ_s) (hθ1 : θ_s ≤ 1)
    (hz_hit0 : 0 ≤ z_hit) (hz_hit_le : z_hit ≤ θ_s * S.width r_param)
    (hz_Jv0 : 0 ≤ z_Jv) (hz_sum_ell : z_hit + z_Jv ≤ ell_in)
    (hz_after : z_after ≤ ((1 - θ_s) * S.prevLine r_param + θ_s * S.remWidth r_param) + pad_0)
    (hFp_r : F_p - (z_after + θ_s * S.width r_param) + 5 * η ≤ r_param) :
    ∃ θ_free : ℝ,
      S.r_lo ≤ r_param + z_hit ∧ r_param + z_hit ≤ S.r_top ∧
      0 ≤ θ_free ∧ θ_free ≤ 1 ∧
      0 ≤ z_Jv ∧ z_Jv ≤ ell_in ∧
      θ_s * S.width r_param - z_hit = θ_free * S.width (r_param + z_hit) ∧
      z_after - z_Jv ≤
        ((1 - θ_free) * S.prevLine (r_param + z_hit) + θ_free * S.remWidth (r_param + z_hit)) -
          z_Jv + pad_0 ∧
      (F_p + 3 * η) - ((z_after - z_Jv) + (θ_s * S.width r_param - z_hit) + z_Jv) + 2 * η ≤
        r_param + z_hit := by
  have hcw := hS.cw_cz_bounds
  have hg := hS.g_bounds
  have hu0 : 0 ≤ S.width r_param := (hS.interval_bounds hr0 hr1).1
  have hz_hit_max : z_hit ≤ S.width r_param :=
    hz_hit_le.trans (by simpa using mul_le_mul_of_nonneg_right hθ1 hu0)
  have hrp'0 : S.r_lo ≤ r_param + z_hit := by linarith only [hr0, hz_hit0]
  have hrp'1 : r_param + z_hit ≤ S.r_top := by
    have hdiff0 : 0 ≤ S.r_top - r_param := by linarith only [hr1]
    have h1 : S.width r_param ≤ (1 / 4 : ℝ) * (S.r_top - r_param) := by
      unfold StageStepSpec.width
      exact mul_le_mul_of_nonneg_right hcw.2.1 hdiff0
    linarith only [hz_hit_max, h1, hr1]
  have hu_p'_nn : 0 ≤ S.width (r_param + z_hit) := (hS.interval_bounds hrp'0 hrp'1).1
  let u_free : ℝ := θ_s * S.width r_param - z_hit
  have hu_free0 : 0 ≤ u_free := sub_nonneg.mpr hz_hit_le
  have hu_free_le : u_free ≤ S.width (r_param + z_hit) := by
    have h1 : θ_s * S.width r_param ≤ S.width r_param :=
      by simpa using mul_le_mul_of_nonneg_right hθ1 hu0
    have h2 : S.cw * z_hit ≤ z_hit := by
      simpa using mul_le_mul_of_nonneg_right (hcw.2.1.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)) hz_hit0
    have hid : S.width (r_param + z_hit) = S.width r_param - S.cw * z_hit := by
      unfold StageStepSpec.width; ring
    dsimp only [u_free]
    linarith only [h1, h2, hid]
  have hlin_id : ∀ (r θ : ℝ),
      ((1 - θ) * S.prevLine r + θ * S.remWidth r) =
        S.prevLine r - (1 - S.cz) * (θ * S.width r) := by
    intro r θ
    unfold StageStepSpec.remWidth StageStepSpec.line StageStepSpec.prevLine
      StageStepSpec.width StageStepSpec.g0 StageStepSpec.g1
    ring
  have hprev_shift : S.prevLine (r_param + z_hit) = S.prevLine r_param - S.g1_prev * z_hit := by
    unfold StageStepSpec.prevLine; ring
  rcases eq_or_lt_of_le hu_p'_nn with hu_p'0 | hu_p'_pos
  · have huf0 : u_free = 0 := le_antisymm (hu_free_le.trans_eq hu_p'0.symm) hu_free0
    have hzh_eq : θ_s * S.width r_param = z_hit := by dsimp only [u_free] at huf0; linarith only [huf0]
    refine ⟨0, hrp'0, hrp'1, le_rfl, zero_le_one, hz_Jv0, by linarith only [hz_hit0, hz_sum_ell],
      by dsimp only [u_free] at huf0; rw [huf0]; ring, ?_, by linarith only [hFp_r]⟩
    rw [hlin_id (r_param + z_hit) 0, zero_mul, mul_zero, sub_zero, hprev_shift]
    rw [hlin_id r_param θ_s, hzh_eq] at hz_after
    have hsave : S.g1_prev * z_hit ≤ (1 - S.cz) * z_hit :=
      mul_le_mul_of_nonneg_right hg.2.2.2.2.1.le hz_hit0
    linarith only [hz_after, hsave]
  · let θ_free : ℝ := u_free / S.width (r_param + z_hit)
    have hθf0 : 0 ≤ θ_free := div_nonneg hu_free0 hu_p'_pos.le
    have hθf1 : θ_free ≤ 1 := (div_le_one hu_p'_pos).mpr hu_free_le
    have hmul : θ_free * S.width (r_param + z_hit) = u_free := div_mul_cancel₀ _ hu_p'_pos.ne'
    refine ⟨θ_free, hrp'0, hrp'1, hθf0, hθf1, hz_Jv0, by linarith only [hz_hit0, hz_sum_ell],
      hmul.symm, ?_, by linarith only [hFp_r]⟩
    rw [hlin_id (r_param + z_hit) θ_free, hmul, hprev_shift]
    rw [hlin_id r_param θ_s] at hz_after
    have hsave : S.g1_prev * z_hit ≤ (1 - S.cz) * z_hit :=
      mul_le_mul_of_nonneg_right hg.2.2.2.2.1.le hz_hit0
    have hid2 : (1 - S.cz) * u_free = (1 - S.cz) * (θ_s * S.width r_param) - (1 - S.cz) * z_hit := by
      dsimp only [u_free]; ring
    linarith only [hz_after, hsave, hid2]

/-- Low-conductor (`H_sub ≤ 5 / 100`) and small-`H_free` (`H_free ≤ max (1 / 10) (r_unm + 10 * t_dual)`)
exponent bound with `-1 / 50` saving across all `ell ∈ [0, 1 / 125]`. -/
theorem StageStepValid.low_or_small_H_exponent (hS : StageStepValid S)
    {r θ ell z_Jv x6 V₀ z_J z_coll H_sub t_dual : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ S.r_top)
    (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (_hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hJv0 : 0 ≤ z_Jv) (_hJv : z_Jv ≤ ell)
    (_hx6 : 0 ≤ x6) (hV0 : 0 ≤ V₀) (hzJ0 : 0 ≤ z_J) (hzc0 : 0 ≤ z_coll)
    (_ht0 : 0 ≤ t_dual) (ht1 : t_dual ≤ 1 / 1000) :
    let u_sel := θ * S.width r
    let H_th := (1 - θ) * 1 + θ * S.dualScale r
    let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
    let H_free := H_th - 6 * ell - 6 * x6
    let r_unm := r - V₀ - 3 * ell + z_Jv - z_coll
    let r_pos := max 0 r_unm
    let z_T := z_rem_th - z_Jv - z_J - z_coll
    0 ≤ z_T → 0 ≤ H_sub → -t_dual ≤ H_free →
    (H_sub ≤ 5 / 100 ∨ (H_sub = H_free ∧ H_free ≤ max (1 / 10) (r_unm + 10 * t_dual))) →
    3 * ell + 5 * u_sel + x6 + max H_sub ((H_sub + 5 * r_pos) / 6) + z_T ≤ 1 - 1 / 50 := by
  intro u_sel H_th z_rem_th H_free r_unm r_pos z_T _hzT0 _hHsub0 hHfree_lo hbranch
  have hr_b := hS.r_bounds
  have hcw := hS.cw_cz_bounds
  have hib := hS.interval_bounds hr0 hr1
  have hr_457 : r ≤ 457 / 625 := hr1.trans hr_b.2.2
  have hu0 : 0 ≤ u_sel := mul_nonneg hθ0 hib.1
  have hu_hi : u_sel ≤ 3 / 200 := by
    have h1 := mul_le_mul_of_nonneg_left hib.2.1 hθ0
    linarith only [h1, _hθ1, hu0, hib.2.1]
  have hH_eq : H_free = 1 - 6 * u_sel - 6 * ell - 6 * x6 := by
    dsimp only [H_free, H_th, u_sel]; unfold StageStepSpec.dualScale; ring
  have hs0_hi : S.prevLine r ≤ (1 - r) / 2 + 1 / 400 :=
    (hS.prev_above_s0 r hr0 hr1).2
  have hlin_id : z_rem_th = S.prevLine r - (1 - S.cz) * u_sel := by
    dsimp only [z_rem_th, u_sel]
    unfold StageStepSpec.remWidth StageStepSpec.line StageStepSpec.prevLine
      StageStepSpec.width StageStepSpec.g0 StageStepSpec.g1
    ring
  have hcz_34 : (3 / 4 : ℝ) * u_sel ≤ (1 - S.cz) * u_sel :=
    mul_le_mul_of_nonneg_right (by linarith only [hcw.2.2.2]) hu0
  have hzT_s0 : z_T ≤ (1 - r) / 2 + 1 / 400 - (3 / 4) * u_sel - z_Jv := by
    dsimp only [z_T]; linarith only [hlin_id, hs0_hi, hcz_34, hzJ0, hzc0]
  have hzT_17 : z_T ≤ 17 / 100 := by
    have hr_lo : 67 / 100 ≤ r := hr_b.1.trans hr0
    linarith only [hzT_s0, hr_lo, hu0, hJv0]
  have hx6_cap : 6 * x6 ≤ 1 - 6 * u_sel - 6 * ell + t_dual := by linarith only [hHfree_lo, hH_eq]
  have hrpos_zT : (5 / 6 : ℝ) * r_pos + z_T ≤
      1 / 2 + r / 3 + 1 / 400 - 2 * ell - (3 / 4) * u_sel := by
    dsimp only [r_pos]
    rcases le_total 0 r_unm with hru | hru
    · rw [max_eq_right hru]
      have hru_ub : r_unm ≤ r - 3 * ell + z_Jv := by
        dsimp only [r_unm]; linarith only [hV0, hzc0]
      linarith only [hru_ub, hzT_s0, _hell0, hJv0]
    · rw [max_eq_left hru]
      have hr_lo : 67 / 100 ≤ r := hr_b.1.trans hr0
      linarith only [hzT_s0, hr_lo, hell1, hJv0]
  rcases hbranch with hlow | ⟨rfl, hsmall⟩
  · rcases le_total H_sub ((H_sub + 5 * r_pos) / 6) with hm_l | hm_r
    · rw [max_eq_right hm_l]
      linarith only [hx6_cap, hlow, hrpos_zT, hr_457, hu_hi, ht1]
    · rw [max_eq_left hm_r]
      linarith only [hx6_cap, hlow, hzT_17, hell1, hu_hi, ht1]
  · have hxH : x6 + H_free / 6 = (1 - 6 * u_sel - 6 * ell) / 6 := by linarith only [hH_eq]
    rcases le_total (1 / 10) (r_unm + 10 * t_dual) with hm1 | hm2
    · have hHf_le : H_free ≤ r_unm + 10 * t_dual := by rwa [max_eq_right hm1] at hsmall
      have hrpos_lo : r_unm ≤ r_pos := le_max_right 0 r_unm
      have hmax_le : max H_free ((H_free + 5 * r_pos) / 6) ≤
          (H_free + 5 * r_pos) / 6 + (25 / 3) * t_dual := by
        apply max_le <;> linarith only [hHf_le, hrpos_lo, _ht0]
      linarith only [hmax_le, hxH, hrpos_zT, hr_457, hu_hi, ht1]
    · have hHf_le : H_free ≤ 1 / 10 := by rwa [max_eq_left hm2] at hsmall
      rcases le_total H_free ((H_free + 5 * r_pos) / 6) with hm_l | hm_r
      · rw [max_eq_right hm_l]
        linarith only [hxH, hrpos_zT, hr_457, hu_hi]
      · rw [max_eq_left hm_r]
        linarith only [hxH, hHf_le, hzT_17, hell1, hu_hi]

/-- Case-2 inner-stage slot-keeping bound: when `T_keep` fills
`S.g0_prev * H_free - S.g1_prev * r_eff` up to `mesh_err` (`0 ≤ r_eff ≤ max 0 r_unm`), the total
exponent is bounded by `1 + ν * mesh_err`. -/
theorem StageStepValid.case2_prev_keep_bound (hS : StageStepValid S)
    {r θ ell x6 V₀ z_Jv z_J z_coll H_free r_eff ν z_keep mesh_err : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ S.r_top)
    (hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (hell0 : 0 ≤ ell) (_hell1 : ell ≤ 1 / 125) (hJv0 : 0 ≤ z_Jv) (_hJv : z_Jv ≤ ell)
    (hx6 : 0 ≤ x6) (hV0 : 0 ≤ V₀) (hzJ0 : 0 ≤ z_J) (hzc0 : 0 ≤ z_coll)
    (hν0 : 0 ≤ ν)
    (hcase : ν ≤ S.nu_lo ∨ (ν ≤ 3 / 4 ∧ θ * S.jCap r ≤ z_J + z_coll))
    (hHf_eq : H_free = (1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6)
    (_hreff0 : 0 ≤ r_eff)
    (hreff_hi : r_eff ≤ max 0 (r - V₀ - 3 * ell + z_Jv - z_coll))
    (_hzT0 : 0 ≤ ((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll)
    (hkeep : min (((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll)
      (S.g0_prev * H_free - S.g1_prev * r_eff) - mesh_err ≤ z_keep) :
    3 * ell + 5 * (θ * S.width r) + x6 + H_free +
      ν * ((((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll) - z_keep) ≤
      1 + ν * mesh_err := by
  have hg := hS.g_bounds
  have hnu := hS.nu_bounds
  have hcw := hS.cw_cz_bounds
  have hr_b := hS.r_bounds
  let u_sel := θ * S.width r
  let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
  let z_T := z_rem_th - z_Jv - z_J - z_coll
  have hu0 : 0 ≤ u_sel := mul_nonneg hθ0 (hS.interval_bounds hr0 hr1).1
  have hbase_id : 3 * ell + 5 * u_sel + x6 + H_free = 1 - u_sel - 3 * ell - 5 * x6 := by
    rw [hHf_eq]; dsimp only [u_sel]; unfold StageStepSpec.dualScale; ring
  have hzrem_id : z_rem_th = S.prevLine r - (1 - S.cz) * u_sel := by
    dsimp only [z_rem_th, u_sel]
    unfold StageStepSpec.remWidth StageStepSpec.line StageStepSpec.prevLine
      StageStepSpec.width StageStepSpec.g0 StageStepSpec.g1
    ring
  have hreff_lin : r_eff ≤ r - 3 * ell + z_Jv - z_coll := by
    apply hreff_hi.trans (max_le _ _)
    · have hr_lo : 67 / 100 ≤ r := hr_b.1.trans hr0
      have hzc_hi : z_coll ≤ 33 / 200 := by
        have hprev_hi : S.prevLine r ≤ 33 / 200 := by
          have hdiff : 0 ≤ r - S.r_lo := by linarith only [hr0]
          have hm := mul_nonneg (by linarith only [hg.2.2.1] : 0 ≤ S.g1_prev) hdiff
          have hid : S.prevLine r = S.prevLine S.r_lo - S.g1_prev * (r - S.r_lo) := by
            unfold StageStepSpec.prevLine; ring
          linarith only [hid, hm, hS.prev_at_lo]
        have hcz_pos : 0 ≤ (1 - S.cz) * u_sel :=
          mul_nonneg (by linarith only [hcw.2.2.2]) hu0
        have hzT0' : 0 ≤ z_rem_th - z_Jv - z_J - z_coll := _hzT0
        linarith only [hzT0', hzrem_id, hprev_hi, hcz_pos, hJv0, hzJ0]
      linarith only [hr_lo, _hell1, hJv0, hzc_hi]
    · linarith only [hV0]
  change 3 * ell + 5 * u_sel + x6 + H_free + ν * (z_T - z_keep) ≤ 1 + ν * mesh_err
  change min z_T (S.g0_prev * H_free - S.g1_prev * r_eff) - mesh_err ≤ z_keep at hkeep
  rcases le_total z_T (S.g0_prev * H_free - S.g1_prev * r_eff) with hmin | hmin
  · rw [min_eq_left hmin] at hkeep
    have h2 : ν * (z_T - z_keep) ≤ ν * mesh_err :=
      mul_le_mul_of_nonneg_left (by linarith only [hkeep]) hν0
    linarith only [hbase_id, hu0, hell0, hx6, h2]
  · rw [min_eq_right hmin] at hkeep
    have hdrop0 : 0 ≤ z_T - (S.g0_prev * H_free - S.g1_prev * r_eff) := sub_nonneg.mpr hmin
    have hmul_drop : ν * (z_T - z_keep) ≤
        ν * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) + ν * mesh_err := by
      have hm := mul_le_mul_of_nonneg_left
        (show z_T - z_keep ≤ z_T - (S.g0_prev * H_free - S.g1_prev * r_eff) + mesh_err
          by linarith only [hkeep]) hν0
      linarith only [hm]
    have h1_H : 1 - H_free = 6 * u_sel + 6 * ell + 6 * x6 := by linarith only [hbase_id]
    have hgap_ub : z_T - (S.g0_prev * H_free - S.g1_prev * r_eff) ≤
        (6 * S.g0_prev - 1 + S.cz) * u_sel + (6 * S.g0_prev - 3 * S.g1_prev) * ell +
          6 * S.g0_prev * x6 - (z_J + z_coll) := by
      have hg1_nn : 0 ≤ S.g1_prev := by linarith only [hg.2.2.1]
      have hre_mul : S.g1_prev * (r_eff - r) ≤
          S.g1_prev * (-3 * ell + z_Jv - z_coll) :=
        mul_le_mul_of_nonneg_left (by linarith only [hreff_lin]) hg1_nn
      have hJv_save : (S.g1_prev - 1) * z_Jv ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg.2.2.2.1]) hJv0
      have hzc_save : -(1 + S.g1_prev) * z_coll ≤ -z_coll := by
        have hm := mul_nonneg hg1_nn hzc0
        linarith only [hm]
      have hid_g : z_T - (S.g0_prev * H_free - S.g1_prev * r_eff) =
          S.g0_prev * (1 - H_free) - (1 - S.cz) * u_sel + S.g1_prev * (r_eff - r) -
            z_Jv - z_J - z_coll := by
        dsimp only [z_T]; rw [hzrem_id]; unfold StageStepSpec.prevLine; ring
      rw [hid_g, h1_H]
      linarith only [hre_mul, hJv_save, hzc_save]
    have hc_prev := hS.case2_prev_coeff
    rcases hcase with hν_lo | ⟨hν_34, hzJ_cap⟩
    · have hnu_pos : 0 < S.nu_lo := by linarith only [hnu.1]
      have h1 : ν * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) ≤
          S.nu_lo * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) :=
        mul_le_mul_of_nonneg_right hν_lo hdrop0
      have h1' : S.nu_lo * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) ≤
          S.nu_lo * ((6 * S.g0_prev - 1 + S.cz) * u_sel +
            (6 * S.g0_prev - 3 * S.g1_prev) * ell + 6 * S.g0_prev * x6 - (z_J + z_coll)) :=
        mul_le_mul_of_nonneg_left hgap_ub hnu_pos.le
      have h2 : (S.nu_lo * (6 * S.g0_prev - 1 + S.cz)) * u_sel ≤ 1 * u_sel := by
        have hm : S.nu_lo * (6 * S.g0_prev - 1 + S.cz) ≤ 1 := by
          have := (le_div_iff₀ hnu_pos).mp hc_prev
          linarith only [this]
        exact mul_le_mul_of_nonneg_right hm hu0
      have h3 : (S.nu_lo * (6 * S.g0_prev - 3 * S.g1_prev)) * ell ≤ 3 * ell := by
        have hm : S.nu_lo * (6 * S.g0_prev - 3 * S.g1_prev) ≤ 3 := by
          have hc1 : 6 * S.g0_prev - 3 * S.g1_prev ≤ 21 / 10 := by linarith only [hg.2.1, hg.2.2.1]
          have hc2 : 0 ≤ 21 / 10 - (6 * S.g0_prev - 3 * S.g1_prev) := by linarith only [hc1]
          have := mul_nonneg hnu_pos.le hc2
          linarith only [this, hnu.2]
        exact mul_le_mul_of_nonneg_right hm hell0
      have h4 : (S.nu_lo * (6 * S.g0_prev)) * x6 ≤ 5 * x6 := by
        have hm : S.nu_lo * (6 * S.g0_prev) ≤ 5 := by
          have hc1 : 0 ≤ 3 / 5 - S.g0_prev := by linarith only [hg.2.1]
          have := mul_nonneg hnu_pos.le hc1
          linarith only [this, hnu.2]
        exact mul_le_mul_of_nonneg_right hm hx6
      have h5 : 0 ≤ S.nu_lo * (z_J + z_coll) := mul_nonneg hnu_pos.le (add_nonneg hzJ0 hzc0)
      linarith only [hbase_id, hmul_drop, h1, h1', h2, h3, h4, h5]
    · have h1 : ν * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) ≤
          (3 / 4) * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) :=
        mul_le_mul_of_nonneg_right hν_34 hdrop0
      have h1' : (3 / 4 : ℝ) * (z_T - (S.g0_prev * H_free - S.g1_prev * r_eff)) ≤
          (3 / 4) * ((6 * S.g0_prev - 1 + S.cz) * u_sel +
            (6 * S.g0_prev - 3 * S.g1_prev) * ell + 6 * S.g0_prev * x6 - (z_J + z_coll)) :=
        mul_le_mul_of_nonneg_left hgap_ub (by norm_num)
      have hJ_u : S.cJ * u_sel ≤ z_J + z_coll := by
        dsimp only [u_sel]; unfold StageStepSpec.jCap at hzJ_cap; linarith only [hzJ_cap]
      have hcJ_ineq : 6 * S.g0_prev - 1 + S.cz - S.cJ ≤ 4 / 3 := by
        unfold StageStepSpec.cJ; linarith only [hc_prev]
      have h2 : (3 / 4 : ℝ) * ((6 * S.g0_prev - 1 + S.cz) * u_sel - (z_J + z_coll)) ≤ u_sel := by
        have hm := mul_le_mul_of_nonneg_right hcJ_ineq hu0
        linarith only [hJ_u, hm]
      have h3 : (3 / 4 : ℝ) * ((6 * S.g0_prev - 3 * S.g1_prev) * ell) ≤ 3 * ell := by
        have hm := mul_le_mul_of_nonneg_right
          (show 6 * S.g0_prev - 3 * S.g1_prev ≤ 4 by linarith only [hg.2.1, hg.2.2.1]) hell0
        linarith only [hm]
      have h4 : (3 / 4 : ℝ) * (6 * S.g0_prev * x6) ≤ 5 * x6 := by
        have hm := mul_le_mul_of_nonneg_right (show 6 * S.g0_prev ≤ 20 / 3 by linarith only [hg.2.1]) hx6
        linarith only [hm]
      linarith only [hbase_id, hmul_drop, h1, h1', h2, h3, h4]

/-- Case-2 Stage-0 fallback slot-keeping bound across all four fallback triggers:
`S.is_higher = false`, `H_free ≤ 4 / 5`, `r_eff ≤ S.r_prev_lo * H_free`, or
`(457 / 625) * H_free ≤ r_eff`. -/
theorem StageStepValid.case2_stage0_keep_bound (hS : StageStepValid S)
    {r θ ell x6 V₀ z_Jv z_J z_coll H_free r_eff ν z_keep mesh_err : ℝ}
    (hr0 : S.r_lo ≤ r) (hr1 : r ≤ S.r_top)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125) (hJv0 : 0 ≤ z_Jv) (_hJv : z_Jv ≤ ell)
    (hx6 : 0 ≤ x6) (hV0 : 0 ≤ V₀) (hzJ0 : 0 ≤ z_J) (hzc0 : 0 ≤ z_coll)
    (hν0 : 0 ≤ ν)
    (hcase : ν ≤ S.nu_lo ∨ (ν ≤ 3 / 4 ∧ θ * S.jCap r ≤ z_J + z_coll))
    (hHf_eq : H_free = (1 - θ) * 1 + θ * S.dualScale r - 6 * ell - 6 * x6)
    (hHf0 : 0 ≤ H_free)
    (hreff0 : 0 ≤ r_eff) (_hreff_H : r_eff ≤ H_free)
    (hreff_unm : r_eff ≤ max 0 (r - V₀ - 3 * ell + z_Jv - z_coll))
    (htrig : S.is_higher = false ∨ H_free ≤ 4 / 5 ∨
      (S.is_higher = true ∧ r_eff ≤ S.r_prev_lo * H_free) ∨
      (457 / 625) * H_free ≤ r_eff)
    (hzT0 : 0 ≤ ((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll)
    (hkeep : min (((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll)
      (min ((H_free - r_eff) / 2) ((3 * H_free - 2 * r_eff) / 8)) - mesh_err ≤ z_keep) :
    3 * ell + 5 * (θ * S.width r) + x6 + H_free +
      ν * ((((1 - θ) * S.prevLine r + θ * S.remWidth r) - z_Jv - z_J - z_coll) - z_keep) ≤
      1 + ν * mesh_err := by
  have hg := hS.g_bounds
  have hnu := hS.nu_bounds
  have hcw := hS.cw_cz_bounds
  have hr_b := hS.r_bounds
  have hib := hS.interval_bounds hr0 hr1
  let u_sel := θ * S.width r
  let z_rem_th := (1 - θ) * S.prevLine r + θ * S.remWidth r
  let z_T := z_rem_th - z_Jv - z_J - z_coll
  let b0 := min ((H_free - r_eff) / 2) ((3 * H_free - 2 * r_eff) / 8)
  have hu0 : 0 ≤ u_sel := mul_nonneg hθ0 hib.1
  have hu_hi : u_sel ≤ 3 / 200 := by
    have h1 := mul_le_mul_of_nonneg_left hib.2.1 hθ0
    linarith only [h1, hθ1, hu0, hib.2.1]
  have hν_34 : ν ≤ 3 / 4 := by
    rcases hcase with h1 | ⟨h1, _⟩
    · linarith only [h1, hnu.2]
    · exact h1
  have hbase_id : 3 * ell + 5 * u_sel + x6 + H_free = 1 - u_sel - 3 * ell - 5 * x6 := by
    rw [hHf_eq]; dsimp only [u_sel]; unfold StageStepSpec.dualScale; ring
  have h1_H : 1 - H_free = 6 * u_sel + 6 * ell + 6 * x6 := by linarith only [hbase_id]
  have hzrem_id : z_rem_th = S.prevLine r - (1 - S.cz) * u_sel := by
    dsimp only [z_rem_th, u_sel]
    unfold StageStepSpec.remWidth StageStepSpec.line StageStepSpec.prevLine
      StageStepSpec.width StageStepSpec.g0 StageStepSpec.g1
    ring
  have hprev_lo_33 : S.prevLine r ≤ 33 / 200 := by
    have hdiff : 0 ≤ r - S.r_lo := by linarith only [hr0]
    have hm := mul_nonneg (by linarith only [hg.2.2.1] : 0 ≤ S.g1_prev) hdiff
    have hid : S.prevLine r = S.prevLine S.r_lo - S.g1_prev * (r - S.r_lo) := by
      unfold StageStepSpec.prevLine; ring
    linarith only [hid, hm, hS.prev_at_lo]
  have hcz_pos : 0 ≤ (1 - S.cz) * u_sel := mul_nonneg (by linarith only [hcw.2.2.2]) hu0
  have hzT_33 : z_T ≤ 33 / 200 := by
    dsimp only [z_T]; linarith only [hzrem_id, hprev_lo_33, hcz_pos, hJv0, hzJ0, hzc0]
  have hzc_hi : z_coll ≤ 33 / 200 := by
    have hzT0' : 0 ≤ z_rem_th - z_Jv - z_J - z_coll := hzT0
    linarith only [hzT0', hzrem_id, hprev_lo_33, hcz_pos, hJv0, hzJ0]
  have hreff_lin : r_eff ≤ r - 3 * ell + z_Jv - z_coll := by
    apply hreff_unm.trans (max_le _ _)
    · have hr_lo : 67 / 100 ≤ r := hr_b.1.trans hr0
      linarith only [hr_lo, hell1, hJv0, hzc_hi]
    · linarith only [hV0]
  have hreff_r : r_eff ≤ r := by linarith only [hreff_lin, _hJv, hell0, hzc0]
  change 3 * ell + 5 * u_sel + x6 + H_free + ν * (z_T - z_keep) ≤ 1 + ν * mesh_err
  change min z_T b0 - mesh_err ≤ z_keep at hkeep
  rcases le_total z_T b0 with hmin | hmin
  · rw [min_eq_left hmin] at hkeep
    have h2 : ν * (z_T - z_keep) ≤ ν * mesh_err :=
      mul_le_mul_of_nonneg_left (by linarith only [hkeep]) hν0
    linarith only [hbase_id, hu0, hell0, hx6, h2]
  · rw [min_eq_right hmin] at hkeep
    have hdrop0 : 0 ≤ z_T - b0 := sub_nonneg.mpr hmin
    have hmul_drop : ν * (z_T - z_keep) ≤ ν * (z_T - b0) + ν * mesh_err := by
      have hm := mul_le_mul_of_nonneg_left
        (show z_T - z_keep ≤ z_T - b0 + mesh_err by linarith only [hkeep]) hν0
      linarith only [hm]
    rcases le_total ((3 * H_free - 2 * r_eff) / 8) ((H_free - r_eff) / 2) with hb8 | hb2
    · have hb0_eq : b0 = (3 * H_free - 2 * r_eff) / 8 := min_eq_right hb8
      have hre_half : r_eff ≤ H_free / 2 := by linarith only [hb8]
      have hb0_lo : H_free / 4 ≤ b0 := by rw [hb0_eq]; linarith only [hre_half]
      have h34_bound : ν * (z_T - b0) ≤ (3 / 4) * (33 / 200 - H_free / 4) := by
        have h1 : ν * (z_T - b0) ≤ (3 / 4) * (z_T - b0) := mul_le_mul_of_nonneg_right hν_34 hdrop0
        linarith only [h1, hzT_33, hb0_lo]
      have hpen_lo : (1 - H_free) / 6 ≤ u_sel + 3 * ell + 5 * x6 := by
        linarith only [h1_H, hell0, hx6]
      linarith only [hbase_id, hmul_drop, h34_bound, hpen_lo, hHf0]
    · have hb0_eq : b0 = (H_free - r_eff) / 2 := min_eq_left hb2
      rcases htrig with h_s1 | h_H45 | ⟨h_hi, h_rprev⟩ | h_457
      · obtain ⟨hg0_eq, hg1_eq⟩ := hS.base_stage_prev h_s1
        have hb0_prev : S.g0_prev * H_free - S.g1_prev * r_eff = b0 := by
          rw [hb0_eq, hg0_eq, hg1_eq]; ring
        have hkeep' : min z_T (S.g0_prev * H_free - S.g1_prev * r_eff) - mesh_err ≤ z_keep := by
          rw [hb0_prev, min_eq_right hmin]; linarith only [hkeep]
        exact hS.case2_prev_keep_bound hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 _hJv hx6 hV0 hzJ0 hzc0
          hν0 hcase hHf_eq hreff0 hreff_unm hzT0 hkeep'
      · have hs0_hi := (hS.prev_above_s0 r hr0 hr1).2
        have hcz_34 : (3 / 4 : ℝ) * u_sel ≤ (1 - S.cz) * u_sel :=
          mul_le_mul_of_nonneg_right (by linarith only [hcw.2.2.2]) hu0
        have hzT_ub : z_T - b0 ≤ (1 - H_free) / 2 + 1 / 400 - (3 / 4) * u_sel := by
          rw [hb0_eq]; dsimp only [z_T]
          linarith only [hzrem_id, hs0_hi, hcz_34, hreff_r, hJv0, hzJ0, hzc0]
        have h34 : ν * (z_T - b0) ≤ (3 / 4) * ((1 - H_free) / 2 + 1 / 400 - (3 / 4) * u_sel) :=
          (mul_le_mul_of_nonneg_right hν_34 hdrop0).trans
            (mul_le_mul_of_nonneg_left hzT_ub (by norm_num))
        linarith only [hbase_id, h1_H, hmul_drop, h34, h_H45, hu_hi, hell1]
      · obtain ⟨_, _, hrp_67, _, hprev_rp⟩ := hS.higher_d_step h_hi
        have hb0_lo : ((1 - S.r_prev_lo) / 2) * H_free ≤ b0 := by
          rw [hb0_eq]; linarith only [h_rprev]
        have hprev_r : S.prevLine r ≤ (1 - S.r_prev_lo) / 2 := by
          have hdiff : 0 ≤ r - S.r_lo := by linarith only [hr0]
          have hm := mul_nonneg (by linarith only [hg.2.2.1] : 0 ≤ S.g1_prev) hdiff
          have hid : S.prevLine r = S.prevLine S.r_lo - S.g1_prev * (r - S.r_lo) := by
            unfold StageStepSpec.prevLine; ring
          linarith only [hid, hm, hprev_rp]
        have hcz_34 : (3 / 4 : ℝ) * u_sel ≤ (1 - S.cz) * u_sel :=
          mul_le_mul_of_nonneg_right (by linarith only [hcw.2.2.2]) hu0
        have hzT_ub : z_T - b0 ≤ ((1 - S.r_prev_lo) / 2) * (1 - H_free) - (3 / 4) * u_sel := by
          dsimp only [z_T]
          linarith only [hzrem_id, hprev_r, hb0_lo, hcz_34, hJv0, hzJ0, hzc0]
        have h1H_nn : 0 ≤ 1 - H_free := by linarith only [h1_H, hu0, hell0, hx6]
        have hc_1H : ((1 - S.r_prev_lo) / 2) * (1 - H_free) ≤ (33 / 200) * (1 - H_free) :=
          mul_le_mul_of_nonneg_right (by linarith only [hrp_67]) h1H_nn
        have h34 : ν * (z_T - b0) ≤ (3 / 4) * ((33 / 200) * (1 - H_free) - (3 / 4) * u_sel) :=
          (mul_le_mul_of_nonneg_right hν_34 hdrop0).trans
            (mul_le_mul_of_nonneg_left (hzT_ub.trans (by linarith only [hc_1H])) (by norm_num))
        linarith only [hbase_id, h1_H, hmul_drop, h34, hu0, hell0, hx6]
      · have hprev_457 := hS.prev_at_457
        have h1 := mul_nonneg hHf0
          (show 0 ≤ 84 / 625 - S.prevLine (457 / 625) by linarith only [hprev_457])
        have h2 := mul_nonneg (show 0 ≤ S.g1_prev - 1 / 2 by linarith only [hg.2.2.1])
          (show 0 ≤ r_eff - (457 / 625) * H_free by linarith only [h_457])
        have hid : (H_free - r_eff) / 2 - (S.g0_prev * H_free - S.g1_prev * r_eff) =
            H_free * (84 / 625 - S.prevLine (457 / 625)) +
              (S.g1_prev - 1 / 2) * (r_eff - (457 / 625) * H_free) := by
          unfold StageStepSpec.prevLine; ring
        have hle_b0 : S.g0_prev * H_free - S.g1_prev * r_eff ≤ b0 := by
          rw [hb0_eq]; linarith only [hid, h1, h2]
        have hkeep' : min z_T (S.g0_prev * H_free - S.g1_prev * r_eff) - mesh_err ≤ z_keep := by
          have hm : min z_T (S.g0_prev * H_free - S.g1_prev * r_eff) ≤ b0 :=
            (min_le_right _ _).trans hle_b0
          linarith only [hm, hkeep]
        exact hS.case2_prev_keep_bound hr0 hr1 hθ0 hθ1 hell0 hell1 hJv0 _hJv hx6 hV0 hzJ0 hzc0
          hν0 hcase hHf_eq hreff0 hreff_unm hzT0 hkeep'

end DerivedStageConsequences

/-! ### Part 4: Unconditional `StageStepValid` proofs for `stageSpec1`, `stageSpec2`, `stageSpec3` -/

private lemma s1_th0_lo {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (33 / 200))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 20729 / 81000) (c01 := 613147 / 4374000) (c02 := 25741 / 364500) (c03 := 47747 / 1458000)
    (c10 := 3919 / 9000) (c11 := 1441519 / 5832000) (c12 := 1551703 / 11664000) (c13 := 266633 / 3888000)
    (c20 := 8881 / 12000) (c21 := 211081 / 486000) (c22 := 961363 / 3888000) (c23 := 178403 / 1296000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (33 / 200))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (20729 / 81000) (613147 / 4374000) (25741 / 364500) (47747 / 1458000)
      (3919 / 9000) (1441519 / 5832000) (1551703 / 11664000) (266633 / 3888000)
      (8881 / 12000) (211081 / 486000) (961363 / 3888000) (178403 / 1296000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_lv1_lo {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (1377 / 20000) -
      ((45869 / 50000) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (61869 / 400000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 1540001 / 8100000) (c01 := 39036217 / 437400000) (c02 := 903977 / 29160000) (c03 := 8239 / 4556250)
    (c10 := 1164139 / 3600000) (c11 := 75420191 / 466560000) (c12 := 316428919 / 4665600000) (c13 := 29498513 / 1555200000)
    (c20 := 349037 / 600000) (c21 := 248718943 / 777600000) (c22 := 257711107 / 1555200000) (c23 := 41795633 / 518400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (1377 / 20000) -
      ((45869 / 50000) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (61869 / 400000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (1540001 / 8100000) (39036217 / 437400000) (903977 / 29160000) (8239 / 4556250)
      (1164139 / 3600000) (75420191 / 466560000) (316428919 / 4665600000) (29498513 / 1555200000)
      (349037 / 600000) (248718943 / 777600000) (257711107 / 1555200000) (41795633 / 518400000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_lv_hi {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 58357 / 405000) (c01 := 1428023 / 21870000) (c02 := 9902 / 455625) (c03 := 11683 / 7290000)
    (c10 := 52829 / 180000) (c11 := 4515713 / 29160000) (c12 := 541969 / 7290000) (c13 := 311393 / 9720000)
    (c20 := 17383 / 30000) (c21 := 1632991 / 4860000) (c22 := 57227 / 303750) (c23 := 166891 / 1620000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (58357 / 405000) (1428023 / 21870000) (9902 / 455625) (11683 / 7290000)
      (52829 / 180000) (4515713 / 29160000) (541969 / 7290000) (311393 / 9720000)
      (17383 / 30000) (1632991 / 4860000) (57227 / 303750) (166891 / 1620000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec1.r_lo ≤ r) (hr1 : r ≤ stageSpec1.r_top)
    (hν0 : stageSpec1.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec1.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec1] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s1_th0_lo hν0 hν1 hx0 hx1
  have hhi := s1_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (67 / 100)) / (153 / 2500) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 153 / 2500)).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec1.prevLine r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (33 / 200))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x)) := by
    rw [hθr_def]; unfold StageStepSpec.prevLine stageSpec1; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec1.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s1_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec1.r_lo ≤ r) (hr1 : r ≤ stageSpec1.r_top)
    (hν0 : stageSpec1.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec1.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec1.remWidth r ≤
      stageSpec1.dualScale r + stageSpec1.width r - 1 / 3000 := by
  dsimp only [stageSpec1] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s1_lv1_lo hν0 hν1 hx0 hx1
  have hhi := s1_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (67 / 100)) / (153 / 2500) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 153 / 2500)).mpr (by linarith)
    linarith
  have haff : (stageSpec1.dualScale r + stageSpec1.width r - 1 / 3000 -
      (stageSpec1.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec1.remWidth r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (1377 / 20000) - ((45869 / 50000) * rowCount ν x + ν * (67 / 100) + 2 * x * ν * (61869 / 400000))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x)) := by
    rw [hθr_def]
    unfold StageStepSpec.remWidth StageStepSpec.dualScale StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec1
    ring
  have hprod : 0 ≤ (stageSpec1.dualScale r + stageSpec1.width r - 1 / 3000 -
      (stageSpec1.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec1.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s1_ss_inv_00 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 17011 / 25000) (c01 := 2169649 / 5400000) (c02 := 37864537 / 174960000) (c03 := 3170419 / 32400000)
    (c10 := 194157 / 200000) (c11 := 39452257 / 64800000) (c12 := 256444337 / 699840000) (c13 := 80872417 / 388800000)
    (c20 := 126113 / 100000) (c21 := 26434363 / 32400000) (c22 := 60238421 / 116640000) (c23 := 61849903 / 194400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (17011 / 25000) (2169649 / 5400000) (37864537 / 174960000) (3170419 / 32400000)
      (194157 / 200000) (39452257 / 64800000) (256444337 / 699840000) (80872417 / 388800000)
      (126113 / 100000) (26434363 / 32400000) (60238421 / 116640000) (61849903 / 194400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_inv_01 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 47833 / 75000) (c01 := 18254041 / 48600000) (c02 := 35227897 / 174960000) (c03 := 26254571 / 291600000)
    (c10 := 548071 / 600000) (c11 := 111267971 / 194400000) (c12 := 240770897 / 699840000) (c13 := 227314051 / 1166400000)
    (c20 := 118913 / 100000) (c21 := 24919963 / 32400000) (c22 := 56771701 / 116640000) (c23 := 58268303 / 194400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (47833 / 75000) (18254041 / 48600000) (35227897 / 174960000) (26254571 / 291600000)
      (548071 / 600000) (111267971 / 194400000) (240770897 / 699840000) (227314051 / 1166400000)
      (118913 / 100000) (24919963 / 32400000) (56771701 / 116640000) (58268303 / 194400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_inv_10 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((84 / 625) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 4897 / 10000) (c01 := 5707 / 22500) (c02 := 8945117 / 87480000) (c03 := 33929 / 3240000)
    (c10 := 32997 / 40000) (c11 := 808741 / 1620000) (c12 := 99535357 / 349920000) (c13 := 5713207 / 38880000)
    (c20 := 23203 / 20000) (c21 := 603289 / 810000) (c22 := 27215041 / 58320000) (c23 := 5509633 / 19440000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((84 / 625) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (4897 / 10000) (5707 / 22500) (8945117 / 87480000) (33929 / 3240000)
      (32997 / 40000) (808741 / 1620000) (99535357 / 349920000) (5713207 / 38880000)
      (23203 / 20000) (603289 / 810000) (27215041 / 58320000) (5509633 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_inv_11 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 13411 / 30000) (c01 := 138179 / 607500) (c02 := 7626797 / 87480000) (c03 := 77441 / 29160000)
    (c10 := 92111 / 120000) (c11 := 2249003 / 4860000) (c12 := 91698637 / 349920000) (c13 := 15609301 / 116640000)
    (c20 := 21763 / 20000) (c21 := 565429 / 810000) (c22 := 25481681 / 58320000) (c23 := 5151473 / 19440000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (13411 / 30000) (138179 / 607500) (7626797 / 87480000) (77441 / 29160000)
      (92111 / 120000) (2249003 / 4860000) (91698637 / 349920000) (15609301 / 116640000)
      (21763 / 20000) (565429 / 810000) (25481681 / 58320000) (5151473 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec1.r_lo ≤ r) (hr1 : r ≤ stageSpec1.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec1.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec1.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤ stageSpec1.remWidth r - stageSpec1.jCap r - ell := by
  dsimp only [stageSpec1] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s1_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s1_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s1_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s1_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (67 / 100)) / (153 / 2500) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 153 / 2500)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec1.remWidth r - stageSpec1.jCap r - ell - 1 / 10000 - (stageSpec1.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((84 / 625) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec1
    ring
  have hprod : 0 ≤ (stageSpec1.remWidth r - stageSpec1.jCap r - ell - 1 / 10000 - (stageSpec1.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s1_ss_pl_00 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 3442603 / 2700000) (c01 := 51065843 / 54675000) (c02 := 8004119 / 11664000) (c03 := 147334481 / 291600000)
    (c10 := 14383343 / 10800000) (c11 := 407636591 / 437400000) (c12 := 2026961 / 3110400) (c13 := 531133261 / 1166400000)
    (c20 := 2499379 / 1800000) (c21 := 67791073 / 72900000) (c22 := 14396177 / 23328000) (c23 := 8757937 / 21600000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (3442603 / 2700000) (51065843 / 54675000) (8004119 / 11664000) (147334481 / 291600000)
      (14383343 / 10800000) (407636591 / 437400000) (2026961 / 3110400) (531133261 / 1166400000)
      (2499379 / 1800000) (67791073 / 72900000) (14396177 / 23328000) (8757937 / 21600000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_pl_01 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 3243403 / 2700000) (c01 := 48111443 / 54675000) (c02 := 7541623 / 11664000) (c03 := 138839281 / 291600000)
    (c10 := 13560143 / 10800000) (c11 := 384291791 / 437400000) (c12 := 28663199 / 46656000) (c13 := 500734061 / 1166400000)
    (c20 := 2357779 / 1800000) (c21 := 63948673 / 72900000) (c22 := 4526651 / 7776000) (c23 := 74351833 / 194400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (3243403 / 2700000) (48111443 / 54675000) (7541623 / 11664000) (138839281 / 291600000)
      (13560143 / 10800000) (384291791 / 437400000) (28663199 / 46656000) (500734061 / 1166400000)
      (2357779 / 1800000) (63948673 / 72900000) (4526651 / 7776000) (74351833 / 194400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_pl_10 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((84 / 625) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 307219 / 270000) (c01 := 1139669 / 1366875) (c02 := 17915039 / 29160000) (c03 := 13255361 / 29160000)
    (c10 := 1315919 / 1080000) (c11 := 37242257 / 43740000) (c12 := 23148373 / 38880000) (c13 := 48589621 / 116640000)
    (c20 := 233827 / 180000) (c21 := 6335851 / 7290000) (c22 := 33615041 / 58320000) (c23 := 272579 / 720000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((84 / 625) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (307219 / 270000) (1139669 / 1366875) (17915039 / 29160000) (13255361 / 29160000)
      (1315919 / 1080000) (37242257 / 43740000) (23148373 / 38880000) (48589621 / 116640000)
      (233827 / 180000) (6335851 / 7290000) (33615041 / 58320000) (272579 / 720000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_ss_pl_11 {ν x : ℝ} (hν0 : 4 / 9 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 36)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 287299 / 270000) (c01 := 1065809 / 1366875) (c02 := 16758799 / 29160000) (c03 := 12405841 / 29160000)
    (c10 := 1233599 / 1080000) (c11 := 34907777 / 43740000) (c12 := 65092079 / 116640000) (c13 := 45549701 / 116640000)
    (c20 := 219667 / 180000) (c21 := 5951611 / 7290000) (c22 := 10524827 / 19440000) (c23 := 6912673 / 19440000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (287299 / 270000) (1065809 / 1366875) (16758799 / 29160000) (12405841 / 29160000)
      (1233599 / 1080000) (34907777 / 43740000) (65092079 / 116640000) (45549701 / 116640000)
      (219667 / 180000) (5951611 / 7290000) (10524827 / 19440000) (6912673 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s1_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec1.r_lo ≤ r) (hr1 : r ≤ stageSpec1.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec1.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec1.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤ stageSpec1.remWidth r - stageSpec1.jCap r - ell := by
  dsimp only [stageSpec1] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s1_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s1_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s1_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s1_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (67 / 100)) / (153 / 2500) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 153 / 2500)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec1.remWidth r - stageSpec1.jCap r - ell - 1 / 10000 - (stageSpec1.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((2841 / 20000) - 1 / 10000 - (45869 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((2681 / 20000) - 1 / 10000 - (43469 / 50000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((84 / 625) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec1
    ring
  have hprod : 0 ≤ (stageSpec1.remWidth r - stageSpec1.jCap r - ell - 1 / 10000 - (stageSpec1.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec1_valid : StageStepValid stageSpec1 where
  d_lo_bounds := by unfold stageSpec1; norm_num
  r_bounds := by unfold stageSpec1; norm_num
  nu_bounds := by unfold stageSpec1; norm_num
  cw_cz_bounds := by unfold stageSpec1; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec1; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec1] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec1; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec1; norm_num
  base_stage_prev := by intro _; unfold stageSpec1; exact ⟨rfl, rfl⟩
  higher_d_step := by intro h; simp [stageSpec1] at h
  env_prev_bounds := by intro h; simp [stageSpec1] at h
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec1; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec1] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec1; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s1_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s1_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s1_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s1_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

private lemma s2_th0_lo {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15843 / 100000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 46064 / 234375) (c01 := 383392091 / 3796875000) (c02 := 136426937 / 3037500000) (c03 := 40333927 / 2531250000)
    (c10 := 110929 / 300000) (c11 := 988199203 / 4860000000) (c12 := 40404367 / 388800000) (c13 := 159880121 / 3240000000)
    (c20 := 4157 / 6000) (c21 := 78397657 / 194400000) (c22 := 17660153 / 77760000) (c23 := 16163519 / 129600000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15843 / 100000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (46064 / 234375) (383392091 / 3796875000) (136426937 / 3037500000) (40333927 / 2531250000)
      (110929 / 300000) (988199203 / 4860000000) (40404367 / 388800000) (159880121 / 3240000000)
      (4157 / 6000) (78397657 / 194400000) (17660153 / 77760000) (16163519 / 129600000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_lv1_lo {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (81 / 2000) -
      ((4757 / 5000) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15141 / 100000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 304117 / 1875000) (c01 := 568328269 / 7593750000) (c02 := 15120127 / 607500000) (c03 := 591977 / 1265625000)
    (c10 := 918049 / 3000000) (c11 := 753839311 / 4860000000) (c12 := 130999253 / 1944000000) (c13 := 70130987 / 3240000000)
    (c20 := 35981 / 60000) (c21 := 65468599 / 194400000) (c22 := 14015639 / 77760000) (c23 := 11954273 / 129600000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (81 / 2000) -
      ((4757 / 5000) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15141 / 100000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (304117 / 1875000) (568328269 / 7593750000) (15120127 / 607500000) (591977 / 1265625000)
      (918049 / 3000000) (753839311 / 4860000000) (130999253 / 1944000000) (70130987 / 3240000000)
      (35981 / 60000) (65468599 / 194400000) (14015639 / 77760000) (11954273 / 129600000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_lv_hi {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (27681 / 200000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 31322 / 234375) (c01 := 454024147 / 7593750000) (c02 := 114873499 / 6075000000) (c03 := 757709 / 5062500000)
    (c10 := 86143 / 300000) (c11 := 1466381501 / 9720000000) (c12 := 11146081 / 155520000) (c13 := 195624907 / 6480000000)
    (c20 := 359 / 600) (c21 := 134998619 / 388800000) (c22 := 30303571 / 155520000) (c23 := 27639973 / 259200000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (27681 / 200000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (31322 / 234375) (454024147 / 7593750000) (114873499 / 6075000000) (757709 / 5062500000)
      (86143 / 300000) (1466381501 / 9720000000) (11146081 / 155520000) (195624907 / 6480000000)
      (359 / 600) (134998619 / 388800000) (30303571 / 155520000) (27639973 / 259200000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec2.r_lo ≤ r) (hr1 : r ≤ stageSpec2.r_top)
    (hν0 : stageSpec2.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec2.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec2] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s2_th0_lo hν0 hν1 hx0 hx1
  have hhi := s2_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (86 / 125)) / (9 / 250) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 250)).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec2.prevLine r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15843 / 100000))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (27681 / 200000))) * (2 * rowJ ν x)) := by
    rw [hθr_def]; unfold StageStepSpec.prevLine stageSpec2; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec2.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s2_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec2.r_lo ≤ r) (hr1 : r ≤ stageSpec2.r_top)
    (hν0 : stageSpec2.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec2.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec2.remWidth r ≤
      stageSpec2.dualScale r + stageSpec2.width r - 1 / 3000 := by
  dsimp only [stageSpec2] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s2_lv1_lo hν0 hν1 hx0 hx1
  have hhi := s2_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (86 / 125)) / (9 / 250) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 250)).mpr (by linarith)
    linarith
  have haff : (stageSpec2.dualScale r + stageSpec2.width r - 1 / 3000 -
      (stageSpec2.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec2.remWidth r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (81 / 2000) - ((4757 / 5000) * rowCount ν x + ν * (86 / 125) + 2 * x * ν * (15141 / 100000))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (27681 / 200000))) * (2 * rowJ ν x)) := by
    rw [hθr_def]
    unfold StageStepSpec.remWidth StageStepSpec.dualScale StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec2
    ring
  have hprod : 0 ≤ (stageSpec2.dualScale r + stageSpec2.width r - 1 / 3000 -
      (stageSpec2.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec2.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s2_ss_inv_00 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 2636861 / 4375000) (c01 := 121213711 / 354375000) (c02 := 2171287667 / 12757500000) (c03 := 65886899 / 1063125000)
    (c10 := 65258063 / 70000000) (c11 := 468636409 / 810000000) (c12 := 9988854473 / 29160000000) (c13 := 12870192443 / 68040000000)
    (c20 := 252361 / 200000) (c21 := 92429807 / 113400000) (c22 := 2102067199 / 4082400000) (c23 := 430472467 / 1360800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (2636861 / 4375000) (121213711 / 354375000) (2171287667 / 12757500000) (65886899 / 1063125000)
      (65258063 / 70000000) (468636409 / 810000000) (9988854473 / 29160000000) (12870192443 / 68040000000)
      (252361 / 200000) (92429807 / 113400000) (2102067199 / 4082400000) (430472467 / 1360800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_inv_01 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 2460461 / 4375000) (c01 := 112515511 / 354375000) (c02 := 1993986067 / 12757500000) (c03 := 58479499 / 1063125000)
    (c10 := 61326863 / 70000000) (c11 := 439765609 / 810000000) (c12 := 9352884073 / 29160000000) (c13 := 12006375643 / 68040000000)
    (c20 := 237961 / 200000) (c21 := 87129407 / 113400000) (c22 := 1980731999 / 4082400000) (c23 := 405401267 / 1360800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (2460461 / 4375000) (112515511 / 354375000) (1993986067 / 12757500000) (58479499 / 1063125000)
      (61326863 / 70000000) (439765609 / 810000000) (9352884073 / 29160000000) (12006375643 / 68040000000)
      (237961 / 200000) (87129407 / 113400000) (1980731999 / 4082400000) (405401267 / 1360800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_inv_10 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((27681 / 200000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 303779 / 625000) (c01 := 50848351 / 202500000) (c02 := 364073731 / 3645000000) (c03 := 4862429 / 607500000)
    (c10 := 16882489 / 20000000) (c11 := 414815527 / 810000000) (c12 := 17070537523 / 58320000000) (c13 := 2953386139 / 19440000000)
    (c20 := 480881 / 400000) (c21 := 12524753 / 16200000) (c22 := 566317907 / 1166400000) (c23 := 115023491 / 388800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((27681 / 200000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (303779 / 625000) (50848351 / 202500000) (364073731 / 3645000000) (4862429 / 607500000)
      (16882489 / 20000000) (414815527 / 810000000) (17070537523 / 58320000000) (2953386139 / 19440000000)
      (480881 / 400000) (12524753 / 16200000) (566317907 / 1166400000) (115023491 / 388800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_inv_11 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 278579 / 625000) (c01 := 45877951 / 202500000) (c02 := 313416131 / 3645000000) (c03 := 629629 / 607500000)
    (c10 := 15759289 / 20000000) (c11 := 385944727 / 810000000) (c12 := 15798596723 / 58320000000) (c13 := 2706581339 / 19440000000)
    (c20 := 452081 / 400000) (c21 := 11767553 / 16200000) (c22 := 531650707 / 1166400000) (c23 := 107860291 / 388800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (278579 / 625000) (45877951 / 202500000) (313416131 / 3645000000) (629629 / 607500000)
      (15759289 / 20000000) (385944727 / 810000000) (15798596723 / 58320000000) (2706581339 / 19440000000)
      (452081 / 400000) (11767553 / 16200000) (531650707 / 1166400000) (107860291 / 388800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec2.r_lo ≤ r) (hr1 : r ≤ stageSpec2.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec2.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec2.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤ stageSpec2.remWidth r - stageSpec2.jCap r - ell := by
  dsimp only [stageSpec2] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s2_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s2_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s2_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s2_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (86 / 125)) / (9 / 250) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 250)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec2.remWidth r - stageSpec2.jCap r - ell - 1 / 10000 - (stageSpec2.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((27681 / 200000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec2
    ring
  have hprod : 0 ≤ (stageSpec2.remWidth r - stageSpec2.jCap r - ell - 1 / 10000 - (stageSpec2.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s2_ss_pl_00 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 24769237 / 19687500) (c01 := 5923821923 / 6378750000) (c02 := 8777809267 / 12757500000) (c03 := 120735847 / 236250000)
    (c10 := 835400117 / 630000000) (c11 := 3393551153 / 3645000000) (c12 := 19061404873 / 29160000000) (c13 := 3469770127 / 7560000000)
    (c20 := 2509099 / 1800000) (c21 := 476288569 / 510300000) (c22 := 2528294399 / 4082400000) (c23 := 20506621 / 50400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (24769237 / 19687500) (5923821923 / 6378750000) (8777809267 / 12757500000) (120735847 / 236250000)
      (835400117 / 630000000) (3393551153 / 3645000000) (19061404873 / 29160000000) (3469770127 / 7560000000)
      (2509099 / 1800000) (476288569 / 510300000) (2528294399 / 4082400000) (20506621 / 50400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_pl_01 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 23324437 / 19687500) (c01 := 5578464323 / 6378750000) (c02 := 2755731889 / 4252500000) (c03 := 1023633823 / 2126250000)
    (c10 := 787503317 / 630000000) (c11 := 3198817553 / 3645000000) (c12 := 5989235491 / 9720000000) (c13 := 29437930343 / 68040000000)
    (c20 := 2367499 / 1800000) (c21 := 449391769 / 510300000) (c22 := 795151733 / 1360800000) (c23 := 522391567 / 1360800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (23324437 / 19687500) (5578464323 / 6378750000) (2755731889 / 4252500000) (1023633823 / 2126250000)
      (787503317 / 630000000) (3198817553 / 3645000000) (5989235491 / 9720000000) (29437930343 / 68040000000)
      (2367499 / 1800000) (449391769 / 510300000) (795151733 / 1360800000) (522391567 / 1360800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_pl_10 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((27681 / 200000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 6609011 / 5625000) (c01 := 1581385159 / 1822500000) (c02 := 2348073731 / 3645000000) (c03 := 32401381 / 67500000)
    (c10 := 226442401 / 180000000) (c11 := 6433964743 / 7290000000) (c12 := 36142537523 / 58320000000) (c13 := 313569857 / 720000000)
    (c20 := 4827929 / 3600000) (c21 := 130847777 / 145800000) (c22 := 694317907 / 1166400000) (c23 := 16891499 / 43200000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((27681 / 200000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (6609011 / 5625000) (1581385159 / 1822500000) (2348073731 / 3645000000) (32401381 / 67500000)
      (226442401 / 180000000) (6433964743 / 7290000000) (36142537523 / 58320000000) (313569857 / 720000000)
      (4827929 / 3600000) (130847777 / 145800000) (694317907 / 1166400000) (16891499 / 43200000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_ss_pl_11 {ν x : ℝ} (hν0 : 21 / 50 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 6196211 / 5625000) (c01 := 1482711559 / 1822500000) (c02 := 734061377 / 1215000000) (c03 := 273615629 / 607500000)
    (c10 := 212757601 / 180000000) (c11 := 6044497543 / 7290000000) (c12 := 11318380241 / 19440000000) (c13 := 7954957339 / 19440000000)
    (c20 := 4544729 / 3600000) (c21 := 123162977 / 145800000) (c22 := 217835569 / 388800000) (c23 := 143084291 / 388800000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (6196211 / 5625000) (1482711559 / 1822500000) (734061377 / 1215000000) (273615629 / 607500000)
      (212757601 / 180000000) (6044497543 / 7290000000) (11318380241 / 19440000000) (7954957339 / 19440000000)
      (4544729 / 3600000) (123162977 / 145800000) (217835569 / 388800000) (143084291 / 388800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s2_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec2.r_lo ≤ r) (hr1 : r ≤ stageSpec2.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec2.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec2.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤ stageSpec2.remWidth r - stageSpec2.jCap r - ell := by
  dsimp only [stageSpec2] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s2_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s2_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s2_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s2_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (86 / 125)) / (9 / 250) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 250)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec2.remWidth r - stageSpec2.jCap r - ell - 1 / 10000 - (stageSpec2.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((100047 / 700000) - 1 / 10000 - (4757 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((94447 / 700000) - 1 / 10000 - (4517 / 5000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((27681 / 200000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((26081 / 200000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec2
    ring
  have hprod : 0 ≤ (stageSpec2.remWidth r - stageSpec2.jCap r - ell - 1 / 10000 - (stageSpec2.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec2_valid : StageStepValid stageSpec2 where
  d_lo_bounds := by unfold stageSpec2; norm_num
  r_bounds := by unfold stageSpec2; norm_num
  nu_bounds := by unfold stageSpec2; norm_num
  cw_cz_bounds := by unfold stageSpec2; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec2; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec2] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec2; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec2; norm_num
  base_stage_prev := by intro h; simp [stageSpec2] at h
  higher_d_step := by intro _; unfold StageStepSpec.prevLine stageSpec2; norm_num
  env_prev_bounds := by
    intro _ r hr0 hr1
    dsimp only [stageSpec2] at hr0
    have henv1 := stageSpec1_valid.envNext_bounds
      (by dsimp only [stageSpec1]; exact hr0) hr1
      le_rfl (by dsimp only [stageSpec1]; linarith)
    have hline_eq : stageSpec2.prevLine r = stageSpec1.line r := by
      unfold StageStepSpec.prevLine StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1
        stageSpec2 stageSpec1
      ring
    change stageSpec2.prevLine r ≤ stageSpec1.envNext r ∧
      0 ≤ stageSpec2.prevLine r ∧ stageSpec1.envNext r ≤ 1 / 5
    rw [hline_eq]
    refine ⟨henv1.1, ?_, henv1.2.2.2⟩
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec1; linarith
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec2; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec2] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec2; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s2_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s2_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s2_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s2_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

private lemma s3_th0_lo {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (60521 / 400000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 11443 / 75000) (c01 := 88796479 / 1215000000) (c02 := 13424519 / 486000000) (c03 := 4399013 / 810000000)
    (c10 := 191 / 600) (c11 := 662491709 / 3888000000) (c12 := 25871333 / 311040000) (c13 := 94629763 / 2592000000)
    (c20 := 7873 / 12000) (c21 := 296188579 / 777600000) (c22 := 66498731 / 311040000) (c23 := 60621293 / 518400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (60521 / 400000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (11443 / 75000) (88796479 / 1215000000) (13424519 / 486000000) (4399013 / 810000000)
      (191 / 600) (662491709 / 3888000000) (25871333 / 311040000) (94629763 / 2592000000)
      (7873 / 12000) (296188579 / 777600000) (66498731 / 311040000) (60621293 / 518400000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_lv1_lo {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (9 / 625) -
      ((3071 / 3125) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (1487681 / 10000000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 53111 / 375000) (c01 := 1967382919 / 30375000000) (c02 := 258246959 / 12150000000) (c03 := 10236893 / 20250000000)
    (c10 := 111113 / 375000) (c11 := 14936863349 / 97200000000) (c12 := 109567609 / 1555200000) (c13 := 1737194443 / 64800000000)
    (c20 := 186889 / 300000) (c21 := 6945667819 / 19440000000) (c22 := 1533234611 / 7776000000) (c23 := 1366433573 / 12960000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (9 / 625) -
      ((3071 / 3125) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (1487681 / 10000000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (53111 / 375000) (1967382919 / 30375000000) (258246959 / 12150000000) (10236893 / 20250000000)
      (111113 / 375000) (14936863349 / 97200000000) (109567609 / 1555200000) (1737194443 / 64800000000)
      (186889 / 300000) (6945667819 / 19440000000) (1533234611 / 7776000000) (1366433573 / 12960000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_lv_hi {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (1787 / 2500) + 2 * x * ν * (287597 / 2000000))) *
      (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 49151 / 375000) (c01 := 359341403 / 6075000000) (c02 := 46127683 / 2430000000) (c03 := 1372441 / 4050000000)
    (c10 := 21691 / 75000) (c11 := 2956944913 / 19440000000) (c12 := 112189273 / 1555200000) (c13 := 390562991 / 12960000000)
    (c20 := 37349 / 60000) (c21 := 1404749903 / 3888000000) (c22 := 315354487 / 1555200000) (c23 := 287568001 / 2592000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (0) -
      ((1) * rowCount ν x + ν * (1787 / 2500) + 2 * x * ν * (287597 / 2000000))) *
      (2 * rowJ ν x) =
      bernstein23 u v
      (49151 / 375000) (359341403 / 6075000000) (46127683 / 2430000000) (1372441 / 4050000000)
      (21691 / 75000) (2956944913 / 19440000000) (112189273 / 1555200000) (390562991 / 12960000000)
      (37349 / 60000) (1404749903 / 3888000000) (315354487 / 1555200000) (287568001 / 2592000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec3.r_lo ≤ r) (hr1 : r ≤ stageSpec3.r_top)
    (hν0 : stageSpec3.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec3.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec3] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s3_th0_lo hν0 hν1 hx0 hx1
  have hhi := s3_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (351 / 500)) / (8 / 625) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 / 625)).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3.prevLine r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (60521 / 400000))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (1787 / 2500) + 2 * x * ν * (287597 / 2000000))) * (2 * rowJ ν x)) := by
    rw [hθr_def]; unfold StageStepSpec.prevLine stageSpec3; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s3_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec3.r_lo ≤ r) (hr1 : r ≤ stageSpec3.r_top)
    (hν0 : stageSpec3.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec3.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3.remWidth r ≤
      stageSpec3.dualScale r + stageSpec3.width r - 1 / 3000 := by
  dsimp only [stageSpec3] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJpos : 0 < 2 * rowJ ν x := by linarith
  have hlo := s3_lv1_lo hν0 hν1 hx0 hx1
  have hhi := s3_lv_hi hν0 hν1 hx0 hx1
  set θr := (r - (351 / 500)) / (8 / 625) with hθr_def
  have hθr0 : 0 ≤ θr := div_nonneg (by linarith) (by norm_num)
  have hθr1 : 0 ≤ 1 - θr := by
    have : θr ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 / 625)).mpr (by linarith)
    linarith
  have haff : (stageSpec3.dualScale r + stageSpec3.width r - 1 / 3000 -
      (stageSpec3.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3.remWidth r)) * (2 * rowJ ν x) =
      (1 - θr) * ((1 - 1 / 3000 - (9 / 625) - ((3071 / 3125) * rowCount ν x + ν * (351 / 500) + 2 * x * ν * (1487681 / 10000000))) * (2 * rowJ ν x)) +
      θr * ((1 - 1 / 3000 - (0) - ((1) * rowCount ν x + ν * (1787 / 2500) + 2 * x * ν * (287597 / 2000000))) * (2 * rowJ ν x)) := by
    rw [hθr_def]
    unfold StageStepSpec.remWidth StageStepSpec.dualScale StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3
    ring
  have hprod : 0 ≤ (stageSpec3.dualScale r + stageSpec3.width r - 1 / 3000 -
      (stageSpec3.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg hθr1 hlo) (mul_nonneg hθr0 hhi)
  have hnn := nonneg_of_mul_nonneg_left hprod hJpos
  linarith only [hnn]

private lemma s3_ss_inv_00 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 27667303 / 50000000) (c01 := 153425251 / 506250000) (c02 := 2253802169 / 16200000000) (c03 := 601550551 / 16200000000)
    (c10 := 183340111 / 200000000) (c11 := 4573593073 / 8100000000) (c12 := 64203568759 / 194400000000) (c13 := 3855637429 / 21600000000)
    (c20 := 25601101 / 20000000) (c21 := 669238213 / 810000000) (c22 := 10136151149 / 19440000000) (c23 := 2072762237 / 6480000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (27667303 / 50000000) (153425251 / 506250000) (2253802169 / 16200000000) (601550551 / 16200000000)
      (183340111 / 200000000) (4573593073 / 8100000000) (64203568759 / 194400000000) (3855637429 / 21600000000)
      (25601101 / 20000000) (669238213 / 810000000) (10136151149 / 19440000000) (2072762237 / 6480000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_inv_01 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 25747303 / 50000000) (c01 := 141680251 / 506250000) (c02 := 18397739521 / 145800000000) (c03 := 1499771653 / 48600000000)
    (c10 := 172300111 / 200000000) (c11 := 4290333073 / 8100000000) (c12 := 180170946277 / 583200000000) (c13 := 32300176861 / 194400000000)
    (c20 := 24161101 / 20000000) (c21 := 631378213 / 810000000) (c22 := 28675093447 / 58320000000) (c23 := 5860126711 / 19440000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (25747303 / 50000000) (141680251 / 506250000) (18397739521 / 145800000000) (1499771653 / 48600000000)
      (172300111 / 200000000) (4290333073 / 8100000000) (180170946277 / 583200000000) (32300176861 / 194400000000)
      (24161101 / 20000000) (631378213 / 810000000) (28675093447 / 58320000000) (5860126711 / 19440000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_inv_10 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((287597 / 2000000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 5106011 / 10000000) (c01 := 27301487 / 101250000) (c02 := 3301565677 / 29160000000) (c03 := 167264161 / 9720000000)
    (c10 := 35388707 / 40000000) (c11 := 875554301 / 1620000000) (c12 := 36401538049 / 116640000000) (c13 := 6410984857 / 38880000000)
    (c20 := 5035337 / 4000000) (c21 := 131428481 / 162000000) (c22 := 5959681339 / 11664000000) (c23 := 1215291307 / 3888000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((287597 / 2000000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (5106011 / 10000000) (27301487 / 101250000) (3301565677 / 29160000000) (167264161 / 9720000000)
      (35388707 / 40000000) (875554301 / 1620000000) (36401538049 / 116640000000) (6410984857 / 38880000000)
      (5035337 / 4000000) (131428481 / 162000000) (5959681339 / 11664000000) (1215291307 / 3888000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_inv_11 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 4722011 / 10000000) (c01 := 24952487 / 101250000) (c02 := 324918853 / 3240000000) (c03 := 35429387 / 3240000000)
    (c10 := 33180707 / 40000000) (c11 := 818902301 / 1620000000) (c12 := 11304528683 / 38880000000) (c13 := 658985873 / 4320000000)
    (c20 := 4747337 / 4000000) (c21 := 123856481 / 162000000) (c22 := 1871003113 / 3888000000) (c23 := 381219769 / 1296000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (4722011 / 10000000) (24952487 / 101250000) (324918853 / 3240000000) (35429387 / 3240000000)
      (33180707 / 40000000) (818902301 / 1620000000) (11304528683 / 38880000000) (658985873 / 4320000000)
      (4747337 / 4000000) (123856481 / 162000000) (1871003113 / 3888000000) (381219769 / 1296000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec3.r_lo ≤ r) (hr1 : r ≤ stageSpec3.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤ stageSpec3.remWidth r - stageSpec3.jCap r - ell := by
  dsimp only [stageSpec3] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s3_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s3_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s3_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (351 / 500)) / (8 / 625) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 / 625)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3.remWidth r - stageSpec3.jCap r - ell - 1 / 10000 - (stageSpec3.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((287597 / 2000000) - 1 / 10000 - (1) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) + b * (((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3
    ring
  have hprod : 0 ≤ (stageSpec3.remWidth r - stageSpec3.jCap r - ell - 1 / 10000 - (stageSpec3.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s3_ss_pl_00 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 568389727 / 450000000) (c01 := 4275244759 / 4556250000) (c02 := 102046523521 / 145800000000) (c03 := 25439067653 / 48600000000)
    (c10 := 2411668999 / 1800000000) (c11 := 68770627657 / 72900000000) (c12 := 387582354277 / 583200000000) (c13 := 91059728861 / 194400000000)
    (c20 := 254977909 / 180000000) (c21 := 6913733917 / 7290000000) (c22 := 36697861447 / 58320000000) (c23 := 8036318711 / 19440000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (568389727 / 450000000) (4275244759 / 4556250000) (102046523521 / 145800000000) (25439067653 / 48600000000)
      (2411668999 / 1800000000) (68770627657 / 72900000000) (387582354277 / 583200000000) (91059728861 / 194400000000)
      (254977909 / 180000000) (6913733917 / 7290000000) (36697861447 / 58320000000) (8036318711 / 19440000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_pl_01 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 535509727 / 450000000) (c01 := 4028164759 / 4556250000) (c02 := 96166443521 / 145800000000) (c03 := 7993262551 / 16200000000)
    (c10 := 2275108999 / 1800000000) (c11 := 64872787657 / 72900000000) (c12 := 365619394277 / 583200000000) (c13 := 28635456287 / 64800000000)
    (c20 := 240817909 / 180000000) (c21 := 6529493917 / 7290000000) (c22 := 34657301447 / 58320000000) (c23 := 843262079 / 2160000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (535509727 / 450000000) (4028164759 / 4556250000) (96166443521 / 145800000000) (7993262551 / 16200000000)
      (2275108999 / 1800000000) (64872787657 / 72900000000) (365619394277 / 583200000000) (28635456287 / 64800000000)
      (240817909 / 180000000) (6529493917 / 7290000000) (34657301447 / 58320000000) (843262079 / 2160000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_pl_10 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((287597 / 2000000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 110954099 / 90000000) (c01 := 834775883 / 911250000) (c02 := 6647188559 / 9720000000) (c03 := 4977264161 / 9720000000)
    (c10 := 473498363 / 360000000) (c11 := 13498738709 / 14580000000) (c12 := 25360512683 / 38880000000) (c13 := 17880984857 / 38880000000)
    (c20 := 50318033 / 36000000) (c21 := 1364106329 / 1458000000) (c22 := 2413227113 / 3888000000) (c23 := 1585291307 / 3888000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((287597 / 2000000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (110954099 / 90000000) (834775883 / 911250000) (6647188559 / 9720000000) (4977264161 / 9720000000)
      (473498363 / 360000000) (13498738709 / 14580000000) (25360512683 / 38880000000) (17880984857 / 38880000000)
      (50318033 / 36000000) (1364106329 / 1458000000) (2413227113 / 3888000000) (1585291307 / 3888000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_ss_pl_11 {ν x : ℝ} (hν0 : 2 / 5 ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (2 / 5)) / (7 / 20) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 20)).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 104378099 / 90000000) (c01 := 785359883 / 911250000) (c02 := 18765549677 / 29160000000) (c03 := 4685408161 / 9720000000)
    (c10 := 446186363 / 360000000) (c11 := 12719170709 / 14580000000) (c12 := 71688946049 / 116640000000) (c13 := 16850312857 / 38880000000)
    (c20 := 47486033 / 36000000) (c21 := 1287258329 / 1458000000) (c22 := 6831569339 / 11664000000) (c23 := 1495899307 / 3888000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v
      (104378099 / 90000000) (785359883 / 911250000) (18765549677 / 29160000000) (4685408161 / 9720000000)
      (446186363 / 360000000) (12719170709 / 14580000000) (71688946049 / 116640000000) (16850312857 / 38880000000)
      (47486033 / 36000000) (1287258329 / 1458000000) (6831569339 / 11664000000) (1495899307 / 3888000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec3.r_lo ≤ r) (hr1 : r ≤ stageSpec3.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤ stageSpec3.remWidth r - stageSpec3.jCap r - ell := by
  dsimp only [stageSpec3] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s3_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s3_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s3_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (351 / 500)) / (8 / 625) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 / 625)).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3.remWidth r - stageSpec3.jCap r - ell - 1 / 10000 - (stageSpec3.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((1454081 / 10000000) - 1 / 10000 - (3071 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((1374081 / 10000000) - 1 / 10000 - (2921 / 3125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((287597 / 2000000) - 1 / 10000 - (1) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) + b * (((271597 / 2000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3
    ring
  have hprod : 0 ≤ (stageSpec3.remWidth r - stageSpec3.jCap r - ell - 1 / 10000 - (stageSpec3.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec3_valid : StageStepValid stageSpec3 where
  d_lo_bounds := by unfold stageSpec3; norm_num
  r_bounds := by unfold stageSpec3; norm_num
  nu_bounds := by unfold stageSpec3; norm_num
  cw_cz_bounds := by unfold stageSpec3; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec3; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec3] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec3; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec3; norm_num
  base_stage_prev := by intro h; simp [stageSpec3] at h
  higher_d_step := by intro _; unfold StageStepSpec.prevLine stageSpec3; norm_num
  env_prev_bounds := by
    intro _ r hr0 hr1
    dsimp only [stageSpec3] at hr0
    have henv1 := stageSpec1_valid.envNext_bounds
      (by dsimp only [stageSpec1]; linarith) hr1
      le_rfl (by dsimp only [stageSpec1]; linarith)
    have henv2 := stageSpec2_valid.envNext_bounds
      (by dsimp only [stageSpec2]; exact hr0) hr1
      henv1.2.2.1 henv1.2.2.2
    have hline_eq : stageSpec3.prevLine r = stageSpec2.line r := by
      unfold StageStepSpec.prevLine StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1
        stageSpec3 stageSpec2
      ring
    change stageSpec3.prevLine r ≤ stageSpec2.envNext r ∧
      0 ≤ stageSpec3.prevLine r ∧ stageSpec2.envNext r ≤ 1 / 5
    rw [hline_eq]
    refine ⟨henv2.1, ?_, henv2.2.2.2⟩
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec2; linarith
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec3] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec3; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s3_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s3_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

/-! ### Part 5: Nested Critical Boxes `B₃ ⊂ B₂ ⊂ B₁` and `rowCountStage2` -/

/-- Crossing denominator for an inverse-marked capacity line `g0 - g1 r` and `9/2` plain count. -/
def rowD_line (g1 x : ℝ) : ℝ := 3 - (8 / 9 + 2 * g1) * x

/-- Short-count slope weight for an inverse-marked line `g0 - g1 r`. -/
def rowP_line (g1 x : ℝ) : ℝ := (2 - 8 * x / 9) * (1 - 2 * g1 * x)

/-- Numerator quadratic `(1 + 2 (g1 - 2 g0) x) (1 - 4 x / 9)` of `balancedCutoff_line - 1`. -/
def rowN_line (g0 g1 x : ℝ) : ℝ :=
  1 - (4 / 9 + 4 * g0 - 2 * g1) * x + (16 / 9 * g0 - 8 / 9 * g1) * x ^ 2

/-- Balance denominator `(5/6 - δ) rowD_line + δ rowP_line`. -/
def rowJ_line (g1 δ x : ℝ) : ℝ := (5 / 6 - δ) * rowD_line g1 x + δ * rowP_line g1 x

/-- Balanced witness cutoff `1 + δ rowN_line / rowJ_line`. -/
def balancedCutoff_line (g0 g1 δ x : ℝ) : ℝ := 1 + δ * rowN_line g0 g1 x / rowJ_line g1 δ x

/-- Crossing point `((2 - 8 x / 9) t - (2 g0 - 4 / 9) x) / rowD_line`. -/
def crossing_line (g0 g1 x t : ℝ) : ℝ :=
  ((2 - 8 * x / 9) * t - (2 * g0 - 4 / 9) * x) / rowD_line g1 x

/-- Balanced row-count exponent `1 - δ + (5/6 - δ) δ rowN_line / rowJ_line`. -/
def rowCount_line (g0 g1 δ x : ℝ) : ℝ :=
  1 - δ + (5 / 6 - δ) * δ * rowN_line g0 g1 x / rowJ_line g1 δ x

theorem rowD_line_pos {g1 x : ℝ} (_hg1 : g1 ≤ 13 / 20) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    343 / 180 ≤ rowD_line g1 x := by
  unfold rowD_line
  nlinarith

theorem rowP_line_bounds {g1 x : ℝ} (hg0 : 1 / 2 ≤ g1) (hg1 : g1 ≤ 13 / 20)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    49 / 90 ≤ rowP_line g1 x ∧ rowP_line g1 x ≤ 2 := by
  unfold rowP_line
  have h1 : 14 / 9 ≤ 2 - 8 * x / 9 ∧ 2 - 8 * x / 9 ≤ 2 := ⟨by linarith, by linarith⟩
  have h2 : 7 / 20 ≤ 1 - 2 * g1 * x ∧ 1 - 2 * g1 * x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨by nlinarith, by nlinarith⟩

theorem rowN_line_bounds {g0 g1 x : ℝ} (hg0 : 1 / 2 ≤ g0) (_hg0_hi : g0 ≤ 3 / 5)
    (_hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20) (hge : g0 ≤ g1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    14 / 45 ≤ rowN_line g0 g1 x ∧ rowN_line g0 g1 x ≤ 1 := by
  have hfac : rowN_line g0 g1 x = (1 + 2 * (g1 - 2 * g0) * x) * (1 - 4 * x / 9) := by
    unfold rowN_line; ring
  rw [hfac]
  have h1 : 2 / 5 ≤ 1 + 2 * (g1 - 2 * g0) * x ∧ 1 + 2 * (g1 - 2 * g0) * x ≤ 1 := by
    have hdiff_neg : g1 - 2 * g0 ≤ 0 := by linarith
    have hdiff_lo : -(3 / 5 : ℝ) ≤ g1 - 2 * g0 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have h2 : 7 / 9 ≤ 1 - 4 * x / 9 ∧ 1 - 4 * x / 9 ≤ 1 := ⟨by linarith, by linarith⟩
  exact ⟨by nlinarith, by nlinarith⟩

theorem rowJ_line_pos {g1 δ x : ℝ} (hg0 : 1 / 2 ≤ g1) (hg1 : g1 ≤ 13 / 20)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    49 / 108 ≤ rowJ_line g1 δ x := by
  unfold rowJ_line
  have hD := rowD_line_pos hg1 hx0 hx1
  have hP := (rowP_line_bounds hg0 hg1 hx0 hx1).1
  nlinarith

theorem balancedCutoff_line_bounds {g0 g1 δ x : ℝ}
    (hg0 : 1 / 2 ≤ g0) (hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20) (hge : g0 ≤ g1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 9 / 20) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    1 ≤ balancedCutoff_line g0 g1 δ x ∧ balancedCutoff_line g0 g1 δ x ≤ 3 / 2 := by
  have hJ := rowJ_line_pos hg1_lo hg1_hi hδ0 (by linarith) hx0 hx1
  have hN := rowN_line_bounds hg0 hg0_hi hg1_lo hg1_hi hge hx0 hx1
  have hD := rowD_line_pos hg1_hi hx0 hx1
  have hP := (rowP_line_bounds hg1_lo hg1_hi hx0 hx1).1
  unfold balancedCutoff_line
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hδ0 (by linarith [hN.1])) (by linarith))
  · have hJ_lo : 2 * (δ * rowN_line g0 g1 x) ≤ rowJ_line g1 δ x := by
      unfold rowJ_line
      have hδN : δ * rowN_line g0 g1 x ≤ 9 / 20 := by nlinarith [hN.2]
      nlinarith
    have hh : δ * rowN_line g0 g1 x / rowJ_line g1 δ x ≤ 1 / 2 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith

/-- Outer Stage-1 box `B₁ = [33/100, 207/500] × [47/100, 1/2]`. -/
def inBoxB1 (δ x : ℝ) : Prop :=
  33 / 100 ≤ δ ∧ δ ≤ 207 / 500 ∧ 47 / 100 ≤ x ∧ x ≤ 1 / 2

/-- Middle Stage-2 box `B₂ = [17/50, 203/500] × [49/100, 1/2]`. -/
def inBoxB2 (δ x : ℝ) : Prop :=
  17 / 50 ≤ δ ∧ δ ≤ 203 / 500 ∧ 49 / 100 ≤ x ∧ x ≤ 1 / 2

/-- Inner Stage-3 box `B₃ = [9/25, 971/2500] × [1999/4000, 1/2]`. -/
def inBoxB3 (δ x : ℝ) : Prop :=
  9 / 25 ≤ δ ∧ δ ≤ 971 / 2500 ∧ 1999 / 4000 ≤ x ∧ x ≤ 1 / 2

theorem inBoxB3_imp_inBoxB2 {δ x : ℝ} (h : inBoxB3 δ x) : inBoxB2 δ x := by
  rcases h with ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, h4⟩

theorem inBoxB2_imp_inBoxB1 {δ x : ℝ} (h : inBoxB2 δ x) : inBoxB1 δ x := by
  rcases h with ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, h4⟩

abbrev rowCount_B1 (δ x : ℝ) : ℝ := rowCount_line (54113 / 100000) (89 / 160) δ x
abbrev rowCount_B2 (δ x : ℝ) : ℝ := rowCount_line (11257 / 20000) (469 / 800) δ x
abbrev rowCount_B3 (δ x : ℝ) : ℝ := rowCount_line (727687 / 1250000) (2453 / 4000) δ x

abbrev balancedCutoff_B1 (δ x : ℝ) : ℝ := balancedCutoff_line (54113 / 100000) (89 / 160) δ x
abbrev balancedCutoff_B2 (δ x : ℝ) : ℝ := balancedCutoff_line (11257 / 20000) (469 / 800) δ x
abbrev balancedCutoff_B3 (δ x : ℝ) : ℝ := balancedCutoff_line (727687 / 1250000) (2453 / 4000) δ x

abbrev crossing_B1 (x t : ℝ) : ℝ := crossing_line (54113 / 100000) (89 / 160) x t
abbrev crossing_B2 (x t : ℝ) : ℝ := crossing_line (11257 / 20000) (469 / 800) x t
abbrev crossing_B3 (x t : ℝ) : ℝ := crossing_line (727687 / 1250000) (2453 / 4000) x t

/-- Combined 3-stage balanced row-count exponent across `[0, 5/6] × [0, 1/2]`. -/
def rowCountStage2 (δ x : ℝ) : ℝ :=
  if inBoxB3 δ x then rowCount_B3 δ x
  else if inBoxB2 δ x then rowCount_B2 δ x
  else if inBoxB1 δ x then rowCount_B1 δ x
  else rowCount δ x

theorem crossing_B1_mem_box {δ x : ℝ} (hB : inBoxB1 δ x) :
    69 / 100 ≤ crossing_B1 x (balancedCutoff_B1 δ x) ∧
      crossing_B1 x (balancedCutoff_B1 δ x) ≤ 457 / 625 := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := 89 / 160) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (89 / 160) x := by linarith
  have hJ := rowJ_line_pos (g1 := 89 / 160) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (89 / 160) δ x := by linarith
  have hDJ : 0 < rowD_line (89 / 160) x * rowJ_line (89 / 160) δ x := mul_pos hD0 hJ0
  set u := (δ - 33 / 100) / (207 / 500 - 33 / 100)
  set v := (x - 47 / 100) / (1 / 2 - 47 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 207 / 500 - 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 47 / 100)).mpr (by linarith)
  have hcr : crossing_B1 x (balancedCutoff_B1 δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (89 / 160) δ x + δ * rowN_line (54113 / 100000) (89 / 160) x) -
        (2 * (54113 / 100000) - 4 / 9) * x * rowJ_line (89 / 160) δ x) /
        (rowD_line (89 / 160) x * rowJ_line (89 / 160) δ x) := by
    unfold crossing_B1 balancedCutoff_B1 crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 2989929699141197 / 97200000000000000) (c01 := 95599971491233 / 3888000000000000)
      (c02 := 120817019771 / 6480000000000) (c03 := 4019881483 / 311040000000)
      (c10 := 7888543953510181 / 121500000000000000) (c11 := 140922892903417 / 2430000000000000)
      (c12 := 831184047491 / 16200000000000) (c13 := 8721708817 / 194400000000)
      (c20 := 48158703132375463 / 486000000000000000) (c21 := 1776766428998507 / 19440000000000000)
      (c22 := 2720651091109 / 32400000000000) (c23 := 119447933657 / 1555200000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (89 / 160) δ x + δ * rowN_line (54113 / 100000) (89 / 160) x) -
        (2 * (54113 / 100000) - 4 / 9) * x * rowJ_line (89 / 160) δ x) -
        (69 / 100) * (rowD_line (89 / 160) x * rowJ_line (89 / 160) δ x) =
        bernstein23 u v
          (2989929699141197 / 97200000000000000) (95599971491233 / 3888000000000000)
          (120817019771 / 6480000000000) (4019881483 / 311040000000)
          (7888543953510181 / 121500000000000000) (140922892903417 / 2430000000000000)
          (831184047491 / 16200000000000) (8721708817 / 194400000000)
          (48158703132375463 / 486000000000000000) (1776766428998507 / 19440000000000000)
          (2720651091109 / 32400000000000) (119447933657 / 1555200000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 743441859911 / 9492187500000) (c01 := 248975250707 / 3037500000000)
      (c02 := 3460144883 / 40500000000) (c03 := 215616947 / 2430000000)
      (c10 := 937529734181 / 23730468750000) (c11 := 166884044911 / 3796875000000)
      (c12 := 2440269409 / 50625000000) (c13 := 158745181 / 3037500000)
      (c20 := 32909637169 / 47460937500000) (c21 := 90196105753 / 15187500000000)
      (c22 := 2221430857 / 202500000000) (c23 := 191876713 / 12150000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (457 / 625) * (rowD_line (89 / 160) x * rowJ_line (89 / 160) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (89 / 160) δ x + δ * rowN_line (54113 / 100000) (89 / 160) x) -
          (2 * (54113 / 100000) - 4 / 9) * x * rowJ_line (89 / 160) δ x) =
        bernstein23 u v
          (743441859911 / 9492187500000) (248975250707 / 3037500000000)
          (3460144883 / 40500000000) (215616947 / 2430000000)
          (937529734181 / 23730468750000) (166884044911 / 3796875000000)
          (2440269409 / 50625000000) (158745181 / 3037500000)
          (32909637169 / 47460937500000) (90196105753 / 15187500000000)
          (2221430857 / 202500000000) (191876713 / 12150000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B2_mem_box {δ x : ℝ} (hB : inBoxB2 δ x) :
    139 / 200 ≤ crossing_B2 x (balancedCutoff_B2 δ x) ∧
      crossing_B2 x (balancedCutoff_B2 δ x) ≤ 1447 / 2000 := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := 469 / 800) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (469 / 800) x := by linarith
  have hJ := rowJ_line_pos (g1 := 469 / 800) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (469 / 800) δ x := by linarith
  have hDJ : 0 < rowD_line (469 / 800) x * rowJ_line (469 / 800) δ x := mul_pos hD0 hJ0
  set u := (δ - 17 / 50) / (203 / 500 - 17 / 50)
  set v := (x - 49 / 100) / (1 / 2 - 49 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 203 / 500 - 17 / 50)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 49 / 100)).mpr (by linarith)
  have hcr : crossing_B2 x (balancedCutoff_B2 δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (469 / 800) δ x + δ * rowN_line (11257 / 20000) (469 / 800) x) -
        (2 * (11257 / 20000) - 4 / 9) * x * rowJ_line (469 / 800) δ x) /
        (rowD_line (469 / 800) x * rowJ_line (469 / 800) δ x) := by
    unfold crossing_B2 balancedCutoff_B2 crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 39052779524911 / 3240000000000000) (c01 := 658310153491 / 64800000000000)
      (c02 := 3581413789 / 432000000000) (c03 := 33419903 / 5184000000)
      (c10 := 4891910824720543 / 129600000000000000) (c11 := 184847096260291 / 5184000000000000)
      (c12 := 435395944949 / 12960000000000) (c13 := 13088734153 / 414720000000)
      (c20 := 4110855234222323 / 64800000000000000) (c21 := 1956971482971 / 32000000000000)
      (c22 := 190837369057 / 3240000000000) (c23 := 11751938033 / 207360000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (469 / 800) δ x + δ * rowN_line (11257 / 20000) (469 / 800) x) -
        (2 * (11257 / 20000) - 4 / 9) * x * rowJ_line (469 / 800) δ x) -
        (139 / 200) * (rowD_line (469 / 800) x * rowJ_line (469 / 800) δ x) =
        bernstein23 u v
          (39052779524911 / 3240000000000000) (658310153491 / 64800000000000)
          (3581413789 / 432000000000) (33419903 / 5184000000)
          (4891910824720543 / 129600000000000000) (184847096260291 / 5184000000000000)
          (435395944949 / 12960000000000) (13088734153 / 414720000000)
          (4110855234222323 / 64800000000000000) (1956971482971 / 32000000000000)
          (190837369057 / 3240000000000) (11751938033 / 207360000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 9145888219943681 / 162000000000000000) (c01 := 561614780418583 / 9720000000000000)
      (c02 := 11485387054091 / 194400000000000) (c03 := 5215277243 / 86400000000)
      (c10 := 183285323916433553 / 6480000000000000000) (c11 := 23180534837406983 / 777600000000000000)
      (c12 := 60872528043377 / 1944000000000000) (c13 := 226665026093 / 6912000000000)
      (c20 := 367559517559933 / 3240000000000000000) (c21 := 715943620663663 / 388800000000000000)
      (c22 := 1722796386461 / 486000000000000) (c23 := 6017978791 / 1152000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (1447 / 2000) * (rowD_line (469 / 800) x * rowJ_line (469 / 800) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (469 / 800) δ x + δ * rowN_line (11257 / 20000) (469 / 800) x) -
          (2 * (11257 / 20000) - 4 / 9) * x * rowJ_line (469 / 800) δ x) =
        bernstein23 u v
          (9145888219943681 / 162000000000000000) (561614780418583 / 9720000000000000)
          (11485387054091 / 194400000000000) (5215277243 / 86400000000)
          (183285323916433553 / 6480000000000000000) (23180534837406983 / 777600000000000000)
          (60872528043377 / 1944000000000000) (226665026093 / 6912000000000)
          (367559517559933 / 3240000000000000000) (715943620663663 / 388800000000000000)
          (1722796386461 / 486000000000000) (6017978791 / 1152000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B3_mem_box {δ x : ℝ} (hB : inBoxB3 δ x) :
    88 / 125 ≤ crossing_B3 x (balancedCutoff_B3 δ x) ∧
      crossing_B3 x (balancedCutoff_B3 δ x) ≤ 7147 / 10000 := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := 2453 / 4000) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (2453 / 4000) x := by linarith
  have hJ := rowJ_line_pos (g1 := 2453 / 4000) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (2453 / 4000) δ x := by linarith
  have hDJ : 0 < rowD_line (2453 / 4000) x * rowJ_line (2453 / 4000) δ x := mul_pos hD0 hJ0
  set u := (δ - 9 / 25) / (971 / 2500 - 9 / 25)
  set v := (x - 1999 / 4000) / (1 / 2 - 1999 / 4000)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 971 / 2500 - 9 / 25)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 1999 / 4000)).mpr (by linarith)
  have hcr : crossing_B3 x (balancedCutoff_B3 δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (2453 / 4000) δ x + δ * rowN_line (727687 / 1250000) (2453 / 4000) x) -
        (2 * (727687 / 1250000) - 4 / 9) * x * rowJ_line (2453 / 4000) δ x) /
        (rowD_line (2453 / 4000) x * rowJ_line (2453 / 4000) δ x) := by
    unfold crossing_B3 balancedCutoff_B3 crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 11585597226359876461 / 20250000000000000000000)
      (c01 := 128326268744133359 / 243000000000000000000)
      (c02 := 29407306759109 / 60750000000000000) (c03 := 1782267347 / 4050000000000)
      (c10 := 46823456168237283668309 / 4050000000000000000000000)
      (c11 := 31091079252840443897 / 2700000000000000000000)
      (c12 := 23224923847671691 / 2025000000000000000) (c13 := 4626314260309 / 405000000000000)
      (c20 := 45664896445601296022209 / 2025000000000000000000000)
      (c21 := 273403399838357327123 / 12150000000000000000000)
      (c22 := 68204406205059623 / 3037500000000000000) (c23 := 56014825839 / 2500000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (2453 / 4000) δ x + δ * rowN_line (727687 / 1250000) (2453 / 4000) x) -
        (2 * (727687 / 1250000) - 4 / 9) * x * rowJ_line (2453 / 4000) δ x) -
        (88 / 125) * (rowD_line (2453 / 4000) x * rowJ_line (2453 / 4000) δ x) =
        bernstein23 u v
          (11585597226359876461 / 20250000000000000000000)
          (128326268744133359 / 243000000000000000000)
          (29407306759109 / 60750000000000000) (1782267347 / 4050000000000)
          (46823456168237283668309 / 4050000000000000000000000)
          (31091079252840443897 / 2700000000000000000000)
          (23224923847671691 / 2025000000000000000) (4626314260309 / 405000000000000)
          (45664896445601296022209 / 2025000000000000000000000)
          (273403399838357327123 / 12150000000000000000000)
          (68204406205059623 / 3037500000000000000) (56014825839 / 2500000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
      (c00 := 44812193465224601063203 / 1944000000000000000000000)
      (c01 := 538650373848177914657 / 23328000000000000000000)
      (c02 := 134888519952808907 / 5832000000000000000) (c03 := 9007623992381 / 388800000000000)
      (c10 := 4535960735745604304288507 / 388800000000000000000000000)
      (c11 := 27311135215100351634479 / 2332800000000000000000000)
      (c12 := 6851617586721888479 / 583200000000000000000) (c13 := 458362830286907 / 38880000000000000)
      (c20 := 54741389223144197968207 / 194400000000000000000000000)
      (c21 := 378616522691455901629 / 1166400000000000000000000)
      (c22 := 107191589081443129 / 291600000000000000000) (c23 := 7981630667857 / 19440000000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (7147 / 10000) * (rowD_line (2453 / 4000) x * rowJ_line (2453 / 4000) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (2453 / 4000) δ x + δ * rowN_line (727687 / 1250000) (2453 / 4000) x) -
          (2 * (727687 / 1250000) - 4 / 9) * x * rowJ_line (2453 / 4000) δ x) =
        bernstein23 u v
          (44812193465224601063203 / 1944000000000000000000000)
          (538650373848177914657 / 23328000000000000000000)
          (134888519952808907 / 5832000000000000000) (9007623992381 / 388800000000000)
          (4535960735745604304288507 / 388800000000000000000000000)
          (27311135215100351634479 / 2332800000000000000000000)
          (6851617586721888479 / 583200000000000000000) (458362830286907 / 38880000000000000)
          (54741389223144197968207 / 194400000000000000000000000)
          (378616522691455901629 / 1166400000000000000000000)
          (107191589081443129 / 291600000000000000000) (7981630667857 / 19440000000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

/-- Inside `B₃`, `rowCount_B3 δ x ≤ rowCount_B2 δ x` everywhere. -/
theorem rowCount_B3_le_rowCount_B2 {δ x : ℝ} (hB : inBoxB3 δ x) :
    rowCount_B3 δ x ≤ rowCount_B2 δ x := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hJ2 := rowJ_line_pos (g1 := 469 / 800) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ3 := rowJ_line_pos (g1 := 2453 / 4000) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ20 : 0 < rowJ_line (469 / 800) δ x := by linarith
  have hJ30 : 0 < rowJ_line (2453 / 4000) δ x := by linarith
  set w := (1 / 2 - x) * 4000
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  let D : ℝ → ℝ := fun d =>
    rowN_line (11257 / 20000) (469 / 800) x * rowJ_line (2453 / 4000) d x -
      rowN_line (727687 / 1250000) (2453 / 4000) x * rowJ_line (469 / 800) d x
  have hD_lo : 0 ≤ D (9 / 25) := by
    have hp := bernstein4_nonneg hw0 hw1
      (15172367 / 30000000000) (151511628407 / 300000000000000)
      (605198480757469 / 1200000000000000000) (1208701162942007081 / 2400000000000000000000)
      (75437851981402608623 / 150000000000000000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : D (9 / 25) = bernstein4 w
        (15172367 / 30000000000) (151511628407 / 300000000000000)
        (605198480757469 / 1200000000000000000) (1208701162942007081 / 2400000000000000000000)
        (75437851981402608623 / 150000000000000000000000) := by
      dsimp [D, w]; unfold bernstein4 rowN_line rowJ_line rowD_line rowP_line; ring
    linarith
  have hD_hi : 0 ≤ D (971 / 2500) := by
    have hp := bernstein4_nonneg hw0 hw1
      (6744633 / 500000000000) (95931724127 / 7500000000000000)
      (241852989833931 / 20000000000000000000) (455780995894341769 / 40000000000000000000000)
      (160447842605102410187 / 15000000000000000000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : D (971 / 2500) = bernstein4 w
        (6744633 / 500000000000) (95931724127 / 7500000000000000)
        (241852989833931 / 20000000000000000000) (455780995894341769 / 40000000000000000000000)
        (160447842605102410187 / 15000000000000000000000000) := by
      dsimp [D, w]; unfold bernstein4 rowN_line rowJ_line rowD_line rowP_line; ring
    linarith
  set θd := (δ - 9 / 25) / (971 / 2500 - 9 / 25)
  have hθd0 : 0 ≤ θd := div_nonneg (by linarith) (by norm_num)
  have hθd1 : 0 ≤ 1 - θd := by
    have : θd ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 971 / 2500 - 9 / 25)).mpr (by linarith)
    linarith
  have haff : D δ = (1 - θd) * D (9 / 25) + θd * D (971 / 2500) := by
    dsimp [D, θd]; unfold rowJ_line; ring
  have hDδ : 0 ≤ D δ := by rw [haff]; positivity
  have hdiff : rowCount_B2 δ x - rowCount_B3 δ x =
      (5 / 6 - δ) * δ * D δ / (rowJ_line (469 / 800) δ x * rowJ_line (2453 / 4000) δ x) := by
    unfold rowCount_B2 rowCount_B3 rowCount_line
    dsimp [D]
    field_simp [hJ20.ne', hJ30.ne']
    ring
  have hnn : 0 ≤ (5 / 6 - δ) * δ * D δ /
      (rowJ_line (469 / 800) δ x * rowJ_line (2453 / 4000) δ x) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDδ) (mul_pos hJ20 hJ30).le
  linarith

/-- Strict lowering of `rowCountStage2` below `rowCountSub16799` on all three Stage-1 Farkas pinch
bins `{40/103, 127/327, 87/224}`. -/
theorem rowCountStage2_pinch_bins :
    rowCountStage2 (40 / 103) (1 / 2) = 1197972701 / 1797110525 ∧
    rowCountStage2 (127 / 327) (1 / 2) = 503064061789 / 754690453125 ∧
    rowCountStage2 (87 / 224) (1 / 2) = 13618408501 / 20430550000 ∧
    rowCountStage2 (40 / 103) (1 / 2) < rowCountSub16799 (40 / 103) (1 / 2) ∧
    rowCountStage2 (127 / 327) (1 / 2) < rowCountSub16799 (127 / 327) (1 / 2) ∧
    rowCountStage2 (87 / 224) (1 / 2) < rowCountSub16799 (87 / 224) (1 / 2) := by
  have hB40 : inBoxB3 (40 / 103) (1 / 2) := by unfold inBoxB3; norm_num
  have hB127 : inBoxB3 (127 / 327) (1 / 2) := by unfold inBoxB3; norm_num
  have hB87 : inBoxB3 (87 / 224) (1 / 2) := by unfold inBoxB3; norm_num
  have hv40 : rowCountStage2 (40 / 103) (1 / 2) = 1197972701 / 1797110525 := by
    rw [rowCountStage2, if_pos hB40]
    norm_num [rowCount_B3, rowCount_line, rowJ_line, rowD_line, rowP_line, rowN_line]
  have hv127 : rowCountStage2 (127 / 327) (1 / 2) = 503064061789 / 754690453125 := by
    rw [rowCountStage2, if_pos hB127]
    norm_num [rowCount_B3, rowCount_line, rowJ_line, rowD_line, rowP_line, rowN_line]
  have hv87 : rowCountStage2 (87 / 224) (1 / 2) = 13618408501 / 20430550000 := by
    rw [rowCountStage2, if_pos hB87]
    norm_num [rowCount_B3, rowCount_line, rowJ_line, rowD_line, rowP_line, rowN_line]
  refine ⟨hv40, hv127, hv87, ?_, ?_, ?_⟩
  · rw [hv40, rowCountSub16799_forty_103]; norm_num
  · rw [hv127, rowCountSub16799_binding_127_327]; norm_num
  · rw [hv87, rowCountSub16799_eightyseven_224]; norm_num

/-! ### Part 6: Sub-Farkas-Barrier Vertex `(3513/10000, 11561/24000, 20039/120000)` at `139987 / 160000` -/

theorem lowBoundary_stage2_vertex :
    lowBoundary (3513 / 10000) (11561 / 24000) (20039 / 120000) = 139987 / 160000 := by
  unfold lowBoundary
  rw [show (3513 : ℝ) / 10000 + 11561 / 24000 + 20039 / 120000 - 1 = 0 by ring, max_self]
  norm_num

theorem lowBoundaryGen_stage2_vertex :
    lowBoundaryGen (3513 / 10000) (11561 / 24000) (20039 / 120000) = 139987 / 160000 := by
  rw [lowBoundaryGen_eq_of_le (20039 / 120000) (by norm_num), lowBoundary_stage2_vertex]

/-- `139987 / 160000` lies strictly below the unconstrained `ℝ³` Stage-1 Farkas barrier
`14925581 / 17059187` and `139989 / 160000`. -/
theorem stage2_vertex_lt_farkas_barrier :
    (139987 / 160000 : ℝ) < 14925581 / 17059187 ∧
    (14925581 / 17059187 : ℝ) < 139989 / 160000 ∧
    (20011 / 160000 : ℝ) < 2133606 / 17059187 ∧
    (2133606 / 17059187 : ℝ) < 20013 / 160000 ∧
    1 - (139987 / 160000 : ℝ) = 20013 / 160000 := by
  norm_num

theorem tupleExponent_reflectedAllowance_stage2_vertex {d : ℝ} (hd : 0 ≤ d) :
    tupleExponent d (reflectedAllowance (99961 / 120000) (20039 / 120000) d) ≤ 0 :=
  tupleExponent_reflectedAllowance_nonpos hd (by norm_num)

def stage2MarginB2 (δ x : ℝ) : ℝ :=
  rowJ_line (469 / 800) δ x * (-(1 + δ) * (1 - 11561 / 24000) / 2 + 139987 / 160000 +
      (20039 / 120000) / 2 - (x * δ) * (20039 / 120000) -
      (1 - 3513 / 10000 + 20039 / 120000) * (1 - δ / 2 - 1 / 6) - 1 / 200000) -
    (1 - 3513 / 10000 + 20039 / 120000) * ((5 / 6 - δ) * δ * rowN_line (11257 / 20000) (469 / 800) x)

def stage2MarginB1 (δ x : ℝ) : ℝ :=
  rowJ_line (89 / 160) δ x * (-(1 + δ) * (1 - 11561 / 24000) / 2 + 139987 / 160000 +
      (20039 / 120000) / 2 - (x * δ) * (20039 / 120000) -
      (1 - 3513 / 10000 + 20039 / 120000) * (1 - δ / 2 - 1 / 6) - 1 / 200000) -
    (1 - 3513 / 10000 + 20039 / 120000) * ((5 / 6 - δ) * δ * rowN_line (54113 / 100000) (89 / 160) x)

def stage2MarginOut (δ x : ℝ) : ℝ :=
  rowJ δ x * (-(1 + δ) * (1 - 11561 / 24000) / 2 + 139987 / 160000 +
      (20039 / 120000) / 2 - (x * δ) * (20039 / 120000) -
      (1 - 3513 / 10000 + 20039 / 120000) * (1 - δ / 2 - 1 / 6) - 1 / 200000) -
    (1 - 3513 / 10000 + 20039 / 120000) * ((5 / 6 - δ) * δ * rowP x / 2)

private def s2_a2_B2 (y : ℝ) : ℝ :=
  8888161757 / 43200000000 + 229881917 / 360000000 * y +
    5193134123 / 10800000000 * y ^ 2 + 9398291 / 54000000 * y ^ 3
private def s2_a1_B2 (y : ℝ) : ℝ :=
  65755979 / 810000000 + 924301571 / 5760000000 * y + 242833349 / 25920000000 * y ^ 2
private def s2_rem_B2 (y : ℝ) : ℝ :=
  82876216189993 / 99532800000000000000 +
    1749277668595741889 / 1343692800000000000000 * y +
    1710166918848494437 / 179159040000000000000 * y ^ 2 +
    155047276416335783 / 8294400000000000000 * y ^ 3 +
    3862052085194859799 / 671846400000000000000 * y ^ 4

private def s2_a2_R0 (z : ℝ) : ℝ :=
  68197379681 / 270000000000 + 8947993 / 14062500 * z +
    12214877 / 27000000 * z ^ 2 + 20039 / 135000 * z ^ 3
private def s2_a1_R0 (z : ℝ) : ℝ :=
  60355250911 / 648000000000 + 4897147 / 33750000 * z + 709529 / 64800000 * z ^ 2
private def s2_rem_R0 (z : ℝ) : ℝ :=
  496212850613621293 / 139968000000000000000000 +
    1362002140486118909 / 524880000000000000000 * z +
    83997176302986031 / 6998400000000000000 * z ^ 2 +
    276851939910317 / 17496000000000000 * z ^ 3 +
    18648506192959 / 4199040000000000 * z ^ 4

private def s2_a2_B1bot (z : ℝ) : ℝ :=
  119713689781657 / 540000000000000 + 26920186663 / 42187500000 * z +
    25459067257 / 54000000000 * z ^ 2 + 1783471 / 10800000 * z ^ 3
private def s2_a1_B1bot (z : ℝ) : ℝ :=
  36852322045669 / 432000000000000 + 125713180079 / 810000000000 * z +
    1296464257 / 129600000000 * z ^ 2
private def s2_rem_B1bot (z : ℝ) : ℝ :=
  8639917792130751579896951 / 1679616000000000000000000000000 +
    3567893131066906367283913 / 2099520000000000000000000000 * z +
    293029377737252745089951 / 27993600000000000000000000 * z ^ 2 +
    3709616517291099169163 / 209952000000000000000000 * z ^ 3 +
    88621270305156187951 / 16796160000000000000000 * z ^ 4

private lemma stage2MarginB2_nonneg {δ x : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ stage2MarginB2 δ x := by
  set y := 1 / 2 - x with hy_def
  have hy0 : 0 ≤ y := by linarith
  have ha2 : 0 < s2_a2_B2 y := by unfold s2_a2_B2; positivity
  have hrem : 0 ≤ s2_rem_B2 y := by unfold s2_rem_B2; positivity
  have hid : s2_a2_B2 y * stage2MarginB2 δ x =
      (s2_a2_B2 y * δ - s2_a1_B2 y) ^ 2 + s2_rem_B2 y := by
    have hx_eq : x = 1 / 2 - y := by linarith
    rw [hx_eq]
    unfold stage2MarginB2 rowJ_line rowD_line rowP_line rowN_line s2_a2_B2 s2_a1_B2 s2_rem_B2
    ring
  have hprod : 0 ≤ s2_a2_B2 y * stage2MarginB2 δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private lemma stage2MarginOut_nonneg_R0 {δ x : ℝ} (hx : x ≤ 47 / 100) :
    0 ≤ stage2MarginOut δ x := by
  set z := 47 / 100 - x with hz_def
  have hz0 : 0 ≤ z := by linarith
  have ha2 : 0 < s2_a2_R0 z := by unfold s2_a2_R0; positivity
  have hrem : 0 ≤ s2_rem_R0 z := by unfold s2_rem_R0; positivity
  have hid : s2_a2_R0 z * stage2MarginOut δ x =
      (s2_a2_R0 z * δ - s2_a1_R0 z) ^ 2 + s2_rem_R0 z := by
    have hx_eq : x = 47 / 100 - z := by linarith
    rw [hx_eq]
    unfold stage2MarginOut rowJ rowD rowP s2_a2_R0 s2_a1_R0 s2_rem_R0
    ring
  have hprod : 0 ≤ s2_a2_R0 z * stage2MarginOut δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private lemma stage2MarginB1_nonneg_bot {δ x : ℝ} (hx : x ≤ 49 / 100) :
    0 ≤ stage2MarginB1 δ x := by
  set z := 49 / 100 - x with hz_def
  have hz0 : 0 ≤ z := by linarith
  have ha2 : 0 < s2_a2_B1bot z := by unfold s2_a2_B1bot; positivity
  have hrem : 0 ≤ s2_rem_B1bot z := by unfold s2_rem_B1bot; positivity
  have hid : s2_a2_B1bot z * stage2MarginB1 δ x =
      (s2_a2_B1bot z * δ - s2_a1_B1bot z) ^ 2 + s2_rem_B1bot z := by
    have hx_eq : x = 49 / 100 - z := by linarith
    rw [hx_eq]
    unfold stage2MarginB1 rowJ_line rowD_line rowP_line rowN_line s2_a2_B1bot s2_a1_B1bot s2_rem_B1bot
    ring
  have hprod : 0 ≤ s2_a2_B1bot z * stage2MarginB1 δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private lemma stage2MarginB1_nonneg_left {δ x : ℝ}
    (hδ0 : 33 / 100 ≤ δ) (hδ1 : δ ≤ 17 / 50) (hx0 : 49 / 100 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ stage2MarginB1 δ x := by
  set u := (δ - 33 / 100) / (17 / 50 - 33 / 100)
  set v := (x - 49 / 100) / (1 / 2 - 49 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 17 / 50 - 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 49 / 100)).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 33478935018472007 / 48600000000000000000)
    (c01 := 100624353542114957 / 145800000000000000000)
    (c02 := 101029338856639 / 145800000000000000) (c03 := 13553218537213 / 19440000000000000)
    (c10 := 27575038582246511 / 48600000000000000000)
    (c11 := 82643545497731861 / 145800000000000000000)
    (c12 := 331145948981713 / 583200000000000000) (c13 := 5543415971087 / 9720000000000000)
    (c20 := 2843570669256991 / 6075000000000000000)
    (c21 := 1060374922225277 / 2278125000000000000)
    (c22 := 4232131892491 / 9112500000000000) (c23 := 564943821247 / 1215000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage2MarginB1 δ x = bernstein23 u v
      (33478935018472007 / 48600000000000000000) (100624353542114957 / 145800000000000000000)
      (101029338856639 / 145800000000000000) (13553218537213 / 19440000000000000)
      (27575038582246511 / 48600000000000000000) (82643545497731861 / 145800000000000000000)
      (331145948981713 / 583200000000000000) (5543415971087 / 9720000000000000)
      (2843570669256991 / 6075000000000000000) (1060374922225277 / 2278125000000000000)
      (4232131892491 / 9112500000000000) (564943821247 / 1215000000000000) := by
    dsimp [u, v]; unfold stage2MarginB1 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

private lemma stage2MarginB1_nonneg_right {δ x : ℝ}
    (hδ0 : 203 / 500 ≤ δ) (hδ1 : δ ≤ 207 / 500) (hx0 : 49 / 100 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ stage2MarginB1 δ x := by
  set u := (δ - 203 / 500) / (207 / 500 - 203 / 500)
  set v := (x - 49 / 100) / (1 / 2 - 49 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 207 / 500 - 203 / 500)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 49 / 100)).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 149291842098526067 / 1215000000000000000000)
    (c01 := 305517711422880017 / 3645000000000000000000)
    (c02 := 42903811864471 / 911250000000000000) (c03 := 6142522143253 / 486000000000000000)
    (c10 := 194982240995322923 / 1215000000000000000000)
    (c11 := 432492701033700473 / 3645000000000000000000)
    (c12 := 288670361370721 / 3645000000000000000) (c13 := 20450470750657 / 486000000000000000)
    (c20 := 257911411220678387 / 1215000000000000000000)
    (c21 := 610687811749624337 / 3645000000000000000000)
    (c22 := 228226534806887 / 1822500000000000000) (c23 := 41456912043133 / 486000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage2MarginB1 δ x = bernstein23 u v
      (149291842098526067 / 1215000000000000000000) (305517711422880017 / 3645000000000000000000)
      (42903811864471 / 911250000000000000) (6142522143253 / 486000000000000000)
      (194982240995322923 / 1215000000000000000000) (432492701033700473 / 3645000000000000000000)
      (288670361370721 / 3645000000000000000) (20450470750657 / 486000000000000000)
      (257911411220678387 / 1215000000000000000000) (610687811749624337 / 3645000000000000000000)
      (228226534806887 / 1822500000000000000) (41456912043133 / 486000000000000000) := by
    dsimp [u, v]; unfold stage2MarginB1 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

private lemma stage2MarginOut_nonneg_left {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 33 / 100) (hx0 : 47 / 100 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ stage2MarginOut δ x := by
  set u := δ / (33 / 100)
  set v := (x - 47 / 100) / (1 / 2 - 47 / 100)
  have hu0 : 0 ≤ u := div_nonneg hδ0 (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 33 / 100)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 47 / 100)).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 267183649 / 7776000000) (c01 := 22066193 / 648000000)
    (c02 := 262404983 / 7776000000) (c03 := 5200313 / 155520000)
    (c10 := 704421384811 / 194400000000000) (c11 := 245924343329 / 64800000000000)
    (c12 := 15418278901 / 3888000000000) (c13 := 80384413 / 19440000000)
    (c20 := 9558961331231 / 24300000000000000) (c21 := 113670354757 / 324000000000000)
    (c22 := 3119225353 / 9720000000000) (c23 := 23573491 / 77760000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage2MarginOut δ x = bernstein23 u v
      (267183649 / 7776000000) (22066193 / 648000000)
      (262404983 / 7776000000) (5200313 / 155520000)
      (704421384811 / 194400000000000) (245924343329 / 64800000000000)
      (15418278901 / 3888000000000) (80384413 / 19440000000)
      (9558961331231 / 24300000000000000) (113670354757 / 324000000000000)
      (3119225353 / 9720000000000) (23573491 / 77760000000) := by
    dsimp [u, v]; unfold stage2MarginOut bernstein23 rowJ rowD rowP; ring
  linarith

private lemma stage2MarginOut_nonneg_right {δ x : ℝ}
    (hδ0 : 207 / 500 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 47 / 100 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ stage2MarginOut δ x := by
  set u := (δ - 207 / 500) / (5 / 6 - 207 / 500)
  set v := (x - 47 / 100) / (1 / 2 - 47 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 6 - 207 / 500)).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2 - 47 / 100)).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1
    (c00 := 322664756021771 / 607500000000000000) (c01 := 2711093524297 / 8100000000000000)
    (c02 := 38591451643 / 243000000000000) (c03 := 5399347 / 1944000000000)
    (c10 := 191645453123 / 36000000000000) (c11 := 4501198317673 / 972000000000000)
    (c12 := 77389988929 / 19440000000000) (c13 := 218532443 / 64800000000)
    (c20 := 353355187 / 6480000000) (c21 := 10152041069 / 194400000000)
    (c22 := 194413691 / 3888000000) (c23 := 206801 / 4320000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage2MarginOut δ x = bernstein23 u v
      (322664756021771 / 607500000000000000) (2711093524297 / 8100000000000000)
      (38591451643 / 243000000000000) (5399347 / 1944000000000)
      (191645453123 / 36000000000000) (4501198317673 / 972000000000000)
      (77389988929 / 19440000000000) (218532443 / 64800000000)
      (353355187 / 6480000000) (10152041069 / 194400000000)
      (194413691 / 3888000000) (206801 / 4320000) := by
    dsimp [u, v]; unfold stage2MarginOut bernstein23 rowJ rowD rowP; ring
  linarith

/-- **Sub-Farkas-barrier Stage-2 endpoint certificate (`≤ -1 / 200000` at `139987 / 160000`).** -/
theorem endpoint_certificate_stage2_vertex {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
      δ (x * δ) (rowCountStage2 δ x) ≤ -(1 / 200000) := by
  have hb2_bound : inBoxB2 δ x →
      endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCount_B2 δ x) ≤ -(1 / 200000) := by
    intro _
    have hJ := rowJ_line_pos (g1 := 469 / 800) (by norm_num) (by norm_num) hδ0 hδ1 hx0 hx1
    have hJ0 : 0 < rowJ_line (469 / 800) δ x := by linarith
    have hM := stage2MarginB2_nonneg (δ := δ) hx1
    have hid : endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCount_B2 δ x) + 1 / 200000 =
        -(stage2MarginB2 δ x / rowJ_line (469 / 800) δ x) := by
      unfold endpointExponent rowCount_B2 rowCount_line stage2MarginB2
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage2MarginB2 δ x / rowJ_line (469 / 800) δ x := div_nonneg hM hJ0.le
    linarith
  unfold rowCountStage2
  split_ifs with hB3 hB2 hB1
  · have hle := rowCount_B3_le_rowCount_B2 hB3
    have hmon : endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCount_B3 δ x) ≤
        endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
          δ (x * δ) (rowCount_B2 δ x) := by
      unfold endpointExponent; linarith
    exact hmon.trans (hb2_bound (inBoxB3_imp_inBoxB2 hB3))
  · exact hb2_bound hB2
  · rcases hB1 with ⟨hd33, hd207, hx47, _⟩
    have hJ := rowJ_line_pos (g1 := 89 / 160) (by norm_num) (by norm_num) hδ0 hδ1 hx0 hx1
    have hJ0 : 0 < rowJ_line (89 / 160) δ x := by linarith
    have hM : 0 ≤ stage2MarginB1 δ x := by
      rcases le_or_gt x (49 / 100) with hx49 | hx49
      · exact stage2MarginB1_nonneg_bot hx49
      · rcases le_or_gt δ (17 / 50) with hd17 | hd17
        · exact stage2MarginB1_nonneg_left hd33 hd17 hx49.le hx1
        · have hd203 : 203 / 500 ≤ δ := by
            by_contra hlt; exact hB2 ⟨hd17.le, le_of_not_ge hlt, hx49.le, hx1⟩
          exact stage2MarginB1_nonneg_right hd203 hd207 hx49.le hx1
    have hid : endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCount_B1 δ x) + 1 / 200000 =
        -(stage2MarginB1 δ x / rowJ_line (89 / 160) δ x) := by
      unfold endpointExponent rowCount_B1 rowCount_line stage2MarginB1
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage2MarginB1 δ x / rowJ_line (89 / 160) δ x := div_nonneg hM hJ0.le
    linarith
  · have hJ := rowJ_pos hδ0 hδ1 hx1
    have hJ0 : 0 < rowJ δ x := by linarith
    have hM : 0 ≤ stage2MarginOut δ x := by
      rcases le_or_gt x (47 / 100) with hx47 | hx47
      · exact stage2MarginOut_nonneg_R0 hx47
      · rcases le_or_gt δ (33 / 100) with hd33 | hd33
        · exact stage2MarginOut_nonneg_left hδ0 hd33 hx47.le hx1
        · have hd207 : 207 / 500 ≤ δ := by
            by_contra hlt; exact hB1 ⟨hd33.le, le_of_not_ge hlt, hx47.le, hx1⟩
          exact stage2MarginOut_nonneg_right hd207 hδ1 hx47.le hx1
    have hid : endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCount δ x) + 1 / 200000 = -(stage2MarginOut δ x / rowJ δ x) := by
      unfold endpointExponent rowCount stage2MarginOut
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage2MarginOut δ x / rowJ δ x := div_nonneg hM hJ0.le
    linarith

theorem rowCountStage2_slope_bounds {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ rowCountStage2 δ x + δ / 2 - 17 / 50 ∧
      rowCountStage2 δ x + δ / 2 - 17 / 50 ≤ 3 := by
  have hline_bd : ∀ {g0 g1 : ℝ}, 1 / 2 ≤ g0 → g0 ≤ 3 / 5 → 1 / 2 ≤ g1 → g1 ≤ 13 / 20 → g0 ≤ g1 →
      0 ≤ rowCount_line g0 g1 δ x + δ / 2 - 17 / 50 ∧
        rowCount_line g0 g1 δ x + δ / 2 - 17 / 50 ≤ 3 := by
    intro g0 g1 hg0 hg0' hg1 hg1' hge
    have hJ := rowJ_line_pos hg1 hg1' hδ0 hδ1 hx0 hx1
    have hN := rowN_line_bounds hg0 hg0' hg1 hg1' hge hx0 hx1
    unfold rowCount_line
    have hq0 : 0 ≤ (5 / 6 - δ) * δ * rowN_line g0 g1 x / rowJ_line g1 δ x :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ0) (by linarith [hN.1])) (by linarith)
    have hq_hi : (5 / 6 - δ) * δ * rowN_line g0 g1 x / rowJ_line g1 δ x ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hdd : (5 / 6 - δ) * δ ≤ (5 / 6) * (5 / 6) :=
        mul_le_mul (by linarith) hδ1 hδ0 (by norm_num)
      have hddN : (5 / 6 - δ) * δ * rowN_line g0 g1 x ≤ (5 / 6) * (5 / 6) * 1 :=
        mul_le_mul hdd hN.2 (by linarith [hN.1]) (by norm_num)
      linarith
    exact ⟨by linarith, by linarith⟩
  unfold rowCountStage2
  split_ifs
  · exact hline_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact hline_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact hline_bd (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hJ := rowJ_pos hδ0 hδ1 hx1
    have hP0 : 0 ≤ rowP x := by unfold rowP; exact mul_nonneg (by linarith) (by linarith)
    have hP2 : rowP x ≤ 2 := by unfold rowP; nlinarith
    unfold rowCount
    have hq0 : 0 ≤ (5 / 6 - δ) * δ * rowP x / (2 * rowJ δ x) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ0) hP0) (by linarith)
    have hq_hi : (5 / 6 - δ) * δ * rowP x / (2 * rowJ δ x) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hdd : (5 / 6 - δ) * δ ≤ (5 / 6) * (5 / 6) :=
        mul_le_mul (by linarith) hδ1 hδ0 (by norm_num)
      have hddP : (5 / 6 - δ) * δ * rowP x ≤ (5 / 6) * (5 / 6) * 2 :=
        mul_le_mul hdd hP2 hP0 (by norm_num)
      linarith
    exact ⟨by linarith, by linarith⟩

/-- Balanced-bin row-exponent certificate across `d ≤ 97883 / 120000 + ζ`
(`97883 / 120000 = 1 - 3513 / 10000 + 20039 / 120000`). -/
theorem rowExponent_balanced_stage2_vertex {δ x d ζ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 5 / 6)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (_hζ : 0 ≤ ζ) (hd : d ≤ 97883 / 120000 + ζ) :
    rowExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000) (17 / 50)
      δ (x * δ) (rowCountStage2 δ x) d ≤ -(1 / 200000) + 3 * ζ := by
  have htop := endpoint_certificate_stage2_vertex hδ0 hδ hx0 hx
  have hsl := rowCountStage2_slope_bounds hδ0 hδ hx0 hx
  have hrel : rowExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000) (17 / 50)
      δ (x * δ) (rowCountStage2 δ x) d =
      endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ (x * δ) (rowCountStage2 δ x) +
      (d - 97883 / 120000) * (rowCountStage2 δ x + δ / 2 - 17 / 50) := by
    unfold rowExponent endpointExponent; ring
  rw [hrel]
  rcases le_total d (97883 / 120000) with hd0 | hd0
  · have hnonpos : (d - 97883 / 120000) * (rowCountStage2 δ x + δ / 2 - 17 / 50) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hsl.1])
    linarith
  · have hbd : (d - 97883 / 120000) * (rowCountStage2 δ x + δ / 2 - 17 / 50) ≤ 3 * ζ := by
      nlinarith [hsl.1, hsl.2]
    linarith

theorem endpoint_high_delta_stage2_vertex {δ q : ℝ} (hδ0 : 5 / 6 ≤ δ) (_hδ1 : δ ≤ 1)
    (hq : q ≤ δ / 2) :
    endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
      δ q (1 - δ) ≤ -(7 / 100) := by
  unfold endpointExponent; linarith

theorem rowExponent_high_delta_stage2_vertex {δ q d ζ : ℝ} (hδ0 : 5 / 6 ≤ δ) (hδ1 : δ ≤ 1)
    (hq : q ≤ δ / 2) (_hζ : 0 ≤ ζ) (hd : d ≤ 97883 / 120000 + ζ) :
    rowExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000) (17 / 50)
      δ q (1 - δ) d ≤ -(7 / 100) + ζ := by
  have htop := endpoint_high_delta_stage2_vertex hδ0 hδ1 hq
  have hrel : rowExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000) (17 / 50)
      δ q (1 - δ) d =
      endpointExponent (3513 / 10000) (11561 / 24000) (20039 / 120000) (139987 / 160000)
        δ q (1 - δ) +
      (d - 97883 / 120000) * (33 / 50 - δ / 2) := by
    unfold rowExponent endpointExponent; ring
  rw [hrel]
  rcases le_total d (97883 / 120000) with hd0 | hd0
  · have hnonpos : (d - 97883 / 120000) * (33 / 50 - δ / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · have hbd : (d - 97883 / 120000) * (33 / 50 - δ / 2) ≤ ζ := by nlinarith
    linarith

/-- Unconstrained `ℝ³` Stage-3 two-bin Farkas identity at `δ₁ = 106 / 273`, `δ₂ = 73 / 188`,
placing the new unconstrained `ℝ³` Farkas barrier at `561033928895242 / 641243591037825`
(within `3.3 × 10⁻⁶` of `139987 / 160000`). -/
theorem stage3_farkas_two_bin_identity (lx ly ℓ σ₀ : ℝ) :
    (347286065215967 / 427495727358550 : ℝ) * (5 / 6 + (lx + ly) / 12 - ℓ / 6) +
      (80209662142583 / 1282487182075650 : ℝ) * (lx + ly + ℓ - 1) +
      (40254917464853 / 427495727358550 : ℝ) *
        (endpointExponent lx ly ℓ σ₀ (106 / 273) (53 / 273)
          (rowCountStage2 (106 / 273) (1 / 2)) + σ₀) +
      (3995474467773 / 42749572735855 : ℝ) *
        (endpointExponent lx ly ℓ σ₀ (73 / 188) (73 / 376)
          (rowCountStage2 (73 / 188) (1 / 2)) + σ₀) =
      561033928895242 / 641243591037825 := by
  have hB1 : inBoxB3 (106 / 273) (1 / 2) := by unfold inBoxB3; norm_num
  have hB2 : inBoxB3 (73 / 188) (1 / 2) := by unfold inBoxB3; norm_num
  have hv1 : rowCountStage2 (106 / 273) (1 / 2) = rowCount_B3 (106 / 273) (1 / 2) := by
    rw [rowCountStage2, if_pos hB1]
  have hv2 : rowCountStage2 (73 / 188) (1 / 2) = rowCount_B3 (73 / 188) (1 / 2) := by
    rw [rowCountStage2, if_pos hB2]
  rw [hv1, hv2]
  have hc1 : rowCount_B3 (106 / 273) (1 / 2) =
      rowCount_line (727687 / 1250000) (2453 / 4000) (106 / 273) (1 / 2) := rfl
  have hc2 : rowCount_B3 (73 / 188) (1 / 2) =
      rowCount_line (727687 / 1250000) (2453 / 4000) (73 / 188) (1 / 2) := rfl
  unfold rowCount_B3 rowCount_line rowJ_line rowD_line rowP_line rowN_line endpointExponent
  norm_num
  ring

end

end GaloisForLFunctions.FamilyContinuationTheory.Budget
