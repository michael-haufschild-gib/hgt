import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage2BudgetCertificates

/-!
# Three-Stage Lever-Arm Complete-Factor Certificates and Sub-Farkas-Barrier Vertex `69993 / 80000`

Re-pivoting the three-stage hit-shift-invariant complete-factor dual-row envelope across
`d_lo ∈ {8/25, 2/5, 1/2}` to unlock the Stage-3 lever arm at the `R(δ_⋆) = 2/3` Farkas pinch:

* **Stage 3A (`stageSpec3A`):** `g_A(r) = 8498/15625 - (14/25) r` on `[17/25, 457/625]`,
  `d ∈ [8/25, 5/6]`, `ν ∈ [4/9, 3/4]`, `(c_w, c_z) = (6/25, 1/4)`.
* **Stage 3B (`stageSpec3B`):** `g_B(r) = 2252051/4000000 - (9383/16000) r` on `[173/250, 181/250]`,
  `d ∈ [2/5, 5/6]`, `ν ∈ [21/50, 3/4]`, `(c_w, c_z) = (9/40, 47/400)`.
* **Stage 3C (`stageSpec3C`):** `g_C(r) = 11493211/20000000 - (48211/80000) r` on `[88/125, 719/1000]`,
  `d ∈ [1/2, 5/6]`, `ν ∈ [51/125, 3/4]`, `(c_w, c_z) = (9/40, 9/125)`.

Evaluating `rowCountStage3` at the Gram-admissible edge vertex
`(lx, ly, ℓ) = (869/2500, 29123/60000, 10021/60000)` (`M₀ = 49979/60000 > 4/5`,
`1 + 3ℓ = 30021/20000 ≤ 49979/30000 = 2 M₀`, Gram gap `2 lx - ly - ℓ = 1369/30000 > 0`) establishes
`lowBoundary = 69993 / 80000 = 139986 / 160000 < 561033928895242 / 641243591037825 < 139987 / 160000`
with `endpointExponent ≤ -1 / 600000` across all `[0, 5/6] × [0, 1/2]`.
-/

namespace GaloisForLFunctions.FamilyContinuationTheory.Budget

open scoped BigOperators Classical

noncomputable section

/-! ### Part 1: Three-Stage Lever-Arm Specifications and `StageStepValid` Certificates -/

/-- Stage-3A complete-factor parameters (`ν₁ = 4/9`, `[17/25, 457/625]`, `d ∈ [8/25, 5/6]`, `c_w = 6/25`). -/
def stageSpec3A : StageStepSpec where
  is_higher := false
  g0_prev := 1 / 2
  g1_prev := 1 / 2
  r_prev_lo := 457 / 625
  d_prev_lo := 8 / 25
  r_lo := 17 / 25
  r_top := 457 / 625
  d_lo := 8 / 25
  nu_lo := 4 / 9
  cw := 6 / 25
  cz := 1 / 4
  envPrev := fun r => (1 - r) / 2

/-- Stage-3B complete-factor parameters (`ν₂ = 21/50`, `[173/250, 181/250]`, `d ∈ [2/5, 5/6]`). -/
def stageSpec3B : StageStepSpec where
  is_higher := true
  g0_prev := 8498 / 15625
  g1_prev := 14 / 25
  r_prev_lo := 17 / 25
  d_prev_lo := 8 / 25
  r_lo := 173 / 250
  r_top := 181 / 250
  d_lo := 2 / 5
  nu_lo := 21 / 50
  cw := 9 / 40
  cz := 47 / 400
  envPrev := stageSpec3A.envNext

/-- Stage-3C complete-factor parameters (`ν₃ = 51/125`, `[88/125, 719/1000]`, `d ∈ [1/2, 5/6]`). -/
def stageSpec3C : StageStepSpec where
  is_higher := true
  g0_prev := 2252051 / 4000000
  g1_prev := 9383 / 16000
  r_prev_lo := 173 / 250
  d_prev_lo := 2 / 5
  r_lo := 88 / 125
  r_top := 719 / 1000
  d_lo := 1 / 2
  nu_lo := 51 / 125
  cw := 9 / 40
  cz := 9 / 125
  envPrev := stageSpec3B.envNext

@[simp] theorem stageSpec3A_g0 : stageSpec3A.g0 = 8498 / 15625 := by
  unfold StageStepSpec.g0 stageSpec3A; norm_num
@[simp] theorem stageSpec3A_g1 : stageSpec3A.g1 = 14 / 25 := by
  unfold StageStepSpec.g1 stageSpec3A; norm_num
@[simp] theorem stageSpec3B_g0 : stageSpec3B.g0 = 2252051 / 4000000 := by
  unfold StageStepSpec.g0 stageSpec3B; norm_num
@[simp] theorem stageSpec3B_g1 : stageSpec3B.g1 = 9383 / 16000 := by
  unfold StageStepSpec.g1 stageSpec3B; norm_num
@[simp] theorem stageSpec3C_g0 : stageSpec3C.g0 = 11493211 / 20000000 := by
  unfold StageStepSpec.g0 stageSpec3C; norm_num
@[simp] theorem stageSpec3C_g1 : stageSpec3C.g1 = 48211 / 80000 := by
  unfold StageStepSpec.g1 stageSpec3C; norm_num

private lemma s3A_lv0_0 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (17 / 25) + 2 * x * ν * (4 / 25))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (19249 / 81000)) (c01 := (559627 / 4374000)) (c02 := (17122 / 273375)) (c03 := (40327 / 1458000)) (c10 := (1649 / 4000)) (c11 := (451183 / 1944000)) (c12 := (179981 / 1458000)) (c13 := (121709 / 1944000)) (c20 := (4283 / 6000)) (c21 := (406547 / 972000)) (c22 := (14437 / 60750)) (c23 := (42767 / 324000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (17 / 25) + 2 * x * ν * (4 / 25))) * (2 * rowJ ν x) =
      bernstein23 u v (19249 / 81000) (559627 / 4374000) (17122 / 273375) (40327 / 1458000) (1649 / 4000) (451183 / 1944000) (179981 / 1458000) (121709 / 1944000) (4283 / 6000) (406547 / 972000) (14437 / 60750) (42767 / 324000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_lv1_0 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2933 / 3125) - 1 / 3000 - ((14473 / 15625) * rowCount ν x + ν * (17 / 25) + 2 * x * ν * (2356 / 15625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1811693 / 10125000)) (c01 := (45102431 / 546750000)) (c02 := (186418 / 6834375)) (c03 := (8939 / 182250000)) (c10 := (468359 / 1500000)) (c11 := (7570519 / 48600000)) (c12 := (11891881 / 182250000)) (c13 := (4455673 / 243000000)) (c20 := (429391 / 750000)) (c21 := (38407303 / 121500000)) (c22 := (1251971 / 7593750)) (c23 := (3284659 / 40500000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2933 / 3125) - 1 / 3000 - ((14473 / 15625) * rowCount ν x + ν * (17 / 25) + 2 * x * ν * (2356 / 15625))) * (2 * rowJ ν x) =
      bernstein23 u v (1811693 / 10125000) (45102431 / 546750000) (186418 / 6834375) (8939 / 182250000) (468359 / 1500000) (7570519 / 48600000) (11891881 / 182250000) (4455673 / 243000000) (429391 / 750000) (38407303 / 121500000) (1251971 / 7593750) (3284659 / 40500000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_inv_00 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (479147 / 750000)) (c01 := (5626177 / 15187500)) (c02 := (16880861 / 87480000)) (c03 := (58621801 / 729000000)) (c10 := (2806807 / 3000000)) (c11 := (70870999 / 121500000)) (c12 := (121774333 / 349920000)) (c13 := (567946781 / 2916000000)) (c20 := (616171 / 500000)) (c21 := (16122097 / 20250000)) (c22 := (9779179 / 19440000)) (c23 := (50078131 / 162000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (479147 / 750000) (5626177 / 15187500) (16880861 / 87480000) (58621801 / 729000000) (2806807 / 3000000) (70870999 / 121500000) (121774333 / 349920000) (567946781 / 2916000000) (616171 / 500000) (16122097 / 20250000) (9779179 / 19440000) (50078131 / 162000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_pl_00 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (8364763 / 6750000)) (c01 := (31021517 / 34171875)) (c02 := (32432137 / 48600000)) (c03 := (119500787 / 243000000)) (c10 := (35102903 / 27000000)) (c11 := (994598441 / 1093500000)) (c12 := (370921211 / 583200000)) (c13 := (144025349 / 324000000)) (c20 := (6124459 / 4500000)) (c21 := (166084723 / 182250000)) (c22 := (176328389 / 291600000)) (c23 := (193074473 / 486000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (8364763 / 6750000) (31021517 / 34171875) (32432137 / 48600000) (119500787 / 243000000) (35102903 / 27000000) (994598441 / 1093500000) (370921211 / 583200000) (144025349 / 324000000) (6124459 / 4500000) (166084723 / 182250000) (176328389 / 291600000) (193074473 / 486000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_inv_01 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (149049 / 250000)) (c01 := (1742809 / 5062500)) (c02 := (15562541 / 87480000)) (c03 := (17641267 / 243000000)) (c10 := (878269 / 1000000)) (c11 := (22146833 / 40500000)) (c12 := (113937613 / 349920000)) (c13 := (19618103 / 108000000)) (c20 := (580171 / 500000)) (c21 := (15175597 / 20250000)) (c22 := (27604177 / 58320000)) (c23 := (141280393 / 486000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (149049 / 250000) (1742809 / 5062500) (15562541 / 87480000) (17641267 / 243000000) (878269 / 1000000) (22146833 / 40500000) (113937613 / 349920000) (19618103 / 108000000) (580171 / 500000) (15175597 / 20250000) (27604177 / 58320000) (141280393 / 486000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_pl_01 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (7866763 / 6750000)) (c01 := (29175017 / 34171875)) (c02 := (91515211 / 145800000)) (c03 := (337264361 / 729000000)) (c10 := (33044903 / 27000000)) (c11 := (936236441 / 1093500000)) (c12 := (116385337 / 194400000)) (c13 := (1220230141 / 2916000000)) (c20 := (5770459 / 4500000)) (c21 := (156478723 / 182250000)) (c22 := (166125589 / 291600000)) (c23 := (60633491 / 162000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (7866763 / 6750000) (29175017 / 34171875) (91515211 / 145800000) (337264361 / 729000000) (33044903 / 27000000) (936236441 / 1093500000) (116385337 / 194400000) (1220230141 / 2916000000) (5770459 / 4500000) (156478723 / 182250000) (166125589 / 291600000) (60633491 / 162000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_lv0_1 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (58357 / 405000)) (c01 := (1428023 / 21870000)) (c02 := (9902 / 455625)) (c03 := (11683 / 7290000)) (c10 := (52829 / 180000)) (c11 := (4515713 / 29160000)) (c12 := (541969 / 7290000)) (c13 := (311393 / 9720000)) (c20 := (17383 / 30000)) (c21 := (1632991 / 4860000)) (c22 := (57227 / 303750)) (c23 := (166891 / 1620000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x) =
      bernstein23 u v (58357 / 405000) (1428023 / 21870000) (9902 / 455625) (11683 / 7290000) (52829 / 180000) (4515713 / 29160000) (541969 / 7290000) (311393 / 9720000) (17383 / 30000) (1632991 / 4860000) (57227 / 303750) (166891 / 1620000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_lv1_1 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (1 * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (58357 / 405000)) (c01 := (1428023 / 21870000)) (c02 := (9902 / 455625)) (c03 := (11683 / 7290000)) (c10 := (52829 / 180000)) (c11 := (4515713 / 29160000)) (c12 := (541969 / 7290000)) (c13 := (311393 / 9720000)) (c20 := (17383 / 30000)) (c21 := (1632991 / 4860000)) (c22 := (57227 / 303750)) (c23 := (166891 / 1620000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (1 * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x) =
      bernstein23 u v (58357 / 405000) (1428023 / 21870000) (9902 / 455625) (11683 / 7290000) (52829 / 180000) (4515713 / 29160000) (541969 / 7290000) (311393 / 9720000) (17383 / 30000) (1632991 / 4860000) (57227 / 303750) (166891 / 1620000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_inv_10 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((84 / 625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (4897 / 10000)) (c01 := (5707 / 22500)) (c02 := (8945117 / 87480000)) (c03 := (33929 / 3240000)) (c10 := (32997 / 40000)) (c11 := (808741 / 1620000)) (c12 := (99535357 / 349920000)) (c13 := (5713207 / 38880000)) (c20 := (23203 / 20000)) (c21 := (603289 / 810000)) (c22 := (27215041 / 58320000)) (c23 := (5509633 / 19440000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((84 / 625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (4897 / 10000) (5707 / 22500) (8945117 / 87480000) (33929 / 3240000) (32997 / 40000) (808741 / 1620000) (99535357 / 349920000) (5713207 / 38880000) (23203 / 20000) (603289 / 810000) (27215041 / 58320000) (5509633 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_pl_10 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((84 / 625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (307219 / 270000)) (c01 := (1139669 / 1366875)) (c02 := (17915039 / 29160000)) (c03 := (13255361 / 29160000)) (c10 := (1315919 / 1080000)) (c11 := (37242257 / 43740000)) (c12 := (23148373 / 38880000)) (c13 := (48589621 / 116640000)) (c20 := (233827 / 180000)) (c21 := (6335851 / 7290000)) (c22 := (33615041 / 58320000)) (c23 := (272579 / 720000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((84 / 625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (307219 / 270000) (1139669 / 1366875) (17915039 / 29160000) (13255361 / 29160000) (1315919 / 1080000) (37242257 / 43740000) (23148373 / 38880000) (48589621 / 116640000) (233827 / 180000) (6335851 / 7290000) (33615041 / 58320000) (272579 / 720000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_inv_11 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (13411 / 30000)) (c01 := (138179 / 607500)) (c02 := (7626797 / 87480000)) (c03 := (77441 / 29160000)) (c10 := (92111 / 120000)) (c11 := (2249003 / 4860000)) (c12 := (91698637 / 349920000)) (c13 := (15609301 / 116640000)) (c20 := (21763 / 20000)) (c21 := (565429 / 810000)) (c22 := (25481681 / 58320000)) (c23 := (5151473 / 19440000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (13411 / 30000) (138179 / 607500) (7626797 / 87480000) (77441 / 29160000) (92111 / 120000) (2249003 / 4860000) (91698637 / 349920000) (15609301 / 116640000) (21763 / 20000) (565429 / 810000) (25481681 / 58320000) (5151473 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_ss_pl_11 {ν x : ℝ} (hν0 : (4 / 9) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (4 / 9)) / (11 / 36) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (11 / 36))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (287299 / 270000)) (c01 := (1065809 / 1366875)) (c02 := (16758799 / 29160000)) (c03 := (12405841 / 29160000)) (c10 := (1233599 / 1080000)) (c11 := (34907777 / 43740000)) (c12 := (65092079 / 116640000)) (c13 := (45549701 / 116640000)) (c20 := (219667 / 180000)) (c21 := (5951611 / 7290000)) (c22 := (10524827 / 19440000)) (c23 := (6912673 / 19440000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (287299 / 270000) (1065809 / 1366875) (16758799 / 29160000) (12405841 / 29160000) (1233599 / 1080000) (34907777 / 43740000) (65092079 / 116640000) (45549701 / 116640000) (219667 / 180000) (5951611 / 7290000) (10524827 / 19440000) (6912673 / 19440000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3A_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec3A.r_lo ≤ r) (hr1 : r ≤ stageSpec3A.r_top)
    (hν0 : stageSpec3A.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec3A] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3A_lv0_0 hν0 hν1 hx0 hx1
  have h1 := s3A_lv0_1 hν0 hν1 hx0 hx1
  set a := (r - (17 / 25)) / (32 / 625) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (32 / 625))).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.prevLine r)) * (2 * rowJ ν x) =
      (1 - a) * ((1 - 1 / 3000 - (rowCount ν x + ν * (17 / 25) + 2 * x * ν * (4 / 25))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x)) := by
    rw [ha_def]; unfold StageStepSpec.prevLine stageSpec3A; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3A_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec3A.r_lo ≤ r) (hr1 : r ≤ stageSpec3A.r_top)
    (hν0 : stageSpec3A.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec3A.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.remWidth r ≤
      stageSpec3A.dualScale r + stageSpec3A.width r - 1 / 3000 := by
  dsimp only [stageSpec3A] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3A_lv1_0 hν0 hν1 hx0 hx1
  have h1 := s3A_lv1_1 hν0 hν1 hx0 hx1
  set a := (r - (17 / 25)) / (32 / 625) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (32 / 625))).mpr (by linarith)
    linarith
  have haff : (stageSpec3A.dualScale r + stageSpec3A.width r - 1 / 3000 -
        (stageSpec3A.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.remWidth r)) * (2 * rowJ ν x) =
      (1 - a) * (((2933 / 3125) - 1 / 3000 - ((14473 / 15625) * rowCount ν x + ν * (17 / 25) + 2 * x * ν * (2356 / 15625))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (1 * rowCount ν x + ν * (457 / 625) + 2 * x * ν * (84 / 625))) * (2 * rowJ ν x)) := by
    rw [ha_def]
    unfold StageStepSpec.dualScale StageStepSpec.remWidth StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
    ring
  have hprod : 0 ≤ (stageSpec3A.dualScale r + stageSpec3A.width r - 1 / 3000 -
      (stageSpec3A.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3A.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3A_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec3A.r_lo ≤ r) (hr1 : r ≤ stageSpec3A.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3A.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3A.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤
      stageSpec3A.remWidth r - stageSpec3A.jCap r - ell := by
  dsimp only [stageSpec3A] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3A_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s3A_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s3A_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s3A_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (17 / 25)) / (32 / 625) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (32 / 625))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3A.remWidth r - stageSpec3A.jCap r - ell - 1 / 10000 -
        (stageSpec3A.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((84 / 625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((79 / 625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
    ring
  have hprod : 0 ≤ (stageSpec3A.remWidth r - stageSpec3A.jCap r - ell - 1 / 10000 -
      (stageSpec3A.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s3A_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec3A.r_lo ≤ r) (hr1 : r ≤ stageSpec3A.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3A.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3A.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤
      stageSpec3A.remWidth r - stageSpec3A.jCap r - ell := by
  dsimp only [stageSpec3A] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3A_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s3A_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s3A_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s3A_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (17 / 25)) / (32 / 625) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (32 / 625))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3A.remWidth r - stageSpec3A.jCap r - ell - 1 / 10000 -
        (stageSpec3A.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((436 / 3125) - 1 / 10000 - (14473 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((411 / 3125) - 1 / 10000 - (13723 / 15625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((84 / 625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((79 / 625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A
    ring
  have hprod : 0 ≤ (stageSpec3A.remWidth r - stageSpec3A.jCap r - ell - 1 / 10000 -
      (stageSpec3A.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec3A_valid : StageStepValid stageSpec3A where
  d_lo_bounds := by unfold stageSpec3A; norm_num
  r_bounds := by unfold stageSpec3A; norm_num
  nu_bounds := by unfold stageSpec3A; norm_num
  cw_cz_bounds := by unfold stageSpec3A; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec3A; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec3A] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec3A; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec3A; norm_num
  base_stage_prev := by intro _; unfold stageSpec3A; norm_num
  higher_d_step := by intro h; simp [stageSpec3A] at h
  env_prev_bounds := by intro h; simp [stageSpec3A] at h
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec3A] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec3A; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3A_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3A_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s3A_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s3A_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

private lemma s3B_lv0_0 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (173 / 250) + 2 * x * ν * (2443 / 15625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (44426 / 234375)) (c01 := (914228681 / 9492187500)) (c02 := (79534253 / 1898437500)) (c03 := (11102129 / 791015625)) (c10 := (4327 / 12000)) (c11 := (1199147999 / 6075000000)) (c12 := (380344 / 3796875)) (c13 := (95257859 / 2025000000)) (c20 := (2047 / 3000)) (c21 := (24113039 / 60750000)) (c22 := (2713763 / 12150000)) (c23 := (1240747 / 10125000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (173 / 250) + 2 * x * ν * (2443 / 15625))) * (2 * rowJ ν x) =
      bernstein23 u v (44426 / 234375) (914228681 / 9492187500) (79534253 / 1898437500) (11102129 / 791015625) (4327 / 12000) (1199147999 / 6075000000) (380344 / 3796875) (95257859 / 2025000000) (2047 / 3000) (24113039 / 60750000) (2713763 / 12150000) (1240747 / 10125000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_lv1_0 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((241 / 250) - 1 / 3000 - ((598 / 625) * rowCount ν x + ν * (173 / 250) + 2 * x * ν * (74999 / 500000))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (37271 / 234375)) (c01 := (1388704663 / 18984375000)) (c02 := (367468261 / 15187500000)) (c03 := (5059811 / 12656250000)) (c10 := (455879 / 1500000)) (c11 := (3757111679 / 24300000000)) (c12 := (131852723 / 1944000000)) (c13 := (365392453 / 16200000000)) (c20 := (8993 / 15000)) (c21 := (328443101 / 972000000)) (c22 := (70694389 / 388800000)) (c23 := (60783667 / 648000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((241 / 250) - 1 / 3000 - ((598 / 625) * rowCount ν x + ν * (173 / 250) + 2 * x * ν * (74999 / 500000))) * (2 * rowJ ν x) =
      bernstein23 u v (37271 / 234375) (1388704663 / 18984375000) (367468261 / 15187500000) (5059811 / 12656250000) (455879 / 1500000) (3757111679 / 24300000000) (131852723 / 1944000000) (365392453 / 16200000000) (8993 / 15000) (328443101 / 972000000) (70694389 / 388800000) (60783667 / 648000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_inv_00 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (6454877 / 10937500)) (c01 := (1177400113 / 3543750000)) (c02 := (10372164653 / 63787500000)) (c03 := (596812627 / 10631250000)) (c10 := (322995607 / 350000000)) (c11 := (1157183743 / 2025000000)) (c12 := (49164150107 / 145800000000)) (c13 := (62988110357 / 340200000000)) (c20 := (1255529 / 1000000)) (c21 := (229819439 / 283500000)) (c22 := (10446869341 / 20412000000)) (c23 := (2137564333 / 6804000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (6454877 / 10937500) (1177400113 / 3543750000) (10372164653 / 63787500000) (596812627 / 10631250000) (322995607 / 350000000) (1157183743 / 2025000000) (49164150107 / 145800000000) (62988110357 / 340200000000) (1255529 / 1000000) (229819439 / 283500000) (10446869341 / 20412000000) (2137564333 / 6804000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_pl_00 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (122976893 / 98437500)) (c01 := (29412671017 / 31893750000)) (c02 := (4843584517 / 7087500000)) (c03 := (5398154627 / 10631250000)) (c10 := (4154388463 / 3150000000)) (c11 := (16874548687 / 18225000000)) (c12 := (10531597123 / 16200000000)) (c13 := (155297782357 / 340200000000)) (c20 := (12495761 / 9000000)) (c21 := (2371859951 / 2551500000)) (c22 := (1398900149 / 2268000000)) (c23 := (2757092333 / 6804000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (122976893 / 98437500) (29412671017 / 31893750000) (4843584517 / 7087500000) (5398154627 / 10631250000) (4154388463 / 3150000000) (16874548687 / 18225000000) (10531597123 / 16200000000) (155297782357 / 340200000000) (12495761 / 9000000) (2371859951 / 2551500000) (1398900149 / 2268000000) (2757092333 / 6804000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_inv_01 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (6013877 / 10937500)) (c01 := (1090418113 / 3543750000)) (c02 := (3161885551 / 21262500000)) (c03 := (174246209 / 3543750000)) (c10 := (303339607 / 350000000)) (c11 := (1085006743 / 2025000000)) (c12 := (15328099369 / 48600000000)) (c13 := (19556342119 / 113400000000)) (c20 := (1183529 / 1000000)) (c21 := (216568439 / 283500000)) (c22 := (3280064447 / 6804000000)) (c23 := (670736111 / 2268000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (6013877 / 10937500) (1090418113 / 3543750000) (3161885551 / 21262500000) (174246209 / 3543750000) (303339607 / 350000000) (1085006743 / 2025000000) (15328099369 / 48600000000) (19556342119 / 113400000000) (1183529 / 1000000) (216568439 / 283500000) (3280064447 / 6804000000) (670736111 / 2268000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_pl_01 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (115752893 / 98437500)) (c01 := (27685883017 / 31893750000)) (c02 := (41039192653 / 63787500000)) (c03 := (5083210627 / 10631250000)) (c10 := (3914904463 / 3150000000)) (c11 := (15900880687 / 18225000000)) (c12 := (89315882107 / 145800000000)) (c13 := (146347778357 / 340200000000)) (c20 := (11787761 / 9000000)) (c21 := (2237375951 / 2551500000)) (c22 := (11875905341 / 20412000000)) (c23 := (2600656333 / 6804000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (115752893 / 98437500) (27685883017 / 31893750000) (41039192653 / 63787500000) (5083210627 / 10631250000) (3914904463 / 3150000000) (15900880687 / 18225000000) (89315882107 / 145800000000) (146347778357 / 340200000000) (11787761 / 9000000) (2237375951 / 2551500000) (11875905341 / 20412000000) (2600656333 / 6804000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_lv0_1 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (31322 / 234375)) (c01 := (567380921 / 9492187500)) (c02 := (35852573 / 1898437500)) (c03 := (97289 / 791015625)) (c10 := (86143 / 300000)) (c11 := (916362959 / 6075000000)) (c12 := (544013 / 7593750)) (c13 := (61067219 / 2025000000)) (c20 := (359 / 600)) (c21 := (21092099 / 60750000)) (c22 := (2367083 / 12150000)) (c23 := (1079377 / 10125000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x) =
      bernstein23 u v (31322 / 234375) (567380921 / 9492187500) (35852573 / 1898437500) (97289 / 791015625) (86143 / 300000) (916362959 / 6075000000) (544013 / 7593750) (61067219 / 2025000000) (359 / 600) (21092099 / 60750000) (2367083 / 12150000) (1079377 / 10125000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_lv1_1 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (1 * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (31322 / 234375)) (c01 := (567380921 / 9492187500)) (c02 := (35852573 / 1898437500)) (c03 := (97289 / 791015625)) (c10 := (86143 / 300000)) (c11 := (916362959 / 6075000000)) (c12 := (544013 / 7593750)) (c13 := (61067219 / 2025000000)) (c20 := (359 / 600)) (c21 := (21092099 / 60750000)) (c22 := (2367083 / 12150000)) (c23 := (1079377 / 10125000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (1 * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x) =
      bernstein23 u v (31322 / 234375) (567380921 / 9492187500) (35852573 / 1898437500) (97289 / 791015625) (86143 / 300000) (916362959 / 6075000000) (544013 / 7593750) (61067219 / 2025000000) (359 / 600) (21092099 / 60750000) (2367083 / 12150000) (1079377 / 10125000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_inv_10 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2163 / 15625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (379987 / 781250)) (c01 := (63623153 / 253125000)) (c02 := (455914793 / 4556250000)) (c03 := (6177187 / 759375000)) (c10 := (21110867 / 25000000)) (c11 := (518741531 / 1012500000)) (c12 := (21349391369 / 72900000000)) (c13 := (3694336817 / 24300000000)) (c20 := (601243 / 500000)) (c21 := (15659809 / 20250000)) (c22 := (708082921 / 1458000000)) (c23 := (143820073 / 486000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2163 / 15625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (379987 / 781250) (63623153 / 253125000) (455914793 / 4556250000) (6177187 / 759375000) (21110867 / 25000000) (518741531 / 1012500000) (21349391369 / 72900000000) (3694336817 / 24300000000) (601243 / 500000) (15659809 / 20250000) (708082921 / 1458000000) (143820073 / 486000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_pl_10 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2163 / 15625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (8263633 / 7031250)) (c01 := (1977295877 / 2278125000)) (c02 := (2935914793 / 4556250000)) (c03 := (40512743 / 84375000)) (c10 := (283122803 / 225000000)) (c11 := (8044455029 / 9112500000)) (c12 := (45189391369 / 72900000000)) (c13 := (130686257 / 300000000)) (c20 := (6036187 / 4500000)) (c21 := (163594531 / 182250000)) (c22 := (868082921 / 1458000000)) (c23 := (21118897 / 54000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2163 / 15625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (8263633 / 7031250) (1977295877 / 2278125000) (2935914793 / 4556250000) (40512743 / 84375000) (283122803 / 225000000) (8044455029 / 9112500000) (45189391369 / 72900000000) (130686257 / 300000000) (6036187 / 4500000) (163594531 / 182250000) (868082921 / 1458000000) (21118897 / 54000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_inv_11 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (348487 / 781250)) (c01 := (57410153 / 253125000)) (c02 := (392592793 / 4556250000)) (c03 := (886187 / 759375000)) (c10 := (19706867 / 25000000)) (c11 := (482653031 / 1012500000)) (c12 := (19759465369 / 72900000000)) (c13 := (3385830817 / 24300000000)) (c20 := (565243 / 500000)) (c21 := (14713309 / 20250000)) (c22 := (664748921 / 1458000000)) (c23 := (134866073 / 486000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (348487 / 781250) (57410153 / 253125000) (392592793 / 4556250000) (886187 / 759375000) (19706867 / 25000000) (482653031 / 1012500000) (19759465369 / 72900000000) (3385830817 / 24300000000) (565243 / 500000) (14713309 / 20250000) (664748921 / 1458000000) (134866073 / 486000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_ss_pl_11 {ν x : ℝ} (hν0 : (21 / 50) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (21 / 50)) / (33 / 100) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (7747633 / 7031250)) (c01 := (1853953877 / 2278125000)) (c02 := (917850931 / 1518750000)) (c03 := (342118687 / 759375000)) (c10 := (266016803 / 225000000)) (c11 := (7557621029 / 9112500000)) (c12 := (14151715123 / 24300000000)) (c13 := (9946300817 / 24300000000)) (c20 := (5682187 / 4500000)) (c21 := (153988531 / 182250000)) (c22 := (272356307 / 486000000)) (c23 := (178896073 / 486000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (7747633 / 7031250) (1853953877 / 2278125000) (917850931 / 1518750000) (342118687 / 759375000) (266016803 / 225000000) (7557621029 / 9112500000) (14151715123 / 24300000000) (9946300817 / 24300000000) (5682187 / 4500000) (153988531 / 182250000) (272356307 / 486000000) (178896073 / 486000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3B_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec3B.r_lo ≤ r) (hr1 : r ≤ stageSpec3B.r_top)
    (hν0 : stageSpec3B.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec3B] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3B_lv0_0 hν0 hν1 hx0 hx1
  have h1 := s3B_lv0_1 hν0 hν1 hx0 hx1
  set a := (r - (173 / 250)) / (4 / 125) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (4 / 125))).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.prevLine r)) * (2 * rowJ ν x) =
      (1 - a) * ((1 - 1 / 3000 - (rowCount ν x + ν * (173 / 250) + 2 * x * ν * (2443 / 15625))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x)) := by
    rw [ha_def]; unfold StageStepSpec.prevLine stageSpec3B; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3B_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec3B.r_lo ≤ r) (hr1 : r ≤ stageSpec3B.r_top)
    (hν0 : stageSpec3B.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec3B.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.remWidth r ≤
      stageSpec3B.dualScale r + stageSpec3B.width r - 1 / 3000 := by
  dsimp only [stageSpec3B] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3B_lv1_0 hν0 hν1 hx0 hx1
  have h1 := s3B_lv1_1 hν0 hν1 hx0 hx1
  set a := (r - (173 / 250)) / (4 / 125) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (4 / 125))).mpr (by linarith)
    linarith
  have haff : (stageSpec3B.dualScale r + stageSpec3B.width r - 1 / 3000 -
        (stageSpec3B.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.remWidth r)) * (2 * rowJ ν x) =
      (1 - a) * (((241 / 250) - 1 / 3000 - ((598 / 625) * rowCount ν x + ν * (173 / 250) + 2 * x * ν * (74999 / 500000))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (1 * rowCount ν x + ν * (181 / 250) + 2 * x * ν * (2163 / 15625))) * (2 * rowJ ν x)) := by
    rw [ha_def]
    unfold StageStepSpec.dualScale StageStepSpec.remWidth StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B
    ring
  have hprod : 0 ≤ (stageSpec3B.dualScale r + stageSpec3B.width r - 1 / 3000 -
      (stageSpec3B.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3B.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3B_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec3B.r_lo ≤ r) (hr1 : r ≤ stageSpec3B.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3B.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3B.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤
      stageSpec3B.remWidth r - stageSpec3B.jCap r - ell := by
  dsimp only [stageSpec3B] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3B_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s3B_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s3B_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s3B_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (173 / 250)) / (4 / 125) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (4 / 125))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3B.remWidth r - stageSpec3B.jCap r - ell - 1 / 10000 -
        (stageSpec3B.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((2163 / 15625) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B
    ring
  have hprod : 0 ≤ (stageSpec3B.remWidth r - stageSpec3B.jCap r - ell - 1 / 10000 -
      (stageSpec3B.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s3B_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec3B.r_lo ≤ r) (hr1 : r ≤ stageSpec3B.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3B.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3B.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤
      stageSpec3B.remWidth r - stageSpec3B.jCap r - ell := by
  dsimp only [stageSpec3B] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3B_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s3B_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s3B_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s3B_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (173 / 250)) / (4 / 125) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (4 / 125))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3B.remWidth r - stageSpec3B.jCap r - ell - 1 / 10000 -
        (stageSpec3B.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((498593 / 3500000) - 1 / 10000 - (598 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((470593 / 3500000) - 1 / 10000 - (568 / 625) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((2163 / 15625) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((2038 / 15625) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B
    ring
  have hprod : 0 ≤ (stageSpec3B.remWidth r - stageSpec3B.jCap r - ell - 1 / 10000 -
      (stageSpec3B.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec3B_valid : StageStepValid stageSpec3B where
  d_lo_bounds := by unfold stageSpec3B; norm_num
  r_bounds := by unfold stageSpec3B; norm_num
  nu_bounds := by unfold stageSpec3B; norm_num
  cw_cz_bounds := by unfold stageSpec3B; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec3B; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec3B] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec3B; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec3B; norm_num
  base_stage_prev := by intro h; simp [stageSpec3B] at h
  higher_d_step := by intro _; unfold StageStepSpec.prevLine stageSpec3B; norm_num
  env_prev_bounds := by
    intro _ r hr0 hr1
    dsimp only [stageSpec3B] at hr0
    have henv1 := stageSpec3A_valid.envNext_bounds
      (by dsimp only [stageSpec3A]; exact hr0) hr1
      le_rfl (by dsimp only [stageSpec3A]; linarith)
    have hline_eq : stageSpec3B.prevLine r = stageSpec3A.line r := by
      unfold StageStepSpec.prevLine StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1
        stageSpec3B stageSpec3A
      ring
    change stageSpec3B.prevLine r ≤ stageSpec3A.envNext r ∧
      0 ≤ stageSpec3B.prevLine r ∧ stageSpec3A.envNext r ≤ 1 / 5
    rw [hline_eq]
    refine ⟨henv1.1, ?_, henv1.2.2.2⟩
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3A; linarith
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec3B] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec3B; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3B_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3B_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s3B_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s3B_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

private lemma s3C_lv0_0 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (88 / 125) + 2 * x * ν * (600643 / 4000000))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (7351249 / 46875000)) (c01 := (1144618112141 / 15187500000000)) (c02 := (175006711441 / 6075000000000)) (c03 := (61183501027 / 10125000000000)) (c10 := (482231 / 1500000)) (c11 := (167495050511 / 972000000000)) (c12 := (6563205623 / 77760000000)) (c13 := (24180464977 / 648000000000)) (c20 := (781 / 1200)) (c21 := (2937866257 / 7776000000)) (c22 := (659519513 / 3110400000)) (c23 := (601176719 / 5184000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (88 / 125) + 2 * x * ν * (600643 / 4000000))) * (2 * rowJ ν x) =
      bernstein23 u v (7351249 / 46875000) (1144618112141 / 15187500000000) (175006711441 / 6075000000000) (61183501027 / 10125000000000) (482231 / 1500000) (167495050511 / 972000000000) (6563205623 / 77760000000) (24180464977 / 648000000000) (781 / 1200) (2937866257 / 7776000000) (659519513 / 3110400000) (601176719 / 5184000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_lv1_0 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1573 / 1600) - 1 / 3000 - ((3919 / 4000) * rowCount ν x + ν * (88 / 125) + 2 * x * ν * (117623 / 800000))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (53777867 / 375000000)) (c01 := (198244890151 / 3037500000000)) (c02 := (25694023421 / 1215000000000)) (c03 := (353324147 / 2025000000000)) (c10 := (3544459 / 12000000)) (c11 := (29677493671 / 194400000000)) (c12 := (1081927723 / 15552000000)) (c13 := (3381892997 / 129600000000)) (c20 := (29377 / 48000)) (c21 := (544758077 / 1555200000)) (c22 := (119906053 / 622080000)) (c23 := (106447459 / 1036800000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1573 / 1600) - 1 / 3000 - ((3919 / 4000) * rowCount ν x + ν * (88 / 125) + 2 * x * ν * (117623 / 800000))) * (2 * rowJ ν x) =
      bernstein23 u v (53777867 / 375000000) (198244890151 / 3037500000000) (25694023421 / 1215000000000) (353324147 / 2025000000000) (3544459 / 12000000) (29677493671 / 194400000000) (1081927723 / 15552000000) (3381892997 / 129600000000) (29377 / 48000) (544758077 / 1555200000) (119906053 / 622080000) (106447459 / 1036800000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_inv_00 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (929461039 / 1700000000)) (c01 := (20532791377 / 68850000000)) (c02 := (673395135773 / 4957200000000)) (c03 := (57958546289 / 1652400000000)) (c10 := (360989909 / 400000000)) (c11 := (76412165627 / 137700000000)) (c12 := (6420594071171 / 19828800000000)) (c13 := (1152275775203 / 6609600000000)) (c20 := (34223251 / 27200000)) (c21 := (223517497 / 275400000)) (c22 := (40590430397 / 79315200000)) (c23 := (8290869461 / 26438400000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (929461039 / 1700000000) (20532791377 / 68850000000) (673395135773 / 4957200000000) (57958546289 / 1652400000000) (360989909 / 400000000) (76412165627 / 137700000000) (6420594071171 / 19828800000000) (1152275775203 / 6609600000000) (34223251 / 27200000) (223517497 / 275400000) (40590430397 / 79315200000) (8290869461 / 26438400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_pl_00 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (18991517851 / 15300000000)) (c01 := (285000490259 / 309825000000)) (c02 := (377082830197 / 550800000000)) (c03 := (844309815289 / 1652400000000)) (c10 := (4744007681 / 3600000000)) (c11 := (2296773431911 / 2478600000000)) (c12 := (1436362527019 / 2203200000000)) (c13 := (3033109688203 / 6609600000000)) (c20 := (341320759 / 244800000)) (c21 := (9254171767 / 9914400000)) (c22 := (5457574933 / 8812800000)) (c23 := (10755920461 / 26438400000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (18991517851 / 15300000000) (285000490259 / 309825000000) (377082830197 / 550800000000) (844309815289 / 1652400000000) (4744007681 / 3600000000) (2296773431911 / 2478600000000) (1436362527019 / 2203200000000) (3033109688203 / 6609600000000) (341320759 / 244800000) (9254171767 / 9914400000) (5457574933 / 8812800000) (10755920461 / 26438400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_inv_01 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (862875439 / 1700000000)) (c01 := (18898424977 / 68850000000)) (c02 := (202451069791 / 1652400000000)) (c03 := (15711235963 / 550800000000)) (c10 := (338756309 / 400000000)) (c11 := (71559699227 / 137700000000)) (c12 := (1997946339457 / 6609600000000)) (c13 := (356579632801 / 2203200000000)) (c20 := (32264851 / 27200000)) (c21 := (210645097 / 275400000)) (c22 := (12744353599 / 26438400000)) (c23 := (2601257287 / 8812800000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (862875439 / 1700000000) (18898424977 / 68850000000) (202451069791 / 1652400000000) (15711235963 / 550800000000) (338756309 / 400000000) (71559699227 / 137700000000) (1997946339457 / 6609600000000) (356579632801 / 2203200000000) (32264851 / 27200000) (210645097 / 275400000) (12744353599 / 26438400000) (2601257287 / 8812800000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_pl_01 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (17871639451 / 15300000000)) (c01 := (268209821459 / 309825000000)) (c02 := (3194427897373 / 4957200000000)) (c03 := (794959984889 / 1652400000000)) (c10 := (4470657281 / 3600000000)) (c11 := (2164289956711 / 2478600000000)) (c12 := (12181732394371 / 19828800000000)) (c13 := (2858426827403 / 6609600000000)) (c20 := (322063159 / 244800000)) (c21 := (8731605367 / 9914400000)) (c22 := (46343012797 / 79315200000)) (c23 := (10148054861 / 26438400000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (17871639451 / 15300000000) (268209821459 / 309825000000) (3194427897373 / 4957200000000) (794959984889 / 1652400000000) (4470657281 / 3600000000) (2164289956711 / 2478600000000) (12181732394371 / 19828800000000) (2858426827403 / 6609600000000) (322063159 / 244800000) (8731605367 / 9914400000) (46343012797 / 79315200000) (10148054861 / 26438400000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_lv0_1 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1537741 / 11718750)) (c01 := (3572622930749 / 60750000000000)) (c02 := (450965282449 / 24300000000000)) (c03 := (436580803 / 40500000000000)) (c10 := (861727 / 3000000)) (c11 := (586528669679 / 3888000000000)) (c12 := (22230342647 / 311040000000)) (c13 := (77400782353 / 2592000000000)) (c20 := (587 / 960)) (c21 := (11037232273 / 31104000000)) (c22 := (2477439257 / 12441600000)) (c23 := (2259099791 / 20736000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x) =
      bernstein23 u v (1537741 / 11718750) (3572622930749 / 60750000000000) (450965282449 / 24300000000000) (436580803 / 40500000000000) (861727 / 3000000) (586528669679 / 3888000000000) (22230342647 / 311040000000) (77400782353 / 2592000000000) (587 / 960) (11037232273 / 31104000000) (2477439257 / 12441600000) (2259099791 / 20736000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_lv1_1 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ (1 - 1 / 3000 - (1 * rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x) := by
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : 2 * rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1537741 / 11718750)) (c01 := (3572622930749 / 60750000000000)) (c02 := (450965282449 / 24300000000000)) (c03 := (436580803 / 40500000000000)) (c10 := (861727 / 3000000)) (c11 := (586528669679 / 3888000000000)) (c12 := (22230342647 / 311040000000)) (c13 := (77400782353 / 2592000000000)) (c20 := (587 / 960)) (c21 := (11037232273 / 31104000000)) (c22 := (2477439257 / 12441600000)) (c23 := (2259099791 / 20736000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : (1 - 1 / 3000 - (1 * rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x) =
      bernstein23 u v (1537741 / 11718750) (3572622930749 / 60750000000000) (450965282449 / 24300000000000) (436580803 / 40500000000000) (861727 / 3000000) (586528669679 / 3888000000000) (22230342647 / 311040000000) (77400782353 / 2592000000000) (587 / 960) (11037232273 / 31104000000) (2477439257 / 12441600000) (2259099791 / 20736000000) := by
    rw [hu_def, hv_def]; unfold rowCount; field_simp [hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_inv_10 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2261827 / 16000000) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (994296163 / 2000000000)) (c01 := (10509776567 / 40500000000)) (c02 := (617376813341 / 5832000000000)) (c03 := (23394054713 / 1944000000000)) (c10 := (6921688201 / 8000000000)) (c11 := (170677865143 / 324000000000)) (c12 := (7060611070307 / 23328000000000)) (c13 := (1232716739051 / 7776000000000)) (c20 := (39464767 / 32000000)) (c21 := (1029110071 / 1296000000)) (c22 := (46606859549 / 93312000000)) (c23 := (9487429037 / 31104000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2261827 / 16000000) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (994296163 / 2000000000) (10509776567 / 40500000000) (617376813341 / 5832000000000) (23394054713 / 1944000000000) (6921688201 / 8000000000) (170677865143 / 324000000000) (7060611070307 / 23328000000000) (1232716739051 / 7776000000000) (39464767 / 32000000) (1029110071 / 1296000000) (46606859549 / 93312000000) (9487429037 / 31104000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_pl_10 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2261827 / 16000000) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (21708665467 / 18000000000)) (c01 := (325862989103 / 364500000000)) (c02 := (1294645604447 / 1944000000000)) (c03 := (967634054713 / 1944000000000)) (c10 := (92815193809 / 72000000000)) (c11 := (2642450786287 / 2916000000000)) (c12 := (4957910356769 / 7776000000000)) (c13 := (3491196739051 / 7776000000000)) (c20 := (395182903 / 288000000)) (c21 := (10711990639 / 11664000000)) (c22 := (18948953183 / 31104000000)) (c23 := (12447429037 / 31104000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2261827 / 16000000) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (21708665467 / 18000000000) (325862989103 / 364500000000) (1294645604447 / 1944000000000) (967634054713 / 1944000000000) (92815193809 / 72000000000) (2642450786287 / 2916000000000) (4957910356769 / 7776000000000) (3491196739051 / 7776000000000) (395182903 / 288000000) (10711990639 / 11664000000) (18948953183 / 31104000000) (12447429037 / 31104000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_inv_11 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (915960163 / 2000000000)) (c01 := (9548384567 / 40500000000)) (c02 := (59964492149 / 648000000000)) (c03 := (1184327857 / 216000000000)) (c10 := (6477016201 / 8000000000)) (c11 := (159260297143 / 324000000000)) (c12 := (728727366923 / 2592000000000)) (c13 := (126179392339 / 864000000000)) (c20 := (37160767 / 32000000)) (c21 := (968534071 / 1296000000)) (c22 := (4870387061 / 10368000000)) (c23 := (990485893 / 3456000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (915960163 / 2000000000) (9548384567 / 40500000000) (59964492149 / 648000000000) (1184327857 / 216000000000) (6477016201 / 8000000000) (159260297143 / 324000000000) (728727366923 / 2592000000000) (126179392339 / 864000000000) (37160767 / 32000000) (968534071 / 1296000000) (4870387061 / 10368000000) (990485893 / 3456000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_ss_pl_11 {ν x : ℝ} (hν0 : (51 / 125) ≤ ν) (hν1 : ν ≤ 3 / 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ ((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hDne : rowD x ≠ 0 := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJne : rowJ ν x ≠ 0 := by linarith
  set u := (ν - (51 / 125)) / (171 / 500) with hu_def
  set v := 2 * x with hv_def
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (171 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (20391161467 / 18000000000)) (c01 := (306109261103 / 364500000000)) (c02 := (3649445549341 / 5832000000000)) (c03 := (909575430713 / 1944000000000)) (c10 := (87348185809 / 72000000000)) (c11 := (2486587874287 / 2916000000000)) (c12 := (13996636542307 / 23328000000000)) (c13 := (3285687491051 / 7776000000000)) (c20 := (372526903 / 288000000)) (c21 := (10097206639 / 11664000000)) (c22 := (53581963549 / 93312000000)) (c23 := (11732293037 / 31104000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : ((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      bernstein23 u v (20391161467 / 18000000000) (306109261103 / 364500000000) (3649445549341 / 5832000000000) (909575430713 / 1944000000000) (87348185809 / 72000000000) (2486587874287 / 2916000000000) (13996636542307 / 23328000000000) (3285687491051 / 7776000000000) (372526903 / 288000000) (10097206639 / 11664000000) (53581963549 / 93312000000) (11732293037 / 31104000000) := by
    rw [hu_def, hv_def]; unfold stage1Crossing; field_simp [hDne, hJne]
    unfold bernstein23 rowJ rowD rowP; ring
  linarith only [hp, hid]

private lemma s3C_large_value_th0 {r ν x : ℝ}
    (hr0 : stageSpec3C.r_lo ≤ r) (hr1 : r ≤ stageSpec3C.r_top)
    (hν0 : stageSpec3C.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.prevLine r ≤ 1 - 1 / 3000 := by
  dsimp only [stageSpec3C] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3C_lv0_0 hν0 hν1 hx0 hx1
  have h1 := s3C_lv0_1 hν0 hν1 hx0 hx1
  set a := (r - (88 / 125)) / (3 / 200) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 200))).mpr (by linarith)
    linarith
  have haff : (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.prevLine r)) * (2 * rowJ ν x) =
      (1 - a) * ((1 - 1 / 3000 - (rowCount ν x + ν * (88 / 125) + 2 * x * ν * (600643 / 4000000))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x)) := by
    rw [ha_def]; unfold StageStepSpec.prevLine stageSpec3C; ring
  have hprod : 0 ≤ (1 - 1 / 3000 - (rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.prevLine r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3C_large_value_th1 {r ν x : ℝ}
    (hr0 : stageSpec3C.r_lo ≤ r) (hr1 : r ≤ stageSpec3C.r_top)
    (hν0 : stageSpec3C.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    stageSpec3C.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.remWidth r ≤
      stageSpec3C.dualScale r + stageSpec3C.width r - 1 / 3000 := by
  dsimp only [stageSpec3C] at hr0 hr1 hν0
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ2 : 0 < 2 * rowJ ν x := by linarith
  have h0 := s3C_lv1_0 hν0 hν1 hx0 hx1
  have h1 := s3C_lv1_1 hν0 hν1 hx0 hx1
  set a := (r - (88 / 125)) / (3 / 200) with ha_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 200))).mpr (by linarith)
    linarith
  have haff : (stageSpec3C.dualScale r + stageSpec3C.width r - 1 / 3000 -
        (stageSpec3C.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.remWidth r)) * (2 * rowJ ν x) =
      (1 - a) * (((1573 / 1600) - 1 / 3000 - ((3919 / 4000) * rowCount ν x + ν * (88 / 125) + 2 * x * ν * (117623 / 800000))) * (2 * rowJ ν x)) +
      a * ((1 - 1 / 3000 - (1 * rowCount ν x + ν * (719 / 1000) + 2 * x * ν * (2261827 / 16000000))) * (2 * rowJ ν x)) := by
    rw [ha_def]
    unfold StageStepSpec.dualScale StageStepSpec.remWidth StageStepSpec.width
      StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3C
    ring
  have hprod : 0 ≤ (stageSpec3C.dualScale r + stageSpec3C.width r - 1 / 3000 -
      (stageSpec3C.dualScale r * rowCount ν x + ν * r + 2 * x * ν * stageSpec3C.remWidth r)) * (2 * rowJ ν x) := by
    rw [haff]; exact add_nonneg (mul_nonneg ha1 h0) (mul_nonneg ha0 h1)
  have hnn := nonneg_of_mul_nonneg_left hprod hJ2
  linarith only [hnn]

private lemma s3C_slot_supply_inv {r ell ν x : ℝ}
    (hr0 : stageSpec3C.r_lo ≤ r) (hr1 : r ≤ stageSpec3C.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3C.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3C.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2 + 1 / 10000 ≤
      stageSpec3C.remWidth r - stageSpec3C.jCap r - ell := by
  dsimp only [stageSpec3C] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3C_ss_inv_00 hν0 hν1 hx0 hx1
  have h01 := s3C_ss_inv_01 hν0 hν1 hx0 hx1
  have h10 := s3C_ss_inv_10 hν0 hν1 hx0 hx1
  have h11 := s3C_ss_inv_11 hν0 hν1 hx0 hx1
  set a := (r - (88 / 125)) / (3 / 200) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 200))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3C.remWidth r - stageSpec3C.jCap r - ell - 1 / 10000 -
        (stageSpec3C.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((2261827 / 16000000) - 1 / 10000 - 1 * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x)) +
        b * (((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3C
    ring
  have hprod : 0 ≤ (stageSpec3C.remWidth r - stageSpec3C.jCap r - ell - 1 / 10000 -
      (stageSpec3C.dualScale r - 6 * ell) * (1 - stage1Crossing ν x) / 2) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

private lemma s3C_slot_supply_pl {r ell ν x : ℝ}
    (hr0 : stageSpec3C.r_lo ≤ r) (hr1 : r ≤ stageSpec3C.r_top)
    (hell0 : 0 ≤ ell) (hell1 : ell ≤ 1 / 125)
    (hν0 : stageSpec3C.nu_lo ≤ ν) (hν1 : ν ≤ 3 / 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (stageSpec3C.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9) + 1 / 10000 ≤
      stageSpec3C.remWidth r - stageSpec3C.jCap r - ell := by
  dsimp only [stageSpec3C] at hr0 hr1 hν0
  have hD : 7 / 9 ≤ rowD x := by unfold rowD; linarith
  have hD0 : 0 < rowD x := by linarith
  have hJ := rowJ_pos (δ := ν) (x := x) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ ν x := by linarith
  have hDJ : 0 < 2 * rowD x * rowJ ν x := by positivity
  have h00 := s3C_ss_pl_00 hν0 hν1 hx0 hx1
  have h01 := s3C_ss_pl_01 hν0 hν1 hx0 hx1
  have h10 := s3C_ss_pl_10 hν0 hν1 hx0 hx1
  have h11 := s3C_ss_pl_11 hν0 hν1 hx0 hx1
  set a := (r - (88 / 125)) / (3 / 200) with ha_def
  set b := 125 * ell with hb_def
  have ha0 : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  have ha1 : 0 ≤ 1 - a := by
    have : a ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 200))).mpr (by linarith)
    linarith
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  have hbiaff : (stageSpec3C.remWidth r - stageSpec3C.jCap r - ell - 1 / 10000 -
        (stageSpec3C.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) =
      (1 - a) * ((1 - b) * (((1948291 / 13600000) - 1 / 10000 - (3919 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((1839491 / 13600000) - 1 / 10000 - (3727 / 4000) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) +
      a * ((1 - b) * (((2261827 / 16000000) - 1 / 10000 - 1 * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x)) +
        b * (((2133827 / 16000000) - 1 / 10000 - (119 / 125) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x))) := by
    rw [ha_def, hb_def]
    unfold StageStepSpec.remWidth StageStepSpec.jCap StageStepSpec.cJ StageStepSpec.dualScale
      StageStepSpec.width StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3C
    ring
  have hprod : 0 ≤ (stageSpec3C.remWidth r - stageSpec3C.jCap r - ell - 1 / 10000 -
      (stageSpec3C.dualScale r - 6 * ell) * (1 - 2 * ((1 + ν * rowP x / (2 * rowJ ν x)) - stage1Crossing ν x)) * (2 / 9)) * (2 * rowD x * rowJ ν x) := by
    rw [hbiaff]
    exact add_nonneg
      (mul_nonneg ha1 (add_nonneg (mul_nonneg hb1 h00) (mul_nonneg hb0 h01)))
      (mul_nonneg ha0 (add_nonneg (mul_nonneg hb1 h10) (mul_nonneg hb0 h11)))
  have hnn := nonneg_of_mul_nonneg_left hprod hDJ
  linarith only [hnn]

theorem stageSpec3C_valid : StageStepValid stageSpec3C where
  d_lo_bounds := by unfold stageSpec3C; norm_num
  r_bounds := by unfold stageSpec3C; norm_num
  nu_bounds := by unfold stageSpec3C; norm_num
  cw_cz_bounds := by unfold stageSpec3C; norm_num
  g_bounds := by unfold StageStepSpec.g1 stageSpec3C; norm_num
  prev_above_s0 := by
    intro r hr0 hr1; dsimp only [StageStepSpec.prevLine, stageSpec3C] at *; constructor <;> linarith
  prev_at_lo := by unfold StageStepSpec.prevLine stageSpec3C; norm_num
  prev_at_457 := by unfold StageStepSpec.prevLine stageSpec3C; norm_num
  base_stage_prev := by intro h; simp [stageSpec3C] at h
  higher_d_step := by intro _; unfold StageStepSpec.prevLine stageSpec3C; norm_num
  env_prev_bounds := by
    intro _ r hr0 hr1
    dsimp only [stageSpec3C] at hr0
    have henv1 := stageSpec3A_valid.envNext_bounds
      (by dsimp only [stageSpec3A]; linarith) hr1
      le_rfl (by dsimp only [stageSpec3A]; linarith)
    have henv2 := stageSpec3B_valid.envNext_bounds
      (by dsimp only [stageSpec3B]; exact hr0) hr1
      henv1.2.2.1 henv1.2.2.2
    have hline_eq : stageSpec3C.prevLine r = stageSpec3B.line r := by
      unfold StageStepSpec.prevLine StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1
        stageSpec3C stageSpec3B
      ring
    change stageSpec3C.prevLine r ≤ stageSpec3B.envNext r ∧
      0 ≤ stageSpec3C.prevLine r ∧ stageSpec3B.envNext r ≤ 1 / 5
    rw [hline_eq]
    refine ⟨henv2.1, ?_, henv2.2.2.2⟩
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3B; linarith
  excess_lo_bound := by
    unfold StageStepSpec.line StageStepSpec.g0 StageStepSpec.g1 stageSpec3C; norm_num
  interval_bounds := by
    intro r hr0 hr1
    dsimp only [StageStepSpec.width, StageStepSpec.remWidth, StageStepSpec.line,
      StageStepSpec.g0, StageStepSpec.g1, stageSpec3C] at *
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  case2_prev_coeff := by unfold stageSpec3C; norm_num
  large_value_th0 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3C_large_value_th0 hr0 hr1 hν0 hν1 hx0 hx1
  large_value_th1 := fun hr0 hr1 hν0 hν1 hx0 hx1 => s3C_large_value_th1 hr0 hr1 hν0 hν1 hx0 hx1
  slot_supply_th1 := fun hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1 =>
    ⟨s3C_slot_supply_inv hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1,
     s3C_slot_supply_pl hr0 hr1 hell0 hell1 hν0 hν1 hx0 hx1⟩

/-! ### Part 2: Nested Critical Boxes `B₃' ⊂ B₂' ⊂ B₁'` and `rowCountStage3` -/

/-- Lower step of outer Stage-3A box `B₁a' = [33/100, 2/5] × [9/20, 1/2]`. -/
def inBoxB1a' (δ x : ℝ) : Prop :=
  33 / 100 ≤ δ ∧ δ ≤ 2 / 5 ∧ 9 / 20 ≤ x ∧ x ≤ 1 / 2

/-- Upper step of outer Stage-3A box `B₁b' = [33/100, 207/500] × [47/100, 1/2]`. -/
def inBoxB1b' (δ x : ℝ) : Prop :=
  33 / 100 ≤ δ ∧ δ ≤ 207 / 500 ∧ 47 / 100 ≤ x ∧ x ≤ 1 / 2

/-- Outer Stage-3A region `B₁' = B₁a' ∪ B₁b'`. -/
def inBoxB1' (δ x : ℝ) : Prop :=
  inBoxB1a' δ x ∨ inBoxB1b' δ x

/-- Middle Stage-3B box `B₂' = [69/200, 401/1000] × [12/25, 1/2]`. -/
def inBoxB2' (δ x : ℝ) : Prop :=
  69 / 200 ≤ δ ∧ δ ≤ 401 / 1000 ∧ 12 / 25 ≤ x ∧ x ≤ 1 / 2

/-- Inner Stage-3C box `B₃' = [46/125, 99/250] × [99/200, 1/2]`. -/
def inBoxB3' (δ x : ℝ) : Prop :=
  46 / 125 ≤ δ ∧ δ ≤ 99 / 250 ∧ 99 / 200 ≤ x ∧ x ≤ 1 / 2

instance (δ x : ℝ) : Decidable (inBoxB1a' δ x) := by unfold inBoxB1a'; infer_instance
instance (δ x : ℝ) : Decidable (inBoxB1b' δ x) := by unfold inBoxB1b'; infer_instance
instance (δ x : ℝ) : Decidable (inBoxB1' δ x) := by unfold inBoxB1'; infer_instance
instance (δ x : ℝ) : Decidable (inBoxB2' δ x) := by unfold inBoxB2'; infer_instance
instance (δ x : ℝ) : Decidable (inBoxB3' δ x) := by unfold inBoxB3'; infer_instance

theorem inBoxB3'_imp_inBoxB2' {δ x : ℝ} (h : inBoxB3' δ x) : inBoxB2' δ x := by
  rcases h with ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, h4⟩

theorem inBoxB2'_imp_inBoxB1' {δ x : ℝ} (h : inBoxB2' δ x) : inBoxB1' δ x := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact Or.inr ⟨by linarith, by linarith, by linarith, h4⟩

theorem inBoxB1'_bounds {δ x : ℝ} (h : inBoxB1' δ x) :
    33 / 100 ≤ δ ∧ δ ≤ 207 / 500 ∧ 9 / 20 ≤ x ∧ x ≤ 1 / 2 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, by linarith, h3, h4⟩
  · exact ⟨h1, h2, by linarith, h4⟩

abbrev rowCount_B1' (δ x : ℝ) : ℝ := rowCount_line (8498 / 15625) (14 / 25) δ x
abbrev rowCount_B2' (δ x : ℝ) : ℝ := rowCount_line (2252051 / 4000000) (9383 / 16000) δ x
abbrev rowCount_B3' (δ x : ℝ) : ℝ := rowCount_line (11493211 / 20000000) (48211 / 80000) δ x

abbrev balancedCutoff_B1' (δ x : ℝ) : ℝ := balancedCutoff_line (8498 / 15625) (14 / 25) δ x
abbrev balancedCutoff_B2' (δ x : ℝ) : ℝ := balancedCutoff_line (2252051 / 4000000) (9383 / 16000) δ x
abbrev balancedCutoff_B3' (δ x : ℝ) : ℝ := balancedCutoff_line (11493211 / 20000000) (48211 / 80000) δ x

abbrev crossing_B1' (x t : ℝ) : ℝ := crossing_line (8498 / 15625) (14 / 25) x t
abbrev crossing_B2' (x t : ℝ) : ℝ := crossing_line (2252051 / 4000000) (9383 / 16000) x t
abbrev crossing_B3' (x t : ℝ) : ℝ := crossing_line (11493211 / 20000000) (48211 / 80000) x t

/-- Piecewise Stage-3 lever-arm balanced row-count exponent on `[0, 5/6] × [0, 1/2]`. -/
def rowCountStage3 (δ x : ℝ) : ℝ :=
  if inBoxB3' δ x then rowCount_B3' δ x
  else if inBoxB2' δ x then rowCount_B2' δ x
  else if inBoxB1' δ x then rowCount_B1' δ x
  else rowCount δ x

theorem crossing_B1a_prime_mem_box {δ x : ℝ} (hB : inBoxB1a' δ x) :
    (69 / 100) ≤ crossing_B1' x (balancedCutoff_B1' δ x) ∧
      crossing_B1' x (balancedCutoff_B1' δ x) ≤ (457 / 625) := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := (14 / 25)) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (14 / 25) x := by linarith
  have hJ := rowJ_line_pos (g1 := (14 / 25)) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (14 / 25) δ x := by linarith
  have hDJ : 0 < rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x := mul_pos hD0 hJ0
  set u := (δ - (33 / 100)) / (7 / 100)
  set v := (x - (9 / 20)) / (1 / 20)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (7 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 20))).mpr (by linarith)
  have hcr : crossing_B1' x (balancedCutoff_B1' δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
        (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) /
        (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) := by
    unfold crossing_B1' balancedCutoff_B1' crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (210157667 / 4882812500)) (c01 := (1275562057 / 39550781250)) (c02 := (12590999701 / 569531250000)) (c03 := (95577283 / 7593750000)) (c10 := (710434877 / 9765625000)) (c11 := (4814477717 / 79101562500)) (c12 := (56580400331 / 1139062500000)) (c13 := (594555473 / 15187500000)) (c20 := (50027721 / 488281250)) (c21 := (353891566 / 3955078125)) (c22 := (4398940063 / 56953125000)) (c23 := (49897819 / 759375000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
        (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) -
        (69 / 100) * (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) =
        bernstein23 u v (210157667 / 4882812500) (1275562057 / 39550781250) (12590999701 / 569531250000) (95577283 / 7593750000) (710434877 / 9765625000) (4814477717 / 79101562500) (56580400331 / 1139062500000) (594555473 / 15187500000) (50027721 / 488281250) (353891566 / 3955078125) (4398940063 / 56953125000) (49897819 / 759375000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (10353323 / 146484375)) (c01 := (20338429 / 263671875)) (c02 := (473228197 / 5695312500)) (c03 := (33626957 / 379687500)) (c10 := (10849813 / 292968750)) (c11 := (23539199 / 527343750)) (c12 := (588844307 / 11390625000)) (c13 := (44218867 / 759375000)) (c20 := (99298 / 29296875)) (c21 := (640154 / 52734375)) (c22 := (11561611 / 569531250)) (c23 := (1059191 / 37968750))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (457 / 625) * (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
          (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) =
        bernstein23 u v (10353323 / 146484375) (20338429 / 263671875) (473228197 / 5695312500) (33626957 / 379687500) (10849813 / 292968750) (23539199 / 527343750) (588844307 / 11390625000) (44218867 / 759375000) (99298 / 29296875) (640154 / 52734375) (11561611 / 569531250) (1059191 / 37968750) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B1b_prime_mem_box {δ x : ℝ} (hB : inBoxB1b' δ x) :
    (69 / 100) ≤ crossing_B1' x (balancedCutoff_B1' δ x) ∧
      crossing_B1' x (balancedCutoff_B1' δ x) ≤ (457 / 625) := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := (14 / 25)) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (14 / 25) x := by linarith
  have hJ := rowJ_line_pos (g1 := (14 / 25)) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (14 / 25) δ x := by linarith
  have hDJ : 0 < rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x := mul_pos hD0 hJ0
  set u := (δ - (33 / 100)) / (21 / 250)
  set v := (x - (47 / 100)) / (3 / 100)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (21 / 250))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 100))).mpr (by linarith)
  have hcr : crossing_B1' x (balancedCutoff_B1' δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
        (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) /
        (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) := by
    unfold crossing_B1' balancedCutoff_B1' crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1127262891713 / 37078857421875)) (c01 := (71891254979 / 2966308593750)) (c02 := (5789954617 / 316406250000)) (c03 := (95577283 / 7593750000)) (c10 := (11958243229996 / 185394287109375)) (c11 := (426956796884 / 7415771484375)) (c12 := (20129554841 / 395507812500)) (c13 := (105505571 / 2373046875)) (c20 := (18280172001427 / 185394287109375)) (c21 := (1348370912641 / 14831542968750)) (c22 := (132086665643 / 1582031250000)) (c23 := (2898291857 / 37968750000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
        (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) -
        (69 / 100) * (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) =
        bernstein23 u v (1127262891713 / 37078857421875) (71891254979 / 2966308593750) (5789954617 / 316406250000) (95577283 / 7593750000) (11958243229996 / 185394287109375) (426956796884 / 7415771484375) (20129554841 / 395507812500) (105505571 / 2373046875) (18280172001427 / 185394287109375) (1348370912641 / 14831542968750) (132086665643 / 1582031250000) (2898291857 / 37968750000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (115963953896 / 1483154296875)) (c01 := (4854227659 / 59326171875)) (c02 := (269832589 / 3164062500)) (c03 := (33626957 / 379687500)) (c10 := (292476549232 / 7415771484375)) (c11 := (13014877328 / 296630859375)) (c12 := (190300097 / 3955078125)) (c13 := (24757411 / 474609375)) (c20 := (5133328984 / 7415771484375)) (c21 := (1758616361 / 296630859375)) (c22 := (173237831 / 15820312500)) (c23 := (29924503 / 1898437500))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (457 / 625) * (rowD_line (14 / 25) x * rowJ_line (14 / 25) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (14 / 25) δ x + δ * rowN_line (8498 / 15625) (14 / 25) x) -
          (2 * (8498 / 15625) - 4 / 9) * x * rowJ_line (14 / 25) δ x) =
        bernstein23 u v (115963953896 / 1483154296875) (4854227659 / 59326171875) (269832589 / 3164062500) (33626957 / 379687500) (292476549232 / 7415771484375) (13014877328 / 296630859375) (190300097 / 3955078125) (24757411 / 474609375) (5133328984 / 7415771484375) (1758616361 / 296630859375) (173237831 / 15820312500) (29924503 / 1898437500) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B2_prime_mem_box {δ x : ℝ} (hB : inBoxB2' δ x) :
    (87 / 125) ≤ crossing_B2' x (balancedCutoff_B2' δ x) ∧
      crossing_B2' x (balancedCutoff_B2' δ x) ≤ (181 / 250) := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := (9383 / 16000)) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (9383 / 16000) x := by linarith
  have hJ := rowJ_line_pos (g1 := (9383 / 16000)) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (9383 / 16000) δ x := by linarith
  have hDJ : 0 < rowD_line (9383 / 16000) x * rowJ_line (9383 / 16000) δ x := mul_pos hD0 hJ0
  set u := (δ - (69 / 200)) / (7 / 125)
  set v := (x - (12 / 25)) / (1 / 50)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (7 / 125))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 50))).mpr (by linarith)
  have hcr : crossing_B2' x (balancedCutoff_B2' δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (9383 / 16000) δ x + δ * rowN_line (2252051 / 4000000) (9383 / 16000) x) -
        (2 * (2252051 / 4000000) - 4 / 9) * x * rowJ_line (9383 / 16000) δ x) /
        (rowD_line (9383 / 16000) x * rowJ_line (9383 / 16000) δ x) := by
    unfold crossing_B2' balancedCutoff_B2' crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1626549432535069 / 84375000000000000)) (c01 := (1867164696031729 / 121500000000000000)) (c02 := (2696845813839709 / 233280000000000000)) (c03 := (4886365919261 / 622080000000000)) (c10 := (17570778310045373 / 421875000000000000)) (c11 := (22721989050072593 / 607500000000000000)) (c12 := (38799644380960253 / 1166400000000000000)) (c13 := (90927969523837 / 3110400000000000)) (c20 := (27008809457415401 / 421875000000000000)) (c21 := (36108154619986541 / 607500000000000000)) (c22 := (64115059692721961 / 1166400000000000000)) (c23 := (157424109451369 / 3110400000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (9383 / 16000) δ x + δ * rowN_line (2252051 / 4000000) (9383 / 16000) x) -
        (2 * (2252051 / 4000000) - 4 / 9) * x * rowJ_line (9383 / 16000) δ x) -
        (87 / 125) * (rowD_line (9383 / 16000) x * rowJ_line (9383 / 16000) δ x) =
        bernstein23 u v (1626549432535069 / 84375000000000000) (1867164696031729 / 121500000000000000) (2696845813839709 / 233280000000000000) (4886365919261 / 622080000000000) (17570778310045373 / 421875000000000000) (22721989050072593 / 607500000000000000) (38799644380960253 / 1166400000000000000) (90927969523837 / 3110400000000000) (27008809457415401 / 421875000000000000) (36108154619986541 / 607500000000000000) (64115059692721961 / 1166400000000000000) (157424109451369 / 3110400000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (260171424303847 / 5273437500000000)) (c01 := (791421696687479 / 15187500000000000)) (c02 := (780220180033 / 14238281250000)) (c03 := (278961426271 / 4860000000000)) (c10 := (656008583564999 / 26367187500000000)) (c11 := (2126464792320343 / 75937500000000000)) (c12 := (4418675477797 / 142382812500000)) (c13 := (825569947007 / 24300000000000)) (c20 := (11160045610763 / 26367187500000000)) (c21 := (295821101203291 / 75937500000000000)) (c22 := (32348411102 / 4449462890625)) (c23 := (256332762659 / 24300000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (181 / 250) * (rowD_line (9383 / 16000) x * rowJ_line (9383 / 16000) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (9383 / 16000) δ x + δ * rowN_line (2252051 / 4000000) (9383 / 16000) x) -
          (2 * (2252051 / 4000000) - 4 / 9) * x * rowJ_line (9383 / 16000) δ x) =
        bernstein23 u v (260171424303847 / 5273437500000000) (791421696687479 / 15187500000000000) (780220180033 / 14238281250000) (278961426271 / 4860000000000) (656008583564999 / 26367187500000000) (2126464792320343 / 75937500000000000) (4418675477797 / 142382812500000) (825569947007 / 24300000000000) (11160045610763 / 26367187500000000) (295821101203291 / 75937500000000000) (32348411102 / 4449462890625) (256332762659 / 24300000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B3_prime_mem_box {δ x : ℝ} (hB : inBoxB3' δ x) :
    (141 / 200) ≤ crossing_B3' x (balancedCutoff_B3' δ x) ∧
      crossing_B3' x (balancedCutoff_B3' δ x) ≤ (719 / 1000) := by
  rcases hB with ⟨hδ0, hδ1, hx0, hx1⟩
  have hD := rowD_line_pos (g1 := (48211 / 80000)) (x := x) (by norm_num) (by linarith) hx1
  have hD0 : 0 < rowD_line (48211 / 80000) x := by linarith
  have hJ := rowJ_line_pos (g1 := (48211 / 80000)) (δ := δ) (x := x) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by linarith) hx1
  have hJ0 : 0 < rowJ_line (48211 / 80000) δ x := by linarith
  have hDJ : 0 < rowD_line (48211 / 80000) x * rowJ_line (48211 / 80000) δ x := mul_pos hD0 hJ0
  set u := (δ - (46 / 125)) / (7 / 250)
  set v := (x - (99 / 200)) / (1 / 200)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (7 / 250))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 200))).mpr (by linarith)
  have hcr : crossing_B3' x (balancedCutoff_B3' δ x) =
      ((2 - 8 * x / 9) * (rowJ_line (48211 / 80000) δ x + δ * rowN_line (11493211 / 20000000) (48211 / 80000) x) -
        (2 * (11493211 / 20000000) - 4 / 9) * x * rowJ_line (48211 / 80000) δ x) /
        (rowD_line (48211 / 80000) x * rowJ_line (48211 / 80000) δ x) := by
    unfold crossing_B3' balancedCutoff_B3' crossing_line balancedCutoff_line
    field_simp [hD0.ne', hJ0.ne']
  rw [hcr, le_div_iff₀ hDJ, div_le_iff₀ hDJ]
  constructor
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (8635249069339931731 / 1200000000000000000000)) (c01 := (904991372000530007 / 144000000000000000000)) (c02 := (313742902509568267 / 58320000000000000000)) (c03 := (348447732208411 / 77760000000000000)) (c10 := (5473387902877217911 / 300000000000000000000)) (c11 := (14939941363814736083 / 864000000000000000000)) (c12 := (1906497748856860091 / 116640000000000000000)) (c13 := (2395822806270053 / 155520000000000000)) (c20 := (35151854153677811557 / 1200000000000000000000)) (c21 := (6112483623906573031 / 216000000000000000000)) (c22 := (99547177896705739 / 3645000000000000000)) (c23 := (1023687537030821 / 38880000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : ((2 - 8 * x / 9) * (rowJ_line (48211 / 80000) δ x + δ * rowN_line (11493211 / 20000000) (48211 / 80000) x) -
        (2 * (11493211 / 20000000) - 4 / 9) * x * rowJ_line (48211 / 80000) δ x) -
        (141 / 200) * (rowD_line (48211 / 80000) x * rowJ_line (48211 / 80000) δ x) =
        bernstein23 u v (8635249069339931731 / 1200000000000000000000) (904991372000530007 / 144000000000000000000) (313742902509568267 / 58320000000000000000) (348447732208411 / 77760000000000000) (5473387902877217911 / 300000000000000000000) (14939941363814736083 / 864000000000000000000) (1906497748856860091 / 116640000000000000000) (2395822806270053 / 155520000000000000) (35151854153677811557 / 1200000000000000000000) (6112483623906573031 / 216000000000000000000) (99547177896705739 / 3645000000000000000) (1023687537030821 / 38880000000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith
  · have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (5827870556202401567 / 240000000000000000000)) (c01 := (6494470116962905291 / 259200000000000000000)) (c02 := (33466597837299391 / 1296000000000000000)) (c03 := (137813096545709 / 5184000000000000)) (c10 := (763248820978575827 / 60000000000000000000)) (c11 := (7017225494288259293 / 518400000000000000000)) (c12 := (111552747196502029 / 7776000000000000000)) (c13 := (52355705315569 / 3456000000000000)) (c20 := (278120011626205049 / 240000000000000000000)) (c21 := (261377688662677001 / 129600000000000000000)) (c22 := (697059605287741 / 243000000000000000)) (c23 := (9627009700499 / 2592000000000000))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hid : (719 / 1000) * (rowD_line (48211 / 80000) x * rowJ_line (48211 / 80000) δ x) -
        ((2 - 8 * x / 9) * (rowJ_line (48211 / 80000) δ x + δ * rowN_line (11493211 / 20000000) (48211 / 80000) x) -
          (2 * (11493211 / 20000000) - 4 / 9) * x * rowJ_line (48211 / 80000) δ x) =
        bernstein23 u v (5827870556202401567 / 240000000000000000000) (6494470116962905291 / 259200000000000000000) (33466597837299391 / 1296000000000000000) (137813096545709 / 5184000000000000) (763248820978575827 / 60000000000000000000) (7017225494288259293 / 518400000000000000000) (111552747196502029 / 7776000000000000000) (52355705315569 / 3456000000000000) (278120011626205049 / 240000000000000000000) (261377688662677001 / 129600000000000000000) (697059605287741 / 243000000000000000) (9627009700499 / 2592000000000000) := by
      dsimp [u, v]; unfold bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
    linarith

theorem crossing_B1_prime_mem_box {δ x : ℝ} (hB : inBoxB1' δ x) :
    69 / 100 ≤ crossing_B1' x (balancedCutoff_B1' δ x) ∧
      crossing_B1' x (balancedCutoff_B1' δ x) ≤ 457 / 625 := by
  rcases hB with ha | hb
  · exact crossing_B1a_prime_mem_box ha
  · exact crossing_B1b_prime_mem_box hb

/-! ### Part 3: Sub-Farkas-Barrier Vertex `(869/2500, 29123/60000, 10021/60000)` at `69993 / 80000` -/

theorem lowBoundary_stage3_lever_vertex :
    lowBoundary (869 / 2500) (29123 / 60000) (10021 / 60000) = 69993 / 80000 := by
  unfold lowBoundary
  rw [show (869 : ℝ) / 2500 + 29123 / 60000 + 10021 / 60000 - 1 = 0 by ring, max_self]
  norm_num

theorem lowBoundaryGen_stage3_lever_vertex :
    lowBoundaryGen (869 / 2500) (29123 / 60000) (10021 / 60000) = 69993 / 80000 := by
  rw [lowBoundaryGen_eq_of_le (10021 / 60000) (by norm_num), lowBoundary_stage3_lever_vertex]

/-- `69993 / 80000 = 139986 / 160000` lies strictly below the unconstrained `ℝ³` Stage-3 Farkas
barrier `561033928895242 / 641243591037825`, the Stage-2 vertex `139987 / 160000`, and the Stage-1
Farkas barrier `14925581 / 17059187`. -/
theorem stage3_lever_beats_stage3_farkas_barrier :
    (69993 / 80000 : ℝ) = 139986 / 160000 ∧
    (69993 / 80000 : ℝ) < 561033928895242 / 641243591037825 ∧
    (561033928895242 / 641243591037825 : ℝ) < 139987 / 160000 ∧
    (139987 / 160000 : ℝ) < 14925581 / 17059187 ∧
    1 - (69993 / 80000 : ℝ) = 10007 / 80000 ∧
    (20013 / 160000 : ℝ) < 10007 / 80000 := by
  norm_num

theorem tupleExponent_reflectedAllowance_stage3_lever_vertex {d : ℝ} (hd : 0 ≤ d) :
    tupleExponent d (reflectedAllowance (49979 / 60000) (10021 / 60000) d) ≤ 0 :=
  tupleExponent_reflectedAllowance_nonpos hd (by norm_num)

def stage3MarginB3 (δ x : ℝ) : ℝ :=
  rowJ_line (48211 / 80000) δ x * (-(1 + δ) * (1 - 29123 / 60000) / 2 + 69993 / 80000 +
      (10021 / 60000) / 2 - (x * δ) * (10021 / 60000) -
      (1 - 869 / 2500 + 10021 / 60000) * (1 - δ / 2 - 1 / 6) - 1 / 600000) -
    (1 - 869 / 2500 + 10021 / 60000) * ((5 / 6 - δ) * δ * rowN_line (11493211 / 20000000) (48211 / 80000) x)

def stage3MarginB2 (δ x : ℝ) : ℝ :=
  rowJ_line (9383 / 16000) δ x * (-(1 + δ) * (1 - 29123 / 60000) / 2 + 69993 / 80000 +
      (10021 / 60000) / 2 - (x * δ) * (10021 / 60000) -
      (1 - 869 / 2500 + 10021 / 60000) * (1 - δ / 2 - 1 / 6) - 1 / 600000) -
    (1 - 869 / 2500 + 10021 / 60000) * ((5 / 6 - δ) * δ * rowN_line (2252051 / 4000000) (9383 / 16000) x)

def stage3MarginB1 (δ x : ℝ) : ℝ :=
  rowJ_line (14 / 25) δ x * (-(1 + δ) * (1 - 29123 / 60000) / 2 + 69993 / 80000 +
      (10021 / 60000) / 2 - (x * δ) * (10021 / 60000) -
      (1 - 869 / 2500 + 10021 / 60000) * (1 - δ / 2 - 1 / 6) - 1 / 600000) -
    (1 - 869 / 2500 + 10021 / 60000) * ((5 / 6 - δ) * δ * rowN_line (8498 / 15625) (14 / 25) x)

def stage3MarginOut (δ x : ℝ) : ℝ :=
  rowJ δ x * (-(1 + δ) * (1 - 29123 / 60000) / 2 + 69993 / 80000 +
      (10021 / 60000) / 2 - (x * δ) * (10021 / 60000) -
      (1 - 869 / 2500 + 10021 / 60000) * (1 - δ / 2 - 1 / 6) - 1 / 600000) -
    (1 - 869 / 2500 + 10021 / 60000) * ((5 / 6 - δ) * δ * rowP x / 2)

private def s3_a2_B3_all (z : ℝ) : ℝ := (425418380443 / 2160000000000) + (23335656281 / 36000000000) * z + (266955688027 / 540000000000) * z ^ 2 + (483122431 / 2700000000) * z ^ 3
private def s3_a1_B3_all (z : ℝ) : ℝ := (99156725897 / 1296000000000) + (139876209997 / 864000000000) * z + (13471746421 / 1296000000000) * z ^ 2
private def s3_rem_B3_all (z : ℝ) : ℝ := (530408103839750357 / 2239488000000000000000000) + (2590437946109586307709 / 3359232000000000000000000) * z + (3383316074347864117909 / 447897600000000000000000) * z ^ 2 + (9914917650632541832181 / 559872000000000000000000) * z ^ 3 + (9397497471263965003159 / 1679616000000000000000000) * z ^ 4

private lemma stage3MarginB3_nonneg_B3_all {δ x : ℝ} (hx : x ≤ (1 / 2)) :
    0 ≤ stage3MarginB3 δ x := by
  set z := (1 / 2) - x with hz_def
  have hz0 : 0 ≤ z := sub_nonneg.mpr hx
  have ha2 : 0 < s3_a2_B3_all z := by unfold s3_a2_B3_all; positivity
  have hrem : 0 ≤ s3_rem_B3_all z := by unfold s3_rem_B3_all; positivity
  have hid : s3_a2_B3_all z * stage3MarginB3 δ x =
      (s3_a2_B3_all z * δ - s3_a1_B3_all z) ^ 2 + s3_rem_B3_all z := by
    have hx_eq : x = (1 / 2) - z := by linarith only [hz_def]
    rw [hx_eq]
    unfold stage3MarginB3 rowJ_line rowD_line rowP_line rowN_line s3_a2_B3_all s3_a1_B3_all s3_rem_B3_all
    ring
  have hprod : 0 ≤ s3_a2_B3_all z * stage3MarginB3 δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private def s3_a2_B2_bot (z : ℝ) : ℝ := (657031680839 / 3200000000000) + (13994352309343 / 21600000000000) * z + (6604479217 / 13500000000) * z ^ 2 + (94027043 / 540000000) * z ^ 3
private def s3_a1_B2_bot (z : ℝ) : ℝ := (90595952185621 / 1152000000000000) + (4125041482439 / 25920000000000) * z + (2788774289 / 259200000000) * z ^ 2
private def s3_rem_B2_bot (z : ℝ) : ℝ := (1295999858589058767624359 / 1327104000000000000000000000000) + (13887713188197162438973481 / 14929920000000000000000000000) * z + (3605234942460513177554579 / 447897600000000000000000000) * z ^ 2 + (57686782692815720952829 / 3359232000000000000000000) * z ^ 3 + (359313408245443956079 / 67184640000000000000000) * z ^ 4

private lemma stage3MarginB2_nonneg_B2_bot {δ x : ℝ} (hx : x ≤ (99 / 200)) :
    0 ≤ stage3MarginB2 δ x := by
  set z := (99 / 200) - x with hz_def
  have hz0 : 0 ≤ z := sub_nonneg.mpr hx
  have ha2 : 0 < s3_a2_B2_bot z := by unfold s3_a2_B2_bot; positivity
  have hrem : 0 ≤ s3_rem_B2_bot z := by unfold s3_rem_B2_bot; positivity
  have hid : s3_a2_B2_bot z * stage3MarginB2 δ x =
      (s3_a2_B2_bot z * δ - s3_a1_B2_bot z) ^ 2 + s3_rem_B2_bot z := by
    have hx_eq : x = (99 / 200) - z := by linarith only [hz_def]
    rw [hx_eq]
    unfold stage3MarginB2 rowJ_line rowD_line rowP_line rowN_line s3_a2_B2_bot s3_a1_B2_bot s3_rem_B2_bot
    ring
  have hprod : 0 ≤ s3_a2_B2_bot z * stage3MarginB2 δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private def s3_a2_B1_bot (z : ℝ) : ℝ := (78585387967 / 351562500000) + (27566256359 / 42187500000) * z + (204077531 / 421875000) * z ^ 2 + (70147 / 421875) * z ^ 3
private def s3_a1_B1_bot (z : ℝ) : ℝ := (140381570609 / 1687500000000) + (15666104279 / 101250000000) * z + (11414351 / 1012500000) * z ^ 2
private def s3_rem_B1_bot (z : ℝ) : ℝ := (5037557959847193373 / 949218750000000000000000) + (38054203524602476613 / 28476562500000000000000) * z + (31266793371842975017 / 3417187500000000000000) * z ^ 2 + (843358079672280571 / 51257812500000000000) * z ^ 3 + (5081380057638799 / 1025156250000000000) * z ^ 4

private lemma stage3MarginB1_nonneg_B1_bot {δ x : ℝ} (hx : x ≤ (12 / 25)) :
    0 ≤ stage3MarginB1 δ x := by
  set z := (12 / 25) - x with hz_def
  have hz0 : 0 ≤ z := sub_nonneg.mpr hx
  have ha2 : 0 < s3_a2_B1_bot z := by unfold s3_a2_B1_bot; positivity
  have hrem : 0 ≤ s3_rem_B1_bot z := by unfold s3_rem_B1_bot; positivity
  have hid : s3_a2_B1_bot z * stage3MarginB1 δ x =
      (s3_a2_B1_bot z * δ - s3_a1_B1_bot z) ^ 2 + s3_rem_B1_bot z := by
    have hx_eq : x = (12 / 25) - z := by linarith only [hz_def]
    rw [hx_eq]
    unfold stage3MarginB1 rowJ_line rowD_line rowP_line rowN_line s3_a2_B1_bot s3_a1_B1_bot s3_rem_B1_bot
    ring
  have hprod : 0 ≤ s3_a2_B1_bot z * stage3MarginB1 δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private def s3_a2_Out_bot (z : ℝ) : ℝ := (31493443 / 120000000) + (8898829 / 13500000) * z + (1258871 / 2700000) * z ^ 2 + (10021 / 67500) * z ^ 3
private def s3_a1_Out_bot (z : ℝ) : ℝ := (133383421 / 1440000000) + (5846573 / 40500000) * z + (394579 / 32400000) * z ^ 2
private def s3_rem_Out_bot (z : ℝ) : ℝ := (16559503076959 / 2073600000000000000) + (276571045713343 / 116640000000000000) * z + (777588015627719 / 69984000000000000) * z ^ 2 + (38698450381157 / 2624400000000000) * z ^ 3 + (4324628369959 / 1049760000000000) * z ^ 4

private lemma stage3MarginOut_nonneg_Out_bot {δ x : ℝ} (hx : x ≤ (9 / 20)) :
    0 ≤ stage3MarginOut δ x := by
  set z := (9 / 20) - x with hz_def
  have hz0 : 0 ≤ z := sub_nonneg.mpr hx
  have ha2 : 0 < s3_a2_Out_bot z := by unfold s3_a2_Out_bot; positivity
  have hrem : 0 ≤ s3_rem_Out_bot z := by unfold s3_rem_Out_bot; positivity
  have hid : s3_a2_Out_bot z * stage3MarginOut δ x =
      (s3_a2_Out_bot z * δ - s3_a1_Out_bot z) ^ 2 + s3_rem_Out_bot z := by
    have hx_eq : x = (9 / 20) - z := by linarith only [hz_def]
    rw [hx_eq]
    unfold stage3MarginOut rowJ rowD rowP s3_a2_Out_bot s3_a1_Out_bot s3_rem_Out_bot
    ring
  have hprod : 0 ≤ s3_a2_Out_bot z * stage3MarginOut δ x := by
    rw [hid]; exact add_nonneg (sq_nonneg _) hrem
  exact nonneg_of_mul_nonneg_right hprod ha2

private lemma stage3MarginOut_nonneg_Out_L {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ (33 / 100)) (hx0 : (9 / 20) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginOut δ x := by
  set u := δ / (33 / 100)
  set v := (x - (9 / 20)) / (1 / 20)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (33 / 100))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 20))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (2827207 / 86400000)) (c01 := (9402107 / 291600000)) (c02 := (74099123 / 2332800000)) (c03 := (2432713 / 77760000)) (c10 := (931076321 / 432000000000)) (c11 := (28811367299 / 11664000000000)) (c12 := (3244461061 / 1166400000000)) (c13 := (60064651 / 19440000000)) (c20 := (1820175893 / 10800000000000)) (c21 := (4721402719 / 58320000000000)) (c22 := (84543067 / 2916000000000)) (c23 := (2064889 / 194400000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginOut δ x = bernstein23 u v (2827207 / 86400000) (9402107 / 291600000) (74099123 / 2332800000) (2432713 / 77760000) (931076321 / 432000000000) (28811367299 / 11664000000000) (3244461061 / 1166400000000) (60064651 / 19440000000) (1820175893 / 10800000000000) (4721402719 / 58320000000000) (84543067 / 2916000000000) (2064889 / 194400000000) := by
    dsimp [u, v]; unfold stage3MarginOut bernstein23 rowJ rowD rowP; ring
  linarith

private lemma stage3MarginOut_nonneg_Out_M {δ x : ℝ}
    (hδ0 : (2 / 5) ≤ δ) (hδ1 : δ ≤ (207 / 500)) (hx0 : (9 / 20) ≤ x) (hx1 : x ≤ (47 / 100)) :
    0 ≤ stage3MarginOut δ x := by
  set u := (δ - (2 / 5)) / (7 / 500)
  set v := (x - (9 / 20)) / (1 / 50)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (7 / 500))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 50))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (33029641 / 54000000000)) (c01 := (3548819861 / 7290000000000)) (c02 := (13508396303 / 36450000000000)) (c03 := (15968286923 / 60750000000000)) (c10 := (8473364267 / 10800000000000)) (c11 := (945632247997 / 1458000000000000)) (c12 := (3802214834101 / 7290000000000000)) (c13 := (4900413123211 / 12150000000000000)) (c20 := (272408616713 / 270000000000000)) (c21 := (31381080155143 / 36450000000000000)) (c22 := (131631840796399 / 182250000000000000)) (c23 := (180030061770169 / 303750000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginOut δ x = bernstein23 u v (33029641 / 54000000000) (3548819861 / 7290000000000) (13508396303 / 36450000000000) (15968286923 / 60750000000000) (8473364267 / 10800000000000) (945632247997 / 1458000000000000) (3802214834101 / 7290000000000000) (4900413123211 / 12150000000000000) (272408616713 / 270000000000000) (31381080155143 / 36450000000000000) (131631840796399 / 182250000000000000) (180030061770169 / 303750000000000000) := by
    dsimp [u, v]; unfold stage3MarginOut bernstein23 rowJ rowD rowP; ring
  linarith

private lemma stage3MarginOut_nonneg_Out_R {δ x : ℝ}
    (hδ0 : (207 / 500) ≤ δ) (hδ1 : δ ≤ (5 / 6)) (hx0 : (9 / 20) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginOut δ x := by
  set u := (δ - (207 / 500)) / (629 / 1500)
  set v := (x - (9 / 20)) / (1 / 20)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (629 / 1500))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 20))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (272408616713 / 270000000000000)) (c01 := (931598220139 / 1458000000000000)) (c02 := (23851634317 / 72900000000000)) (c03 := (342241729 / 4860000000000)) (c10 := (16694075339 / 2160000000000)) (c11 := (376772806121 / 58320000000000)) (c12 := (30988490969 / 5832000000000)) (c13 := (34680967 / 8100000000)) (c20 := (6544483 / 108000000)) (c21 := (658999793 / 11664000000)) (c22 := (61414531 / 1166400000)) (c23 := (79457 / 1620000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginOut δ x = bernstein23 u v (272408616713 / 270000000000000) (931598220139 / 1458000000000000) (23851634317 / 72900000000000) (342241729 / 4860000000000) (16694075339 / 2160000000000) (376772806121 / 58320000000000) (30988490969 / 5832000000000) (34680967 / 8100000000) (6544483 / 108000000) (658999793 / 11664000000) (61414531 / 1166400000) (79457 / 1620000) := by
    dsimp [u, v]; unfold stage3MarginOut bernstein23 rowJ rowD rowP; ring
  linarith

private lemma stage3MarginB1_nonneg_B1_L {δ x : ℝ}
    (hδ0 : (33 / 100) ≤ δ) (hδ1 : δ ≤ (69 / 200)) (hx0 : (12 / 25) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginB1 δ x := by
  set u := (δ - (33 / 100)) / (3 / 200)
  set v := (x - (12 / 25)) / (1 / 50)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (3 / 200))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 50))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (6660657229721 / 15820312500000000)) (c01 := (241254784475647 / 569531250000000000)) (c02 := (492322452139 / 1139062500000000)) (c03 := (135690924673 / 303750000000000)) (c10 := (35395152259837 / 126562500000000000)) (c11 := (314561451647921 / 1139062500000000000)) (c12 := (2542201212833 / 9112500000000000)) (c13 := (174946649339 / 607500000000000)) (c20 := (23870463107233 / 126562500000000000)) (c21 := (405571297579903 / 2278125000000000000)) (c22 := (1586402099297 / 9112500000000000)) (c23 := (214610842777 / 1215000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginB1 δ x = bernstein23 u v (6660657229721 / 15820312500000000) (241254784475647 / 569531250000000000) (492322452139 / 1139062500000000) (135690924673 / 303750000000000) (35395152259837 / 126562500000000000) (314561451647921 / 1139062500000000000) (2542201212833 / 9112500000000000) (174946649339 / 607500000000000) (23870463107233 / 126562500000000000) (405571297579903 / 2278125000000000000) (1586402099297 / 9112500000000000) (214610842777 / 1215000000000000) := by
    dsimp [u, v]; unfold stage3MarginB1 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

private lemma stage3MarginB1_nonneg_B1_R {δ x : ℝ}
    (hδ0 : (401 / 1000) ≤ δ) (hδ1 : δ ≤ (207 / 500)) (hx0 : (12 / 25) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginB1 δ x := by
  set u := (δ - (401 / 1000)) / (13 / 1000)
  set v := (x - (12 / 25)) / (1 / 50)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (13 / 1000))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 50))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (663480259175353 / 3164062500000000000)) (c01 := (7555511172696823 / 56953125000000000000)) (c02 := (14761624152377 / 227812500000000000)) (c03 := (178745161057 / 30375000000000000)) (c10 := (928670122828717 / 3164062500000000000)) (c11 := (5899662626231711 / 28476562500000000000)) (c12 := (29690612654753 / 227812500000000000)) (c13 := (952925047949 / 15187500000000000)) (c20 := (82086772598743 / 197753906250000000)) (c21 := (4538180452017127 / 14238281250000000000)) (c22 := (1652896911631 / 7119140625000000)) (c23 := (1178582161993 / 7593750000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginB1 δ x = bernstein23 u v (663480259175353 / 3164062500000000000) (7555511172696823 / 56953125000000000000) (14761624152377 / 227812500000000000) (178745161057 / 30375000000000000) (928670122828717 / 3164062500000000000) (5899662626231711 / 28476562500000000000) (29690612654753 / 227812500000000000) (952925047949 / 15187500000000000) (82086772598743 / 197753906250000000) (4538180452017127 / 14238281250000000000) (1652896911631 / 7119140625000000) (1178582161993 / 7593750000000000) := by
    dsimp [u, v]; unfold stage3MarginB1 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

private lemma stage3MarginB2_nonneg_B2_L {δ x : ℝ}
    (hδ0 : (69 / 200) ≤ δ) (hδ1 : δ ≤ (46 / 125)) (hx0 : (99 / 200) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginB2 δ x := by
  set u := (δ - (69 / 200)) / (23 / 1000)
  set v := (x - (99 / 200)) / (1 / 200)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (23 / 1000))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 200))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (1042100536075463 / 3456000000000000000)) (c01 := (1417069263388709843 / 4665600000000000000000)) (c02 := (1429278127576387 / 4665600000000000000)) (c03 := (48115007645687 / 155520000000000000)) (c10 := (2108049668608381 / 17280000000000000000)) (c11 := (1419733674082643873 / 11664000000000000000000)) (c12 := (2843650814070239 / 23328000000000000000)) (c13 := (11909804112083 / 97200000000000000)) (c20 := (68943230962823 / 1350000000000000000)) (c21 := (87034882923624833 / 1822500000000000000000)) (c22 := (655058750191151 / 14580000000000000000)) (c23 := (10348049653013 / 243000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginB2 δ x = bernstein23 u v (1042100536075463 / 3456000000000000000) (1417069263388709843 / 4665600000000000000000) (1429278127576387 / 4665600000000000000) (48115007645687 / 155520000000000000) (2108049668608381 / 17280000000000000000) (1419733674082643873 / 11664000000000000000000) (2843650814070239 / 23328000000000000000) (11909804112083 / 97200000000000000) (68943230962823 / 1350000000000000000) (87034882923624833 / 1822500000000000000000) (655058750191151 / 14580000000000000000) (10348049653013 / 243000000000000000) := by
    dsimp [u, v]; unfold stage3MarginB2 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

private lemma stage3MarginB2_nonneg_B2_R {δ x : ℝ}
    (hδ0 : (99 / 250) ≤ δ) (hδ1 : δ ≤ (401 / 1000)) (hx0 : (99 / 200) ≤ x) (hx1 : x ≤ (1 / 2)) :
    0 ≤ stage3MarginB2 δ x := by
  set u := (δ - (99 / 250)) / (1 / 200)
  set v := (x - (99 / 200)) / (1 / 200)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by norm_num)
  have hu1 : u ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 200))).mpr (by linarith)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (by norm_num)
  have hv1 : v ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 200))).mpr (by linarith)
  have hp := bernstein23_nonneg hu0 hu1 hv0 hv1 (c00 := (425044243465681 / 10800000000000000000)) (c01 := (101319623205144619 / 3645000000000000000000)) (c02 := (122516558311867 / 7290000000000000000)) (c03 := (48449914531 / 7593750000000000)) (c10 := (4551785535770513 / 86400000000000000000)) (c11 := (2350985141932217899 / 58320000000000000000000)) (c12 := (3326206216767907 / 116640000000000000000)) (c13 := (16810126098383 / 972000000000000000)) (c20 := (6146713508381903 / 86400000000000000000)) (c21 := (6757284015059180363 / 116640000000000000000000)) (c22 := (5284582049233867 / 116640000000000000000)) (c23 := (129318303616367 / 3888000000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hid : stage3MarginB2 δ x = bernstein23 u v (425044243465681 / 10800000000000000000) (101319623205144619 / 3645000000000000000000) (122516558311867 / 7290000000000000000) (48449914531 / 7593750000000000) (4551785535770513 / 86400000000000000000) (2350985141932217899 / 58320000000000000000000) (3326206216767907 / 116640000000000000000) (16810126098383 / 972000000000000000) (6146713508381903 / 86400000000000000000) (6757284015059180363 / 116640000000000000000000) (5284582049233867 / 116640000000000000000) (129318303616367 / 3888000000000000000) := by
    dsimp [u, v]; unfold stage3MarginB2 bernstein23 rowJ_line rowD_line rowP_line rowN_line; ring
  linarith

/-- **Sub-Farkas-barrier Stage-3 lever-arm endpoint certificate (`≤ -1 / 600000` at `69993 / 80000`).** -/
theorem endpoint_certificate_stage3_lever_vertex {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
      δ (x * δ) (rowCountStage3 δ x) ≤ -(1 / 600000) := by
  unfold rowCountStage3
  split_ifs with hB3 hB2 hB1
  · have hJ := rowJ_line_pos (g1 := 48211 / 80000) (by norm_num) (by norm_num) hδ0 hδ1 hx0 hx1
    have hJ0 : 0 < rowJ_line (48211 / 80000) δ x := by linarith
    have hM := stage3MarginB3_nonneg_B3_all (δ := δ) hx1
    have hid : endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ (x * δ) (rowCount_B3' δ x) + 1 / 600000 =
        -(stage3MarginB3 δ x / rowJ_line (48211 / 80000) δ x) := by
      unfold endpointExponent rowCount_B3' rowCount_line stage3MarginB3
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage3MarginB3 δ x / rowJ_line (48211 / 80000) δ x := div_nonneg hM hJ0.le
    linarith
  · rcases hB2 with ⟨hd69, hd401, hx12, _⟩
    have hJ := rowJ_line_pos (g1 := 9383 / 16000) (by norm_num) (by norm_num) hδ0 hδ1 hx0 hx1
    have hJ0 : 0 < rowJ_line (9383 / 16000) δ x := by linarith
    have hM : 0 ≤ stage3MarginB2 δ x := by
      rcases le_or_gt x (99 / 200) with hx99 | hx99
      · exact stage3MarginB2_nonneg_B2_bot hx99
      · rcases le_or_gt δ (46 / 125) with hd46 | hd46
        · exact stage3MarginB2_nonneg_B2_L hd69 hd46 hx99.le hx1
        · have hd99 : 99 / 250 ≤ δ := by
            by_contra hlt; exact hB3 ⟨hd46.le, le_of_not_ge hlt, hx99.le, hx1⟩
          exact stage3MarginB2_nonneg_B2_R hd99 hd401 hx99.le hx1
    have hid : endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ (x * δ) (rowCount_B2' δ x) + 1 / 600000 =
        -(stage3MarginB2 δ x / rowJ_line (9383 / 16000) δ x) := by
      unfold endpointExponent rowCount_B2' rowCount_line stage3MarginB2
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage3MarginB2 δ x / rowJ_line (9383 / 16000) δ x := div_nonneg hM hJ0.le
    linarith
  · obtain ⟨hd33, hd207, _, _⟩ := inBoxB1'_bounds hB1
    have hJ := rowJ_line_pos (g1 := 14 / 25) (by norm_num) (by norm_num) hδ0 hδ1 hx0 hx1
    have hJ0 : 0 < rowJ_line (14 / 25) δ x := by linarith
    have hM : 0 ≤ stage3MarginB1 δ x := by
      rcases le_or_gt x (12 / 25) with hx12 | hx12
      · exact stage3MarginB1_nonneg_B1_bot hx12
      · rcases le_or_gt δ (69 / 200) with hd69 | hd69
        · exact stage3MarginB1_nonneg_B1_L hd33 hd69 hx12.le hx1
        · have hd401 : 401 / 1000 ≤ δ := by
            by_contra hlt; exact hB2 ⟨hd69.le, le_of_not_ge hlt, hx12.le, hx1⟩
          exact stage3MarginB1_nonneg_B1_R hd401 hd207 hx12.le hx1
    have hid : endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ (x * δ) (rowCount_B1' δ x) + 1 / 600000 =
        -(stage3MarginB1 δ x / rowJ_line (14 / 25) δ x) := by
      unfold endpointExponent rowCount_B1' rowCount_line stage3MarginB1
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage3MarginB1 δ x / rowJ_line (14 / 25) δ x := div_nonneg hM hJ0.le
    linarith
  · have hJ := rowJ_pos hδ0 hδ1 hx1
    have hJ0 : 0 < rowJ δ x := by linarith
    have hM : 0 ≤ stage3MarginOut δ x := by
      rcases le_or_gt x (9 / 20) with hx920 | hx920
      · exact stage3MarginOut_nonneg_Out_bot hx920
      · rcases le_or_gt δ (33 / 100) with hd33 | hd33
        · exact stage3MarginOut_nonneg_Out_L hδ0 hd33 hx920.le hx1
        · rcases lt_or_ge (207 / 500) δ with hd207 | hd207
          · exact stage3MarginOut_nonneg_Out_R hd207.le hδ1 hx920.le hx1
          · have hx47 : x ≤ 47 / 100 := by
              by_contra hgt
              exact hB1 (Or.inr ⟨hd33.le, hd207, (not_le.mp hgt).le, hx1⟩)
            have hd25 : 2 / 5 ≤ δ := by
              by_contra hlt
              exact hB1 (Or.inl ⟨hd33.le, (not_le.mp hlt).le, hx920.le, hx1⟩)
            exact stage3MarginOut_nonneg_Out_M hd25 hd207 hx920.le hx47
    have hid : endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ (x * δ) (rowCount δ x) + 1 / 600000 = -(stage3MarginOut δ x / rowJ δ x) := by
      unfold endpointExponent rowCount stage3MarginOut
      field_simp [hJ0.ne']; ring
    have hq : 0 ≤ stage3MarginOut δ x / rowJ δ x := div_nonneg hM hJ0.le
    linarith

theorem rowCountStage3_slope_bounds {δ x : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ rowCountStage3 δ x + δ / 2 - 17 / 50 ∧
      rowCountStage3 δ x + δ / 2 - 17 / 50 ≤ 3 := by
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
  unfold rowCountStage3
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

/-- Balanced-bin row-exponent certificate across `d ≤ 9833 / 12000 + ζ`
(`9833 / 12000 = 49165 / 60000 = 1 - 869 / 2500 + 10021 / 60000`). -/
theorem rowExponent_balanced_stage3_lever_vertex {δ x d ζ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 5 / 6)
    (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (_hζ : 0 ≤ ζ) (hd : d ≤ 9833 / 12000 + ζ) :
    rowExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000) (17 / 50)
      δ (x * δ) (rowCountStage3 δ x) d ≤ -(1 / 600000) + 3 * ζ := by
  have htop := endpoint_certificate_stage3_lever_vertex hδ0 hδ hx0 hx
  have hsl := rowCountStage3_slope_bounds hδ0 hδ hx0 hx
  have hrel : rowExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000) (17 / 50)
      δ (x * δ) (rowCountStage3 δ x) d =
      endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ (x * δ) (rowCountStage3 δ x) +
      (d - 9833 / 12000) * (rowCountStage3 δ x + δ / 2 - 17 / 50) := by
    unfold rowExponent endpointExponent; ring
  rw [hrel]
  rcases le_total d (9833 / 12000) with hd0 | hd0
  · have hnonpos : (d - 9833 / 12000) * (rowCountStage3 δ x + δ / 2 - 17 / 50) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hsl.1])
    linarith
  · have hbd : (d - 9833 / 12000) * (rowCountStage3 δ x + δ / 2 - 17 / 50) ≤ 3 * ζ := by
      nlinarith [hsl.1, hsl.2]
    linarith

theorem endpoint_high_delta_stage3_lever_vertex {δ q : ℝ} (hδ0 : 5 / 6 ≤ δ) (_hδ1 : δ ≤ 1)
    (hq : q ≤ δ / 2) :
    endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
      δ q (1 - δ) ≤ -(7 / 100) := by
  unfold endpointExponent; linarith

theorem rowExponent_high_delta_stage3_lever_vertex {δ q d ζ : ℝ} (hδ0 : 5 / 6 ≤ δ) (hδ1 : δ ≤ 1)
    (hq : q ≤ δ / 2) (_hζ : 0 ≤ ζ) (hd : d ≤ 9833 / 12000 + ζ) :
    rowExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000) (17 / 50)
      δ q (1 - δ) d ≤ -(7 / 100) + ζ := by
  have htop := endpoint_high_delta_stage3_lever_vertex hδ0 hδ1 hq
  have hrel : rowExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000) (17 / 50)
      δ q (1 - δ) d =
      endpointExponent (869 / 2500) (29123 / 60000) (10021 / 60000) (69993 / 80000)
        δ q (1 - δ) +
      (d - 9833 / 12000) * (33 / 50 - δ / 2) := by
    unfold rowExponent endpointExponent; ring
  rw [hrel]
  rcases le_total d (9833 / 12000) with hd0 | hd0
  · have hnonpos : (d - 9833 / 12000) * (33 / 50 - δ / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  · have hbd : (d - 9833 / 12000) * (33 / 50 - δ / 2) ≤ ζ := by nlinarith
    linarith

/-- Unconstrained `ℝ³` Farkas two-bin identity for `rowCountStage3` at `δ₁ = 172 / 443`,
`δ₂ = 311 / 801`, placing the new unconstrained `ℝ³` Farkas barrier at
`124258214343852309221 / 142023674191111150119` (within `5.18 × 10⁻⁷` of `69993 / 80000`). -/
theorem stage3_lever_farkas_two_bin_identity (lx ly ℓ σ₀ : ℝ) :
    (38458494806740962924 / 47341224730370383373 : ℝ) * (5 / 6 + (lx + ly) / 12 - ℓ / 6) +
      (8882729923629420449 / 142023674191111150119 : ℝ) * (lx + ly + ℓ - 1) +
      (3915746943705841424 / 47341224730370383373 : ℝ) *
        (endpointExponent lx ly ℓ σ₀ (172 / 443) (86 / 443)
          (rowCountStage3 (172 / 443) (1 / 2)) + σ₀) +
      (4966982979923579025 / 47341224730370383373 : ℝ) *
        (endpointExponent lx ly ℓ σ₀ (311 / 801) (311 / 1602)
          (rowCountStage3 (311 / 801) (1 / 2)) + σ₀) =
      124258214343852309221 / 142023674191111150119 := by
  have hB1 : inBoxB3' (172 / 443) (1 / 2) := by unfold inBoxB3'; norm_num
  have hB2 : inBoxB3' (311 / 801) (1 / 2) := by unfold inBoxB3'; norm_num
  have hv1 : rowCountStage3 (172 / 443) (1 / 2) = rowCount_B3' (172 / 443) (1 / 2) := by
    rw [rowCountStage3, if_pos hB1]
  have hv2 : rowCountStage3 (311 / 801) (1 / 2) = rowCount_B3' (311 / 801) (1 / 2) := by
    rw [rowCountStage3, if_pos hB2]
  rw [hv1, hv2]
  have hc1 : rowCount_B3' (172 / 443) (1 / 2) =
      rowCount_line (11493211 / 20000000) (48211 / 80000) (172 / 443) (1 / 2) := rfl
  have hc2 : rowCount_B3' (311 / 801) (1 / 2) =
      rowCount_line (11493211 / 20000000) (48211 / 80000) (311 / 801) (1 / 2) := rfl
  unfold rowCount_B3' rowCount_line rowJ_line rowD_line rowP_line rowN_line endpointExponent
  norm_num
  ring

end

end GaloisForLFunctions.FamilyContinuationTheory.Budget
