import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.Stage2BudgetCertificates
import GaloisForLFunctions.MetaplecticMobiusDescent.Hecke.SubFarkasDetectorRowCounts

/-!
# Stage-2 Detector Row Counts Across Nested Critical Boxes `B₃ ⊂ B₂ ⊂ B₁`

Combines the `(9/2 + 12 Δ, 2)` raw moment bundle `Moments` with the three-stage complete-factor
inverse-marked capacity envelope across `B₃ ⊂ B₂ ⊂ B₁`:

* Stage 1 (`B₁ = [33/100, 207/500] × [47/100, 1/2]`):
  `∑ s ∈ selected, F.widths s < 54113/100000 - (89/160) F.r` on `69/100 ≤ F.r ≤ 457/625`,
  meeting `(1 - F.r)/2` continuously at `F.r = 457/625`.
* Stage 2 (`B₂ = [17/50, 203/500] × [49/100, 1/2]`):
  `∑ s ∈ selected, F.widths s < 11257/20000 - (469/800) F.r` on `139/200 ≤ F.r ≤ 181/250`,
  meeting the Stage-1 line continuously at `F.r = 181/250`.
* Stage 3 (`B₃ = [9/25, 971/2500] × [1999/4000, 1/2]`):
  `∑ s ∈ selected, F.widths s < 727687/1250000 - (2453/4000) F.r` on `88/125 ≤ F.r ≤ 1787/2500`,
  meeting the Stage-2 line continuously at `F.r = 1787/2500`.

Main theorems:
* `count_from_raw_moments_stage2`: establishes `(F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
  U ^ (Budget.rowCountStage2 δ x + Δ / 4 + 159 ε + εm + F.mesh + 7 ν)` at `cutoffStage2 δ q`.
* `adaptive_source_count_from_raw_moments_stage2` and
  `actual_nonfloor_class_from_raw_moments_stage2`: propagate `MomentsStage2` into the nonfloor
  central cube amplitude-class bound.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators Classical Topology ContDiff SchwartzMap ComplexConjugate

namespace GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

open Eisenstein CubicJacobi CubicRamified CompletedGauss CanonicalRowCompletion SchwartzPlanePoisson
open GaloisForLFunctions.FamilyContinuationTheory

namespace HeckeDetectorRowCount

/-- Inverse count exponent `1 - δ r - 2 δ x (g0 - g1 r)` for a linear capacity bound `g0 - g1 r`. -/
def inverseExponent_line (g0 g1 δ x r : ℝ) : ℝ :=
  1 - δ * (2 * g0 * x + (1 - 2 * g1 * x) * r)

/-- Short count exponent at witness cutoff `t` for a linear inverse capacity bound `g0 - g1 r`. -/
def shortExponent_line (g0 g1 δ x t : ℝ) : ℝ :=
  inverseExponent_line g0 g1 δ x (Budget.crossing_line g0 g1 x t)

theorem crossing_line_sub_bounds {g0 g1 x t : ℝ}
    (_hg0_lo : 1 / 2 ≤ g0) (_hg0_hi : g0 ≤ 3 / 5)
    (_hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20)
    (hgap : 4 * g1 / 3 + 4 / 27 ≤ 2 * g0)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (ht : 1 ≤ t) (_ht' : t ≤ 3 / 2) :
    1 / 3 ≤ t - Budget.crossing_line g0 g1 x t := by
  have hd : 0 < Budget.rowD_line g1 x :=
    lt_of_lt_of_le (by norm_num) (Budget.rowD_line_pos hg1_hi hx hx')
  have hm : 0 ≤ 1 - 2 * g1 * x := by nlinarith
  have hmt := mul_le_mul_of_nonneg_left ht hm
  have he : t - Budget.crossing_line g0 g1 x t =
      ((1 - 2 * g1 * x) * t + (2 * g0 - 4 / 9) * x) / Budget.rowD_line g1 x := by
    unfold Budget.crossing_line
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    unfold Budget.rowD_line
    ring
  rw [he]
  apply (le_div_iff₀ hd).mpr
  unfold Budget.rowD_line
  nlinarith

lemma plain_at_crossing_line (g0 g1 δ x t : ℝ) (hd : Budget.rowD_line g1 x ≠ 0) :
    plainExponent δ x t (Budget.crossing_line g0 g1 x t) = shortExponent_line g0 g1 δ x t := by
  unfold plainExponent shortExponent_line inverseExponent_line Budget.crossing_line
  field_simp [hd]
  unfold Budget.rowD_line
  ring

theorem inverseExponent_line_anti {g0 g1 δ x r₁ r₂ : ℝ}
    (hδ : 0 ≤ δ) (hg1_hi : g1 ≤ 13 / 20) (_hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hr : r₁ ≤ r₂) :
    inverseExponent_line g0 g1 δ x r₂ ≤ inverseExponent_line g0 g1 δ x r₁ := by
  unfold inverseExponent_line
  have hm : 0 ≤ 1 - 2 * g1 * x := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hr hm
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hh)]

theorem plain_le_shortExponent_line {g0 g1 δ x t r : ℝ}
    (hδ : 0 ≤ δ) (hg1_hi : g1 ≤ 13 / 20) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hr : r ≤ Budget.crossing_line g0 g1 x t) :
    plainExponent δ x t r ≤ shortExponent_line g0 g1 δ x t := by
  have hd : Budget.rowD_line g1 x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (Budget.rowD_line_pos hg1_hi hx hx'))
  rw [← plain_at_crossing_line g0 g1 δ x t hd]
  unfold plainExponent
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 - 8 * x / 9 by linarith)
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hh)]

theorem balanced_count_identity_line {g0 g1 δ x : ℝ}
    (_hg0_lo : 1 / 2 ≤ g0) (_hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 5 / 6) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    max (shortExponent_line g0 g1 δ x (Budget.balancedCutoff_line g0 g1 δ x))
        (longExponent δ (Budget.balancedCutoff_line g0 g1 δ x)) =
      Budget.rowCount_line g0 g1 δ x := by
  have hD0 : 0 < Budget.rowD_line g1 x :=
    lt_of_lt_of_le (by norm_num) (Budget.rowD_line_pos hg1_hi hx hx')
  have hJ := Budget.rowJ_line_pos hg1_lo hg1_hi hδ hδ' hx hx'
  have hJ0 : 0 < Budget.rowJ_line g1 δ x := by linarith
  have hl : longExponent δ (Budget.balancedCutoff_line g0 g1 δ x) =
      Budget.rowCount_line g0 g1 δ x := by
    unfold longExponent Budget.balancedCutoff_line Budget.rowCount_line
    field_simp [hJ0.ne']
    ring
  have hs : shortExponent_line g0 g1 δ x (Budget.balancedCutoff_line g0 g1 δ x) =
      Budget.rowCount_line g0 g1 δ x := by
    unfold shortExponent_line inverseExponent_line Budget.crossing_line
      Budget.balancedCutoff_line Budget.rowCount_line
    field_simp [hD0.ne', hJ0.ne']
    unfold Budget.rowJ_line Budget.rowD_line Budget.rowP_line Budget.rowN_line
    ring
  rw [hl, hs, max_self]

theorem rowCount_line_ge_base {g0 g1 δ x : ℝ}
    (hg0_lo : 1 / 2 ≤ g0) (hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20) (hge : g0 ≤ g1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 5 / 6) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    1 - δ ≤ Budget.rowCount_line g0 g1 δ x := by
  have hJ := Budget.rowJ_line_pos hg1_lo hg1_hi hδ hδ' hx hx'
  have hN := Budget.rowN_line_bounds hg0_lo hg0_hi hg1_lo hg1_hi hge hx hx'
  unfold Budget.rowCount_line
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ) (by linarith [hN.1])) (by linarith))

lemma inverseExponent_join_s0_s1 (δ x : ℝ) :
    inverseExponent δ x (457 / 625) =
      inverseExponent_line (54113 / 100000) (89 / 160) δ x (457 / 625) := by
  unfold inverseExponent inverseExponent_line; ring

lemma inverseExponent_join_s1_s2 (δ x : ℝ) :
    inverseExponent_line (54113 / 100000) (89 / 160) δ x (181 / 250) =
      inverseExponent_line (11257 / 20000) (469 / 800) δ x (181 / 250) := by
  unfold inverseExponent_line; ring

lemma inverseExponent_join_s2_s3 (δ x : ℝ) :
    inverseExponent_line (11257 / 20000) (469 / 800) δ x (1787 / 2500) =
      inverseExponent_line (727687 / 1250000) (2453 / 4000) δ x (1787 / 2500) := by
  unfold inverseExponent_line; ring

end HeckeDetectorRowCount

namespace HeckeDetectorBranchBudget
open HeckeDetectorRowCount

theorem selected_inverse_requested_capacity_line (g0 g1 r ν : ℝ)
    (htop : g0 - g1 * r ≤ 7 / 37) (hν : 0 < ν) (hcap : ν < g0 - g1 * r) :
    0 ≤ (g0 - g1 * r) - ν ∧
      (g0 - g1 * r) - ν ≤ 7 / 37 ∧
      (g0 - g1 * r) - ν < g0 - g1 * r := by
  refine ⟨by linarith, by linarith, by linarith⟩

theorem selected_inverse_marked_loss_line (g0 g1 r δ x ε εm mesh ν : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (_hx : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hε : 0 ≤ ε) (hmesh : 0 ≤ mesh) (hν : 0 ≤ ν) :
    1 - δ * r - 2 * (δ * x) * ((g0 - g1 * r) - ν) +
      2 * ε + δ * mesh + εm ≤
      inverseExponent_line g0 g1 δ x r + commonLoss ε εm mesh ν := by
  have hq : 2 * (δ * x) ≤ 1 := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hx1), hδ1]
  have hm := mul_le_mul_of_nonneg_right hδ1 hmesh
  have hn := mul_le_mul_of_nonneg_right hq hν
  unfold inverseExponent_line commonLoss
  have heq : 1 - δ * r - 2 * (δ * x) * ((g0 - g1 * r) - ν) =
      (1 - δ * (2 * g0 * x + (1 - 2 * g1 * x) * r)) + 2 * (δ * x) * ν := by ring
  rw [heq]
  linarith

theorem plain_requested_capacity_line (g0 g1 Δ x t r m ε ν : ℝ)
    (hg0_lo : 1 / 2 ≤ g0) (hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20)
    (hgap : 4 * g1 / 3 + 4 / 27 ≤ 2 * g0)
    (hΔ : 0 ≤ Δ) (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) (ht : 1 ≤ t) (ht1 : t ≤ 3 / 2)
    (hr : r ≤ Budget.crossing_line g0 g1 x t) (hleft : t - r - ε ≤ m) (_hε : ε ≤ 1 / 1000)
    (hν : 0 ≤ ν) (hνcap : ν < (1 - 2 * m) / (9 / 2 + 12 * Δ)) :
    0 ≤ (1 - 2 * m) / (9 / 2 + 12 * Δ) - ν ∧
      (1 - 2 * m) / (9 / 2 + 12 * Δ) - ν ≤ 7 / 37 ∧
      2 * m + 6 * (3 / 4 + 2 * Δ) * ((1 - 2 * m) / (9 / 2 + 12 * Δ) - ν) ≤ 1 := by
  have hcross := crossing_line_sub_bounds hg0_lo hg0_hi hg1_lo hg1_hi hgap hx hx1 ht ht1
  have hm : 1 / 3 - ε ≤ m := by linarith
  have hd : 0 < 9 / 2 + 12 * Δ := by linarith
  have hc : (1 - 2 * m) / (9 / 2 + 12 * Δ) ≤ 7 / 37 := (div_le_iff₀ hd).mpr (by nlinarith)
  refine ⟨by linarith, by linarith, ?_⟩
  have heq : 6 * (3 / 4 + 2 * Δ) = 9 / 2 + 12 * Δ := by ring
  rw [heq, mul_sub, mul_div_cancel₀ _ hd.ne']
  nlinarith [mul_nonneg hd.le hν]

end HeckeDetectorBranchBudget

namespace HeckeDetectorAdaptiveCutoff
open HeckeDetectorRowCount

/-- Three-stage adaptive witness cutoff matching `Budget.rowCountStage2`. -/
def cutoffStage2 (δ q : ℝ) : ℝ :=
  if δ ≤ 5 / 6 then
    let x := min (1 / 2) (max 0 (q / δ))
    if Budget.inBoxB3 δ x then Budget.balancedCutoff_B3 δ x
    else if Budget.inBoxB2 δ x then Budget.balancedCutoff_B2 δ x
    else if Budget.inBoxB1 δ x then Budget.balancedCutoff_B1 δ x
    else cutoff δ q
  else 3 / 2

theorem cutoffStage2_bounds (δ q : ℝ) (hδ : 0 ≤ δ) :
    1 ≤ cutoffStage2 δ q ∧ cutoffStage2 δ q ≤ 3 / 2 := by
  unfold cutoffStage2
  dsimp only
  split_ifs with hd hB3 hB2 hB1
  · rcases hB3 with ⟨hd0, hd1, hx0, hx1⟩
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · rcases hB2 with ⟨hd0, hd1, hx0, hx1⟩
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · rcases hB1 with ⟨hd0, hd1, hx0, hx1⟩
    exact Budget.balancedCutoff_line_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hx1
  · exact cutoff_bounds δ q hδ
  · norm_num

theorem cutoffStage2_eq_inBoxB3 (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : Budget.inBoxB3 δ (q / δ)) :
    cutoffStage2 δ q = Budget.balancedCutoff_B3 δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage2, if_pos hd, max_eq_right hx, min_eq_right hx', if_pos hB3]

theorem cutoffStage2_eq_inBoxB2 (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3 δ (q / δ))
    (hB2 : Budget.inBoxB2 δ (q / δ)) :
    cutoffStage2 δ q = Budget.balancedCutoff_B2 δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage2, if_pos hd, max_eq_right hx, min_eq_right hx', if_neg hB3, if_pos hB2]

theorem cutoffStage2_eq_inBoxB1 (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3 δ (q / δ))
    (hB2 : ¬ Budget.inBoxB2 δ (q / δ)) (hB1 : Budget.inBoxB1 δ (q / δ)) :
    cutoffStage2 δ q = Budget.balancedCutoff_B1 δ (q / δ) := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage2, if_pos hd, max_eq_right hx, min_eq_right hx',
    if_neg hB3, if_neg hB2, if_pos hB1]

theorem cutoffStage2_eq_outBoxB1 (δ q : ℝ) (hδ : 0 < δ) (hd : δ ≤ 5 / 6)
    (hq : 0 ≤ q) (hq' : q ≤ δ / 2) (hB3 : ¬ Budget.inBoxB3 δ (q / δ))
    (hB2 : ¬ Budget.inBoxB2 δ (q / δ)) (hB1 : ¬ Budget.inBoxB1 δ (q / δ)) :
    cutoffStage2 δ q = cutoff δ q := by
  have hx : 0 ≤ q / δ := div_nonneg hq hδ.le
  have hx' : q / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
  simp only [cutoffStage2, if_pos hd, max_eq_right hx, min_eq_right hx',
    if_neg hB3, if_neg hB2, if_neg hB1]

theorem cutoffStage2_eq_high (δ q : ℝ) (hδ : 5 / 6 < δ) : cutoffStage2 δ q = 3 / 2 := by
  simp only [cutoffStage2, if_neg (not_le_of_gt hδ)]

end HeckeDetectorAdaptiveCutoff

namespace HeckeDetectorRawFiber
open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorWitnessRows
open HeckeDetectorSupportedWitness HeckeDetectorPlainFiberCount HeckeDetectorRowwisePolynomial
open HeckeDetectorDyadicProfiles HeckeDetectorCoefficientTransfer

variable {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Label Slot : Type*}
  {U a ε tstar T allowance : ℝ} {i : ℕ}

/-- The standard `Moments` bundle augmented with the three-stage complete-factor inverse-marked
bounds on `[69/100, 457/625]`, `[139/200, 181/250]`, and `[88/125, 1787/2500]`. -/
structure MomentsStage2 (F : Fiber M H Label Slot U a ε tstar T allowance i)
    (Δ c κ C height εm : ℝ) : Prop where
  base : Moments F Δ c κ C height εm
  inverse_marked_s1 : 69 / 100 ≤ F.r → F.r ≤ 457 / 625 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 54113 / 100000 - (89 / 160) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)
  inverse_marked_s2 : 139 / 200 ≤ F.r → F.r ≤ 181 / 250 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 11257 / 20000 - (469 / 800) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)
  inverse_marked_s3 : 88 / 125 ≤ F.r → F.r ≤ 1787 / 2500 →
    ∀ selected : Finset Slot, selected ⊆ F.slots →
    (∑ s ∈ selected, F.widths s) < 727687 / 1250000 - (2453 / 4000) * F.r →
    ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
      ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
        (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm)

theorem Fiber.line_inverse_marked_count (F : Fiber M H Label Slot U a ε tstar T allowance i)
    {C height εm cap : ℝ}
    (hmom : ∀ selected : Finset Slot, selected ⊆ F.slots →
      (∑ s ∈ selected, F.widths s) < cap →
      ∀ n : ℕ, n ≤ 2 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-height) height,
        ∑ u ∈ F.rows, ‖polynomial (F.family u F.label) true ((logProfile^[n]) F.inverseProfile)
          (U ^ F.r) s t * F.physicalProduct selected u‖ ^ 2 ≤ C * U ^ (1 + εm))
    (hU : 1 < U) (ha : 1 / 2 ≤ a) (hC : 0 ≤ C) (hh : 0 ≤ height)
    (hf : 2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 7 / 37) (hcap : z < cap) :
    (F.rows.card : ℝ) ≤
      (12 * (1 + height) * C) * U ^ (1 - (2 * a - 1) * F.r - 2 * F.q * z +
        2 * ε + (2 * a - 1) * F.mesh + εm) := by
  let r := F.r
  have hδ : 0 ≤ 2 * a - 1 := by linarith
  obtain ⟨selected, hsub, _hpos, hlen, hspike⟩ :=
    HeckeDetectorPhysicalSelection.select_physical_product M H F.rows F.nonempty F.slots
      (fun u => u.val) F.profile F.upper F.widths F.bin F.external U (2 * a - 1) F.mesh F.binWidth z
      hU hδ F.mesh_nonneg F.binWidth_pos F.widths_pos F.widths_mesh (by linarith [F.supply])
      hz (hz'.trans F.supply) F.fixed_bin
  have hsp := HeckeDetectorFiberSpikes.fiber_spikes F.rows F.family U a ε tstar T allowance i hU
    (by linarith) (fun u => (F.witness u).toWitness) F.label F.left F.right
    F.fixed_label F.fixed_left F.fixed_right
  have hcap' : (∑ s ∈ selected, F.widths s) < cap := lt_of_le_of_lt hlen hcap
  have hUp : 0 < U := zero_lt_one.trans hU
  have hDp : 0 < U ^ r := Real.rpow_pos_of_pos hUp _
  have hE : 0 ≤ C * U ^ (1 + εm) := mul_nonneg hC (Real.rpow_nonneg hUp.le _)
  have he := HeckeDetectorFiberEnergy.inverse_energy F.rows F.family U a ε tstar T allowance i
    (by linarith) (fun u => (F.witness u).toWitness) F.label F.inverseProfile (U ^ r)
    (1 / 4) (9 / 4) (C * U ^ (1 + εm)) (fun u => F.physicalProduct selected u)
    hDp (by norm_num) (HeckeDetectorDyadicActual.inverse_profile_support _ _) hE height hh hf
    (hmom selected hsub hcap')
  have he' : ∑ u ∈ F.rows,
      ‖polynomial (F.family u F.label) true F.inverseProfile (U ^ r)
        (F.witness u).zero.re (F.witness u).frequency * F.physicalProduct selected u‖ ^ 2 ≤
      (12 * (1 + height) * C) * U ^ (1 + εm) := by
    (convert he using 1; first | rfl | ring)
  exact HeckeDetectorRowCount.inverse_count F.rows (fun u => F.family u F.label)
    F.inverseProfile (U ^ r) (fun u => (F.witness u).zero.re) (fun u => (F.witness u).frequency)
    (fun u => F.physicalProduct selected u) U (2 * a - 1) r F.q z (2 * ε)
    ((2 * a - 1) * F.mesh) εm (12 * (1 + height) * C) hUp
    (fun u hu => (hsp u hu).2.2.1) hspike he'

end HeckeDetectorRawFiber

namespace HeckeDetectorCountFromMoments
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBranchBudget
open HeckeDetectorRowCount HeckeDetectorBatch

private lemma balancedRowCount_eq_rowCount' {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 5 / 6)
    (hx : x ≤ 1 / 2) :
    Endpoint.balancedRowCount δ (1 / 2 - x) = Budget.rowCount δ x := by
  have hJ := Budget.rowJ_pos (δ := δ) (x := x) hδ0 hδ hx
  have hJ0 : 0 < Budget.rowJ δ x := by linarith
  have hden : Endpoint.balanceDenominator δ (1 / 2 - x) = Budget.rowJ δ x := by
    unfold Endpoint.balanceDenominator Endpoint.denominator Endpoint.primeWeight
      Budget.rowJ Budget.rowD Budget.rowP
    ring
  unfold Endpoint.balancedRowCount Endpoint.balancedCutoff Budget.rowCount
  rw [hden]
  unfold Endpoint.primeWeight Budget.rowP
  field_simp [hJ0.ne']
  ring

private lemma segment_inverse_bound
    {N C U g0 g1 δ x r loss ν : ℝ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδcap : δ ≤ 5 / 6)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hν : 0 ≤ ν)
    (hI0 : N ≤ C * U ^ (1 - δ * r + loss))
    (hI_seg : ν < g0 - g1 * r → N ≤ C * U ^ (inverseExponent_line g0 g1 δ x r + loss)) :
    N ≤ C * U ^ (inverseExponent_line g0 g1 δ x r + loss + 6 * ν) := by
  by_cases hcap : g0 - g1 * r ≤ ν
  · apply hI0.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU ?_) hC)
    have hq2 : 2 * (δ * x) ≤ 1 := by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hx')]
    have h1 : 1 - δ * r ≤ inverseExponent_line g0 g1 δ x r + 2 * (δ * x) * ν := by
      unfold inverseExponent_line
      have : 2 * (δ * x) * (g0 - g1 * r) ≤ 2 * (δ * x) * ν :=
        mul_le_mul_of_nonneg_left hcap (mul_nonneg (by norm_num) (mul_nonneg hδ hx))
      linarith
    have hv : 2 * (δ * x) * ν ≤ 6 * ν := by nlinarith
    linarith
  · exact (hI_seg (lt_of_not_ge hcap)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hC)

private theorem count_bound_of_line_branches
    (g0 g1 N C U δ x Δ t r m loss ν γ : ℝ)
    (hg0_lo : 1 / 2 ≤ g0) (hg0_hi : g0 ≤ 3 / 5)
    (hg1_lo : 1 / 2 ≤ g1) (hg1_hi : g1 ≤ 13 / 20) (hge : g0 ≤ g1)
    (hgap : 4 * g1 / 3 + 4 / 27 ≤ 2 * g0)
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδ9 : δ ≤ 9 / 20)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (ht_eq : t = Budget.balancedCutoff_line g0 g1 δ x)
    (hΔ : 0 ≤ Δ) (hΔ' : Δ ≤ 1 / 8) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (hleft : t - r - γ ≤ m) (hright : r ≤ t + γ)
    (hI0 : N ≤ C * U ^ (max 1 ((1 + 5 * r) / 6) - δ * r + loss))
    (hP0 : N ≤ C * U ^ (1 - 2 * δ * m + loss))
    (hI_above : r < 1 → Budget.crossing_line g0 g1 x t ≤ r →
      N ≤ C * U ^ (shortExponent_line g0 g1 δ x t + loss + 6 * ν))
    (hP : r ≤ Budget.crossing_line g0 g1 x t → m < 1 / 2 → ν < (1 - 2 * m) / (9 / 2 + 12 * Δ) →
      N ≤ C * U ^ (1 - 2 * δ * m - 2 * (δ * x) * (1 - 2 * m) / (9 / 2 + 12 * Δ) + loss)) :
    N ≤ C * U ^ (Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) := by
  have hδcap : δ ≤ 5 / 6 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have ht_bds : 1 ≤ t ∧ t ≤ 3 / 2 :=
    ht_eq ▸ Budget.balancedCutoff_line_bounds hg0_lo hg0_hi hg1_lo hg1_hi hge hδ hδ9 hx hx'
  have hid_bal : max (shortExponent_line g0 g1 δ x t) (longExponent δ t) =
      Budget.rowCount_line g0 g1 δ x :=
    ht_eq ▸ balanced_count_identity_line hg0_lo hg0_hi hg1_lo hg1_hi hδ hδcap hx hx'
  have hshort_le : shortExponent_line g0 g1 δ x t ≤ Budget.rowCount_line g0 g1 δ x :=
    hid_bal ▸ le_max_left _ _
  have hlong_le : longExponent δ t ≤ Budget.rowCount_line g0 g1 δ x :=
    hid_bal ▸ le_max_right _ _
  have hbase_le : 1 - δ ≤ Budget.rowCount_line g0 g1 δ x :=
    rowCount_line_ge_base hg0_lo hg0_hi hg1_lo hg1_hi hge hδ hδcap hx hx'
  have hcross := crossing_line_sub_bounds hg0_lo hg0_hi hg1_lo hg1_hi hgap hx hx' ht_bds.1 ht_bds.2
  have promote (p : ℝ) (hb : N ≤ C * U ^ p)
      (hpq : p ≤ Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) :
      N ≤ C * U ^ (Budget.rowCount_line g0 g1 δ x + loss + Δ / 4 + 5 * γ + 6 * ν) :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpq) hC)
  by_cases hr1 : 1 ≤ r
  · rw [max_eq_right (show 1 ≤ (1 + 5 * r) / 6 by linarith)] at hI0
    apply promote _ hI0
    have hl := long_count_bound hδcap hγ hright
    have hcγ : (5 / 6 - δ) * γ ≤ γ := by nlinarith [mul_nonneg hδ hγ]
    linarith
  have hr1' : r < 1 := lt_of_not_ge hr1
  by_cases hrc : Budget.crossing_line g0 g1 x t ≤ r
  · apply promote _ (hI_above hr1' hrc)
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hΔ]
  · have hrc' : r ≤ Budget.crossing_line g0 g1 x t := (lt_of_not_ge hrc).le
    by_cases hm : 1 / 2 ≤ m
    · apply promote _ hP0
      have hm' := mul_le_mul_of_nonneg_left hm hδ
      linarith
    · have hm' : m < 1 / 2 := lt_of_not_ge hm
      by_cases hcap : (1 - 2 * m) / (9 / 2 + 12 * Δ) ≤ ν
      · apply promote _ hP0
        have hk0 : 0 < 3 / 4 + 2 * Δ := by linarith
        have hk1 : 3 / 4 + 2 * Δ ≤ 1 := by linarith
        have hz := plain_zero_capacity hδ hk0 hk1 hν
          (show (1 - 2 * m) / (6 * (3 / 4 + 2 * Δ)) ≤ ν by convert hcap using 1; ring)
        have hv : 6 * δ * ν ≤ 6 * ν := by nlinarith [mul_nonneg (sub_nonneg.mpr hδcap) hν]
        linarith
      · apply promote _ (hP hrc' hm' (lt_of_not_ge hcap))
        have hmm : 1 / 3 - γ ≤ m := by linarith
        have hp := plain_capacity_comparison hδ hδ1 hx hx' hΔ hΔ' hmm hm'.le hγ hleft
        have hs := plain_le_shortExponent_line hδ hg1_hi hx hx' hrc'
        linarith

private theorem envelope_chain_bounds
    {N C U δ x r loss ν : ℝ}
    (hC : 0 ≤ C) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (hδcap : δ ≤ 5 / 6)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hν : 0 ≤ ν)
    (hr1 : r < 1)
    (hI0 : N ≤ C * U ^ (max 1 ((1 + 5 * r) / 6) - δ * r + loss))
    (hI : 23 / 37 ≤ r → r < 1 → ν < (1 - r) / 2 → N ≤ C * U ^ (inverseExponent δ x r + loss))
    (hI_s1 : 69 / 100 ≤ r → r ≤ 457 / 625 → ν < 54113 / 100000 - (89 / 160) * r →
      N ≤ C * U ^ (inverseExponent_line (54113 / 100000) (89 / 160) δ x r + loss))
    (hI_s2 : 139 / 200 ≤ r → r ≤ 181 / 250 → ν < 11257 / 20000 - (469 / 800) * r →
      N ≤ C * U ^ (inverseExponent_line (11257 / 20000) (469 / 800) δ x r + loss))
    (hI_s3 : 88 / 125 ≤ r → r ≤ 1787 / 2500 → ν < 727687 / 1250000 - (2453 / 4000) * r →
      N ≤ C * U ^ (inverseExponent_line (727687 / 1250000) (2453 / 4000) δ x r + loss)) :
    (69 / 100 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (54113 / 100000) (89 / 160) δ x (min r (457 / 625)) +
        loss + 6 * ν)) ∧
    (139 / 200 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (11257 / 20000) (469 / 800) δ x (min r (181 / 250)) +
        loss + 6 * ν)) ∧
    (88 / 125 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (727687 / 1250000) (2453 / 4000) δ x (min r (1787 / 2500)) +
        loss + 6 * ν)) := by
  have hI0_1 : N ≤ C * U ^ (1 - δ * r + loss) := by
    rwa [max_eq_left (show (1 + 5 * r) / 6 ≤ 1 by linarith only [hr1])] at hI0
  have up {p q : ℝ} (hb : N ≤ C * U ^ p) (hpq : p ≤ q) : N ≤ C * U ^ q :=
    hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU hpq) hC)
  have hEnv1 : 69 / 100 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (54113 / 100000) (89 / 160) δ x (min r (457 / 625)) +
        loss + 6 * ν) := by
    intro hr69
    rcases le_or_gt r (457 / 625) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound hC hU hδ hδcap hx hx' hν hI0_1 (hI_s1 hr69 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_s0_s1]
      have hm : inverseExponent δ x r ≤ inverseExponent δ x (457 / 625) := by
        have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ (by linarith only [hx'])
        have h2 := mul_nonneg h1 (show 0 ≤ r - 457 / 625 by linarith only [hr_top])
        have hid : inverseExponent δ x (457 / 625) - inverseExponent δ x r =
            δ * (1 - x) * (r - 457 / 625) := by unfold inverseExponent; ring
        linarith only [hid, h2]
      by_cases hcap : (1 - r) / 2 ≤ ν
      · apply up hI0_1
        have hz := inverse_zero_capacity hδ hcap
        have hv : 2 * δ * ν ≤ 6 * ν := by
          have := mul_nonneg (show 0 ≤ 3 - δ by linarith only [hδcap]) hν
          linarith only [this, hν]
        have hge : 1 - δ ≤ inverseExponent δ x (457 / 625) := by
          have h1 : 0 ≤ δ * (1 - x) := mul_nonneg hδ (by linarith only [hx'])
          have hid : inverseExponent δ x (457 / 625) - (1 - δ) = (168 / 625 : ℝ) * (δ * (1 - x)) := by
            unfold inverseExponent; ring
          linarith only [hid, h1]
        linarith only [hz, hv, hge]
      · exact up (hI (by linarith only [hr_top]) hr1 (lt_of_not_ge hcap))
          (by linarith only [hm, hν])
  have hEnv2 : 139 / 200 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (11257 / 20000) (469 / 800) δ x (min r (181 / 250)) +
        loss + 6 * ν) := by
    intro hr139
    rcases le_or_gt r (181 / 250) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound hC hU hδ hδcap hx hx' hν hI0_1 (hI_s2 hr139 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_s1_s2]
      apply up (hEnv1 (by linarith only [hr139]))
      have hm := inverseExponent_line_anti (g0 := 54113 / 100000) (g1 := 89 / 160)
        hδ (by norm_num) hx hx'
        (show 181 / 250 ≤ min r (457 / 625) by apply le_min hr_top.le; norm_num)
      linarith only [hm]
  have hEnv3 : 88 / 125 ≤ r →
      N ≤ C * U ^ (inverseExponent_line (727687 / 1250000) (2453 / 4000) δ x (min r (1787 / 2500)) +
        loss + 6 * ν) := by
    intro hr88
    rcases le_or_gt r (1787 / 2500) with hr_top | hr_top
    · rw [min_eq_left hr_top]
      exact segment_inverse_bound hC hU hδ hδcap hx hx' hν hI0_1 (hI_s3 hr88 hr_top)
    · rw [min_eq_right hr_top.le, ← inverseExponent_join_s2_s3]
      apply up (hEnv2 (by linarith only [hr88]))
      have hm := inverseExponent_line_anti (g0 := 11257 / 20000) (g1 := 469 / 800)
        hδ (by norm_num) hx hx'
        (show 1787 / 2500 ≤ min r (181 / 250) by apply le_min hr_top.le; norm_num)
      linarith only [hm]
  exact ⟨hEnv1, hEnv2, hEnv3⟩

private lemma loss_add_eq (rc ε εm mesh ν Δ : ℝ) :
    rc + commonLoss ε εm mesh ν + Δ / 4 + 5 * ε + 6 * ν =
      rc + Δ / 4 + 159 * ε + εm + mesh + 7 * ν := by
  unfold commonLoss; ring

theorem count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      0 ≤ q → q ≤ (2 * a - 1) / 2 →
      ∀ {Label Slot : Type*}
        (F : Fiber M H Label Slot U a ε (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q)
          T allowance i),
      F.q = q →
      MomentsStage2 F Δ c κ C height εm →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (Budget.rowCountStage2 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + F.mesh + 7 * ν) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hamp⟩ :=
    HeckeDetectorNoSlotInverseCount.no_slot_inverse_count
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB 2 εm (by norm_num) hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hamp] with U hamp
  intro a ε T allowance Δ ν C height q i hU ha hδcap hε hεsmall hΔ hΔ' hν hC hh hf hq0 hqδ
    Label Slot F hFq moments
  have hδ : 0 < 2 * a - 1 := by linarith only [ha]
  have ha' : 1 / 2 ≤ a := by linarith only [ha]
  have hδ1 : 2 * a - 1 ≤ 1 := by linarith only [hδcap]
  have hx : 0 ≤ q / (2 * a - 1) := div_nonneg hq0 hδ.le
  have hx' : q / (2 * a - 1) ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith only [hqδ])
  have hqx : (2 * a - 1) * (q / (2 * a - 1)) = F.q := by rw [hFq]; field_simp [hδ.ne']
  have ht_bounds := HeckeDetectorAdaptiveCutoff.cutoffStage2_bounds (2 * a - 1) q hδ.le
  have hgeom := F.lengths hU
  have hr0 : 0 ≤ F.r := by linarith only [hgeom.2.2.2.1, ht_bounds.1, hεsmall]
  have hr2 : F.r ≤ 2 := by linarith only [hgeom.2.1, ht_bounds.2, hεsmall]
  have hUp : 0 < U := zero_lt_one.trans hU
  obtain ⟨hconst, hconstP, hconstI, hconstI0⟩ := fiberConstant_bounds C height K₀ hC hh hK
  have promote (C' p q' : ℝ) (hC' : C' ≤ fiberConstant C height K₀)
      (hb : (F.rows.card : ℝ) ≤ C' * U ^ p) (hpq : p ≤ q') :
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ * U ^ q' :=
    hb.trans ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hUp.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU.le hpq) hconst))
  have hi0 := hamp F.rows F.family a ε
    (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) T allowance i hU ha'
    (fun u => (F.witness u).toWitness) F.label F.left F.right F.fixed_label F.fixed_left
    F.fixed_right hr0 hr2 F.rowData F.reverse C height hC hh hf F.row_norm F.row_coeff
    moments.base.inverse_raw
  have hI0 : (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
      U ^ (max 1 ((1 + 5 * F.r) / 6) - (2 * a - 1) * F.r + commonLoss ε εm F.mesh ν) :=
    promote _ _ _ hconstI0 hi0
      (no_slot_inverse_loss F.r (2 * a - 1) ε εm F.mesh ν hε F.mesh_nonneg hν.le)
  have hp0 := F.plain_unmarked_count moments.base hU (by linarith only [ha]) hC hh hf
  have hP0 : (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
      U ^ (1 - 2 * (2 * a - 1) * F.m + commonLoss ε εm F.mesh ν) :=
    promote _ _ _ hconstP hp0
      (no_slot_plain_loss F.m (2 * a - 1) ε εm F.mesh ν hε hgeom.2.2.1 F.mesh_nonneg hν.le)
  have hI : 23 / 37 ≤ F.r → F.r < 1 → ν < (1 - F.r) / 2 →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent (2 * a - 1) (q / (2 * a - 1)) F.r + commonLoss ε εm F.mesh ν) := by
    intro hr hr1 hv
    obtain ⟨hz, hz', hcap1, hcap2⟩ := inverse_requested_capacity F.r ν hr hr1 hν hv
    have hb := F.inverse_marked_count moments.base hU ha' hC hh hf ((1 - F.r) / 2 - ν)
      hz hz' hcap1 hcap2
    apply promote _ _ _ hconstI hb
    have hl := inverse_marked_loss F.r (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν
      hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s1 : 69 / 100 ≤ F.r → F.r ≤ 457 / 625 → ν < 54113 / 100000 - (89 / 160) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (54113 / 100000) (89 / 160) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (54113 / 100000) (89 / 160) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s1 hr0' hr1') hU ha' hC hh hf
      ((54113 / 100000 - (89 / 160) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (54113 / 100000) (89 / 160) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s2 : 139 / 200 ≤ F.r → F.r ≤ 181 / 250 → ν < 11257 / 20000 - (469 / 800) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (11257 / 20000) (469 / 800) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (11257 / 20000) (469 / 800) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s2 hr0' hr1') hU ha' hC hh hf
      ((11257 / 20000 - (469 / 800) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (11257 / 20000) (469 / 800) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hI_s3 : 88 / 125 ≤ F.r → F.r ≤ 1787 / 2500 → ν < 727687 / 1250000 - (2453 / 4000) * F.r →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (inverseExponent_line (727687 / 1250000) (2453 / 4000) (2 * a - 1) (q / (2 * a - 1)) F.r +
          commonLoss ε εm F.mesh ν) := by
    intro hr0' hr1' hv
    obtain ⟨hz, hz', hcap_sel⟩ :=
      selected_inverse_requested_capacity_line (727687 / 1250000) (2453 / 4000) F.r ν
        (by linarith only [hr0']) hν hv
    have hb := F.line_inverse_marked_count (moments.inverse_marked_s3 hr0' hr1') hU ha' hC hh hf
      ((727687 / 1250000 - (2453 / 4000) * F.r) - ν) hz hz' hcap_sel
    apply promote _ _ _ hconstI hb
    have hl := selected_inverse_marked_loss_line (727687 / 1250000) (2453 / 4000) F.r
      (2 * a - 1) (q / (2 * a - 1)) ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    rwa [hqx] at hl
  have hEnv := fun (hr1 : F.r < 1) =>
    envelope_chain_bounds hconst hU.le hδ.le hδcap hx hx' hν.le hr1 hI0 hI hI_s1 hI_s2 hI_s3
  have hP_line : ∀ {g0 g1 : ℝ}, 1 / 2 ≤ g0 → g0 ≤ 3 / 5 → 1 / 2 ≤ g1 → g1 ≤ 13 / 20 →
      4 * g1 / 3 + 4 / 27 ≤ 2 * g0 →
      F.r ≤ Budget.crossing_line g0 g1 (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) →
      F.m < 1 / 2 → ν < (1 - 2 * F.m) / (9 / 2 + 12 * Δ) →
      (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
        U ^ (1 - 2 * (2 * a - 1) * F.m -
          2 * ((2 * a - 1) * (q / (2 * a - 1))) * (1 - 2 * F.m) / (9 / 2 + 12 * Δ) +
          commonLoss ε εm F.mesh ν) := by
    intro g0 g1 hg0 hg0' hg1 hg1' hgap hr hm hv
    obtain ⟨hz, hz', hcap_pln⟩ := plain_requested_capacity_line g0 g1 Δ (q / (2 * a - 1))
      (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m ε ν
      hg0 hg0' hg1 hg1' hgap hΔ hx hx' ht_bounds.1 ht_bounds.2 hr hgeom.1 hεsmall hν.le hv
    have hb := F.plain_marked_count moments.base hU ha' hΔ hC hh hf
      ((1 - 2 * F.m) / (9 / 2 + 12 * Δ) - ν) hz hz' hcap_pln
    apply promote _ _ _ hconstP hb
    have hl := plain_marked_loss F.m (2 * a - 1) (q / (2 * a - 1)) Δ ε εm F.mesh ν
      hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
    simpa only [hqx] using hl
  by_cases hB3 : Budget.inBoxB3 (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage2, if_pos hB3, ← loss_add_eq]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage2_eq_inBoxB3 (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3
    have hcr := ht_eq ▸ Budget.crossing_B3_mem_box hB3
    unfold Budget.crossing_B3 at hcr
    exact count_bound_of_line_branches (727687 / 1250000) (2453 / 4000)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hB3.2.1]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).2.2 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 727687 / 1250000) (g1 := 2453 / 4000)
          (r₂ := min F.r (1787 / 2500)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  by_cases hB2 : Budget.inBoxB2 (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage2, if_neg hB3, if_pos hB2, ← loss_add_eq]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage2_eq_inBoxB2 (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2
    have hcr := ht_eq ▸ Budget.crossing_B2_mem_box hB2
    unfold Budget.crossing_B2 at hcr
    exact count_bound_of_line_branches (11257 / 20000) (469 / 800)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hB2.2.1]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).2.1 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 11257 / 20000) (g1 := 469 / 800)
          (r₂ := min F.r (181 / 250)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  by_cases hB1 : Budget.inBoxB1 (2 * a - 1) (q / (2 * a - 1))
  · simp only [Budget.rowCountStage2, if_neg hB3, if_neg hB2, if_pos hB1, ← loss_add_eq]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage2_eq_inBoxB1 (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2 hB1
    have hcr := ht_eq ▸ Budget.crossing_B1_mem_box hB1
    unfold Budget.crossing_B1 at hcr
    exact count_bound_of_line_branches (54113 / 100000) (89 / 160)
      (F.rows.card : ℝ) (fiberConstant C height K₀) U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hconst hU.le hδ.le (by linarith only [hB1.2.1]) hx hx' ht_eq hΔ hΔ' hν.le hε
      hgeom.1 hgeom.2.1 hI0 hP0
      (fun hr1 hrc => promote _ _ _ le_rfl ((hEnv hr1).1 (by linarith only [hcr.1, hrc])) (by
        have hm := inverseExponent_line_anti (g0 := 54113 / 100000) (g1 := 89 / 160)
          (r₂ := min F.r (457 / 625)) hδ.le (by norm_num) hx hx'
          (le_min hrc (by linarith only [hcr.2]))
        unfold shortExponent_line; linarith only [hm]))
      (hP_line (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simp only [Budget.rowCountStage2, if_neg hB3, if_neg hB2, if_neg hB1]
    have ht_eq := HeckeDetectorAdaptiveCutoff.cutoffStage2_eq_outBoxB1 (2 * a - 1) q
      hδ hδcap hq0 hqδ hB3 hB2 hB1
    have ht_bal := HeckeDetectorAdaptiveCutoff.cutoff_eq_balanced (2 * a - 1) q
      hδ hδcap hq0 hqδ
    have hP : F.r ≤ crossing (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) →
        F.m < 1 / 2 → ν < (1 - 2 * F.m) / (9 / 2 + 12 * Δ) →
        (F.rows.card : ℝ) ≤ fiberConstant C height K₀ *
          U ^ (1 - 2 * (2 * a - 1) * F.m -
            2 * ((2 * a - 1) * (q / (2 * a - 1))) * (1 - 2 * F.m) / (9 / 2 + 12 * Δ) +
            commonLoss ε εm F.mesh ν) := by
      intro hr hm hv
      obtain ⟨hz, hz', hcap⟩ := plain_requested_capacity Δ (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m ε ν
        hΔ hx hx' ht_bounds.1 ht_bounds.2 hr hgeom.1 (by linarith only [hεsmall]) hν.le hv
      have hb := F.plain_marked_count moments.base hU ha' hΔ hC hh hf
        ((1 - 2 * F.m) / (9 / 2 + 12 * Δ) - ν) hz hz' hcap
      apply promote _ _ _ hconstP hb
      have hl := plain_marked_loss F.m (2 * a - 1) (q / (2 * a - 1)) Δ ε εm F.mesh ν
        hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
      simpa only [hqx] using hl
    have hc' := count_bound_of_source_branches (F.rows.card : ℝ) (fiberConstant C height K₀)
      U (2 * a - 1) (q / (2 * a - 1)) Δ
      (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q) F.r F.m
      (commonLoss ε εm F.mesh ν) ν ε hconst hU.le hδ.le hδcap hx hx' hΔ hΔ'
      ht_bounds.1 ht_bounds.2 hν.le hε hgeom.1 hgeom.2.1 hI0 hP0 hI hP
    have hid_out : max (shortExponent (2 * a - 1) (q / (2 * a - 1))
        (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q))
        (longExponent (2 * a - 1)
          (HeckeDetectorAdaptiveCutoff.cutoffStage2 (2 * a - 1) q)) =
        Budget.rowCount (2 * a - 1) (q / (2 * a - 1)) := by
      rw [ht_eq, ht_bal, balanced_count_identity hδ.le hδcap hx hx']
      exact balancedRowCount_eq_rowCount' hδ.le hδcap hx'
    refine promote _ _ _ le_rfl hc' ?_
    rw [hid_out]; unfold commonLoss; ring_nf; rfl

end HeckeDetectorCountFromMoments

namespace ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst
open HeckeDetectorRowCount HeckeDetectorAdaptiveCutoff HeckeDetectorFiberPartition
open ProbePhysical ProbeMellinBoundary ProbeRaySlots

local notation "O" => Eisenstein.O

/-- Adaptive row-count exponent with `Budget.rowCountStage2` on balanced bins `δ ≤ 5/6`. -/
def adaptiveRowExponentStage2 (δ q Δ ε εm slotMesh ν : ℝ) : ℝ :=
  if δ ≤ 5 / 6 then Budget.rowCountStage2 δ (q / δ) + Δ / 4 + 159 * ε + εm + slotMesh + 7 * ν
  else 1 - δ + 78 * ε + εm

theorem balanced_adaptive_count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type*} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage2 (2 * a - 1) q) T allowance i),
      B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots U ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external U) u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ c κ C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (Budget.rowCountStage2 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hcount⟩ :=
    HeckeDetectorCountFromMoments.count_from_raw_moments_stage2
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hcount] with U hcount
  intro a ε T allowance Δ ν C height q i hU ha hd hε hε' hΔ hΔ' hν hC hh hf Label Slot _ B
    hne hq hmom
  have hqb := HeckeDetectorFixedAmplitudeCount.batch_mean_bounds B hne (by linarith) q hq
  have hb := B.card_bound (fiberConstant C height K₀)
    (fun _ => Budget.rowCountStage2 (2 * a - 1) (q / (2 * a - 1)) +
      Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν)
    (fiberConstant_bounds C height K₀ hC hh hK).1 (zero_lt_one.trans hU) (by
      intro bin j J K hnef
      exact hcount a ε T allowance Δ ν C height q i hU ha hd hε hε' hΔ hΔ' hν hC hh hf
        hqb.1 hqb.2 (B.fiber bin j J K hnef)
        (HeckeDetectorFixedAmplitudeCount.fiber_mean_eq B q hq bin j J K hnef)
        (hmom bin j J K hnef))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hb

theorem high_adaptive_count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    ∃ c κ K₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < κ ∧ 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ C height q : ℝ) (i : ℕ),
      1 < U → 5 / 6 < 2 * a - 1 → a ≤ 1 → 0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type*} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage2 (2 * a - 1) q) T allowance i),
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ c κ C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (1 - (2 * a - 1) + 78 * ε + εm) := by
  obtain ⟨c, κ, K₀, hc, hc1, hκ, hK, hcount⟩ :=
    HeckeDetectorHighBatchCount.high_batch_count_from_raw_moments
      M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  refine ⟨c, κ, K₀, hc, hc1, hκ, hK, ?_⟩
  filter_upwards [hcount] with U hcount
  intro a ε T allowance Δ C height q i hU ha ha' hε hε' hC hh hf
  rw [cutoffStage2_eq_high (2 * a - 1) q ha]
  intro Label Slot _ B hmom
  exact hcount a ε T allowance Δ C height i hU ha.le ha' hε hε' hC hh hf B
    (fun bin j J K hne => (hmom bin j J K hne).base)

section WithModulus
variable (M : Ideal O) [NeZero M]
local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

/-- Moment bounds for every retained source batch under `cutoffStage2` and `MomentsStage2`. -/
def SourceMomentsAtStage2 {N : ℕ} (S : Finset (Ideal O)) (hS : ∀ P ∈ S, Prime P)
    (η : Character) (rows : Finset FreeRow) (ell : Fin N → ℝ) (W : Fin N → ℝ → ℂ)
    (Z d a ε τ dmax b slotMesh binWidth : ℝ) (i : ℕ) (z : ℂ)
    (Δ c κ C height εm : ℝ) : Prop :=
  ∀ q : ℝ, ∀ B : Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin N)
      (Z ^ d) a ε (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i,
    B.rows ⊆ rows → B.data = sourceMomentData M H hH S hS η →
    B.reverse = sourceMomentReverse M H → B.slots = Finset.univ →
    B.widths = (fun j => ell j / d) → B.profile = W → B.upper = (fun _ => b) →
    B.external = (fun _ => z) → B.mesh = slotMesh → B.binWidth = binWidth →
    (∀ u ∈ B.rows, ∀ j, B.family u j = sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j) →
    ∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
      MomentsStage2 (B.fiber bin j J K hne) Δ c κ C height εm

theorem actual_source_amplitude_batches_stage2 (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (hmax : ∀ P ∈ S, P.IsMaximal) (η : Character)
    (dmin dmax τ ε e κ heightCost margin mesh binWidth : ℝ) (I : ℕ)
    (hdmin : 0 < dmin) (hdmax : dmin ≤ dmax) (hdtop : dmax ≤ 37 / 42) (hτ : 0 < τ)
    (hτzero : τ < dmin / 2) (hτheight : 4 * τ < dmin * heightCost)
    (hε : 0 < ε) (he : 0 < e) (he' : e < 1 / 1000) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hheightCost : 0 ≤ heightCost) (hmargin : 0 < margin) (hm : 0 ≤ mesh) (hb : 0 < binWidth)
    (hbudget : 12 * e * ((22 : ℝ) + 2) + 8 * κ + 2 * heightCost ≤ ε / 2) :
    ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
    ∀ (U : ℝ) (rows : Finset FreeRow), rows.Nonempty → rows ⊆ rowBand (Z ^ (1 / 100 : ℝ)) U →
      (∀ u ∈ rows, (calibrationForSet S hmax).residueMonoid u.val ≠ 0) →
      (∀ u ∈ rows, rowNorm u ≤ Z ^ (d - margin)) →
    ∀ (a : ℝ) (i : ℕ), i ≤ I → 51 / 100 < a → a ≤ 1 →
      (∀ u ∈ rows, detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3 * (i + 1 : ℕ) * Z ^ τ) < a + 2 * e) →
      (∀ u ∈ rows, a ≤ detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3 * i : ℕ) * Z ^ τ)) →
    ∀ (N : ℕ) (ell : Fin N → ℝ), (∀ j, 0 < ell j) → (∀ j, ell j ≤ dmin * mesh) →
      (∑ j, ell j) = 1 / 6 →
    ∀ (W : Fin N → ℝ → ℂ) (upper : Fin N → ℝ) (z : Fin N → ℂ),
    let Q := physical M H (fun u : FreeRow => u.val) W upper (fun j => ell j / d) z (Z ^ d)
    ∀ bin : BinLabel (Finset.univ : Finset (Fin N)) ((2 * a - 1) / 2) binWidth,
    let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
      (fun j => ell j / d) Q bin
    rows'.Nonempty →
    let q := classMean Finset.univ ((2 * a - 1) / 2) binWidth (fun j => ell j / d) bin
    ∃ B : Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin N)
        (Z ^ d) a ε (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i,
      B.rows = rows' ∧ B.data = sourceMomentData M H hH S hS.prime η ∧
      B.reverse = sourceMomentReverse M H ∧ B.slots = Finset.univ ∧
      B.widths = (fun j => ell j / d) ∧ B.profile = W ∧ B.upper = upper ∧ B.external = z ∧
      B.mesh = mesh ∧ B.binWidth = binWidth ∧
      (∀ u ∈ rows', ∀ j, B.family u j =
        sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j) ∧
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val)
          B.profile B.upper B.widths B.external (Z ^ d)) u = q) := by
  have hbatches := actual_source_batch M H hH S hS hmax η
    dmin dmax τ ε e κ heightCost margin mesh binWidth I hdmin hdmax hdtop hτ hτzero hτheight
    hε he he' hκ hκ' hheightCost hmargin hm hb hbudget
  filter_upwards [hbatches] with Z hbatch
  intro d hd hd' U rows _hne hrows hcal hrow a i hi ha ha' hnext hcurrent N ell hell hsmall hsum
    W upper z
  dsimp only
  intro bin hne'
  let Q := physical M H (fun u : FreeRow => u.val) W upper (fun j => ell j / d) z (Z ^ d)
  let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
    (fun j => ell j / d) Q bin
  let q := classMean Finset.univ ((2 * a - 1) / 2) binWidth (fun j => ell j / d) bin
  have hsub : rows' ⊆ rows := Finset.filter_subset _ _
  have hcut := cutoffStage2_bounds (2 * a - 1) q (by linarith)
  obtain ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW, hUpper, hZ, hMesh, hBin, hFam⟩ :=
    hbatch d hd hd' U rows' hne' (hsub.trans hrows)
      (fun u hu => hcal u (hsub hu)) (fun u hu => hrow u (hsub hu)) a i hi ha ha'
      (fun u hu => hnext u (hsub hu)) (fun u hu => hcurrent u (hsub hu))
      (cutoffStage2 (2 * a - 1) q) hcut.1 hcut.2 N ell hell hsmall hsum W upper z
  refine ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW, hUpper, hZ, hMesh, hBin, hFam, ?_⟩
  intro u hu
  have hu' : u ∈ rows' := hBr ▸ hu
  rw [hSlots, hWidths, hW, hUpper, hZ, hBin]
  exact rowMean_eq rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) binWidth hb
    (fun j => ell j / d) Q bin u hu'

end WithModulus
end ProbeHighRowFamily

namespace ProbeFinalAssembly
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorBatch
open HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst
open HeckeDetectorRowCount HeckeDetectorAdaptiveCutoff HeckeDetectorFiberPartition
open ProbeHighRowFamily ProbePhysical ProbeMellinBoundary ProbeRaySlots Parameters

local notation "O" => Eisenstein.O

structure CountParametersStage2 (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ) (εm : ℝ) where
  cB : ℝ
  kB : ℝ
  cH : ℝ
  kH : ℝ
  cB_pos : 0 < cB
  cB_one : cB ≤ 1
  kB_pos : 0 < kB
  cH_pos : 0 < cH
  cH_one : cH ≤ 1
  kH_pos : 0 < kH
  balanced : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ ν C height q : ℝ) (i : ℕ),
      1 < U → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → 0 ≤ ε → ε ≤ 1 / 1000 →
      0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage2 (2 * a - 1) q) T allowance i),
      B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots U ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external U) u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ cB kB C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (Budget.rowCountStage2 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν)
  high : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε T allowance Δ C height q : ℝ) (i : ℕ),
      1 < U → 5 / 6 < 2 * a - 1 → a ≤ 1 → 0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C → 0 ≤ height →
      2 * Real.pi * allowance + (3 * i : ℕ) * T ≤ height →
      ∀ {Label Slot : Type} [Fintype Label]
        (B : Batch M H Label Slot U a ε (cutoffStage2 (2 * a - 1) q) T allowance i),
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ cH kH C height εm) →
      (B.rows.card : ℝ) ≤ (Fintype.card Label : ℝ) * (dyadicLength U : ℝ) ^ 2 *
        fiberConstant C height K₀ * (Fintype.card B.Bin : ℝ) *
        U ^ (1 - (2 * a - 1) + 78 * ε + εm)

theorem exists_count_parameters_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M ≤ H) (S : Finset (Ideal O))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ ⊆ Ioi 0) (hφ0 : ∀ y, 0 ≤ φ y) (hφne : φ ≠ 0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) (hB₀ : 0 < B₀)
    (hφs : Function.support φ ⊆ Ioo a₀ b₀) (hφB : ∀ y, φ y ≤ B₀)
    (εm : ℝ) (hεm : 0 < εm) :
    Nonempty (CountParametersStage2 M H εm) := by
  obtain ⟨cB, kB, KB, hcB, hcB1, hkB, hKB, hbalanced⟩ :=
    balanced_adaptive_count_from_raw_moments_stage2 M H hH S φ hφ hφc hφp hφ0 hφne
      a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  obtain ⟨cH, kH, KH, hcH, hcH1, hkH, hKH, hhigh⟩ :=
    high_adaptive_count_from_raw_moments_stage2 M H hH S φ hφ hφc hφp hφ0 hφne
      a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB εm hεm
  exact ⟨⟨cB, kB, cH, kH, hcB, hcB1, hkB, hcH, hcH1, hkH, ⟨KB, hKB, hbalanced⟩, ⟨KH, hKH, hhigh⟩⟩⟩

theorem source_count_parameters_stage2 {Δ : ℝ} {D : HighData Δ} (F : SourceData D)
    {εm : ℝ} (hεm : 0 < εm) :
    Nonempty (CountParametersStage2 F.modulus ⊤ εm) :=
  exists_count_parameters_stage2 F.modulus ⊤ le_top F.S F.w F.smooth F.compact
    F.positive_support (fun x => (F.bounded x).1) F.nonzero 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) F.support (fun x => (F.bounded x).2) εm hεm

lemma momentsStage2_mono_constant {M : Ideal O} [NeZero M] {H : Subgroup (O ⧸ M)ˣ}
    {Label Slot : Type*} {U a ε tstar T allowance : ℝ} {i : ℕ}
    {F : Fiber M H Label Slot U a ε tstar T allowance i}
    {Δ c κ C D height εm : ℝ} (hU : 0 ≤ U) (h : MomentsStage2 F Δ c κ C height εm)
    (hCD : C ≤ D) :
    MomentsStage2 F Δ c κ D height εm where
  base := moments_mono_constant hU h.base hCD
  inverse_marked_s1 hr0 hr1 selected hsel hcap n hn s hs t ht :=
    (h.inverse_marked_s1 hr0 hr1 selected hsel hcap n hn s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))
  inverse_marked_s2 hr0 hr1 selected hsel hcap n hn s hs t ht :=
    (h.inverse_marked_s2 hr0 hr1 selected hsel hcap n hn s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))
  inverse_marked_s3 hr0 hr1 selected hsel hcap n hn s hs t ht :=
    (h.inverse_marked_s3 hr0 hr1 selected hsel hcap n hn s hs t ht).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hU _))

theorem balanced_source_count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage2 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ ν C q : ℝ) (i : ℕ), i ≤ n → 51 / 100 < a → 2 * a - 1 ≤ 5 / 6 → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth → B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external (Z ^ d))
          u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ counts.cB counts.kB
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (Budget.rowCountStage2 (2 * a - 1) (q / (2 * a - 1)) +
          Δ / 4 + 159 * ε + εm + B.mesh + 7 * ν) := by
  obtain ⟨K₀, hK₀, hcount⟩ := counts.balanced
  obtain ⟨K, hK, hpref⟩ := source_count_prefactor_eventually (Label := Label)
    N dmin dmax logCost heightCost momentCost binWidth K₀ hdmin hdmax hl (by linarith) hb
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_all_rpow_ge hcount dmin hdmin, hpref,
    source_count_frequency_eventually n dmax τ heightCost hdmax hτ hh,
    eventually_all_rpow_ge (eventually_gt_atTop (1 : ℝ)) dmin hdmin,
    eventually_ge_atTop (1 : ℝ)] with Z hcount hpref hfreq hU hZ
  intro d hd hd' a ε Δ ν C q i hi ha haδ ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
  have hcard := hcount d hd a ε (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) Δ ν
    (C * Z ^ momentCost) (Z ^ heightCost) q i (hU d hd) ha haδ hε hε' hΔ hΔ' hν (by positivity)
    (by positivity) (hfreq d hd' i hi) B hne hq hmom
  apply hcard.trans
  exact mul_le_mul_of_nonneg_right
    (hpref d hd hd' C a ε (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i
      hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)

theorem high_source_count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage2 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ C q : ℝ) (i : ℕ), i ≤ n → 5 / 6 < 2 * a - 1 → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ counts.cH counts.kH
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (1 - (2 * a - 1) + 78 * ε + εm) := by
  obtain ⟨K₀, hK₀, hcount⟩ := counts.high
  obtain ⟨K, hK, hpref⟩ := source_count_prefactor_eventually (Label := Label)
    N dmin dmax logCost heightCost momentCost binWidth K₀ hdmin hdmax hl (by linarith) hb
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_all_rpow_ge hcount dmin hdmin, hpref,
    source_count_frequency_eventually n dmax τ heightCost hdmax hτ hh,
    eventually_all_rpow_ge (eventually_gt_atTop (1 : ℝ)) dmin hdmin,
    eventually_ge_atTop (1 : ℝ)] with Z hcount hpref hfreq hU hZ
  intro d hd hd' a ε Δ C q i hi ha ha' hε hε' hC Slot B hslots hbin hmom
  have hcard := hcount d hd a ε (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) Δ
    (C * Z ^ momentCost) (Z ^ heightCost) q i (hU d hd) ha ha' hε hε' (by positivity)
    (by positivity) (hfreq d hd' i hi) B hmom
  apply hcard.trans
  exact mul_le_mul_of_nonneg_right
    (hpref d hd hd' C a ε (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i
      hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)

theorem adaptive_source_count_from_raw_moments_stage2
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (Label : Type) [Fintype Label] (N n : ℕ)
    (dmin dmax τ logCost heightCost momentCost binWidth εm : ℝ)
    (hdmin : 0 < dmin) (hdmax : 0 < dmax) (hτ : 0 < τ)
    (hl : 0 < logCost) (hh : τ < heightCost) (hb : 0 < binWidth)
    (counts : CountParametersStage2 M H εm) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax →
      ∀ (a ε Δ ν C q : ℝ) (i : ℕ), i ≤ n → 51 / 100 < a → a ≤ 1 →
        0 ≤ ε → ε ≤ 1 / 1000 → 0 ≤ Δ → Δ ≤ 1 / 8 → 0 < ν → 0 ≤ C →
      ∀ {Slot : Type} (B : Batch M H Label Slot (Z ^ d) a ε
        (cutoffStage2 (2 * a - 1) q) (Z ^ τ) ((Z ^ d) ^ (τ / (2 * dmax))) i),
      B.slots.card ≤ N → B.binWidth = binWidth → B.rows.Nonempty →
      (∀ u ∈ B.rows, rowMean B.slots (Z ^ d) ((2 * a - 1) / 2) B.binWidth B.widths
        (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external (Z ^ d))
          u = q) →
      (∀ bin j J K, ∀ hne : (B.fiberRows bin j J K).Nonempty,
        MomentsStage2 (B.fiber bin j J K hne) Δ
          (if 2 * a - 1 ≤ 5 / 6 then counts.cB else counts.cH)
          (if 2 * a - 1 ≤ 5 / 6 then counts.kB else counts.kH)
          (C * Z ^ momentCost) (Z ^ heightCost) εm) →
      (B.rows.card : ℝ) ≤ K * C * Z ^ (logCost + heightCost + momentCost) *
        (Z ^ d) ^ (adaptiveRowExponentStage2 (2 * a - 1) q Δ ε εm B.mesh ν) := by
  obtain ⟨KB, hKB, hbalanced⟩ := balanced_source_count_from_raw_moments_stage2
    M H Label N n dmin dmax τ logCost heightCost momentCost binWidth εm hdmin hdmax hτ hl hh hb
    counts
  obtain ⟨KH, hKH, hhigh⟩ := high_source_count_from_raw_moments_stage2
    M H Label N n dmin dmax τ logCost heightCost momentCost binWidth εm hdmin hdmax hτ hl hh hb
    counts
  refine ⟨max KB KH, lt_of_lt_of_le hKB (le_max_left _ _), ?_⟩
  filter_upwards [hbalanced, hhigh, eventually_ge_atTop (1 : ℝ)] with Z hb' hh' _hZ
  intro d hd hd' a ε Δ ν C q i hi ha ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
  by_cases hδ : 2 * a - 1 ≤ 5 / 6
  · simp only [if_pos hδ] at hmom
    have hc := hb' d hd hd' a ε Δ ν C q i hi ha hδ ha' hε hε' hΔ hΔ' hν hC B hslots hbin hne hq hmom
    simp only [adaptiveRowExponentStage2, if_pos hδ]
    exact hc.trans (by gcongr; exact le_max_left _ _)
  · simp only [if_neg hδ] at hmom
    have hc := hh' d hd hd' a ε Δ C q i hi (lt_of_not_ge hδ) ha' hε hε' hC B hslots hbin hmom
    simp only [adaptiveRowExponentStage2, if_neg hδ]
    exact hc.trans (by gcongr; exact le_max_right _ _)

section NonfloorClass
variable (M : Ideal O) [NeZero M]
local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)

/-- Fixed Stage-2 count parameters give the upgraded nonfloor amplitude-class estimate. -/
theorem actual_nonfloor_class_from_raw_moments_stage2
    (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh margin loss : ℝ)
    (he : 0 < e) (he1 : e < 1 / 1000) (heps : 0 < eps) (hc : 0 < c) (hcb : c ≤ b) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hdmin : 0 < dmin) (hdmax : 0 ≤ dmax) (hdRange : dmin ≤ dmax) (hrmin : 0 < rmin)
    (hτ : 0 < τ) (hε : 0 < ε) (hκ : 0 < κ) (hcost : 0 ≤ cost) (hmesh : 0 < mesh)
    (hbudget : 8 * e * R + κ ≤ ε) (hgap : ε < rmin * mesh) (hmargin : 0 < margin)
    (hheight : 2 * τ < dmin * cost) (hloss : τ * (2 + 4 * eps) < loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4 * e) S)
    (hmax : ∀ P ∈ S, P.IsMaximal)
    (ell : Fin N → ℝ) (hell : Function.Injective ell)
    (hello : ∀ j, dmax * rmin ≤ ell j) (hellhi : ∀ j, ell j ≤ dmin * R)
    (W : Fin N → ℝ → ℂ)
    (hWs : ∀ j, Function.support (W j) ⊆ Ioo c b) (hW : ∀ j, ContDiff ℝ ∞ (W j))
    (hWB : ∀ j t, ‖W j t‖ ≤ A) (hellsum : ∑ j, ell j = 1 / 6)
    (hdtop : dmax ≤ 37 / 42) (hε1 : ε ≤ 1 / 1000) (hκ1 : κ ≤ 1)
    (hτzero : τ < dmin / 2) (hτheight : 4 * τ < dmin * cost)
    (hwbudget : 12 * e * ((22 : ℝ) + 2) + 8 * κ + 2 * cost ≤ ε / 2)
    (εm Δ ν logCost heightCost momentCost : ℝ)
    (_hεm : 0 < εm) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / 8) (hν : 0 < ν)
    (hlog : 0 < logCost) (hMomentHeight : τ < heightCost)
    (counts : CountParametersStage2 M H εm) :
    ∃ C : ℝ, 0 < C ∧
    ∀ η : Character, ∀ᶠ Z : ℝ in atTop,
      ∀ d : ℝ, dmin ≤ d → d ≤ dmax → ∀ (v a C0 : ℝ), 0 ≤ v → 51 / 100 < a → a ≤ 1 → 0 ≤ C0 →
      ∀ rows : Finset FreeRow,
      (∀ u ∈ rows, u.val ≠ 1 ∧ Z ^ (1 / 100 : ℝ) ≤ rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val ≠ 0 ∧ rowNorm u ≤ Z ^ (d - margin)) →
      (∀ u ∈ rows, Z ^ v ≤ rowNorm u ∧ rowNorm u ≤ 2 * Z ^ v) →
      ∀ i : ℕ, i ≤ n →
      (∀ u ∈ rows, detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3 * (i + 1 : ℕ) * Z ^ τ) < a + 2 * e) →
      (∀ u ∈ rows, a ≤ detectorMaximum
        (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3 * i : ℕ) * Z ^ τ)) →
      let Y : Fin N → ℝ := fun j => Z ^ (ell j)
      let T : Fin N → Finset ProbePhysical.PrimeIdeal :=
        fun j => pool (RayQuotient.identityClass M H) S c b (Y j)
      ∀ t : HeightSpace,
        ((|t.1.1| ≤ (3 * i + 1 : ℕ) * Z ^ τ ∧ |t.2| ≤ (3 * i + 1 : ℕ) * Z ^ τ) ∧
          |t.1.2| ≤ (3 * i + 1 : ℕ) * Z ^ τ) →
      let z : ℂ := (17 / 50 : ℂ) + t.1.2 * Complex.I
      SourceMomentsAtStage2 M H hH S hS.prime η rows ell W Z d a ε τ dmax b R mesh i z Δ
        (if 2 * a - 1 ≤ 5 / 6 then counts.cB else counts.cH)
        (if 2 * a - 1 ≤ 5 / 6 then counts.kB else counts.kH)
        (C0 * Z ^ momentCost) (Z ^ heightCost) εm →
      let Q := physical M H (fun u : FreeRow => u.val) W (fun _ => b)
        (fun j => ell j / d) (fun _ => z) (Z ^ d)
      ∀ bin : BinLabel (Finset.univ : Finset (Fin N)) ((2 * a - 1) / 2) mesh,
      let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) mesh hmesh
        (fun j => ell j / d) Q bin
      let q := classMean Finset.univ ((2 * a - 1) / 2) mesh (fun j => ell j / d) bin
      rows'.Nonempty → 0 ≤ q ∧ q ≤ (2 * a - 1) / 2 ∧
      ‖cubeArithmeticSum S hS hmax η rows' T (nonfloorPoolOutside M H S N c b Y) W Y a e t‖ ≤
        C * C0 * (η.modulus.absNorm : ℝ) ^ (2 * eps) *
          Z ^ (logCost + heightCost + momentCost +
            d * adaptiveRowExponentStage2 (2 * a - 1) q Δ ε εm R ν +
            v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6) := by
  have hdmax0 : 0 < dmax := hdmin.trans_le hdRange
  obtain ⟨K, hK, hcount⟩ :=
    adaptive_source_count_from_raw_moments_stage2 M H
      (Sum Bool (RayQuotient.Characters M H)) N n dmin dmax τ logCost heightCost momentCost mesh εm
      hdmin hdmax0 hτ hlog hMomentHeight hmesh counts
  obtain ⟨C, hC, hphysical⟩ :=
    actual_class_cube_arithmetic M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh
      (1 / 100) margin loss he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost
      hmesh (by norm_num) hbudget hgap hmargin hheight hloss S hS hfirst hmax ell hell hello
      hellhi W hWs hW hWB hellsum
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro η
  have hbatches := actual_source_amplitude_batches_stage2 M H hH S hS hmax η
    dmin dmax τ ε e κ cost margin R mesh n hdmin hdRange hdtop hτ hτzero hτheight
    hε he he1 hκ hκ1 hcost hmargin hR hmesh hwbudget
  filter_upwards [hphysical η, hcount, hbatches, eventually_gt_atTop (1 : ℝ)] with Z hphysical
    hcount hbatch hZ
  intro d hd hd' v a C0 hv ha ha' hC0 rows hrows hnorm i hi hnext hcurrent
  dsimp only
  intro t ht hmom bin hne
  have hZp : 0 < Z := zero_lt_one.trans hZ
  have hd0 : 0 < d := hdmin.trans_le hd
  let z : ℂ := (17 / 50 : ℂ) + t.1.2 * Complex.I
  let Q := physical M H (fun u : FreeRow => u.val) W (fun _ => b)
    (fun j => ell j / d) (fun _ => z) (Z ^ d)
  let rows' := amplitudeRows rows Finset.univ (Z ^ d) ((2 * a - 1) / 2) mesh hmesh
    (fun j => ell j / d) Q bin
  let q := classMean Finset.univ ((2 * a - 1) / 2) mesh (fun j => ell j / d) bin
  have hsub : rows' ⊆ rows := Finset.filter_subset _ _
  have hrowne : rows.Nonempty := hne.mono hsub
  have hband : rows ⊆ rowBand (Z ^ (1 / 100 : ℝ)) (2 * Z ^ v + 1) := by
    intro u hu
    exact mem_rowBand.mpr ⟨(hrows u hu).1, (hrows u hu).2.1, by linarith [(hnorm u hu).2]⟩
  have hellpos (j : Fin N) : 0 < ell j := (mul_pos hdmax0 hrmin).trans_le (hello j)
  obtain ⟨B, hBr, hBd, hRev, hSlots, hWidths, hW', hUpper, hExternal, hMesh, hBin, hFam, hMean⟩ :=
    hbatch d hd hd' (2 * Z ^ v + 1) rows hrowne hband (fun u hu => (hrows u hu).2.2.1)
      (fun u hu => (hrows u hu).2.2.2) a i hi ha ha' hnext hcurrent
      N ell hellpos hellhi hellsum W (fun _ => b) (fun _ => z) bin hne
  have hBsub : B.rows ⊆ rows := hBr ▸ hsub
  have hBfam : ∀ u ∈ B.rows, ∀ j,
      B.family u j = sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j :=
    fun u hu j => hFam u (hBr ▸ hu) j
  have hraw := hmom q B hBsub hBd hRev hSlots hWidths hW' hUpper hExternal hMesh hBin hBfam
  have hcard := hcount d hd hd' a ε Δ ν C0 q i hi ha ha' hε.le hε1 hΔ hΔ1 hν hC0 B
    (by rw [hSlots]; simp) hBin (hBr.symm ▸ hne) hMean hraw
  rw [hBr, hMesh] at hcard
  have hqb := classMean_bounds rows Finset.univ (Z ^ d) (2 * a - 1) mesh hmesh
    (fun j => ell j / d) Q bin (by linarith) (fun j _ => div_nonneg (hellpos j).le hd0.le)
    (by rw [source_slot_length_sum Finset.univ ell d hellsum]; positivity) hne
  refine ⟨hqb.1, hqb.2, ?_⟩
  have hp := hphysical d hd hd' v a q (K * C0 * Z ^ (logCost + heightCost + momentCost))
    (adaptiveRowExponentStage2 (2 * a - 1) q Δ ε εm R ν) hv ha.le ha' (by positivity) rows'
    (fun u hu => hrows u (hsub hu)) (fun u hu => hnorm u (hsub hu)) hcard i hi
    (fun u hu => hnext u (hsub hu)) t ht
    (fun u hu => source_amplitude_class_mean M H ell W Z d b a mesh z hZp hd0.ne' hmesh rows bin u hu)
  apply hp.trans_eq
  rw [show logCost + heightCost + momentCost +
      d * adaptiveRowExponentStage2 (2 * a - 1) q Δ ε εm R ν +
      v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6 =
      (logCost + heightCost + momentCost) + (d * adaptiveRowExponentStage2 (2 * a - 1) q Δ ε εm R ν +
      v * (a - 1 / 2 + 12 * e + eps * (N + 8) - 17 / 50) + loss - 2 / 75 + q / 6 + mesh / 6) by ring,
    Real.rpow_add hZp (logCost + heightCost + momentCost)]
  ring

end NonfloorClass
end ProbeFinalAssembly

end GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein
