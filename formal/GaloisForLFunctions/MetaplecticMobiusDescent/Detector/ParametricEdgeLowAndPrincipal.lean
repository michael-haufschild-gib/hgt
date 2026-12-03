import GaloisForLFunctions.MetaplecticMobiusDescent.Reflection.EdgeReflectedEnergy
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.PrincipalSignalComparison
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.SubSevenEighthsLowProbe
import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.SubSevenEighthsPrincipalComparison

/-!
# Parametric Low Physical Detector Bounds and Principal-Row Comparison Across Edge Vertices

Establishes the normalized low-frequency physical detector bound and normalized principal-residue
contour comparison uniformly for every Gram-admissible edge vertex `V = (lx, ly, ellMax)` satisfying
`EdgeVertexValid V`:

* `lx + ly + ellMax = 1` (`M₀ = 1 - ellMax = lx + ly`),
* `1 / 3 ≤ lx < ly ≤ 1 / 2`, `23 / 50 ≤ ly`, `1 / 8 ≤ ellMax < 1 / 5`,
* `1 + 3 * ellMax ≤ 2 * (1 - ellMax)`, `4 / 5 ≤ 1 - lx + ellMax`,
* `0 < 2 * lx - ly - ellMax`, `0 < lx - ellMax`.

For every valid edge vertex `V`:
* `V.gramExp = (5 * V.lx + V.ly) / 12` governs the normalized low physical probe
  `O(Z^{V.gramExp + loss})`.
* `V.principalShift = V.lx / 3 + V.ellMax / 6 - 5 / 6` governs the normalized principal contour
  comparison to `HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) V.principalShift Z`.
* `V.gramExp - V.principalShift = 11 / 12 - V.ellMax / 4` (`gramExp_sub_principalShift_eq`).
-/

noncomputable section
open MeasureTheory Set Filter Asymptotics Complex
open scoped BigOperators Classical Topology InnerProductSpace ComplexConjugate MatrixGroups ENNReal
open scoped ContDiff FourierTransform SchwartzMap

namespace GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

/-- Edge scale exponents `(lx, ly, ellMax)` for the cubic physical probe `(Z^{lx}, Z^{ly}, Z)` with
total prime-slot exponent `∑ i, ell i = ellMax`. -/
structure EdgeVertexSpec where
  lx : ℝ
  ly : ℝ
  ellMax : ℝ

namespace EdgeVertexSpec

/-- Parent reflected-scale sum `M₀ = lx + ly`. -/
def M0 (V : EdgeVertexSpec) : ℝ := V.lx + V.ly

/-- Normalized low-detector Gram exponent `(5 lx + ly) / 12`. -/
def gramExp (V : EdgeVertexSpec) : ℝ := (5 * V.lx + V.ly) / 12

/-- Principal contour shift `lx / 3 + ellMax / 6 - 5 / 6`. -/
def principalShift (V : EdgeVertexSpec) : ℝ := V.lx / 3 + V.ellMax / 6 - 5 / 6

/-- Edge low-boundary abscissa `11 / 12 - ellMax / 4`. -/
def sigma0 (V : EdgeVertexSpec) : ℝ := 11 / 12 - V.ellMax / 4

end EdgeVertexSpec

/-- Admissibility conditions for an edge vertex `V = (lx, ly, ellMax)` on the unit simplex
`lx + ly + ellMax = 1`. -/
structure EdgeVertexValid (V : EdgeVertexSpec) : Prop where
  sum_eq_one : V.lx + V.ly + V.ellMax = 1
  lx_bounds : 1 / 3 ≤ V.lx ∧ V.lx < V.ly
  ly_bounds : 23 / 50 ≤ V.ly ∧ V.ly ≤ 1 / 2
  ell_bounds : 1 / 8 ≤ V.ellMax ∧ V.ellMax < 1 / 5 ∧ 1 + 3 * V.ellMax ≤ 2 * (1 - V.ellMax)
  gram_gap_pos : 0 < 2 * V.lx - V.ly - V.ellMax
  lx_gt_ell : 0 < V.lx - V.ellMax
  principal_slope_ge : 4 / 5 ≤ 1 - V.lx + V.ellMax

theorem EdgeVertexValid.gramExp_sub_principalShift_eq {V : EdgeVertexSpec} (hV : EdgeVertexValid V) :
    V.gramExp - V.principalShift = V.sigma0 := by
  have hs := hV.sum_eq_one
  unfold EdgeVertexSpec.gramExp EdgeVertexSpec.principalShift EdgeVertexSpec.sigma0
  linarith only [hs]

theorem EdgeVertexValid.M0_eq_one_sub_ell {V : EdgeVertexSpec} (hV : EdgeVertexValid V) :
    V.M0 = 1 - V.ellMax := by
  have hs := hV.sum_eq_one
  unfold EdgeVertexSpec.M0
  linarith only [hs]

namespace InverseReflectedPhase

open Eisenstein CubicJacobi CubicRamified CompletedGauss CanonicalRowCompletion
local notation "Eis" => Eisenstein.O

/-- Specialization of `edge_low_original_completed_energy` to any valid `V : EdgeVertexSpec`. -/
theorem edgeVertex_low_original_completed_energy {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (Q : Ideal Eis) (hQ : Q ≠ 0)
    (F : Ideal Eis) (hF : Squarefree F) (m : Eis) (hm : m ≠ 0)
    (hmLam : lambda ∣ m) (hm2 : (2 : Eis) ∣ m)
    (hperiod : Q * Ideal.span {(72 : Eis)} ∣ Ideal.span {m})
    (hbad : ∀ P ∈ fixedBadPrimes, P ∣ Ideal.span {m} * F)
    (lo hi : ℝ) (hlo : 0 < lo)
    (W : ℝ → ℂ) (hWs : Function.support W ⊆ Set.Icc lo hi) (hW : ContDiff ℝ ∞ W)
    (Ck η : ℝ) (hCk : 0 < Ck) (hη : 0 < η) (hη1 : η ≤ 1) (rmax : ℕ) :
    ∃ (degree : ℕ) (C Z₀ : ℝ), 0 < C ∧ 1 < Z₀ ∧
    ∀ {σ : Type*} [Fintype σ] [DecidableEq σ], ∀ (Z d ell0 shift : ℝ),
      Z₀ ≤ Z → 0 ≤ d → d ≤ V.ellMax → 0 ≤ ell0 → ell0 ≤ V.ellMax - d + η → |shift| ≤ η →
    ∀ (parents : Finset (Ideal Eis)),
      (∀ I ∈ parents, I ≠ 0 ∧ (Ideal.absNorm I : ℝ) ≤ Ck * Z ^ (V.M0 - 2 * d)) →
      Fintype.card σ ≤ rmax → ∀ (lists : σ → Finset (Ideal Eis)) (H : σ → ℝ),
      Pairwise (fun i j => Disjoint (lists i) (lists j)) →
      (∀ i, ∀ P ∈ lists i, P.IsMaximal) →
      (∀ i, ∀ P ∈ lists i, lambda ∉ P) →
      (∀ i, ∀ P ∈ lists i, Prime P) →
      (∀ i, ∀ P ∈ lists i, ringChar (Eis ⧸ P) ≠ 2) →
      (∀ i, 1 ≤ H i) → (∀ i, ∀ P ∈ lists i, (Ideal.absNorm P : ℝ) ≤ H i) → (∏ i, H i) ≤ Z ^ ell0 →
    ∀ (Ψ : Eis →* ℂ), (∀ n, ‖Ψ n‖ ≤ 1) → CanonicalCoefficientClass.FactorsModulo Q Ψ →
    ∀ (u : Eisˣ) (θ : ℝ) (w : ∀ i, lists i → ℂ), (∀ i P, ‖w i P‖ ≤ 1) →
      (∑ I ∈ parents,
        ‖∑ p : ∀ i, lists i, (∏ i, w i (p i)) * InverseMoment.markedCompletedT
          (rowTwist Ψ m (cubicIdealGenerator F)
            (u.val * cubicIdealGenerator I)) (CompletedHeight.normTwistedSource W θ)
          (Z ^ (1 + ell0 + shift)) (fun A => ∏ i, if (p i).val ∣ A then (1 : ℂ) else 0)‖ ^ 2) ≤
      C * (1 + ‖θ‖) ^ degree * Z ^ ((V.M0 - 7 * d / 4) + 507 * η) := by
  have hM0_eq := hV.M0_eq_one_sub_ell
  have hell := hV.ell_bounds
  exact edge_low_original_completed_energy V.M0 V.ellMax
    (by linarith only [hM0_eq]) (by linarith only [hM0_eq, hell.2.1]) (by linarith only [hell.1])
    Q hQ F hF m hm hmLam hm2 hperiod hbad lo hi hlo W hWs hW Ck η hCk hη hη1 rmax

end InverseReflectedPhase

/-! ### Part 1: Parametric Low Physical Detector Bounds -/

namespace ParametricEdgeLowProbe
open Eisenstein CubicJacobi CubicRamified CompletedGauss CanonicalRowCompletion SchwartzPlanePoisson
open CanonicalQuadraticSieve RayFourExpansion
open ProbePhysical ProbePrincipalResidueActual ProbeRaySlots PrincipalSignalComparison PrincipalMellinResidues
local notation "O" => Eisenstein.O
local notation "Id" => Ideal O
local notation "SupportedIdeal" => {I : Ideal O // Supported I}
local instance instFintypeUnitsOEdgeVertex : Fintype Oˣ := @Fintype.ofFinite _ cubic_units_finite

lemma edgeVertex_lowLength_bounds {V : EdgeVertexSpec} {K : ℕ} (ell : Fin K → ℝ)
    (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax) (J : Finset (Fin K)) :
    0 ≤ lowUnselectedLength ell J ∧ lowUnselectedLength ell J ≤ V.ellMax ∧
    0 ≤ lowSelectedLength ell J ∧ lowSelectedLength ell J ≤ V.ellMax - lowUnselectedLength ell J := by
  have hu : 0 ≤ lowUnselectedLength ell J := Finset.sum_nonneg (fun i _ => hell i)
  have hs : 0 ≤ lowSelectedLength ell J := Finset.sum_nonneg (fun i _ => hell i.val)
  have he := lowLength_sum ell J
  exact ⟨hu, by linarith, hs, by linarith⟩

lemma edgeVertex_lowUnselectedProduct_norm_bound {V : EdgeVertexSpec} {K : ℕ} (ell : Fin K → ℝ)
    (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (b Z : ℝ) (hb : 1 ≤ b) (hZ : 1 ≤ Z) (slots : Fin K → Finset O)
    (hslots : ∀ i x, x ∈ slots i → elementNorm x ≤ b * Z ^ (ell i))
    (J : Finset (Fin K)) (a : LowUnselectedTuple slots J) :
    elementNorm (∏ i : J, (a i).val) ≤ b ^ K * Z ^ V.ellMax := by
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hsub : ∑ i ∈ J, ell i ≤ V.ellMax :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hell i)).trans hsum
  have hc : J.card ≤ K := by simpa using Finset.card_le_card (Finset.subset_univ J)
  rw [elementNorm_finset_prod]
  calc
    _ ≤ ∏ i : J, b * Z ^ (ell i.val) := Finset.prod_le_prod (fun _ _ => by unfold elementNorm; positivity)
      (fun i _ => hslots i.val _ (a i).property)
    _ = b ^ J.card * Z ^ (∑ i ∈ J, ell i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← Real.rpow_sum_of_pos hz, Finset.sum_coe_sort]
    _ ≤ b ^ K * Z ^ V.ellMax := mul_le_mul (pow_le_pow_right₀ hb hc)
      (Real.rpow_le_rpow_of_exponent_le hZ hsub) (by positivity) (by positivity)

lemma edgeVertex_source_scale_ratio (V : EdgeVertexSpec) (Z : ℝ) (hZ : 0 < Z) :
    Z ^ V.ly / Z ^ V.lx = Z ^ (V.ly - V.lx) :=
  (Real.rpow_sub hZ V.ly V.lx).symm

lemma edgeVertex_source_scale_square (V : EdgeVertexSpec) (Z : ℝ) (hZ : 0 < Z) :
    Z ^ (2 * V.lx - V.ly) * Z ^ V.ly = (Z ^ V.lx) ^ 2 := by
  rw [← Real.rpow_add hZ, ← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
  congr 1; push_cast; ring

lemma edgeVertex_source_gram_power (V : EdgeVertexSpec) (Z δ : ℝ) (hZ : 0 < Z) :
    Z ^ V.lx * (Z ^ (V.ly - V.lx)) ^ (1 / 6 : ℝ) * (Z ^ V.ly) ^ δ =
      Z ^ (2 * V.gramExp + V.ly * δ) := by
  rw [← Real.rpow_mul hZ.le, ← Real.rpow_mul hZ.le, ← Real.rpow_add hZ, ← Real.rpow_add hZ]
  congr 1; unfold EdgeVertexSpec.gramExp; ring

lemma edgeVertex_source_gram_sqrt_power (V : EdgeVertexSpec) (Z δ : ℝ) (hZ : 0 < Z) :
    Real.sqrt (Z ^ (2 * V.gramExp + V.ly * δ)) = Z ^ (V.gramExp + (V.ly / 2) * δ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ.le]
  congr 1; ring

lemma edgeVertex_source_compensated_scale_admissible {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (q Z L : ℝ) (hq : 1 ≤ q) (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hql : q ≤ Z ^ (V.ly - V.lx)) (hLl : L ≤ Z ^ (2 * V.lx - V.ly)) :
    1 ≤ Z ^ V.ly / L ∧
    q * Z ^ V.lx ≤ Z ^ V.ly ∧
    L * Z ^ V.ly ≤ q ^ 2 * (Z ^ V.lx) ^ 2 := by
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hxy := hV.lx_bounds.2
  refine ⟨(le_div_iff₀ hl).mpr (by
    simpa using hLl.trans (Real.rpow_le_rpow_of_exponent_le hZ (by linarith only [hxy]))), ?_, ?_⟩
  · apply (le_div_iff₀ (Real.rpow_pos_of_pos hz V.lx)).mp
    rwa [edgeVertex_source_scale_ratio V Z hz]
  · calc
      _ ≤ Z ^ (2 * V.lx - V.ly) * Z ^ V.ly := mul_le_mul_of_nonneg_right hLl (by positivity)
      _ = (Z ^ V.lx) ^ 2 := edgeVertex_source_scale_square V Z hz
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hq)

lemma edgeVertex_lowGramFactor_source_bound {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (C : CalibrationData) (Z L δ : ℝ) (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hql : elementNorm C.generator ≤ Z ^ (V.ly - V.lx))
    (hLl : L ≤ Z ^ (2 * V.lx - V.ly)) (hδ : 0 ≤ δ) :
    lowGramFactor C (Z ^ V.lx / L) (Z ^ V.ly / L) δ ≤
      Real.sqrt (3 * elementNorm C.generator / L) * Z ^ (V.gramExp + (V.ly / 2) * δ) := by
  let q := elementNorm C.generator
  have hq : 1 ≤ q := calibration_elementNorm_ge_one C
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨_, hqp, ht⟩ := edgeVertex_source_compensated_scale_admissible hV q Z L hq hZ hL hql hLl
  have hb := compensated_gram_scale_bound q (Z ^ V.lx) (Z ^ V.ly)
    L δ hq0 (by positivity) (by positivity) hL hδ hqp ht
  have hratio : Z ^ V.ly / (q * Z ^ V.lx) ≤ Z ^ (V.ly - V.lx) := by
    rw [← edgeVertex_source_scale_ratio V Z hz]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) hq)
  have hscale : (lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L) / (Z ^ V.ly / L)) *
      (1 + ((Z ^ V.ly / L) ^ 2 / lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L)) ^ (1 / 6 : ℝ) +
      ((Z ^ V.ly / L) ^ 2 / lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L)) ^ 2 /
        (Z ^ V.ly / L)) * (Z ^ V.ly / L) ^ δ ≤
      (3 * q / L) * Z ^ (2 * V.gramExp + V.ly * δ) := by
    unfold lowPhysicalScale
    apply hb.trans
    calc
      _ ≤ 3 * (q * Z ^ V.lx / L) * (Z ^ (V.ly - V.lx)) ^ (1 / 6 : ℝ) * (Z ^ V.ly) ^ δ := by gcongr
      _ = (3 * q / L) * (Z ^ V.lx * (Z ^ (V.ly - V.lx)) ^ (1 / 6 : ℝ) * (Z ^ V.ly) ^ δ) := by ring
      _ = _ := by rw [edgeVertex_source_gram_power V Z δ hz]
  unfold lowGramFactor
  apply (Real.sqrt_le_sqrt hscale).trans_eq
  rw [Real.sqrt_mul (by positivity), edgeVertex_source_gram_sqrt_power V Z δ hz]

theorem eventually_edgeVertex_slot_scales {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (C : CalibrationData) (ell : Fin K → ℝ)
    (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax) (b : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ Z : ℝ in Filter.atTop, 1 ≤ Z ∧
      ∀ (slots : Fin K → Finset O) (_hslots : ∀ i x, x ∈ slots i → x ≠ 0),
      (∀ i x, x ∈ slots i → elementNorm x ≤ b * Z ^ (ell i)) →
      ∀ (J : Finset (Fin K)) (a : LowUnselectedTuple slots J),
      let L := elementNorm (∏ i : J, (a i).val)
      1 ≤ Z ^ V.ly / L ∧
      1 ≤ (Z ^ V.ly / L) ^ 2 / lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L) ∧
      ∀ δ : ℝ, 0 ≤ δ →
        lowGramFactor C (Z ^ V.lx / L) (Z ^ V.ly / L) δ ≤
          Real.sqrt (3 * elementNorm C.generator / L) * Z ^ (V.gramExp + (V.ly / 2) * δ) := by
  have hdiff_pos : 0 < V.ly - V.lx := sub_pos.mpr hV.lx_bounds.2
  have hgap_pos : 0 < 2 * V.lx - V.ly - V.ellMax := hV.gram_gap_pos
  have hq := (tendsto_rpow_atTop hdiff_pos).eventually
    (Filter.eventually_ge_atTop (elementNorm C.generator))
  have hbZ := (tendsto_rpow_atTop hgap_pos).eventually (Filter.eventually_ge_atTop (b ^ K))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hq, hbZ] with Z hZ hq hbZ
  refine ⟨hZ, ?_⟩
  intro slots hslots hnorm J a
  let L := elementNorm (∏ i : J, (a i).val)
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hL : 1 ≤ L := lowUnselectedProduct_norm_ge_one slots hslots J a
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLB : L ≤ b ^ K * Z ^ V.ellMax :=
    edgeVertex_lowUnselectedProduct_norm_bound ell hell hsum b Z hb hZ slots hnorm J a
  have hLl : L ≤ Z ^ (2 * V.lx - V.ly) := calc
    L ≤ b ^ K * Z ^ V.ellMax := hLB
    _ ≤ Z ^ (2 * V.lx - V.ly - V.ellMax) * Z ^ V.ellMax := mul_le_mul_of_nonneg_right hbZ (by positivity)
    _ = Z ^ (2 * V.lx - V.ly) := by rw [← Real.rpow_add hz]; congr 1; ring
  obtain ⟨hy, hp, _⟩ := edgeVertex_source_compensated_scale_admissible hV _ Z L
    (calibration_elementNorm_ge_one C) hZ hL hq hLl
  refine ⟨hy, ?_, fun δ hδ => edgeVertex_lowGramFactor_source_bound hV C Z L δ hZ hL hq hLl hδ⟩
  rw [lowPhysicalScale, compensated_gram_ratio _ _ _ _ (calibration_elementNorm_pos C)
    (by positivity) (by positivity) hl]
  exact (le_div_iff₀ (mul_pos (calibration_elementNorm_pos C) (by positivity))).mpr (by simpa using hp)

lemma edgeVertex_lowPhysicalScale_source (V : EdgeVertexSpec) (C : CalibrationData)
    (Z L : ℝ) (hZ : 0 < Z) :
    lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L) =
      elementNorm C.generator * Z ^ V.M0 / L ^ 2 := by
  unfold lowPhysicalScale EdgeVertexSpec.M0
  rw [Real.rpow_add hZ]
  ring

lemma edgeVertex_lowPhysicalScale_nominal_bound (V : EdgeVertexSpec) (C : CalibrationData)
    (Z L c d : ℝ) (hZ : 0 < Z) (hc : 0 < c) (hL : c * Z ^ d ≤ L) :
    lowPhysicalScale C (Z ^ V.lx / L) (Z ^ V.ly / L) ≤
      (elementNorm C.generator / c ^ 2) * Z ^ (V.M0 - 2 * d) := by
  rw [edgeVertex_lowPhysicalScale_source V C Z L hZ]
  calc
    _ ≤ elementNorm C.generator * Z ^ V.M0 / (c * Z ^ d) ^ 2 :=
      div_le_div_of_nonneg_left (by unfold elementNorm; positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hL 2)
    _ = _ := by
      have hp : (Z ^ d) ^ 2 = Z ^ (2 * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
        congr 1; push_cast; ring
      rw [mul_pow, hp, Real.rpow_sub hZ]
      ring

lemma edgeVertex_low_inverse_power_cancel (M0 Z d α : ℝ) (hZ : 0 < Z) :
    Z ^ (M0 - 7 * d / 4 + α) * (Z ^ d) ^ 2 / Z ^ M0 = Z ^ (d / 4 + α) := by
  have hp : (Z ^ d) ^ 2 = Z ^ (2 * d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
    congr 1; push_cast; ring
  rw [hp, ← Real.rpow_add hZ, ← Real.rpow_sub hZ]
  congr 1; ring

lemma edgeVertex_low_inverse_sqrt_normalized (M0 q C B Z L d α H E : ℝ) (n : ℕ)
    (hq : 0 < q) (hC : 0 ≤ C) (_hB : 0 ≤ B) (hZ : 0 < Z) (hL : 0 < L) (hH : 1 ≤ H)
    (hE : 0 ≤ E) (hEL : E ≤ C * H ^ n * Z ^ (M0 - 7 * d / 4 + α)) (hLB : L ≤ B * Z ^ d) :
    Real.sqrt E / Real.sqrt (q * Z ^ M0 / L ^ 2) ≤
      Real.sqrt (C * B ^ 2 / q) * H ^ n * Z ^ (d / 8 + α / 2) := by
  have hratio : E / (q * Z ^ M0 / L ^ 2) ≤ (C * B ^ 2 / q) * H ^ n * Z ^ (d / 4 + α) := by
    calc
      _ ≤ (C * H ^ n * Z ^ (M0 - 7 * d / 4 + α)) / (q * Z ^ M0 / L ^ 2) :=
        div_le_div_of_nonneg_right hEL (by positivity)
      _ = (C * H ^ n * Z ^ (M0 - 7 * d / 4 + α)) * L ^ 2 / (q * Z ^ M0) := by field_simp
      _ ≤ (C * H ^ n * Z ^ (M0 - 7 * d / 4 + α)) * (B * Z ^ d) ^ 2 / (q * Z ^ M0) := by gcongr
      _ = (C * B ^ 2 / q) * H ^ n * (Z ^ (M0 - 7 * d / 4 + α) * (Z ^ d) ^ 2 / Z ^ M0) := by ring
      _ = _ := by rw [edgeVertex_low_inverse_power_cancel M0 Z d α hZ]
  rw [← Real.sqrt_div hE]
  apply (Real.sqrt_le_sqrt hratio).trans
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hp : Real.sqrt (Z ^ (d / 4 + α)) = Z ^ (d / 8 + α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ.le]
    congr 1; ring
  rw [hp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_pow₀ hH))) (by positivity))
    (by positivity)

theorem edgeVertex_low_selected_physical_energy {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    (K : ℕ) (Ck ε : ℝ) (hCk : 0 < Ck) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ degree : ℕ, ∃ C Z₀ : ℝ, 0 < C ∧ 1 < Z₀ ∧
    ∀ (Z d ell0 shift : ℝ), Z₀ ≤ Z → 0 ≤ d → d ≤ V.ellMax → 0 ≤ ell0 →
      ell0 ≤ V.ellMax - d + ε → |shift| ≤ ε →
    ∀ (R : Finset O), (∀ z ∈ R, z ≠ 0 ∧ elementNorm z ≤ Ck * Z ^ (V.M0 - 2 * d)) →
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
    ∀ (J : Finset (Fin K)) (H : SelectedSlot J → ℝ),
      (∀ i, 1 ≤ H i) → (∀ i P, P ∈ T i.val → (Ideal.absNorm P.val : ℝ) ≤ H i) → (∏ i, H i) ≤ Z ^ ell0 →
    ∀ (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) → ∀ (Y : Fin K → ℝ) (t : ℝ) (σ : RayRing),
      (∑ z ∈ R, ‖lowSelectedInverseRow Finset.univ
        (lowSelectedWeight η (fun i => canonicalSlotSupport (T i)) J W Y t)
        η S hS (lowSelectedIdeal (fun i => canonicalSlotSupport (T i)) J) (Z ^ (1 + ell0 + shift)) t σ z‖ ^ 2) ≤
        C * (1 + ‖t‖) ^ degree * Z ^ ((V.M0 - 7 * d / 4) + 507 * ε) := by
  obtain ⟨degree, C, Z₀, hC, hZ₀, he⟩ := InverseReflectedPhase.edgeVertex_low_original_completed_energy hV
    (lowReflectionPeriod η S hS) (lowReflectionPeriod_ne_zero η S hS)
    (1 : Id) squarefree_one (lowReflectionMask η S hS) (lowReflectionMask_ne_zero η S hS)
    (lowReflectionMask_bad η S hS hbad).1 (lowReflectionMask_bad η S hS hbad).2
    (lowReflectionMask_period η S hS) (lowReflectionMask_bad_ideals η S hS hbad)
    (1 / 2) 2 (by norm_num) gaussianFixedWindow gaussianFixedWindow_support gaussianFixedWindow_contDiff
    Ck ε hCk hε hε1 K
  let C0 := (lowCorrectionEnergy + 1) * ((Fintype.card RayCharacter : ℝ) + 1) * 6 * C
  have hC0 : 0 < C0 := by have hh := lowCorrectionEnergy_nonneg; dsimp [C0]; positivity
  refine ⟨degree, C0, Z₀, hC0, hZ₀, ?_⟩
  intro Z d ell0 shift hZ hd hd1 hell hellcap hshift R hR T hT hout hdis J H hH1 hH hprod W hW Y t σ
  let L := fun i : SelectedSlot J => lowPrimeIdealList (lowPeriodPrimeList η S hS (T i.val))
  have hLP (i : SelectedSlot J) : lowPeriodPrimeList η S hS (T i.val) ⊆ T i.val := Finset.filter_subset _ _
  have hLS (i : SelectedSlot J) : ∀ P ∈ lowPeriodPrimeList η S hS (T i.val), Supported P.val :=
    fun P hP => hT i.val P (hLP i hP)
  have hlists : Pairwise (fun i j => Disjoint (L i) (L j)) :=
    lowPrimeIdealList_disjoint _ (lowPeriodPrimeList_disjoint η S hS _
      (fun i j hij => hdis (fun h => hij (Subtype.ext h))))
  have hparents : ∀ I ∈ lowIdealRows R, I ≠ 0 ∧ (Ideal.absNorm I : ℝ) ≤ Ck * Z ^ (V.M0 - 2 * d) :=
    fun I hI => ⟨lowIdealRows_nonzero R (fun z hz => (hR z hz).1) I hI,
      lowIdealRows_norm_bound R _ (fun z hz => (hR z hz).2) I hI⟩
  have hcard : Fintype.card (SelectedSlot J) ≤ K := by
    simpa only [Fintype.card_coe, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (Finset.univ \ J))
  have hrow (χ : RayCharacter) (u : Oˣ) :
      (∑ I ∈ lowIdealRows R, ‖lowActualIdealPolynomial L
        (fun i I => lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryIdealGenerator I))
        (rowTwist (physicalRayPeriodicBase η S hS σ χ) (lowReflectionMask η S hS)
          (cubicIdealGenerator (1 : Id)) (u.val * cubicIdealGenerator I))
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) (Z ^ (1 + ell0 + shift))‖ ^ 2) ≤
          C * (1 + ‖t‖) ^ degree * Z ^ ((V.M0 - 7 * d / 4) + 507 * ε) := by
    convert he Z d ell0 shift hZ hd hd1 hell hellcap hshift (lowIdealRows R) hparents hcard L H
      hlists (fun i => lowPrimeIdealList_maximal _)
      (fun i P hP => (lowPrimeIdealList_good_odd _ (hLS i) P hP).1)
      (fun i => lowPrimeIdealList_prime _)
      (fun i P hP => (lowPrimeIdealList_good_odd _ (hLS i) P hP).2)
      hH1 (fun i => lowPrimeIdealList_norm _ _ (fun P hP => hH i P (hLP i hP))) hprod
      (physicalRayPeriodicBase η S hS σ χ) (lowReflectionPeriod_actual η S hS σ χ).2
      (lowReflectionPeriod_actual η S hS σ χ).1 u t
      (fun i P => lowSingleSlotWeight η (W i.val) (Y i.val) t (primaryIdealGenerator P.val))
      (fun i P => low_actual_ideal_weight_bound η (W i.val) (hW i.val) (Y i.val) t P.val) using 1
    apply Finset.sum_congr rfl
    intro I _
    congr 2
    unfold lowActualIdealPolynomial
    congr 1; ext p; simp
  apply (lowSelectedInverseRow_actual_reflected_energy η S hS hbad T hT hout hdis J W Y
    (Z ^ (1 + ell0 + shift)) t σ R (fun z hz => (hR z hz).1)).trans
  have hh := Finset.sum_le_sum (fun χ (_ : χ ∈ (Finset.univ : Finset RayCharacter)) =>
    Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset Oˣ)) => hrow χ u))
  have hm := mul_le_mul_of_nonneg_left hh lowCorrectionEnergy_nonneg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, low_unit_card] at hm
  simp only [Nat.cast_ofNat, Real.norm_eq_abs] at hm ⊢
  apply hm.trans
  dsimp [C0]
  have hc0 := lowCorrectionEnergy_nonneg
  have hcount : 0 ≤ (Fintype.card RayCharacter : ℝ) := Nat.cast_nonneg _
  have hzpos : 0 ≤ Z ^ ((V.M0 - 7 * d / 4) + 507 * ε) :=
    Real.rpow_nonneg (le_trans zero_le_one (hZ₀.le.trans hZ)) _
  have htpos : 0 ≤ (1 + |t|) ^ degree := by positivity
  calc
    _ = (lowCorrectionEnergy * (Fintype.card RayCharacter : ℝ) * 6 * C) * (1 + |t|) ^ degree *
        Z ^ ((V.M0 - 7 * d / 4) + 507 * ε) := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem edgeVertex_low_selected_nominal_energy {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (Ck b ε : ℝ) (hCk : 0 < Ck) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ degree : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (R : Finset O),
      (∀ z ∈ R, z ≠ 0 ∧ elementNorm z ≤ Ck * Z ^ (V.M0 - 2 * lowUnselectedLength ell J)) →
    ∀ X : ℝ, 0 < X → Z ^ (1 + lowSelectedLength ell J - ε / 2) ≤ X → X ≤ Z ^ (1 + lowSelectedLength ell J + ε / 2) →
    ∀ (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) → ∀ (Y : Fin K → ℝ) (t : ℝ) (σ : RayRing),
      (∑ z ∈ R, ‖lowSelectedInverseRow Finset.univ
        (lowSelectedWeight η (fun i => canonicalSlotSupport (T i)) J W Y t)
        η S hS (lowSelectedIdeal (fun i => canonicalSlotSupport (T i)) J) X t σ z‖ ^ 2) ≤
        C * (1 + ‖t‖) ^ degree * Z ^ ((V.M0 - 7 * lowUnselectedLength ell J / 4) + 507 * ε) := by
  obtain ⟨degree, C, Z₀, hC, _, he⟩ := edgeVertex_low_selected_physical_energy hV η S hS hbad K Ck ε hCk hε hε1
  refine ⟨degree, C, hC, ?_⟩
  filter_upwards [eventually_low_selected_caps ell hell b ε hε, Filter.eventually_ge_atTop Z₀] with Z hc hZ
  refine ⟨hc.1, ?_⟩
  intro T hT hout hdis hnorm J R hR X hX hXlo hXhi W hW Y t σ
  obtain ⟨hd, hd1, hs, hscap⟩ := edgeVertex_lowLength_bounds ell hell hsum J
  have hscale := lowCentralShift_scale Z X (lowSelectedLength ell J + ε / 2) hc.1 hX
  rw [← hscale]
  exact he Z (lowUnselectedLength ell J) (lowSelectedLength ell J + ε / 2)
    (lowCentralShift Z X (lowSelectedLength ell J + ε / 2)) hZ hd hd1 (by linarith) (by linarith)
    (lowCentralShift_bound Z X (lowSelectedLength ell J) ε hc.1 hX hε.le hXlo hXhi)
    R hR T hT hout hdis J (fun i => max 1 (b * Z ^ (ell i.val)))
    (fun i => le_max_left _ _)
    (fun i P hP => (hnorm i.val P hP).trans (le_max_right _ _)) (hc.2 J) W hW Y t σ

theorem edgeVertex_low_physical_inverse_normalized {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b aCut bCut ε : ℝ) (ha : 0 < a) (haCut : 0 < aCut) (hbCut : 0 < bCut)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ degree : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (p : LowUnselectedTuple (fun i => canonicalSlotSupport (T i)) J),
    ∀ X : ℝ, 0 < X → Z ^ (1 + lowSelectedLength ell J - ε / 2) ≤ X → X ≤ Z ^ (1 + lowSelectedLength ell J + ε / 2) →
    ∀ (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) → ∀ t : ℝ,
      let L := elementNorm (∏ i : J, (p i).val)
      let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L)
      ∀ (hX0 : 0 < Z ^ V.lx / L) (hY0 : 0 < Z ^ V.ly / L),
      (Real.sqrt Q)⁻¹ / (2 * Real.pi) *
        lowInverseMass (calibrationForSet S hS) aCut bCut haCut hbCut
          (Z ^ V.lx / L) (Z ^ V.ly / L) hX0 hY0
          (lowSelectedInverseRow Finset.univ
            (lowSelectedWeight η (fun i => canonicalSlotSupport (T i)) J W (fun i => Z ^ (ell i)) t)
            η S hS (lowSelectedIdeal (fun i => canonicalSlotSupport (T i)) J) X t) ≤
        C * (1 + ‖t‖) ^ degree * Z ^ (lowUnselectedLength ell J / 8 + 507 * ε / 2) := by
  let q := elementNorm (calibrationForSet S hS).generator
  let c := (min 1 a) ^ K
  let B := (max 1 b) ^ K
  have hq : 0 < q := calibration_elementNorm_pos _
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let Ck := 2 * bCut * (q / c ^ 2)
  have hCk : 0 < Ck := by dsimp [Ck]; positivity
  obtain ⟨degree, C, ZC, hbound⟩ := edgeVertex_low_selected_nominal_energy hV η S hS hbad
    ell hell hsum Ck b ε hCk hε hε1
  let C0 := ((Fintype.card RayRing : ℝ) + 1) * Real.sqrt (C * B ^ 2 / q) / (2 * Real.pi)
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨degree, C0, hC0, ?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1, ?_⟩
  intro T hT hout hdis hnorm J p X hX hXlo hXhi W hW t
  dsimp only
  let L := elementNorm (∏ i : J, (p i).val)
  let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L)
  intro hX0 hY0
  have hz : 0 < Z := lt_trans zero_lt_one hZ.1
  have hL : 0 < L := lowUnselectedProduct_norm_pos _
    (fun i n hn => canonicalSlotSupport_nonzero _ (hT i) n hn) J p
  have hnormE (i : Fin K) (n : O) (hn : n ∈ canonicalSlotSupport (T i)) :
      a * Z ^ (ell i) ≤ elementNorm n ∧ elementNorm n ≤ b * Z ^ (ell i) := by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P (hT i P hP)]
    exact hnorm i P hP
  have hLlo : c * Z ^ (lowUnselectedLength ell J) ≤ L :=
    lowUnselectedProduct_norm_lower ell a Z ha hz _ (fun i n hn => (hnormE i n hn).1) J p
  have hLhi : L ≤ B * Z ^ (lowUnselectedLength ell J) :=
    lowUnselectedProduct_norm_upper_nominal ell b Z hz _ (fun i n hn => (hnormE i n hn).2) J p
  have hQ : 0 < Q := lowPhysicalScale_pos _ _ _ hX0 hY0
  let R := lowNumeratorRows aCut bCut haCut hbCut Q hQ
  let row := lowSelectedInverseRow Finset.univ
    (lowSelectedWeight η (fun i => canonicalSlotSupport (T i)) J W (fun i => Z ^ (ell i)) t)
    η S hS (lowSelectedIdeal (fun i => canonicalSlotSupport (T i)) J) X t
  have hrows : ∀ z ∈ R, z ≠ 0 ∧ elementNorm z ≤ Ck * Z ^ (V.M0 - 2 * lowUnselectedLength ell J) := by
    intro z hzR
    refine ⟨lowNumeratorRows_nonzero aCut bCut haCut hbCut Q hQ z hzR, ?_⟩
    apply (lowNumeratorRows_norm_bound aCut bCut haCut hbCut Q hQ z hzR).trans
    have hh := mul_le_mul_of_nonneg_left
      (edgeVertex_lowPhysicalScale_nominal_bound V (calibrationForSet S hS)
        Z L c (lowUnselectedLength ell J) hz hc hLlo)
      (show 0 ≤ 2 * bCut by positivity)
    simpa only [Ck, mul_assoc] using hh
  have he (σ : RayRing) : (∑ z ∈ R, ‖row σ z‖ ^ 2) ≤
      C * (1 + ‖t‖) ^ degree * Z ^ (V.M0 - 7 * lowUnselectedLength ell J / 4 + 507 * ε) :=
    hZ.2 T hT hout hdis (fun i P hP => (hnorm i P hP).2) J R hrows X hX hXlo hXhi W hW
      (fun i => Z ^ (ell i)) t σ
  have hn (σ : RayRing) : Real.sqrt (∑ z ∈ R, ‖row σ z‖ ^ 2) / Real.sqrt Q ≤
      Real.sqrt (C * B ^ 2 / q) * (1 + ‖t‖) ^ degree * Z ^ (lowUnselectedLength ell J / 8 + 507 * ε / 2) := by
    dsimp only [Q]
    rw [edgeVertex_lowPhysicalScale_source V _ Z L hz]
    exact edgeVertex_low_inverse_sqrt_normalized V.M0 q C B Z L (lowUnselectedLength ell J) (507 * ε)
      (1 + ‖t‖) (∑ z ∈ R, ‖row σ z‖ ^ 2) degree hq ZC.le hB.le hz hL
      (le_add_of_nonneg_right (norm_nonneg t))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (he σ) hLhi
  change (Real.sqrt Q)⁻¹ / (2 * Real.pi) * (∑ σ : RayRing, Real.sqrt (∑ z ∈ R, ‖row σ z‖ ^ 2)) ≤ _
  calc
    _ = (∑ σ : RayRing, Real.sqrt (∑ z ∈ R, ‖row σ z‖ ^ 2) / Real.sqrt Q) / (2 * Real.pi) := by
      rw [← Finset.sum_div]; ring
    _ ≤ (∑ σ : RayRing, Real.sqrt (C * B ^ 2 / q) * (1 + ‖t‖) ^ degree *
        Z ^ (lowUnselectedLength ell J / 8 + 507 * ε / 2)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hn σ)) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [C0]
      calc
        _ = ((Fintype.card RayRing : ℝ) * Real.sqrt (C * B ^ 2 / q) / (2 * Real.pi)) *
            (1 + |t|) ^ degree * Z ^ (lowUnselectedLength ell J / 8 + 507 * ε / 2) := by ring
        _ ≤ _ := by gcongr; linarith

theorem edgeVertex_low_central_compensated_tuple {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hM : 0 ≤ M)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) :
    ∃ degree : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (X : ℝ), 0 < X →
      Z ^ (1 + lowSelectedLength ell J - ε / 2) ≤ X → X ≤ Z ^ (1 + lowSelectedLength ell J + ε / 2) →
    ∀ (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) → ∀ t : ℝ,
      ‖∑ p : ∀ i, canonicalSlotSupport (T i),
        compensationSubsetWeight η W (fun i => Z ^ (ell i)) (fun i => (p i).val) J *
          compensationRowTest η (calibrationForSet S hS) W0 W1 (fun i => (p i).val) J
            (Z ^ V.lx) (Z ^ V.ly) X t *
          selectedSlotFactor W (fun i => Z ^ (ell i)) (fun i => (p i).val) J t‖ ≤
        C * (1 + ‖t‖) ^ degree * Z ^ (V.gramExp + 254 * ε) := by
  obtain ⟨Cg, hCg, hgram⟩ := compensation_tuple_actual_gram ε hε hε1 W0 W1
    a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM S hS hbad
  obtain ⟨degree, Ci, hCi, hinverse⟩ := edgeVertex_low_physical_inverse_normalized hV η S hS hbad
    ell hell hsum a b (a0 * a1) (max 1 (b0 * b1)) ε ha (mul_pos ha0 ha1)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hε hε1.le
  obtain ⟨Cu, hCu, hmass⟩ := sub_lowUnselectedMass_bound K a 1 ha (by norm_num)
  let q := elementNorm (calibrationForSet S hS).generator
  have hq : 0 < q := calibration_elementNorm_pos _
  let C0 := Cg * Ci * Real.sqrt (3 * q) * Cu
  have hC0 : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨degree, C0, hC0, ?_⟩
  filter_upwards [hinverse, eventually_edgeVertex_slot_scales hV (calibrationForSet S hS)
    ell hell hsum (max 1 b) (le_max_left _ _)] with Z hInv hScale
  refine ⟨hInv.1, ?_⟩
  intro T hT hout hdis hnorm J X hX hXlo hXhi W hW t
  let slots := fun i => canonicalSlotSupport (T i)
  let Yp := fun i => Z ^ (ell i)
  let d := lowUnselectedLength ell J
  have hz : 0 < Z := lt_trans zero_lt_one hInv.1
  have hd : 0 ≤ d := (edgeVertex_lowLength_bounds ell hell hsum J).1
  have hslots : ∀ i n, n ∈ slots i → n ≠ 0 := fun i => canonicalSlotSupport_nonzero _ (hT i)
  have hnormE : ∀ i n, n ∈ slots i → elementNorm n ≤ max 1 b * Z ^ (ell i) := by
    intro i n hn
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P (hT i P hP)]
    exact (hnorm i P hP).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hs := hScale.2 slots hslots hnormE J
  have hg := hgram K η slots hslots J W Yp (Z ^ V.lx) (Z ^ V.ly) X t
    (by positivity) (by positivity) hX (fun p => (hs p).1) (fun p => (hs p).2.1)
  apply hg.trans
  let G := Z ^ (V.gramExp + (V.ly / 2) * ε)
  let W_inv := Ci * (1 + ‖t‖) ^ degree * Z ^ (d / 8 + 507 * ε / 2)
  have hly_half := hV.ly_bounds.2
  have hGV : G * W_inv ≤ Ci * (1 + ‖t‖) ^ degree * Z ^ (V.gramExp + d / 8 + 254 * ε) := by
    dsimp only [G, W_inv]
    calc
      _ = Ci * (1 + ‖t‖) ^ degree *
          (Z ^ (V.gramExp + (V.ly / 2) * ε) * Z ^ (d / 8 + 507 * ε / 2)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hz]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hInv.1.le (by nlinarith only [hly_half, hε])
  have hterm (p : LowUnselectedTuple slots J) :
      let L := elementNorm (∏ i : J, (p i).val)
      let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L)
      ‖lowUnselectedWeight slots J W Yp p‖ * ((Real.sqrt Q)⁻¹ / (2 * Real.pi)) *
        lowGramFactor (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L) ε *
        lowInverseMass (calibrationForSet S hS) (a0 * a1) (max 1 (b0 * b1)) (mul_pos ha0 ha1)
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (Z ^ V.lx / L) (Z ^ V.ly / L)
          (div_pos (by positivity) (lowUnselectedProduct_norm_pos slots hslots J p))
          (div_pos (by positivity) (lowUnselectedProduct_norm_pos slots hslots J p))
          (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W Yp t)
            η S hS (lowSelectedIdeal slots J) X t) ≤
      (Ci * Real.sqrt (3 * q) * (1 + ‖t‖) ^ degree * Z ^ (V.gramExp + d / 8 + 254 * ε)) *
        (‖lowUnselectedWeight slots J W Yp p‖ * L ^ (-(1 / 2 : ℝ))) := by
    dsimp only
    let L := elementNorm (∏ i : J, (p i).val)
    let Q := lowPhysicalScale (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L)
    have hL := lowUnselectedProduct_norm_pos slots hslots J p
    have hgb := (hs p).2.2 ε hε.le
    have hib := hInv.2 T hT hout hdis hnorm J p X hX hXlo hXhi W hW t
      (div_pos (by positivity) hL) (div_pos (by positivity) hL)
    have hgn : 0 ≤ lowGramFactor (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L) ε :=
      Real.sqrt_nonneg _
    calc
      _ = (‖lowUnselectedWeight slots J W Yp p‖ *
          lowGramFactor (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L) ε) *
          (((Real.sqrt Q)⁻¹ / (2 * Real.pi)) *
          lowInverseMass (calibrationForSet S hS) (a0 * a1) (max 1 (b0 * b1)) (mul_pos ha0 ha1)
            (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
            (Z ^ V.lx / L) (Z ^ V.ly / L)
            (div_pos (by positivity) hL) (div_pos (by positivity) hL)
            (lowSelectedInverseRow Finset.univ (lowSelectedWeight η slots J W Yp t)
              η S hS (lowSelectedIdeal slots J) X t)) := by ring
      _ ≤ (‖lowUnselectedWeight slots J W Yp p‖ *
          lowGramFactor (calibrationForSet S hS) (Z ^ V.lx / L) (Z ^ V.ly / L) ε) * W_inv :=
        mul_le_mul_of_nonneg_left hib (mul_nonneg (norm_nonneg _) hgn)
      _ ≤ (‖lowUnselectedWeight slots J W Yp p‖ * (Real.sqrt (3 * q / L) * G)) * W_inv :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgb (norm_nonneg _))
          (by dsimp [W_inv]; positivity)
      _ = (‖lowUnselectedWeight slots J W Yp p‖ * Real.sqrt (3 * q / L)) * (G * W_inv) := by ring
      _ ≤ (‖lowUnselectedWeight slots J W Yp p‖ * Real.sqrt (3 * q / L)) *
          (Ci * (1 + ‖t‖) ^ degree * Z ^ (V.gramExp + d / 8 + 254 * ε)) :=
        mul_le_mul_of_nonneg_left hGV (by positivity)
      _ = _ := by rw [low_compensated_sqrt_factor q L hq.le hL]; ring
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hterm p)) hCg.le
  apply hh.trans
  rw [← Finset.mul_sum]
  have hm := hmass ell Z hz T hT (fun i P hP => (hnorm i P hP).1) J W Yp hW
  have hcancel : Z ^ (V.gramExp + d / 8 + 254 * ε) * Z ^ (-d / 2) ≤ Z ^ (V.gramExp + 254 * ε) := by
    rw [← Real.rpow_add hz]
    exact Real.rpow_le_rpow_of_exponent_le hInv.1.le (by linarith)
  calc
    _ ≤ Cg * ((Ci * Real.sqrt (3 * q) * (1 + ‖t‖) ^ degree *
        Z ^ (V.gramExp + d / 8 + 254 * ε)) * (Cu * Z ^ (-d / 2))) := by gcongr
    _ = C0 * (1 + ‖t‖) ^ degree * (Z ^ (V.gramExp + d / 8 + 254 * ε) * Z ^ (-d / 2)) := by
      dsimp [C0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcancel (by positivity)

theorem edgeVertex_low_central_gaussian_dyad {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hM : 0 ≤ M)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) :
    ∃ degree : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (U : ℝ), 0 < U →
      Z ^ (1 + lowSelectedLength ell J - ε / 2) ≤ U → U ≤ Z ^ (1 + lowSelectedLength ell J + ε / 2) →
    ∀ (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) →
    ∀ (V_g : SchwartzMap ℝ ℂ) (hVg : HasCompactSupport (V_g : ℝ → ℂ)),
      ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i => canonicalSlotSupport (T i))
        W (fun i => Z ^ (ell i)) J (Z ^ V.lx) (Z ^ V.ly) U
          (Z ^ (1 + lowSelectedLength ell J)) V_g hVg‖ ≤
        C * Z ^ (V.gramExp + 254 * ε) *
          gaussianJointMoment V_g hVg degree (U / Z ^ (1 + lowSelectedLength ell J)) := by
  obtain ⟨degree, C, hC, he⟩ := edgeVertex_low_central_compensated_tuple hV η S hS hbad ell hell hsum
    a b ε ha hε hε1 W0 W1 a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM
  refine ⟨degree, C, hC, ?_⟩
  filter_upwards [he] with Z hZ
  refine ⟨hZ.1, ?_⟩
  intro T hT hout hdis hnorm J U hU hlo hhi W hW V_g hVg
  apply lowCommonDyad_norm_of_bound
  intro t
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hZ.2 T hT hout hdis hnorm J U hU hlo hhi W hW t

lemma eventually_edgeVertex_low_physical_scales {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i)
    (hsum : ∑ i, ell i ≤ V.ellMax) (b : ℝ) :
    ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
      ∀ (slots : Fin K → Finset O), (∀ i x, x ∈ slots i → x ≠ 0) →
      (∀ i x, x ∈ slots i → elementNorm x ≤ b * Z ^ (ell i)) →
      ∀ (J : Finset (Fin K)) (p : ∀ i, slots i),
      1 ≤ Z ^ V.lx / elementNorm (slotProduct (fun i => (p i).val) J) ∧
      1 ≤ Z ^ V.ly / elementNorm (slotProduct (fun i => (p i).val) J) := by
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hV.lx_gt_ell).eventually
      (Filter.eventually_ge_atTop ((max 1 b) ^ K))] with Z hZ hc
  refine ⟨hZ, ?_⟩
  intro slots hn hnorm J p
  have hl : 0 < elementNorm (slotProduct (fun i => (p i).val) J) :=
    slotProduct_norm_pos _ (fun i => hn i _ (p i).property) J
  have hb := edgeVertex_lowUnselectedProduct_norm_bound ell hell hsum (max 1 b) Z
    (le_max_left _ _) hZ.le slots
    (fun i n hm => (hnorm i n hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    J (fun i => p i.val)
  rw [← slotProduct_subtype (fun i => (p i).val) J] at hb
  have hLX : elementNorm (slotProduct (fun i => (p i).val) J) ≤ Z ^ V.lx := by
    apply hb.trans
    calc
      _ ≤ Z ^ (V.lx - V.ellMax) * Z ^ V.ellMax := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add (lt_trans zero_lt_one hZ)]; congr 1; ring
  exact ⟨(one_le_div hl).mpr hLX,
    (one_le_div hl).mpr (hLX.trans (Real.rpow_le_rpow_of_exponent_le hZ.le hV.lx_bounds.2.le))⟩

lemma edgeVertex_canonicalTuple_count {V : EdgeVertexSpec} {K : ℕ} (ell : Fin K → ℝ)
    (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax) (b Z : ℝ) (hZ : 1 ≤ Z)
    (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal) (hT : ∀ i P, P ∈ T i → Supported P.val)
    (hnorm : ∀ i P, P ∈ T i → (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) :
    (Fintype.card (∀ i, canonicalSlotSupport (T i)) : ℝ) ≤
      (128 * max 1 b) ^ K * Z ^ V.ellMax := by
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ i, 128 * (max 1 b * Z ^ (ell i)) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      intro i _
      simp only [Fintype.card_coe]
      apply canonicalSlot_count _ (hT i) _
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hZ (hell i)))
      intro P hP
      exact (hnorm i P hP).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = (128 * max 1 b) ^ K * Z ^ (∑ i, ell i) := by
      simp_rw [← mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_sum_of_pos (lt_of_lt_of_le zero_lt_one hZ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hsum) (by positivity)

lemma edgeVertex_compensation_scale_mass_bound {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (η : HeckeFamily.Character) (C : CalibrationData)
    (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (b Z : ℝ) (hZ : 1 ≤ Z) (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal)
    (hT : ∀ i P, P ∈ T i → Supported P.val)
    (hnorm : ∀ i P, P ∈ T i → (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i))
    (J : Finset (Fin K)) (W : Fin K → ℝ → ℂ) (hW : ∀ i x, ‖W i x‖ ≤ 1) :
    gaussianPhysicalScaleMass C (Finset.univ : Finset (∀ i, canonicalSlotSupport (T i)))
      (fun p => compensationSubsetWeight η W (fun i => Z ^ (ell i)) (fun i => (p i).val) J)
      (fun p => Z ^ V.lx / elementNorm (slotProduct (fun i => (p i).val) J))
      (fun p => Z ^ V.ly / elementNorm (slotProduct (fun i => (p i).val) J))
      (fun i : SelectedSlot J => W i.val)
      (fun p i => elementNorm (p i.val).val / Z ^ (ell i.val)) ≤
        (elementNorm C.generator * (128 * max 1 b) ^ K) * Z := by
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hp (p : ∀ i, canonicalSlotSupport (T i)) (i : Fin K) : (p i).val ≠ 0 :=
    canonicalSlotSupport_nonzero _ (hT i) _ (p i).property
  have hterm (p : ∀ i, canonicalSlotSupport (T i)) :
      ‖compensationSubsetWeight η W (fun i => Z ^ (ell i)) (fun i => (p i).val) J‖ *
        (∏ i : SelectedSlot J, ‖W i.val (elementNorm (p i.val).val / Z ^ (ell i.val))‖) *
        lowPhysicalScale C (Z ^ V.lx / elementNorm (slotProduct (fun i => (p i).val) J))
          (Z ^ V.ly / elementNorm (slotProduct (fun i => (p i).val) J)) ≤
      elementNorm C.generator * Z ^ V.M0 := by
    have hcoeff : ‖compensationSubsetWeight η W (fun i => Z ^ (ell i)) (fun i => (p i).val) J‖ *
        (∏ i : SelectedSlot J, ‖W i.val (elementNorm (p i.val).val / Z ^ (ell i.val))‖) ≤ 1 :=
      (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        (compensationSubsetWeight_norm_le_one η W hW _ _ (hp p) J)).trans
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun (i : SelectedSlot J) _ => hW i.val _))
    have hL := slotProduct_norm_ge_one _ (hp p) J
    rw [edgeVertex_lowPhysicalScale_source V C Z _ hz]
    apply (mul_le_of_le_one_left (by unfold elementNorm; positivity) hcoeff).trans
    exact div_le_self (by unfold elementNorm; positivity) (one_le_pow₀ hL)
  unfold gaussianPhysicalScaleMass
  apply (Finset.sum_le_sum (fun p _ => hterm p)).trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc := mul_le_mul_of_nonneg_right
    (edgeVertex_canonicalTuple_count ell hell hsum b Z hZ T hT hnorm)
    (show 0 ≤ elementNorm C.generator * Z ^ V.M0 by unfold elementNorm; positivity)
  apply hc.trans_eq
  calc
    _ = (elementNorm C.generator * (128 * max 1 b) ^ K) * (Z ^ V.ellMax * Z ^ V.M0) := by ring
    _ = _ := by
      rw [← Real.rpow_add hz, show V.ellMax + V.M0 = 1 by unfold EdgeVertexSpec.M0; linarith [hV.sum_eq_one],
        Real.rpow_one]

lemma edgeVertex_low_remote_power {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (Z ell ε : ℝ) (N : ℕ) (hZ : 1 ≤ Z) (hell : ell ≤ V.ellMax)
    (hN : 9 / 2 ≤ (ε / 2) * (N : ℝ)) :
    Z * (Z ^ (1 + ell)) ^ 2 / (Z ^ (ε / 2)) ^ N ≤ Z ^ (-1 : ℝ) := by
  have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hsq : (Z ^ (1 + ell)) ^ 2 = Z ^ (2 * (1 + ell)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    congr 1; push_cast; ring
  have hn : (Z ^ (ε / 2)) ^ N = Z ^ ((ε / 2) * (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  rw [hsq, hn, show Z * Z ^ (2 * (1 + ell)) = Z ^ (1 + 2 * (1 + ell)) by
    rw [Real.rpow_add hz, Real.rpow_one], ← Real.rpow_sub hz]
  exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith [hV.ell_bounds.2.1])

theorem edgeVertex_low_remote_gaussian_dyads {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (S : Finset Id) (hS : ∀ P ∈ S, P.IsMaximal)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (b ε : ℝ) (hε : 0 < ε) (V_g : SchwartzMap ℝ ℂ) (hVg : HasCompactSupport (V_g : ℝ → ℂ))
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWB0 : ∀ x, ‖W0 x‖ ≤ B0) (hWB1 : ∀ x, ‖W1 x‖ ≤ B1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (η : HeckeFamily.Character) (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal),
      (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) →
      let f := fun j : ℕ => if lowRemote Z (lowSelectedLength ell J) ε ((2 : ℝ) ^ j) then
        ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i => canonicalSlotSupport (T i))
          W (fun i => Z ^ (ell i)) J (Z ^ V.lx) (Z ^ V.ly) ((2 : ℝ) ^ j)
            (Z ^ (1 + lowSelectedLength ell J)) V_g hVg‖ else 0
      Summable f ∧ (∑' j : ℕ, f j) ≤ C * Z ^ (-1 : ℝ) := by
  have hep : 0 < ε / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((9 / 2 : ℝ) / (ε / 2))
  have hN' : (9 / 2 : ℝ) ≤ (ε / 2) * (N : ℝ) := by
    have hh := (div_lt_iff₀ hep).mp hN
    nlinarith
  obtain ⟨Cg, _, he⟩ := gaussianPhysicalFamily_remote_polynomial V_g hVg N
    a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1
  let q := elementNorm (calibrationForSet S hS).generator
  let C0 := Cg * (q * (128 * max 1 b) ^ K)
  have hq : 0 < q := calibration_elementNorm_pos _
  refine ⟨C0, by dsimp [C0]; positivity, ?_⟩
  filter_upwards [eventually_edgeVertex_low_physical_scales hV ell hell hsum b] with Z hZ
  refine ⟨hZ.1, ?_⟩
  intro η T hT hnorm J W hW
  dsimp only [lowRemote]
  have hz : 0 < Z := lt_trans zero_lt_one hZ.1
  have hslots : ∀ i n, n ∈ canonicalSlotSupport (T i) → n ≠ 0 := fun i => canonicalSlotSupport_nonzero _ (hT i)
  have hnormE : ∀ i n, n ∈ canonicalSlotSupport (T i) → elementNorm n ≤ b * Z ^ (ell i) := by
    intro i n hn
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hn
    rw [primaryTuple_norm P (hT i P hP)]
    exact hnorm i P hP
  have hs := hZ.2 _ hslots hnormE J
  have hh := he η S hS W0 W1
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1)
    hW0 hW1 hWB0 hWB1 (Finset.univ : Finset (∀ i, canonicalSlotSupport (T i)))
    (fun p => compensationSubsetWeight η W (fun i => Z ^ (ell i)) (fun i => (p i).val) J)
    (fun p => Ideal.span {slotProduct (fun i => (p i).val) (Finset.univ \ J)})
    (fun p => Z ^ V.lx / elementNorm (slotProduct (fun i => (p i).val) J))
    (fun p => Z ^ V.ly / elementNorm (slotProduct (fun i => (p i).val) J))
    (fun p _ => (hs p).1) (fun p _ => (hs p).2)
    (fun i : SelectedSlot J => W i.val) (fun p i => elementNorm (p i.val).val / Z ^ (ell i.val))
    (Z ^ (1 + lowSelectedLength ell J)) (Z ^ (ε / 2))
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one hZ.1) _) (Real.one_le_rpow hZ.1.le hep.le)
  simp only [← lowCommonDyad_eq_family] at hh
  refine ⟨?_, ?_⟩
  · convert hh.1 using 1; funext j; split_ifs with h <;> simp_all only
  · have hhFinal := hh.2.trans (show _ ≤ C0 * Z ^ (-1 : ℝ) from by
      have hm := edgeVertex_compensation_scale_mass_bound hV η (calibrationForSet S hS)
        ell hell hsum b Z hZ.1.le T hT hnorm J W hW
      calc
        _ ≤ Cg * ((q * (128 * max 1 b) ^ K) * Z) *
            (Z ^ (1 + lowSelectedLength ell J)) ^ 2 / (Z ^ (ε / 2)) ^ N := by gcongr
        _ = C0 * (Z * (Z ^ (1 + lowSelectedLength ell J)) ^ 2 / (Z ^ (ε / 2)) ^ N) := by
          dsimp [C0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (edgeVertex_low_remote_power hV Z (lowSelectedLength ell J) ε N hZ.1.le
            (by have hb := edgeVertex_lowLength_bounds ell hell hsum J; linarith) hN')
          (by dsimp [C0]; positivity))
    convert hhFinal using 1 <;> first
    | rfl
    | apply tsum_congr; intro j; split_ifs with h <;> simp_all only

theorem edgeVertex_low_central_gaussian_dyads {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (V_g : SchwartzMap ℝ ℂ) (hVg : HasCompactSupport (V_g : ℝ → ℂ))
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 M : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hM : 0 ≤ M)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1) (hWM : ∀ x, ‖W1 x‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) →
      let f := fun j : ℕ => if lowRemote Z (lowSelectedLength ell J) ε ((2 : ℝ) ^ j) then 0 else
        ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i => canonicalSlotSupport (T i))
          W (fun i => Z ^ (ell i)) J (Z ^ V.lx) (Z ^ V.ly) ((2 : ℝ) ^ j)
            (Z ^ (1 + lowSelectedLength ell J)) V_g hVg‖
      Summable f ∧ (∑' j : ℕ, f j) ≤ C * Z ^ (V.gramExp + 256 * ε) := by
  obtain ⟨degree, C, hC, he⟩ := edgeVertex_low_central_gaussian_dyad hV η S hS hbad ell hell hsum
    a b ε ha hε hε1 W0 W1 a0 b0 a1 b1 M ha0 ha1 hab1 hM hW0 hW1 hW0s hW1s hWM
  obtain ⟨Cm, hCm, hm⟩ := gaussianJointMoment_summed V_g hVg degree ε hε
  refine ⟨C * Cm, mul_pos hC hCm, ?_⟩
  filter_upwards [he] with Z hZ
  refine ⟨hZ.1, ?_⟩
  intro T hT hout hdis hnorm J W hW
  let R := Z ^ (1 + lowSelectedLength ell J)
  let f := fun j : ℕ => if lowRemote Z (lowSelectedLength ell J) ε ((2 : ℝ) ^ j) then 0 else
    ‖lowCommonDyad η (calibrationForSet S hS) W0 W1 (fun i => canonicalSlotSupport (T i))
      W (fun i => Z ^ (ell i)) J (Z ^ V.lx) (Z ^ V.ly) ((2 : ℝ) ^ j) R V_g hVg‖
  have hz : 0 < Z := lt_trans zero_lt_one hZ.1
  obtain ⟨hsm, hmb⟩ := hm R (by dsimp [R]; positivity)
  have hb (j : ℕ) : f j ≤ (C * Z ^ (V.gramExp + 254 * ε)) *
      (((2 : ℝ) ^ j) ^ ε * gaussianJointMoment V_g hVg degree ((2 : ℝ) ^ j / R)) := by
    dsimp only [f]
    split_ifs with hj
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (gaussianJointMoment_nonneg V_g hVg degree _))
    · obtain ⟨hlo, hhi⟩ := not_lowRemote_bounds Z (lowSelectedLength ell J) ε ((2 : ℝ) ^ j) hz hj
      apply (hZ.2 T hT hout hdis hnorm J ((2 : ℝ) ^ j) (by positivity) hlo hhi W hW V_g hVg).trans
      have hp : 1 ≤ ((2 : ℝ) ^ j) ^ ε := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hε.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_left (gaussianJointMoment_nonneg V_g hVg degree _) hp
  have hn (j : ℕ) : 0 ≤ f j := by dsimp [f]; split_ifs <;> positivity
  have hsumf := Summable.of_nonneg_of_le hn hb (hsm.mul_left (C * Z ^ (V.gramExp + 254 * ε)))
  refine ⟨hsumf, ?_⟩
  calc
    _ ≤ ∑' j : ℕ, (C * Z ^ (V.gramExp + 254 * ε)) *
        (((2 : ℝ) ^ j) ^ ε * gaussianJointMoment V_g hVg degree ((2 : ℝ) ^ j / R)) :=
      hsumf.tsum_le_tsum hb (hsm.mul_left _)
    _ = (C * Z ^ (V.gramExp + 254 * ε)) *
        (∑' j : ℕ, ((2 : ℝ) ^ j) ^ ε * gaussianJointMoment V_g hVg degree ((2 : ℝ) ^ j / R)) := tsum_mul_left
    _ ≤ (C * Z ^ (V.gramExp + 254 * ε)) * (Cm * R ^ ε) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    _ ≤ _ := by
      dsimp only [R]
      rw [← Real.rpow_mul hz.le]
      calc
        _ = (C * Cm) * (Z ^ (V.gramExp + 254 * ε) * Z ^ ((1 + lowSelectedLength ell J) * ε)) := by ring
        _ ≤ _ := by
          rw [← Real.rpow_add hz]
          apply mul_le_mul_of_nonneg_left _ (mul_pos hC hCm).le
          have hh := edgeVertex_lowLength_bounds ell hell hsum J
          have hell_hi := hV.ell_bounds.2.1
          exact Real.rpow_le_rpow_of_exponent_le hZ.1.le (by nlinarith)

theorem edgeVertex_low_all_gaussian_dyads {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (V_g : SchwartzMap ℝ ℂ) (hVg : HasCompactSupport (V_g : ℝ → ℂ))
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1)
    (hWB0 : ∀ x, ‖W0 x‖ ≤ B0) (hWB1 : ∀ x, ‖W1 x‖ ≤ B1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
    ∀ (J : Finset (Fin K)) (W : Fin K → ℝ → ℂ), (∀ i x, ‖W i x‖ ≤ 1) →
      let f := fun j : ℕ => lowCommonDyad η (calibrationForSet S hS) W0 W1
        (fun i => canonicalSlotSupport (T i))
        W (fun i => Z ^ (ell i)) J (Z ^ V.lx) (Z ^ V.ly) ((2 : ℝ) ^ j)
          (Z ^ (1 + lowSelectedLength ell J)) V_g hVg
      Summable f ∧ ‖∑' j : ℕ, f j‖ ≤ C * Z ^ (V.gramExp + 256 * ε) := by
  obtain ⟨Cc, hCc, hcentral⟩ := edgeVertex_low_central_gaussian_dyads hV η S hS hbad ell hell hsum
    a b ε ha hε hε1 V_g hVg W0 W1 a0 b0 a1 b1 B1 ha0 ha1 hab1 hB1 hW0 hW1 hW0s hW1s hWB1
  obtain ⟨Cr, hCr, hremote⟩ := edgeVertex_low_remote_gaussian_dyads hV S hS ell hell hsum b ε hε V_g hVg
    W0 W1 a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1 hW0 hW1 hWB0 hWB1
  refine ⟨Cc + Cr, add_pos hCc hCr, ?_⟩
  filter_upwards [hcentral, hremote] with Z hc hr
  refine ⟨hc.1, ?_⟩
  intro T hT hout hdis hnorm J W hW
  have hc' := hc.2 T hT hout hdis hnorm J W hW
  have hr' := hr.2 η T hT (fun i P hP => (hnorm i P hP).2) J W hW
  dsimp only at hc' hr' ⊢
  have hh := low_dyad_norm_split _ (fun j => lowRemote Z (lowSelectedLength ell J) ε ((2 : ℝ) ^ j)) hc'.1 hr'.1
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hgram_pos : 0 ≤ V.gramExp := by
    unfold EdgeVertexSpec.gramExp
    have := hV.lx_bounds.1; have := hV.ly_bounds.1; linarith
  have hp : Z ^ (-1 : ℝ) ≤ Z ^ (V.gramExp + 256 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hc.1.le (by linarith)
  calc
    _ ≤ Cc * Z ^ (V.gramExp + 256 * ε) + Cr * Z ^ (-1 : ℝ) := add_le_add hc'.2 hr'.2
    _ ≤ Cc * Z ^ (V.gramExp + 256 * ε) + Cr * Z ^ (V.gramExp + 256 * ε) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hCr.le)
    _ = _ := by ring

theorem edgeVertex_compensatedPhysicalProbe_low {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (η : HeckeFamily.Character) (S : Finset Id)
    (hS : ∀ P ∈ S, P.IsMaximal) (hbad : fixedBadPrimes ⊆ S)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hsum : ∑ i, ell i ≤ V.ellMax)
    (a b ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1)
    (W : Fin K → ℝ → ℂ) (hW : ∀ i, Function.support (W i) ⊆ Set.Icc a b) (hWnorm : ∀ i x, ‖W i x‖ ≤ 1)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1)
    (hWB0 : ∀ x, ‖W0 x‖ ≤ B0) (hWB1 : ∀ x, ‖W1 x‖ ≤ B1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z ∧
    ∀ (T : Fin K → Finset HeckeIdealSeries.PrimeIdeal), (∀ i P, P ∈ T i → Supported P.val) →
      (∀ i P, P ∈ T i → P.val ∉ S) → Pairwise (fun i j => Disjoint (T i) (T j)) →
      (∀ i P, P ∈ T i → a * Z ^ (ell i) ≤ (Ideal.absNorm P.val : ℝ) ∧ (Ideal.absNorm P.val : ℝ) ≤ b * Z ^ (ell i)) →
      ‖compensatedPhysicalProbe η (calibrationForSet S hS) W0 W1
        (fun i => canonicalSlotSupport (T i)) W (fun i => Z ^ (ell i))
        (Z ^ V.lx) (Z ^ V.ly) Z‖ ≤
        C * Z ^ (V.gramExp + 256 * ε) := by
  obtain ⟨V_g, hVg, _, hidentity⟩ := compensatedPhysicalProbe_common_gaussian W
    (fun _ => |Real.log a| + |Real.log b|) (fun _ => by positivity)
    (fun i => low_window_log_support (W i) a b ha (hW i))
  choose C hC he using fun A : Finset (Fin K) => edgeVertex_low_all_gaussian_dyads hV η S hS hbad ell hell hsum
    a b ε ha hε hε1 (V_g A) (hVg A) W0 W1 a0 b0 a1 b1 B0 B1 ha0 ha1 hab1 hB0 hB1
    hW0 hW1 hW0s hW1s hWB0 hWB1
  let C0 := (∑ A ∈ (Finset.univ : Finset (Fin K)).powerset, C A) + 1
  have hC0 : 0 < C0 := by
    have hn := Finset.sum_nonneg (fun A (_ : A ∈ (Finset.univ : Finset (Fin K)).powerset) => (hC A).le)
    dsimp only [C0]; linarith
  refine ⟨C0, hC0, ?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with Z hZ
  have hz1 : 1 < Z := (hZ ∅).1
  have hz : 0 < Z := lt_trans zero_lt_one hz1
  refine ⟨hz1, ?_⟩
  intro T hT hout hdis hnorm
  have hslots : ∀ i n, n ∈ canonicalSlotSupport (T i) → n ≠ 0 := fun i => canonicalSlotSupport_nonzero _ (hT i)
  rw [hidentity η (calibrationForSet S hS) W0 W1
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW0)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hW1)
    _ hslots (fun i => Z ^ (ell i)) (fun i => by positivity)
    (Z ^ V.lx) (Z ^ V.ly) Z (by positivity) (by positivity) hz]
  apply (norm_sum_le _ _).trans
  have hterm (A : Finset (Fin K)) :
      ‖∑' j : ℕ, lowCommonDyad η (calibrationForSet S hS) W0 W1
        (fun i => canonicalSlotSupport (T i)) W (fun i => Z ^ (ell i)) A
        (Z ^ V.lx) (Z ^ V.ly) ((2 : ℝ) ^ j)
        (Z * ∏ i ∈ Finset.univ \ A, Z ^ (ell i)) (V_g A) (hVg A)‖ ≤
        C A * Z ^ (V.gramExp + 256 * ε) := by
    have hc : Z * (∏ i ∈ Finset.univ \ A, Z ^ (ell i)) = Z ^ (1 + lowSelectedLength ell A) := by
      rw [lowSelectedScale_product ell A Z hz, Real.rpow_add hz, Real.rpow_one]
    rw [hc]
    exact ((hZ A).2 T hT hout hdis hnorm A W hWnorm).2
  have hh := Finset.sum_le_sum (fun A (_ : A ∈ (Finset.univ : Finset (Fin K)).powerset) => hterm A)
  apply hh.trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [C0]; linarith) (Real.rpow_nonneg hz.le _)

theorem edgeVertex_ray_compensatedPhysicalProbe_low_loss {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (S : Finset Id) (hS : SourceExclusions S) (hmax : ∀ P ∈ S, P.IsMaximal)
    {K : ℕ} (ell : Fin K → ℝ) (hell : ∀ i, 0 ≤ ell i) (hinj : Function.Injective ell)
    (hsum : ∑ i, ell i ≤ V.ellMax) (R : Set Id)
    (a b B loss : ℝ) (ha : 0 < a) (hab : a ≤ b) (hloss : 0 < loss)
    (W : Fin K → ℝ → ℂ) (hW : ∀ i, Function.support (W i) ⊆ Set.Icc a b) (hWnorm : ∀ i x, ‖W i x‖ ≤ B)
    (W0 W1 : ℝ → ℂ) (a0 b0 a1 b1 B0 B1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hab1 : a1 < b1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hW0s : ContDiff ℝ ∞ W0) (hW1s : ContDiff ℝ ∞ W1)
    (hWB0 : ∀ x, ‖W0 x‖ ≤ B0) (hWB1 : ∀ x, ‖W1 x‖ ≤ B1) :
    ∀ η : HeckeFamily.Character, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in Filter.atTop,
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
        (fun i => canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z ^ (ell i)))) W (fun i => Z ^ (ell i))
        (Z ^ V.lx) (Z ^ V.ly) Z‖ ≤
        C * Z ^ (V.gramExp + loss) := by
  let D := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Wn := fun i x => W i x / (D : ℂ)
  have hWn : ∀ i, Function.support (Wn i) ⊆ Set.Icc a b := by
    intro i x hx; apply hW i; intro hz; exact hx (by dsimp [Wn]; rw [hz, zero_div])
  have hn : ∀ i x, ‖Wn i x‖ ≤ 1 := by
    intro i x; dsimp only [Wn]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
    exact (div_le_one hD).mpr ((hWnorm i x).trans (le_max_right _ _))
  have hscale : (fun i x => (D : ℂ) * Wn i x) = W := by
    funext i x; dsimp [Wn]; exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hD.ne')
  let ε := min (loss / 512) (1 / 2)
  have he : 0 < ε := by dsimp [ε]; positivity
  have he1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have heloss : 256 * ε ≤ loss := by
    have hh := min_le_left (loss / 512) (1 / 2 : ℝ); dsimp only [ε]; linarith
  intro η
  obtain ⟨C, hC, hbound⟩ := edgeVertex_compensatedPhysicalProbe_low hV η S hmax hS.bad ell hell hsum
    a b ε ha he he1 Wn hWn hn W0 W1 a0 b0 a1 b1 B0 B1 ha0 ha1 hab1 hB0 hB1
    hW0 hW1 hW0s hW1s hWB0 hWB1
  refine ⟨D ^ K * C, by positivity, ?_⟩
  filter_upwards [hbound, ProbeRaySlots.power_pools_eventually_disjoint R S (fun _ => a) (fun _ => b) ell
    (fun _ => ha) (fun _ => hab) hinj] with Z hZ hd
  have hz : 0 < Z := lt_trans zero_lt_one hZ.1
  have hraw : ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
      (fun i => canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z ^ (ell i)))) Wn (fun i => Z ^ (ell i))
      (Z ^ V.lx) (Z ^ V.ly) Z‖ ≤
      C * Z ^ (V.gramExp + 256 * ε) := by
    apply hZ.2 _ (fun i => ProbeRaySlots.pool_supported R S hS a b (Z ^ (ell i)))
      (fun i P hP => ((ProbeRaySlots.mem_pool R S a b (Z ^ (ell i)) P).mp hP).2.2.2)
      (fun i j hij => hd i j hij)
    intro i P hP
    have hh := ProbeRaySlots.pool_norm_bounds R S ha.le hab (Real.rpow_pos_of_pos hz _) P hP
    simpa only [mul_comm] using And.intro hh.1.le hh.2
  have heq := compensatedPhysicalProbe_window_scale η (calibrationForSet S hmax) W0 W1
    (fun i => canonicalSlotSupport (ProbeRaySlots.pool R S a b (Z ^ (ell i)))) Wn (fun i => Z ^ (ell i))
    (Z ^ V.lx) (Z ^ V.ly) Z (D : ℂ)
  rw [hscale] at heq
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  have hz1 : 1 ≤ Z := hZ.1.le
  calc
    _ ≤ D ^ K * (C * Z ^ (V.gramExp + 256 * ε)) := mul_le_mul_of_nonneg_left hraw (by positivity)
    _ ≤ D ^ K * (C * Z ^ (V.gramExp + loss)) := by gcongr
    _ = _ := by ring

theorem edgeVertex_ray_normalizer_inverse (V : EdgeVertexSpec) {K : ℕ}
    (M : Ideal O) [NeZero M] [Finite (O ⧸ M)]
    (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)
    (S : Finset (Ideal O)) (hS : SourceExclusions S)
    (c b : ℝ) (hc : 0 < c) (hcb : c ≤ b)
    (ell : Fin K → ℝ) (hell : ∀ j, 0 < ell j) (hellsum : ∑ j, ell j = V.ellMax)
    (W : Fin K → ℝ → ℝ) (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hcompact : ∀ j, HasCompactSupport (W j))
    (hsupp : ∀ j, Function.support (W j) ⊆ Set.Ioo c b) (hp : ∀ j y, 0 ≤ W j y) (hne : ∀ j, W j ≠ 0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hr0 : ∀ y, (W0 y).im = 0) (hr1 : ∀ y, (W1 y).im = 0)
    (hp0 : ∀ y, 0 ≤ (W0 y).re) (hp1 : ∀ y, 0 ≤ (W1 y).re) (hn0 : W0 ≠ 0) (hn1 : W1 ≠ 0)
    (nu : ℝ) (hnu : 0 < nu) :
    letI : NeZero (∏ P ∈ S, P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      let T := fun j => pool (RayQuotient.identityClass M H) S c b (Z ^ (ell j))
      let normer := sourceResidueConstant W0 W1 (∏ P ∈ S, P) *
        (Probe.principalScalar Finset.univ Z V.ellMax
          (slotMass T (residueWeights W (fun j => Z ^ (ell j)))) : ℂ)
      normer ≠ 0 ∧ ‖normer⁻¹‖ ≤ C * Z ^ nu := by
  let : NeZero (∏ P ∈ S, P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  let cs := sourceResidueConstant W0 W1 (∏ P ∈ S, P)
  refine ⟨‖cs⁻¹‖ + 1, by positivity, ?_⟩
  have hpos (j : Fin K) : tsupport (W j) ⊆ Set.Ioi 0 := by
    apply Set.Subset.trans (closure_minimal (Set.Subset.trans (hsupp j) Set.Ioo_subset_Icc_self) isClosed_Icc)
    intro y hy; exact lt_of_lt_of_le hc hy.1
  filter_upwards [power_ray_mass_and_normalizer M H hH S W c b hc hcb hsupp hW hcompact hpos hp hne ell hell nu hnu,
    eventually_gt_atTop (0 : ℝ)] with Z hmass hZ
  dsimp only
  refine ⟨ProbePrincipalNormalizer.signed_source_normalizer_ne_zero (∏ P ∈ S, P)
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1 Finset.univ
    (fun j => pool (RayQuotient.identityClass M H) S c b (Z ^ (ell j)))
    (residueWeights W (fun j => Z ^ (ell j))) Z V.ellMax hZ (fun j _ => hmass.1 j), ?_⟩
  have hb : ‖(sourceResidueConstant W0 W1 (∏ P ∈ S, P) *
      (Probe.principalScalar Finset.univ Z V.ellMax
        (slotMass (fun j => pool (RayQuotient.identityClass M H) S c b (Z ^ (ell j)))
          (residueWeights W (fun j => Z ^ (ell j)))) : ℂ))⁻¹‖ ≤ ‖cs⁻¹‖ * Z ^ nu := by
    rw [mul_inv_rev, norm_mul, ← Complex.ofReal_inv, Complex.norm_real]
    simpa only [hellsum, Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left hmass.2 (norm_nonneg cs⁻¹)
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hZ.le _))

/-- Parametric normalized low-frequency detector bound: at `(X, Y, Z) = (Z^{V.lx}, Z^{V.ly}, Z)`
and `∑ j, ell j = V.ellMax`, the normalized low-frequency detector is `O(Z^{V.gramExp + loss})`. -/
theorem edgeVertex_normalized_compensatedPhysicalProbe_low {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (M : Ideal O) [NeZero M] [Finite (O ⧸ M)]
    (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀ P ∈ S, P.IsMaximal)
    (a b B loss : ℝ) (ha : 0 < a) (hab : a ≤ b) (hloss : 0 < loss)
    (ell : Fin K → ℝ) (hell : ∀ j, 0 < ell j) (hinj : Function.Injective ell)
    (hsum : ∑ j, ell j = V.ellMax)
    (W : Fin K → ℝ → ℝ) (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hcompact : ∀ j, HasCompactSupport (W j))
    (hsupp : ∀ j, Function.support (W j) ⊆ Set.Ioo a b)
    (hWB : ∀ j y, 0 ≤ W j y ∧ W j y ≤ B) (hne : ∀ j, W j ≠ 0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hr0 : ∀ y, (W0 y).im = 0) (hr1 : ∀ y, (W1 y).im = 0)
    (hp0 : ∀ y, 0 ≤ (W0 y).re) (hp1 : ∀ y, 0 ≤ (W1 y).re) (hn0 : W0 ≠ 0) (hn1 : W1 ≠ 0) :
    letI : NeZero (∏ P ∈ S, P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∀ η : HeckeFamily.Character, ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      let Yp := fun j => Z ^ (ell j)
      let T := fun j => pool (RayQuotient.identityClass M H) S a b (Yp j)
      let WC : Fin K → ℝ → ℂ := fun j y => (W j y : ℂ)
      let normer := sourceResidueConstant W0 W1 (∏ P ∈ S, P) *
        (Probe.principalScalar Finset.univ Z V.ellMax (slotMass T (residueWeights W Yp)) : ℂ)
      normer ≠ 0 ∧
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
        (fun j => canonicalSlotSupport (T j)) WC Yp
        (Z ^ V.lx) (Z ^ V.ly) Z / normer‖ ≤
        C * Z ^ (V.gramExp + loss) := by
  let : NeZero (∏ P ∈ S, P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  let WC : Fin K → ℝ → ℂ := fun j y => (W j y : ℂ)
  have hWC (j : Fin K) : Function.support (WC j) ⊆ Set.Icc a b := by
    intro y hy; apply Set.Ioo_subset_Icc_self (hsupp j _)
    intro hz; exact hy (by dsimp [WC]; rw [hz]; simp)
  have hWCB (j : Fin K) (y : ℝ) : ‖WC j y‖ ≤ B := by
    simpa only [WC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWB j y).1] using (hWB j y).2
  have hW1' : Function.support W1 ⊆ Set.Icc a1 (max b1 (a1 + 1)) :=
    fun _ hy => ⟨(hW1 hy).1, (hW1 hy).2.trans (le_max_left _ _)⟩
  have hab1 : a1 < max b1 (a1 + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨Cn, hCn, hnorm⟩ := edgeVertex_ray_normalizer_inverse V M H hH S hS a b ha hab
    ell hell hsum W hW hcompact hsupp (fun j y => (hWB j y).1) hne W0 W1 a0 b0 a1 b1 ha0 ha1
    hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1 (loss / 2) (by positivity)
  intro η
  obtain ⟨Cp, hCp, hprobe⟩ := edgeVertex_ray_compensatedPhysicalProbe_low_loss hV S hS hmax ell
    (fun j => (hell j).le) hinj hsum.le (RayQuotient.identityClass M H) a b B (loss / 2)
    ha hab (by positivity) WC hWC hWCB W0 W1 a0 b0 a1 (max b1 (a1 + 1))
    (SchwartzMap.seminorm ℝ 0 0 W0) (SchwartzMap.seminorm ℝ 0 0 W1)
    ha0 ha1 hab1 (by positivity) (by positivity) hW0 hW1' (W0.smooth (⊤ : ℕ∞)) (W1.smooth (⊤ : ℕ∞))
    (SchwartzMap.norm_le_seminorm ℝ W0) (SchwartzMap.norm_le_seminorm ℝ W1) η
  refine ⟨Cp * Cn, by positivity, ?_⟩
  filter_upwards [hprobe, hnorm, eventually_gt_atTop (0 : ℝ)] with Z hp hn hZ
  dsimp only at hn ⊢
  refine ⟨hn.1, ?_⟩
  rw [div_eq_mul_inv, norm_mul]
  calc
    _ ≤ (Cp * Z ^ (V.gramExp + loss / 2)) * (Cn * Z ^ (loss / 2)) :=
      mul_le_mul hp hn.2 (norm_nonneg _) (by positivity)
    _ = (Cp * Cn) * Z ^ (V.gramExp + loss) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hZ]; congr 2; ring

end ParametricEdgeLowProbe

/-! ### Part 2: Parametric Principal-Row Comparison -/

namespace ParametricEdgePrincipalComparison
open Eisenstein CubicJacobi CubicKubota CubicRamified CompletedGauss
open CanonicalRowCompletion CanonicalQuadraticSieve SchwartzPlanePoisson HeckeFamily
open ProbePhysical ProbeFiniteProductBounds PrincipalMellinResidues PrincipalSlotEstimate
open PrincipalSignalComparison ProbeMellinBoundary ProbePrincipalContours ProbeEuler ProbeLocal
open ProbePrincipalRemainderBounds ProbePrincipalPhysical ProbePrincipalResidueActual ProbePrincipalNormalized
open Continuation HeckeSignal ProbeRaySlots
local notation "Id" => Ideal Eisenstein.O

lemma edgeVertex_source_scale_identity (V : EdgeVertexSpec) {ι : Type*} (J : Finset ι) (ell : ι → ℝ)
    (hell : ∑ j ∈ J, ell j = V.ellMax) (Z a ξ υ : ℝ) (hZ : 0 < Z) :
    scalePower (Z ^ V.lx) (Z ^ V.ly) Z a ξ υ * (∏ j ∈ J, (Z ^ (ell j)) ^ ξ) =
      Z ^ (a + V.principalShift + (1 - V.lx + V.ellMax) * (ξ - 1 / 6) + V.ly * (υ - 1)) := by
  have hp : (∏ j ∈ J, (Z ^ (ell j)) ^ ξ) = Z ^ (V.ellMax * ξ) := by
    simp only [← Real.rpow_mul hZ.le]
    rw [← Real.rpow_sum_of_pos hZ, ← Finset.sum_mul, hell]
  rw [hp, scalePower, ← Real.rpow_mul hZ.le, ← Real.rpow_mul hZ.le,
    ← Real.rpow_add hZ, ← Real.rpow_add hZ, ← Real.rpow_add hZ]
  congr 1; unfold EdgeVertexSpec.principalShift; ring

lemma edgeVertex_source_w_strict_exponent {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (β e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 2000) :
    (β + e) + V.principalShift + (1 - V.lx + V.ellMax) * e - V.ly / 20 ≤
      β + V.principalShift - 1 / 1200 := by
  have h1 := hV.lx_bounds.1
  have h2 := hV.ell_bounds.2.1
  have h3 := hV.ly_bounds.1
  nlinarith

lemma edgeVertex_source_z_strict_exponent {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    (β e : ℝ) (he : e ≤ 1 / 2000) :
    (β + e) + V.principalShift - (1 - V.lx + V.ellMax) / 600 ≤
      β + V.principalShift - 1 / 1200 := by
  have hslope := hV.principal_slope_ge
  linarith

theorem edgeVertex_source_remainders_strict_saving {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {ι : Type*} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (J : Finset ι) (c d B : ℝ) (hc : 0 < c) (hd : c ≤ d) (hB : 0 ≤ B)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Icc a0 b0) (hW1 : Function.support W1 ⊆ Icc a1 b1)
    (e : ℝ) (he : 0 < e) (hehi : e ≤ 1 / 2000)
    (ha : HeckeZeroSupremum.beta + e ∈ Icc (43 / 50 : ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ell : ι → ℝ), (∑ j ∈ J, ell j = V.ellMax) → ∀ (W : ι → ℝ → ℝ),
    (∀ j ∈ J, ∀ x, 0 ≤ W j x ∧ W j x ≤ B) →
    (∀ j ∈ J, Function.support (W j) ⊆ Icc c d) → ∀ T : ι → Finset PrimeIdeal,
    (∀ j ∈ J, ∀ p ∈ T j, p.val ∉ S) → ∀ Z : ℝ, 1 ≤ Z →
    (∀ j ∈ J, 480 ≤ c * Z ^ (ell j)) → (∀ j ∈ J, (Ideal.absNorm η.modulus : ℝ) < c * Z ^ (ell j)) →
    let K0 := fun s => sourceMultiplier W0 W1 (Z ^ V.lx) (Z ^ V.ly) Z
      (η.excludePrimes S hS.prime) s (globalClosedCorrection η S s)
      (windowMultiplier η J T (fun j x => (W j x : ℂ)) (fun j => Z ^ (ell j)) s)
    let π := fixedSourcePrincipal S hS.prime
    (‖verticalIntegral (HeckeZeroSupremum.beta + e) (fun s => verticalIntegral (1 / 6 + e)
      (fun z => verticalIntegral (19 / 20) (fun w => K0 s w z * LFunction π (6 * z) * LFunction π w)))‖ ≤
      C / e * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200)) ∧
    (‖HeckeReciprocal.regularizedL π 1 * verticalIntegral (HeckeZeroSupremum.beta + e)
      (fun s => verticalIntegral (33 / 200) (fun z => K0 s 1 z * LFunction π (6 * z)))‖ ≤
      C * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200)) := by
  obtain ⟨C, hC, hbound⟩ := sub_ordered_remainders_scale_bound η S hS J c d B hc hd hB
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 (HeckeZeroSupremum.beta + e) e ha (by linarith) he (by linarith)
  refine ⟨C, hC, ?_⟩
  intro ell hell W hW hsupp T hT Z hZ hthreshold hmod
  dsimp only
  have hZ0 : 0 < Z := by linarith
  have hh := hbound W hW hsupp (fun j => Z ^ (ell j)) (fun _ _ => Real.rpow_pos_of_pos hZ0 _)
    hthreshold hmod T hT (Z ^ V.lx) (Z ^ V.ly) Z
    (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0
  dsimp only at hh
  have hw_id : scalePower (Z ^ V.lx) (Z ^ V.ly) Z (HeckeZeroSupremum.beta + e) (1 / 6 + e) (19 / 20) *
      (∏ j ∈ J, (Z ^ (ell j)) ^ (1 / 6 + e)) =
      Z ^ ((HeckeZeroSupremum.beta + e) + V.principalShift + (1 - V.lx + V.ellMax) * e - V.ly / 20) := by
    rw [edgeVertex_source_scale_identity V J ell hell Z (HeckeZeroSupremum.beta + e) (1 / 6 + e) (19 / 20) hZ0]
    congr 1; ring
  have hz_id : scalePower (Z ^ V.lx) (Z ^ V.ly) Z (HeckeZeroSupremum.beta + e) (33 / 200) 1 *
      (∏ j ∈ J, (Z ^ (ell j)) ^ (33 / 200 : ℝ)) =
      Z ^ ((HeckeZeroSupremum.beta + e) + V.principalShift - (1 - V.lx + V.ellMax) / 600) := by
    rw [edgeVertex_source_scale_identity V J ell hell Z (HeckeZeroSupremum.beta + e) (33 / 200) 1 hZ0]
    congr 1; ring
  rw [hw_id, hz_id] at hh
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (edgeVertex_source_w_strict_exponent hV HeckeZeroSupremum.beta e he.le hehi))
      (div_nonneg hC.le he.le)),
    hh.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (edgeVertex_source_z_strict_exponent hV HeckeZeroSupremum.beta e hehi)) hC.le)⟩

theorem edgeVertex_principal_physical_pool_ordered {K : ℕ} (η : Character)
    (S : Finset Id) (hS : SourceExclusions S)
    (T : Fin K → Finset PrimeIdeal) (hT : ∀ i P, P ∈ T i → P.val ∉ S)
    (hdis : ∀ P : (∀ i, T i), Function.Injective (fun i => (P i).val))
    (b : Fin K → PrimeIdeal → ℂ) (W0 W1 : SchwartzMap ℝ ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (X Y Z a e : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (ha : 43 / 50 < a) (ha3 : a ≤ 3) (hβ : HeckeZeroSupremum.beta < a) (he : 0 < e) (he2 : e ≤ 11 / 6) :
    let F := fun s => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection η S s) (slotMultiplier η Finset.univ T b s)
    let π := fixedSourcePrincipal S hS.prime
    let R := HeckeReciprocal.regularizedL π 1
    (∑ P : (∀ i, T i), (∏ i, b i (P i).val) *
      principalRowIntegral η S (fun i => primaryIdealGenerator (P i).val.val) W0 W1 X Y Z) =
      verticalIntegral a (fun s => verticalIntegral (1 / 6 + e) (fun z => verticalIntegral (19 / 20)
        (fun w => F s w z * LFunction π (6 * z) * LFunction π w))) +
      R * verticalIntegral a (fun s => verticalIntegral (33 / 200) (fun z => F s 1 z * LFunction π (6 * z))) +
      R ^ 2 / 6 * verticalIntegral a (fun s => F s 1 (1 / 6)) := by
  dsimp only
  rw [principal_physical_pool_initial η S hS T hT hdis b W0 W1 a0 b0 a1 b1
    ha0 ha1 hW0 hW1 X Y Z hX hY hZ]
  exact ProbePrincipalTransport.sub_source_initial_joint_ordered_at_a η S hS Finset.univ T b
    (fun i _ p hp => hT i p hp) W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a e hX hY hZ ha ha3 hβ he he2

theorem edgeVertex_physical_principal_residue_remainder {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (c d B : ℝ) (hc : 0 < c) (hd : c ≤ d) (hB : 0 ≤ B)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (e : ℝ) (he : 0 < e) (hehi : e ≤ 1 / 2000)
    (ha : 43 / 50 < HeckeZeroSupremum.beta + e) (ha2 : HeckeZeroSupremum.beta + e ≤ 2) :
    letI : NeZero (∏ p ∈ S, p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃ C : ℝ, 0 < C ∧ ∀ ell : Fin K → ℝ, (∑ j, ell j) = V.ellMax → ∀ W : Fin K → ℝ → ℝ,
    (∀ j x, 0 ≤ W j x ∧ W j x ≤ B) → (∀ j, Function.support (W j) ⊆ Set.Icc c d) →
    ∀ T : Fin K → Finset PrimeIdeal, (∀ j p, p ∈ T j → p.val ∉ S) →
    (∀ P : (∀ j, T j), Function.Injective (fun j => (P j).val)) →
    ∀ Z : ℝ, 1 ≤ Z → (∀ j, 480 ≤ c * Z ^ (ell j)) →
    (∀ j, (Ideal.absNorm η.modulus : ℝ) < c * Z ^ (ell j)) →
    ‖(∑ P : (∀ j, T j), (∏ j, (W j ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (ell j)) : ℂ)) *
        principalRowIntegral η S (fun j => primaryIdealGenerator (P j).val.val)
          W0 W1 (Z ^ V.lx) (Z ^ V.ly) Z) -
      sourceResidueIntegral W0 W1 (∏ p ∈ S, p) (η.excludePrimes S hS.prime)
        (HeckeZeroSupremum.beta + e) (Z ^ V.lx) (Z ^ V.ly) Z
        (globalClosedCorrection η S)
        (windowMultiplier η Finset.univ T (fun j x => (W j x : ℂ)) (fun j => Z ^ (ell j)))‖ ≤
      C / e * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200) := by
  let : NeZero (∏ p ∈ S, p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨C, hC, hbound⟩ := edgeVertex_source_remainders_strict_saving hV η S hS
    (Finset.univ : Finset (Fin K)) c d B hc hd hB W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 e he hehi ⟨ha.le, ha2⟩
  refine ⟨2 * C, by positivity, ?_⟩
  intro ell hell W hW hsupp T hT hdis Z hZ hthreshold hmod
  have hZ0 : 0 < Z := by linarith
  have hb := hbound ell hell W (fun j _ => hW j) (fun j _ => hsupp j) T (fun j _ p hp => hT j p hp)
    Z hZ (fun j _ => hthreshold j) (fun j _ => hmod j)
  dsimp only at hb
  have heq := edgeVertex_principal_physical_pool_ordered η S hS T hT hdis
    (fun j p => (W j ((Ideal.absNorm p.val : ℝ) / Z ^ (ell j)) : ℂ)) W0 W1 a0 b0 a1 b1
    ha0 ha1 hW0 hW1 (Z ^ V.lx) (Z ^ V.ly) Z
    (HeckeZeroSupremum.beta + e) e
    (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ0 ha (by linarith) (by linarith) he (by linarith)
  dsimp only at heq
  have hres (F : ℂ → ℂ) :
      (HeckeReciprocal.regularizedL (fixedSourcePrincipal S hS.prime) 1) ^ 2 / 6 *
        verticalIntegral (HeckeZeroSupremum.beta + e) F =
      verticalIntegral (HeckeZeroSupremum.beta + e)
        (fun s => fixedPrincipalResidue (∏ p ∈ S, p) ^ 2 / 6 * F s) := by
    rw [verticalIntegral, verticalIntegral, integral_const_mul]
    dsimp only [fixedPrincipalResidue, fixedPrincipal, fixedSourcePrincipal]; ring
  rw [heq]
  unfold sourceResidueIntegral windowMultiplier
  rw [hres, add_sub_cancel_right]
  have hn := (norm_add_le _ _).trans (add_le_add hb.1 hb.2)
  change _ ≤ (2 * C) / e * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200)
  apply hn.trans
  have hCe : C ≤ C / e := (le_div_iff₀ he).mpr (by nlinarith)
  have hzpow : 0 ≤ Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200) := Real.rpow_nonneg hZ0.le _
  have htwo : (2 * C) / e = 2 * (C / e) := by ring
  rw [htwo]; nlinarith

def edgeVertexSlotResidue (V : EdgeVertexSpec) {κ ι : Type*} (χ : Character) (H : ℂ → ℂ) (a Z : ℝ)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (Z : ℂ) ^ (((a : ℂ) + t * I) + (V.principalShift : ℂ)) *
      Complex.exp ((((a : ℂ) + t * I) - 5 / 6) ^ 2) *
      H ((a : ℂ) + t * I) / LFunction χ ((a : ℂ) + t * I) *
        slotRatio S T w Q A η ((a : ℂ) + t * I)

theorem edgeVertexSlotResidue_eq_reciprocal (V : EdgeVertexSpec) {κ ι : Type*}
    (χ : Character) (H : ℂ → ℂ) (a Z : ℝ)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ) :
    edgeVertexSlotResidue V χ H a Z S T w Q A η = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      gaussianContourIntegrand (quotient χ H) V.principalShift Z ((a : ℂ) + t * I) *
        slotRatio S T w Q A η ((a : ℂ) + t * I) := by
  unfold edgeVertexSlotResidue
  congr 1
  apply integral_congr_ae
  filter_upwards [raw_inverse_ae_reciprocal χ a] with t ht
  simp only [gaussianContourIntegrand, quotient, div_eq_mul_inv]
  rw [ht]; ring_nf

def edgeVertexKernel (V : EdgeVertexSpec) (χ : Character) (H : ℂ → ℂ) (a Z : ℝ) (t : ℝ) : ℂ :=
  gaussianContourIntegrand (quotient χ H) V.principalShift Z ((a : ℂ) + t * I)

def edgeVertexKernelEnvelope (V : EdgeVertexSpec) (a C Z : ℝ) : ℝ :=
  Z ^ (a + V.principalShift) * Real.exp ((a - 5 / 6) ^ 2) * ((3 / 2) * C)

theorem edgeVertexKernel_continuous (V : EdgeVertexSpec) (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 43 / 50 < s.re})
    {a Z : ℝ} (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hZ : 0 < Z) : Continuous (edgeVertexKernel V χ H a Z) := by
  have hh := gaussianContourIntegrand_differentiableOn
    (HeckeSignalShift.sub_quotient_holomorphic χ H hH ha hβ) V.principalShift hZ
  exact hh.continuousOn.comp_continuous (by fun_prop)
    (by intro t; simpa using And.intro (le_refl a) ha2)

theorem edgeVertexKernel_norm_bound (V : EdgeVertexSpec) (χ : Character) (H : ℂ → ℂ)
    (hb : ∀ s : ℂ, 43 / 50 < s.re → ‖H s - 1‖ ≤ 1 / 2)
    {a C Z : ℝ} (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s : ℂ, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C * (1 + |s.im| ^ 2))
    (t : ℝ) : ‖edgeVertexKernel V χ H a Z t‖ ≤ edgeVertexKernelEnvelope V a C Z * polynomialGaussian 2 t := by
  have hq := HeckeSignalShift.sub_quotient_polynomial_bound χ H hb 2 ha hC
    (fun s hs _ => hR s hs) (s := (a : ℂ) + t * I) (by simpa using And.intro (le_refl a) ha2)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hq
  unfold edgeVertexKernel
  rw [norm_gaussianContourIntegrand _ _ _ _ hZ]
  calc
    _ ≤ (Z ^ (a + V.principalShift) * Real.exp ((a - 5 / 6) ^ 2)) *
        (((3 / 2) * C) * (1 + |t| ^ 2)) * Real.exp (-(t ^ 2)) := by gcongr
    _ = _ := by unfold edgeVertexKernelEnvelope polynomialGaussian; ring_nf

theorem edgeVertexKernel_integrable (V : EdgeVertexSpec) (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 43 / 50 < s.re})
    (hb : ∀ s : ℂ, 43 / 50 < s.re → ‖H s - 1‖ ≤ 1 / 2)
    {a C Z : ℝ} (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (hC : 0 ≤ C) (hZ : 0 < Z)
    (hR : ∀ s : ℂ, a ≤ s.re → ‖HeckeReciprocal.reciprocal χ s‖ ≤ C * (1 + |s.im| ^ 2)) :
    Integrable (edgeVertexKernel V χ H a Z) :=
  ((polynomialGaussian_integrable 2).const_mul (edgeVertexKernelEnvelope V a C Z)).mono'
    (edgeVertexKernel_continuous V χ H hH ha ha2 hβ hZ).aestronglyMeasurable
    (ae_of_all _ (edgeVertexKernel_norm_bound V χ H hb ha ha2 hC hZ hR))

theorem edgeVertex_exists_slotResidue_bound (V : EdgeVertexSpec) {κ ι : Type*}
    (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 43 / 50 < s.re})
    (hb : ∀ s : ℂ, 43 / 50 < s.re → ‖H s - 1‖ ≤ 1 / 2)
    {a : ℝ} (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a)
    (S : Finset κ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : κ → Finset ι) (w Q : κ → ι → ℝ)
      (A η : κ → ι → ℂ) (P Z : ℝ), SubSlotBounds S T w Q A η P → 1 ≤ Z →
      Integrable (fun t : ℝ => edgeVertexKernel V χ H a Z t * slotRatio S T w Q A η ((a : ℂ) + t * I)) ∧
        ‖edgeVertexSlotResidue V χ H a Z S T w Q A η - signal χ H V.principalShift Z‖ ≤
          D * Z ^ (a + V.principalShift) * P ^ (-(43 / 50 : ℝ)) := by
  obtain ⟨C, hC, hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound χ a hβ
  refine ⟨HeckeSignalShift.infinityConstant a C 2 * slotErrorConstant S, ?_, ?_⟩
  · have hi : 0 ≤ ∫ t : ℝ, polynomialGaussian 2 t :=
      integral_nonneg (polynomialGaussian_nonneg 2)
    unfold HeckeSignalShift.infinityConstant slotErrorConstant; positivity
  · intro T w Q A η P Z h hZ
    have hZ0 : 0 < Z := by linarith
    have hg := edgeVertexKernel_integrable V χ H hH hb ha ha2 hβ hC hZ0 hR
    have hc := sub_slotRatio_continuous_line S T w Q A η h ha.le
    have hbound (t : ℝ) := sub_slotRatio_bound S T w Q A η h
      (s := (a : ℂ) + t * I) (by simpa using ha.le)
    have hint := hg.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hbound)
    refine ⟨hint, ?_⟩
    have herror (t : ℝ) := sub_slotRatio_error S T w Q A η h
      (s := (a : ℂ) + t * I) (by simpa using ha.le)
    have heq : edgeVertexSlotResidue V χ H a Z S T w Q A η - signal χ H V.principalShift Z =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          edgeVertexKernel V χ H a Z t * (slotRatio S T w Q A η ((a : ℂ) + t * I) - 1) := by
      rw [edgeVertexSlotResidue_eq_reciprocal,
        HeckeSignalShift.sub_contour_shift_left χ H hH hb V.principalShift a ha ha2 hβ hZ,
        ← mul_sub]
      change (1 / (2 * Real.pi) : ℂ) *
        ((∫ t : ℝ, edgeVertexKernel V χ H a Z t * slotRatio S T w Q A η ((a : ℂ) + t * I)) -
          ∫ t : ℝ, edgeVertexKernel V χ H a Z t) = _
      rw [← integral_sub hint hg]; congr 1; apply integral_congr_ae
      filter_upwards [] with t
      change edgeVertexKernel V χ H a Z t * _ - edgeVertexKernel V χ H a Z t = _; ring_nf
    rw [heq, norm_mul]
    have hbnd (t : ℝ) :
        ‖edgeVertexKernel V χ H a Z t * (slotRatio S T w Q A η ((a : ℂ) + t * I) - 1)‖ ≤
          (edgeVertexKernelEnvelope V a C Z * (slotErrorConstant S * P ^ (-(43 / 50 : ℝ)))) *
            polynomialGaussian 2 t := by
      rw [norm_mul]
      calc
        _ ≤ (edgeVertexKernelEnvelope V a C Z * polynomialGaussian 2 t) *
            (slotErrorConstant S * P ^ (-(43 / 50 : ℝ))) :=
          mul_le_mul (edgeVertexKernel_norm_bound V χ H hb ha ha2 hC hZ0 hR t) (herror t)
            (norm_nonneg _) (mul_nonneg (by unfold edgeVertexKernelEnvelope; positivity)
              (polynomialGaussian_nonneg 2 t))
        _ = _ := by ring_nf
    have hn := norm_integral_le_of_norm_le
      ((polynomialGaussian_integrable 2).const_mul
        (edgeVertexKernelEnvelope V a C Z * (slotErrorConstant S * P ^ (-(43 / 50 : ℝ)))))
      (ae_of_all _ hbnd)
    have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (1 / (2 * Real.pi) : ℂ))
    rw [integral_const_mul] at hm
    convert hm using 1 <;> try rfl
    unfold edgeVertexKernelEnvelope HeckeSignalShift.infinityConstant; ring_nf

theorem edgeVertex_raw_slot_integrable (V : EdgeVertexSpec) {κ ι : Type*}
    (χ : Character) (H : ℂ → ℂ) (a Z : ℝ)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hi : Integrable (fun t : ℝ => edgeVertexKernel V χ H a Z t * slotRatio S T w Q A η ((a : ℂ) + t * I))) :
    Integrable (fun t : ℝ =>
      (Z : ℂ) ^ (((a : ℂ) + t * I) + (V.principalShift : ℂ)) *
        Complex.exp ((((a : ℂ) + t * I) - 5 / 6) ^ 2) *
        H ((a : ℂ) + t * I) / LFunction χ ((a : ℂ) + t * I) *
          slotRatio S T w Q A η ((a : ℂ) + t * I)) := by
  apply hi.congr
  filter_upwards [raw_inverse_ae_reciprocal χ a] with t ht
  unfold edgeVertexKernel gaussianContourIntegrand quotient
  simp only [div_eq_mul_inv, ht]; ring_nf

theorem edgeVertex_source_power_identity {V : EdgeVertexSpec} (_hV : EdgeVertexValid V)
    {Z : ℝ} (hZ : 0 < Z) (s : ℂ) :
    ((Z ^ V.lx : ℝ) : ℂ) ^ (1 / 3 : ℂ) * (Z : ℂ) ^ (s - 5 / 6) =
      (Z : ℂ) ^ (((-V.ellMax / 6 : ℝ) : ℂ)) * (Z : ℂ) ^ (s + (V.principalShift : ℂ)) := by
  have hz : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  rw [← Complex.cpow_mul_ofReal_nonneg hZ.le V.lx (1 / 3),
    ← Complex.cpow_add _ _ hz, ← Complex.cpow_add _ _ hz]
  congr 1; unfold EdgeVertexSpec.principalShift; push_cast; ring_nf

theorem edgeVertex_normalized_source_double_residue {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {κ ι : Type*} (W0 W1 : SchwartzMap ℝ ℂ)
    (M : Ideal Eisenstein.O) [NeZero M] (χ : Character)
    (Y Z : ℝ) (hZ : 0 < Z) (s : ℂ) (H B : ℂ → ℂ → ℂ)
    (S : Finset κ) (T : κ → Finset ι) (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hc : sourceResidueConstant W0 W1 M ≠ 0)
    (hB : B 1 (1 / 6) = slotProduct S T w Q A η s) :
    (fixedPrincipalResidue M ^ 2 / 6 *
      sourceMultiplier W0 W1 (Z ^ V.lx) Y Z χ s H B 1 (1 / 6)) /
        (sourceResidueConstant W0 W1 M *
          (Probe.principalScalar S Z V.ellMax (slotMass T w) : ℂ)) =
      (Z : ℂ) ^ (s + (V.principalShift : ℂ)) * Complex.exp ((s - 5 / 6) ^ 2) * H 1 (1 / 6) /
        LFunction χ s * slotRatio S T w Q A η s := by
  rw [source_double_residue, source_normalizer_cast S T w hZ, hB]
  have hp := edgeVertex_source_power_identity hV hZ s
  have hz : (Z : ℂ) ^ (((-V.ellMax / 6 : ℝ) : ℂ)) ≠ 0 :=
    (Complex.cpow_eq_zero_iff _ _).not.mpr (by simp [hZ.ne'])
  rw [hp]
  simp only [slotRatio, div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (sourceResidueConstant W0 W1 M * (sourceResidueConstant W0 W1 M)⁻¹) *
        ((Z : ℂ) ^ (((-V.ellMax / 6 : ℝ) : ℂ)) * ((Z : ℂ) ^ (((-V.ellMax / 6 : ℝ) : ℂ)))⁻¹) *
        ((Z : ℂ) ^ (s + (V.principalShift : ℂ)) * Complex.exp ((s - 5 / 6) ^ 2) * H 1 (1 / 6) *
          (LFunction χ s)⁻¹ * (slotProduct S T w Q A η s *
            (PrincipalSlotEstimate.principalScalar S (slotMass T w))⁻¹)) := by ring_nf
    _ = _ := by rw [mul_inv_cancel₀ hc, mul_inv_cancel₀ hz]; ring_nf

theorem edgeVertex_sourceResidueIntegral_normalized {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {κ ι : Type*} (W0 W1 : SchwartzMap ℝ ℂ)
    (M : Ideal Eisenstein.O) [NeZero M] (χ : Character) (a Y Z : ℝ) (hZ : 0 < Z)
    (H B : ℂ → ℂ → ℂ → ℂ) (S : Finset κ) (T : κ → Finset ι)
    (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hc : sourceResidueConstant W0 W1 M ≠ 0)
    (hm : ∀ j ∈ S, 0 < slotMass T w j)
    (hB : ∀ t : ℝ, B ((a : ℂ) + t * I) 1 (1 / 6) =
      slotProduct S T w Q A η ((a : ℂ) + t * I)) :
    sourceResidueConstant W0 W1 M *
      (Probe.principalScalar S Z V.ellMax (slotMass T w) : ℂ) ≠ 0 ∧
    sourceResidueIntegral W0 W1 M χ a (Z ^ V.lx) Y Z H B /
      (sourceResidueConstant W0 W1 M *
        (Probe.principalScalar S Z V.ellMax (slotMass T w) : ℂ)) =
        edgeVertexSlotResidue V χ (fun s => H s 1 (1 / 6)) a Z S T w Q A η := by
  refine ⟨mul_ne_zero hc (source_normalizer_ne_zero S T w hZ hm), ?_⟩
  unfold sourceResidueIntegral verticalIntegral edgeVertexSlotResidue
  norm_num only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [mul_div_assoc, ← integral_div]
  congr 1; apply integral_congr_ae; filter_upwards [] with t
  exact edgeVertex_normalized_source_double_residue hV W0 W1 M χ Y Z hZ _ (H _) (B _)
    S T w Q A η hc (hB _)

theorem edgeVertex_source_double_residue_integrable {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {κ ι : Type*} (W0 W1 : SchwartzMap ℝ ℂ)
    (M : Ideal Eisenstein.O) [NeZero M] (χ : Character) (a Y Z : ℝ) (hZ : 0 < Z)
    (H B : ℂ → ℂ → ℂ → ℂ) (S : Finset κ) (T : κ → Finset ι)
    (w Q : κ → ι → ℝ) (A η : κ → ι → ℂ)
    (hc : sourceResidueConstant W0 W1 M ≠ 0)
    (hm : ∀ j ∈ S, 0 < slotMass T w j)
    (hB : ∀ t : ℝ, B ((a : ℂ) + t * I) 1 (1 / 6) =
      slotProduct S T w Q A η ((a : ℂ) + t * I))
    (hi : Integrable (fun t : ℝ => edgeVertexKernel V χ (fun s => H s 1 (1 / 6)) a Z t *
      slotRatio S T w Q A η ((a : ℂ) + t * I))) :
    Integrable (fun t : ℝ => fixedPrincipalResidue M ^ 2 / 6 *
      sourceMultiplier W0 W1 (Z ^ V.lx) Y Z χ ((a : ℂ) + t * I)
        (H ((a : ℂ) + t * I)) (B ((a : ℂ) + t * I)) 1 (1 / 6)) := by
  have hiraw := edgeVertex_raw_slot_integrable V χ (fun s => H s 1 (1 / 6)) a Z S T w Q A η hi
  have hn := mul_ne_zero hc (source_normalizer_ne_zero S T w hZ hm (ℓ := V.ellMax))
  apply (hiraw.mul_const
    (sourceResidueConstant W0 W1 M *
      (Probe.principalScalar S Z V.ellMax (slotMass T w) : ℂ))).congr
  filter_upwards [] with t
  exact ((div_eq_iff hn).mp (edgeVertex_normalized_source_double_residue hV W0 W1 M χ Y Z hZ _
    (H _) (B _) S T w Q A η hc (hB _))).symm

theorem edgeVertex_exists_normalized_actual_source_bound {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {κ : Type*} (E : Finset (Ideal Eisenstein.O))
    (hE : SourceExclusions E) (η : Character) {a : ℝ}
    (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a) (S : Finset κ) :
    letI : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W0 W1 : SchwartzMap ℝ ℂ) (T : κ → Finset PrimeIdeal)
      (w : κ → PrimeIdeal → ℝ) (P Y Z : ℝ) (B : ℂ → ℂ → ℂ → ℂ),
      480 ≤ P → 1440 * P ^ (-(43 / 50 : ℝ)) ≤ 1 →
      (∀ j ∈ S, ∀ p ∈ T j, 0 ≤ w j p) →
      (∀ j ∈ S, ∀ p ∈ T j, P ≤ (Ideal.absNorm p.val : ℝ)) →
      (∀ j ∈ S, ∀ p ∈ T j, IsCoprime p.val η.modulus) →
      (∀ j ∈ S, 0 < slotMass T w j) → 1 ≤ Z →
      sourceResidueConstant W0 W1 (∏ p ∈ E, p) ≠ 0 →
      (∀ t : ℝ, B ((a : ℂ) + t * I) 1 (1 / 6) = slotProduct S T w (fun _ p => Ideal.absNorm p.val)
        (fun _ p => actualAPhase η (primaryIdealGenerator p.val)) (fun _ p => idealCoeff η p.val)
          ((a : ℂ) + t * I)) →
      let normer := sourceResidueConstant W0 W1 (∏ p ∈ E, p) *
        (Probe.principalScalar S Z V.ellMax (slotMass T w) : ℂ)
      normer ≠ 0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏ p ∈ E, p) ^ 2 / 6 *
        sourceMultiplier W0 W1 (Z ^ V.lx) Y Z (η.excludePrimes E hE.prime)
          ((a : ℂ) + t * I) (globalClosedCorrection η E ((a : ℂ) + t * I)) (B ((a : ℂ) + t * I)) 1 (1 / 6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
          a (Z ^ V.lx) Y Z (globalClosedCorrection η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) V.principalShift Z‖ ≤
        D * Z ^ (a + V.principalShift) * P ^ (-(43 / 50 : ℝ)) := by
  dsimp only
  let : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  obtain ⟨D, hD, hb⟩ := edgeVertex_exists_slotResidue_bound V (ι := PrimeIdeal)
    (η.excludePrimes E hE.prime) (sourceCorrection η E)
    (sub_sourceCorrection_differentiable η E hE) (sub_sourceCorrection_bound η E hE) ha ha2 hβ S
  refine ⟨D, hD, ?_⟩
  intro W0 W1 T w P Y Z B hP hsmall hw hnorm hcop hmass hZ hc hB
  have he := edgeVertex_sourceResidueIntegral_normalized hV W0 W1 (∏ p ∈ E, p)
    (η.excludePrimes E hE.prime) a Y Z (by linarith) (globalClosedCorrection η E) B S T w
    (fun _ p => Ideal.absNorm p.val) (fun _ p => actualAPhase η (primaryIdealGenerator p.val))
    (fun _ p => idealCoeff η p.val) hc hmass hB
  have hslots : SubSlotBounds S T w (fun _ p => (Ideal.absNorm p.val : ℝ))
      (fun _ p => actualAPhase η (primaryIdealGenerator p.val)) (fun _ p => idealCoeff η p.val) P :=
    ⟨hP, hsmall, hw, hnorm, fun _ _ p _ => actualAPhase_norm_le_one η _,
      fun j hj p hp => idealCoeff_norm_one_of_coprime η p.val p.property.ne_zero (hcop j hj p hp), hmass⟩
  have hbnd := hb T w (fun _ p => Ideal.absNorm p.val)
    (fun _ p => actualAPhase η (primaryIdealGenerator p.val)) (fun _ p => idealCoeff η p.val) P Z hslots hZ
  refine ⟨he.1, ?_, ?_⟩
  · exact edgeVertex_source_double_residue_integrable hV W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
      a Y Z (by linarith) (globalClosedCorrection η E) B S T w
      (fun _ p => Ideal.absNorm p.val) (fun _ p => actualAPhase η (primaryIdealGenerator p.val))
      (fun _ p => idealCoeff η p.val) hc hmass hB hbnd.1
  rw [he.2]; exact hbnd.2

theorem edgeVertex_normalized_actual_window_residue {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {κ : Type*} (E : Finset (Ideal Eisenstein.O)) (hE : SourceExclusions E) (η : Character)
    {a : ℝ} (ha : 43 / 50 < a) (ha2 : a ≤ 2) (hβ : HeckeZeroSupremum.beta < a) (S : Finset κ) :
    letI : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ),
      0 < a0 → 0 < a1 → Function.support W0 ⊆ Set.Icc a0 b0 →
      Function.support W1 ⊆ Set.Icc a1 b1 →
      (∀ y, (W0 y).im = 0) → (∀ y, (W1 y).im = 0) →
      (∀ y, 0 ≤ (W0 y).re) → (∀ y, 0 ≤ (W1 y).re) → W0 ≠ 0 → W1 ≠ 0 →
      ∀ (T : κ → Finset PrimeIdeal) (W : κ → ℝ → ℝ) (scale : κ → ℝ) (P Y Z : ℝ),
      480 ≤ P → 1440 * P ^ (-(43 / 50 : ℝ)) ≤ 1 →
      (∀ j ∈ S, ∀ p ∈ T j, 0 ≤ W j ((Ideal.absNorm p.val : ℝ) / scale j)) →
      (∀ j ∈ S, ∀ p ∈ T j, P ≤ (Ideal.absNorm p.val : ℝ)) →
      (∀ j ∈ S, ∀ p ∈ T j, IsCoprime p.val η.modulus) →
      (∀ j ∈ S, 0 < slotMass T (residueWeights W scale) j) → 1 ≤ Z →
      let B := windowMultiplier η S T (fun j t => (W j t : ℂ)) scale
      let normer := sourceResidueConstant W0 W1 (∏ p ∈ E, p) *
        (Probe.principalScalar S Z V.ellMax (slotMass T (residueWeights W scale)) : ℂ)
      normer ≠ 0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏ p ∈ E, p) ^ 2 / 6 *
        sourceMultiplier W0 W1 (Z ^ V.lx) Y Z (η.excludePrimes E hE.prime)
          ((a : ℂ) + t * I) (globalClosedCorrection η E ((a : ℂ) + t * I))
          (B ((a : ℂ) + t * I)) 1 (1 / 6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏ p ∈ E, p) (η.excludePrimes E hE.prime)
          a (Z ^ V.lx) Y Z (globalClosedCorrection η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) V.principalShift Z‖ ≤
        D * Z ^ (a + V.principalShift) * P ^ (-(43 / 50 : ℝ)) := by
  dsimp only
  let : NeZero (∏ p ∈ E, p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  obtain ⟨D, hD, hbound⟩ := edgeVertex_exists_normalized_actual_source_bound hV E hE η ha ha2 hβ S
  refine ⟨D, hD, ?_⟩
  intro W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    T W scale P Y Z hP hsmall hW hnorm hcop hmass hZ
  refine hbound W0 W1 T (residueWeights W scale) P Y Z
    (windowMultiplier η S T (fun j t => (W j t : ℂ)) scale)
    hP hsmall ?_ hnorm hcop hmass hZ ?_ ?_
  · intro j hj p hp; exact mul_nonneg (hW j hj p hp) (Real.rpow_nonneg (by positivity) _)
  · exact ProbePrincipalNormalizer.sourceResidueConstant_ne_zero (∏ p ∈ E, p)
      W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
  · intro t; exact actual_window_residue η S T W scale _

/-- Parametric normalized principal-row comparison along `(Z^{V.lx}, Z^{V.ly}, Z)` with
`∑ j, ell j = V.ellMax`: the normalized principal pool converges to
`HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) V.principalShift Z` with
strict polynomial saving below `Z^{β + V.principalShift}`. -/
theorem edgeVertex_actual_ray_principal_comparison {V : EdgeVertexSpec} (hV : EdgeVertexValid V)
    {K : ℕ} (M : Id) [NeZero M] [Finite (Eisenstein.O ⧸ M)]
    (H : Subgroup (Eisenstein.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)
    (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (c d B ellMin : ℝ) (hc : 0 < c) (hd : c ≤ d) (hB : 0 ≤ B) (hmin : 0 < ellMin)
    (ell : Fin K → ℝ) (hell : ∀ j, ellMin ≤ ell j) (hdis : Function.Injective ell)
    (hsum : (∑ j, ell j) = V.ellMax)
    (W : Fin K → ℝ → ℝ) (hW : ∀ j, ContDiff ℝ ∞ (W j))
    (hcompact : ∀ j, HasCompactSupport (W j))
    (hsupp : ∀ j, Function.support (W j) ⊆ Set.Ioo c d)
    (hWbounds : ∀ j y, 0 ≤ W j y ∧ W j y ≤ B) (hne : ∀ j, W j ≠ 0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hr0 : ∀ y, (W0 y).im = 0) (hr1 : ∀ y, (W1 y).im = 0)
    (hp0 : ∀ y, 0 ≤ (W0 y).re) (hp1 : ∀ y, 0 ≤ (W1 y).re) (hn0 : W0 ≠ 0) (hn1 : W1 ≠ 0)
    (e nu : ℝ) (he : 0 < e) (hehi : e ≤ 1 / 2000) (hnu : 0 < nu)
    (ha : 43 / 50 < HeckeZeroSupremum.beta + e) (ha2 : HeckeZeroSupremum.beta + e ≤ 2) :
    letI : NeZero (∏ p ∈ S, p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      let T := fun j => pool (RayQuotient.identityClass M H) S c d (Z ^ (ell j))
      let normer := sourceResidueConstant W0 W1 (∏ p ∈ S, p) *
        (Probe.principalScalar Finset.univ Z V.ellMax
          (slotMass T (residueWeights W (fun j => Z ^ (ell j)))) : ℂ)
      normer ≠ 0 ∧
      ‖(∑ P : (∀ j, T j), (∏ j, (W j ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (ell j)) : ℂ)) *
        principalRowIntegral η S (fun j => primaryIdealGenerator (P j).val.val)
          W0 W1 (Z ^ V.lx) (Z ^ V.ly) Z) / normer -
        HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) V.principalShift Z‖ ≤
      C * (Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200 + nu) +
        Z ^ (HeckeZeroSupremum.beta + V.principalShift + e - (43 / 50) * ellMin)) := by
  let : NeZero (∏ p ∈ S, p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
  obtain ⟨C0, hC0, hrem⟩ := edgeVertex_physical_principal_residue_remainder hV
    η S hS c d B hc hd hB W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 e he hehi ha ha2 (K := K)
  obtain ⟨D, hD, hres⟩ := edgeVertex_normalized_actual_window_residue hV S hS η ha ha2 (by linarith)
    (Finset.univ : Finset (Fin K))
  let cs := sourceResidueConstant W0 W1 (∏ p ∈ S, p)
  let C := C0 / e * ‖cs⁻¹‖ + D * c ^ (-(43 / 50 : ℝ)) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hpos (j : Fin K) : tsupport (W j) ⊆ Set.Ioi 0 := by
    apply subset_trans (closure_minimal (Set.Subset.trans (hsupp j) Set.Ioo_subset_Icc_self) isClosed_Icc)
    intro y hy; exact lt_of_lt_of_le hc hy.1
  filter_upwards [sub_power_pool_thresholds (RayQuotient.identityClass M H) S η c d ellMin hc hd hmin ell hell,
    power_ray_mass_and_normalizer M H hH S W c d hc hd hsupp hW hcompact hpos
      (fun j y => (hWbounds j y).1) hne ell (fun j => hmin.trans_le (hell j)) nu hnu,
    power_pool_tuples_eventually_injective (RayQuotient.identityClass M H) S
      (fun _ => c) (fun _ => d) ell (fun _ => hc) (fun _ => hd) hdis] with Z hthreshold hmass htuple
  rcases hthreshold with ⟨hZ, h480, hsmall, hslot, hpool⟩
  have hZ0 : 0 < Z := by linarith
  let T := fun j => pool (RayQuotient.identityClass M H) S c d (Z ^ (ell j))
  let normer := cs * (Probe.principalScalar Finset.univ Z V.ellMax
    (slotMass T (residueWeights W (fun j => Z ^ (ell j)))) : ℂ)
  have hr := hres W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    T W (fun j => Z ^ (ell j)) (c * Z ^ ellMin) (Z ^ V.ly) Z h480 hsmall
    (fun j _ p _ => (hWbounds j _).1) (fun j _ p hp => (hpool j p hp).1)
    (fun j _ p hp => (hpool j p hp).2.1) (fun j _ => hmass.1 j) hZ
  dsimp only at hr ⊢
  refine ⟨hr.1, ?_⟩
  have hraw := hrem ell hsum W hWbounds (fun j => Set.Subset.trans (hsupp j) Set.Ioo_subset_Icc_self)
    T (fun j p hp => (hpool j p hp).2.2) htuple Z hZ (fun j => (hslot j).1) (fun j => (hslot j).2)
  have hinv : ‖normer⁻¹‖ ≤ ‖cs⁻¹‖ * Z ^ nu := by
    dsimp only [normer]
    rw [mul_inv_rev, norm_mul, ← Complex.ofReal_inv, norm_real]
    simpa only [hsum, Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left hmass.2 (norm_nonneg cs⁻¹)
  have hh := normalized_error _ _ _ normer _ _ _ (by positivity) hraw hinv hr.2.2
  have hpw : (c * Z ^ ellMin) ^ (-(43 / 50 : ℝ)) = c ^ (-(43 / 50 : ℝ)) * Z ^ (-(43 / 50 : ℝ) * ellMin) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hZ0.le _), ← Real.rpow_mul hZ0.le]
    congr 2; ring
  have heq1 : (C0 / e * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200)) * (‖cs⁻¹‖ * Z ^ nu) =
      (C0 / e * ‖cs⁻¹‖) * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200 + nu) := by
    rw [Real.rpow_add hZ0]; ring
  have heq2 : D * Z ^ ((HeckeZeroSupremum.beta + e) + V.principalShift) * (c * Z ^ ellMin) ^ (-(43 / 50 : ℝ)) =
      (D * c ^ (-(43 / 50 : ℝ))) * Z ^ (HeckeZeroSupremum.beta + V.principalShift + e - (43 / 50) * ellMin) := by
    rw [hpw]
    calc D * Z ^ ((HeckeZeroSupremum.beta + e) + V.principalShift) *
            (c ^ (-(43 / 50 : ℝ)) * Z ^ (-(43 / 50 : ℝ) * ellMin))
        = (D * c ^ (-(43 / 50 : ℝ))) *
            (Z ^ ((HeckeZeroSupremum.beta + e) + V.principalShift) * Z ^ (-(43 / 50 : ℝ) * ellMin)) := by ring
      _ = (D * c ^ (-(43 / 50 : ℝ))) *
            Z ^ (HeckeZeroSupremum.beta + V.principalShift + e - (43 / 50) * ellMin) := by
          rw [← Real.rpow_add hZ0]
          exact congrArg (fun x : ℝ => (D * c ^ (-(43 / 50 : ℝ))) * Z ^ x) (by ring)
  apply hh.trans
  rw [heq1, heq2]
  have h1 : C0 / e * ‖cs⁻¹‖ ≤ C := by
    dsimp [C]
    have : 0 ≤ D * c ^ (-(43 / 50 : ℝ)) := by positivity
    linarith
  have h2 : D * c ^ (-(43 / 50 : ℝ)) ≤ C := by
    dsimp [C]
    have : 0 ≤ C0 / e * ‖cs⁻¹‖ := by positivity
    linarith
  calc
    _ ≤ C * Z ^ (HeckeZeroSupremum.beta + V.principalShift - 1 / 1200 + nu) +
        C * Z ^ (HeckeZeroSupremum.beta + V.principalShift + e - (43 / 50) * ellMin) := by gcongr
    _ = _ := by ring

end ParametricEdgePrincipalComparison

end GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein

end
