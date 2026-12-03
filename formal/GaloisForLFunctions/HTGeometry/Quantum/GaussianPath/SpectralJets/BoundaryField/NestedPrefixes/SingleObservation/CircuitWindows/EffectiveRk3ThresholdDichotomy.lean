import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.MatchgateRankThreeEscape
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.TuranNazarovChoiBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.DisjointSectors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.PhysicalSpeed.EarlyTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.Grid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw
import GaloisForLFunctions.HTGeometry.NonstationaryPhaseLowerBound
import GaloisForLFunctions.HTGeometry.GaussianSmallBallLowerBound
import GaloisForLFunctions.HTGeometry.TorsionPolygonRecurrenceShadowing
import GaloisForLFunctions.HTGeometry.NearHilbertContinuousCircuitEntropyLaw

/-!
# Quantitative Multi-Field Oscillatory Thresholds, Hadamard Transverse Bond Rigidity, and Crossing-Onset Scale Dichotomy on `Ω_rk3(η)`

This module establishes five structural results governing quantitative capture thresholds and
crossing-onset scales on the `U(2)^⊗K`-invariant rank-three bond and nonzero-field bulk event
`bondRankThreeFieldEvent n η` (`Ω_rk3(n, η)`):

1. `rk3_hadamard_transverse_rigidity_and_sector_excision`: an `SO(3)`-invariant `3 × 3` Hadamard
   longitudinal–transverse determinant inequality
   `4 * B.det ^ 2 ≤ bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2`
   for every unit spin axis `nvec ∈ S²`, enforcing frame-free transverse bond floors on
   `Ω_rk3(n, η)` and excising all orthogonally rotated hidden-axis transverse-shrunk central-cut
   sectors once `6 * M * δ ^ 2 < η ^ 3`.
2. `rk3_hhkl_capture_and_unsigned_vdc_dichotomy`: an explicit isotropic Heisenberg cube inside
   `Ω_rk3(n, η)` (`0 ≤ η ≤ 1 / 2`) of Gaussian mass at least `(gaussianDensityFloor / 6) ^ (12n + 15)`
   combined with `capped_increment` forces `(9 / 80, D / (32 * (K + 1)))` projective capture above
   `4 * (1 / 2) ^ D` at fixed `η ≤ 1 / 2` and above `1 / 2` whenever `(38n + 39) * η ^ 2 ≤ 1 / 4`
   across all `|t| ≤ localCrossingWidth K`, while unsigned multi-field oscillatory moments weighted
   by `atMostQuarterCircuitEntropyBound K s` retain a small-ball floor
   `2 ^ s * (2 * gaussianDensityFloor * ρ) ^ |J|`.
3. `quantitative_natFindFree_nonstationary_capture_bound`: explicit `Nat.find`-free complex
   nonstationary-phase decay with Kato curvature against `gaussianPDFReal 0 1`, an exact
   dimension-free `ℓ^∞` torus isometry for `physicalPacket`, and a closed-form threshold `T_eff`
   certifying single-date and `(2 ^ D + 1)`-grid `(9 / 80, s)` capture bounds.
4. `rk3_polar_disintegration_and_ray_obstruction`: exact positive-ray homogeneity
   `r • x ∈ Ω_rk3(n, η) ↔ x ∈ Ω_rk3(n, η / r)`, polar radial disintegration of joint early-onset /
   late-return events on `Ω_rk3(n, η)`, and angular empty-ray obstructions.
5. `rk3_summable_crossing_onset_and_choi_regime_separation`: explicit summable failure bounds on
   `Ω_rk3(k + 1, (k + 3)⁻²)` closing `{0 ≤ σ_k(ω) ≤ localCrossingWidth (k + 3)}` almost surely
   eventually alongside positive-gap Turán–Montgomery–Vaughan Choi annihilator witnesses above the
   `choose(2K, 2)` matchgate gate count.
-/

open Filter Set MeasureTheory ProbabilityTheory Topology Matrix Real intervalIntegral
open scoped Matrix.Norms.L2Operator ENNReal BigOperators

namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation

open AccuracyScales.TenthPlateau
open Dephasing.GappedSpin.CentralCut.FreeAxis
open LocalPatches LocalPatches.PhysicalSpeed
open PrescribedTimes PrescribedTimes.ShortWindows FieldWindows
open private exists_orthog3_row_zero_eq from
  GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.MatchgateRankThreeEscape
open private phaseWeight packet_on_eigenline from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.PhysicalPacket
open private move_phase transfer_capture from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.FieldWindows.CircuitCapture

noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-! ## Section 1: `SO(3)`-Invariant Hadamard Longitudinal–Transverse Bond Rigidity -/

/-- Squared Euclidean norm `‖B nvec‖₂² = ∑_p (∑_q B_{p,q} nvec_q)²` of the longitudinal image of a
spin-axis vector `nvec : Fin 3 → ℝ` under a `3 × 3` real bond coupling matrix `B`. -/
def bondLongitudinalNormSq (B : Matrix (Fin 3) (Fin 3) ℝ) (nvec : Fin 3 → ℝ) : ℝ :=
  ∑ p : Fin 3, (∑ q : Fin 3, B p q * nvec q) ^ 2

private theorem frobSq3_transpose (B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobSq3 Bᵀ = frobSq3 B := by
  simp only [frobSq3, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobSq3_orthog_mul (O B : Matrix (Fin 3) (Fin 3) ℝ) (hOL : Oᵀ * O = 1) :
    frobSq3 (O * B) = frobSq3 B := by
  have htr (X : Matrix (Fin 3) (Fin 3) ℝ) : frobSq3 X = Matrix.trace (Xᵀ * X) := by
    simp only [frobSq3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, sq, Fin.sum_univ_three]
    ring
  rw [htr (O * B), htr B, Matrix.transpose_mul, mul_assoc, ← mul_assoc Oᵀ, hOL, one_mul]

/-- Exact `3 × 3` Hadamard longitudinal–transverse inequality along any unit spin axis `nvec ∈ S²`. -/
private theorem four_det3_sq_le_longitudinal_mul_transverse_sq
    (B : Matrix (Fin 3) (Fin 3) ℝ) {nvec : Fin 3 → ℝ}
    (hn : nvec 0 ^ 2 + nvec 1 ^ 2 + nvec 2 ^ 2 = 1) :
    0 ≤ frobSq3 B - bondLongitudinalNormSq B nvec ∧
      4 * B.det ^ 2 ≤
        bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2 := by
  obtain ⟨O, hOL, _hOR, hO_row0⟩ := exists_orthog3_row_zero_eq hn
  let B' : Matrix (Fin 3) (Fin 3) ℝ := O * Bᵀ
  have hO_det_sq : O.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hOL
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at hd
  have hdet_eq : B'.det ^ 2 = B.det ^ 2 := by
    dsimp only [B']
    rw [Matrix.det_mul, Matrix.det_transpose, mul_pow, hO_det_sq, one_mul]
  have hfrob_eq : frobSq3 B' = frobSq3 B :=
    (frobSq3_orthog_mul O Bᵀ hOL).trans (frobSq3_transpose B)
  have hrow0_eq (p : Fin 3) : B' 0 p = ∑ q : Fin 3, B p q * nvec q := by
    dsimp only [B']
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hO_row0 q, Matrix.transpose_apply, mul_comm]
  let r0 := B' 0 0 ^ 2 + B' 0 1 ^ 2 + B' 0 2 ^ 2
  let r1 := B' 1 0 ^ 2 + B' 1 1 ^ 2 + B' 1 2 ^ 2
  let r2 := B' 2 0 ^ 2 + B' 2 1 ^ 2 + B' 2 2 ^ 2
  have hr0_eq : r0 = bondLongitudinalNormSq B nvec := by
    simp only [r0, bondLongitudinalNormSq, Fin.sum_univ_three, hrow0_eq]
  have hfrob_split : frobSq3 B' = r0 + r1 + r2 := by
    simp only [frobSq3, Fin.sum_univ_three, r0, r1, r2]
  have hr12_eq : r1 + r2 = frobSq3 B - bondLongitudinalNormSq B nvec := by
    linarith only [hfrob_eq, hfrob_split, hr0_eq]
  have hr12_nn : 0 ≤ r1 + r2 := by dsimp only [r1, r2]; positivity
  let C0 := B' 1 1 * B' 2 2 - B' 1 2 * B' 2 1
  let C1 := B' 1 2 * B' 2 0 - B' 1 0 * B' 2 2
  let C2 := B' 1 0 * B' 2 1 - B' 1 1 * B' 2 0
  have hdet_B' : B'.det = B' 0 0 * C0 + B' 0 1 * C1 + B' 0 2 * C2 := by
    rw [Matrix.det_fin_three]; dsimp only [C0, C1, C2]; ring
  have hcs_det : B'.det ^ 2 ≤ r0 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) := by
    have hid : r0 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) - (B' 0 0 * C0 + B' 0 1 * C1 + B' 0 2 * C2) ^ 2 =
        (B' 0 0 * C1 - B' 0 1 * C0) ^ 2 + (B' 0 1 * C2 - B' 0 2 * C1) ^ 2 +
          (B' 0 2 * C0 - B' 0 0 * C2) ^ 2 := by
      dsimp only [r0]; ring
    rw [hdet_B']
    linarith only [hid, sq_nonneg (B' 0 0 * C1 - B' 0 1 * C0),
      sq_nonneg (B' 0 1 * C2 - B' 0 2 * C1), sq_nonneg (B' 0 2 * C0 - B' 0 0 * C2)]
  have hlag_cof : 4 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) ≤ (r1 + r2) ^ 2 := by
    have hid1 : r1 * r2 - (C0 ^ 2 + C1 ^ 2 + C2 ^ 2) =
        (B' 1 0 * B' 2 0 + B' 1 1 * B' 2 1 + B' 1 2 * B' 2 2) ^ 2 := by
      dsimp only [r1, r2, C0, C1, C2]; ring
    have hid2 : (r1 + r2) ^ 2 - 4 * (r1 * r2) = (r1 - r2) ^ 2 := by ring
    linarith only [hid1, hid2,
      sq_nonneg (B' 1 0 * B' 2 0 + B' 1 1 * B' 2 1 + B' 1 2 * B' 2 2), sq_nonneg (r1 - r2)]
  refine ⟨hr12_eq ▸ hr12_nn, ?_⟩
  rw [← hdet_eq, ← hr12_eq, ← hr0_eq]
  calc 4 * B'.det ^ 2
      ≤ 4 * (r0 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2)) := by linarith only [hcs_det]
    _ = r0 * (4 * (C0 ^ 2 + C1 ^ 2 + C2 ^ 2)) := by ring
    _ ≤ r0 * (r1 + r2) ^ 2 :=
          mul_le_mul_of_nonneg_left hlag_cof (by dsimp only [r0]; positivity)

private theorem bondMatrix_rotateLabels_eq {n : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ)
    (w : PathLabel n → ℝ) (e : Fin (n + 1)) :
    bondMatrixOfPrefix n (fun i => rotateLabels R n w (pathCoeffEquiv n i)) e =
      R * (Matrix.of fun p q => w (.inr (e, p, q))) * Rᵀ := by
  ext p q
  simp only [bondMatrixOfPrefix, Equiv.apply_symm_apply, rotateLabels,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem abs_det_rotated_transverse_le {n : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : Rᵀ * R = 1) (w : PathLabel n → ℝ) (a : Fin (n + 1)) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (htrans : ∀ p : Fin 3, |w (.inr (a, p, 0))| ≤ δ ∧ |w (.inr (a, p, 1))| ≤ δ)
    (hlong : ∀ p : Fin 3, |w (.inr (a, p, 2))| ≤ M) :
    |(bondMatrixOfPrefix n (fun i => rotateLabels R n w (pathCoeffEquiv n i)) a).det| ≤
      3 * Real.sqrt 3 * M * δ ^ 2 := by
  let Bw : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p q => w (.inr (a, p, q))
  have hR_det_sq : R.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det hR
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_one] at hd
  have hdet_sq_eq :
      (bondMatrixOfPrefix n (fun i => rotateLabels R n w (pathCoeffEquiv n i)) a).det ^ 2 =
        Bw.det ^ 2 := by
    rw [bondMatrix_rotateLabels_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc (R.det * Bw.det * R.det) ^ 2
        = (R.det ^ 2) ^ 2 * Bw.det ^ 2 := by ring
      _ = Bw.det ^ 2 := by rw [hR_det_sq]; ring
  let e3 : Fin 3 → ℝ := fun q => if q = 2 then 1 else 0
  have he3 : e3 0 ^ 2 + e3 1 ^ 2 + e3 2 ^ 2 = 1 := by
    dsimp only [e3]
    simp
  obtain ⟨htrans_nn, hhad⟩ := four_det3_sq_le_longitudinal_mul_transverse_sq Bw he3
  have hlong_sq : bondLongitudinalNormSq Bw e3 ≤ 3 * M ^ 2 := by
    have hp (p : Fin 3) : (∑ q : Fin 3, Bw p q * e3 q) ^ 2 ≤ M ^ 2 := by
      have hsum : (∑ q : Fin 3, Bw p q * e3 q) = w (.inr (a, p, 2)) := by
        simp [e3, Bw]
      rw [hsum]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hlong p)
    simpa only [bondLongitudinalNormSq, Fin.sum_univ_three] using
      (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2)).trans_eq (by ring)
  have htrans_sq : frobSq3 Bw - bondLongitudinalNormSq Bw e3 ≤ 6 * δ ^ 2 := by
    have hsplit : frobSq3 Bw - bondLongitudinalNormSq Bw e3 =
        ∑ p : Fin 3, (Bw p 0 ^ 2 + Bw p 1 ^ 2) := by
      simp [frobSq3, bondLongitudinalNormSq, Fin.sum_univ_three, e3]
      ring
    rw [hsplit]
    have hp (p : Fin 3) : Bw p 0 ^ 2 + Bw p 1 ^ 2 ≤ 2 * δ ^ 2 := by
      have h0 : Bw p 0 ^ 2 ≤ δ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact (htrans p).1)
      have h1 : Bw p 1 ^ 2 ≤ δ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact (htrans p).2)
      linarith only [h0, h1]
    simpa only [Fin.sum_univ_three] using
      (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2)).trans_eq (by ring)
  have hbound_sq : 4 * Bw.det ^ 2 ≤ 4 * (3 * Real.sqrt 3 * M * δ ^ 2) ^ 2 := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : (frobSq3 Bw - bondLongitudinalNormSq Bw e3) ^ 2 ≤ (6 * δ ^ 2) ^ 2 :=
      pow_le_pow_left₀ htrans_nn htrans_sq 2
    have h2 : bondLongitudinalNormSq Bw e3 * (frobSq3 Bw - bondLongitudinalNormSq Bw e3) ^ 2 ≤
        (3 * M ^ 2) * (6 * δ ^ 2) ^ 2 :=
      mul_le_mul hlong_sq h1 (sq_nonneg _) (by positivity)
    have hrhs : 4 * (3 * Real.sqrt 3 * M * δ ^ 2) ^ 2 = (3 * M ^ 2) * (6 * δ ^ 2) ^ 2 := by
      calc 4 * (3 * Real.sqrt 3 * M * δ ^ 2) ^ 2
          = 36 * (Real.sqrt 3 ^ 2) * M ^ 2 * δ ^ 4 := by ring
        _ = (3 * M ^ 2) * (6 * δ ^ 2) ^ 2 := by rw [hsq3]; ring
    linarith only [hhad, h2, hrhs]
  have hrhs_nn : 0 ≤ 3 * Real.sqrt 3 * M * δ ^ 2 := by positivity
  have habs_sq :
      |(bondMatrixOfPrefix n (fun i => rotateLabels R n w (pathCoeffEquiv n i)) a).det| ^ 2 ≤
        (3 * Real.sqrt 3 * M * δ ^ 2) ^ 2 := by
    rw [sq_abs, hdet_sq_eq]
    linarith only [hbound_sq]
  exact (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp habs_sq

/-- **Theorem 1 (`SO(3)`-Invariant Hadamard Longitudinal–Transverse Bond Rigidity & Sector Excision).**
1. Every `3 × 3` real bond matrix `B` and unit spin axis `nvec ∈ S²` satisfy both right- and
   left-endpoint longitudinal–transverse Hadamard inequalities:
   `4 * B.det ^ 2 ≤ bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2`
   and the transpose counterpart.
2. On `bondRankThreeFieldEvent n η` (`η ≥ 0`), every bond `e` and unit spin axis `nvec ∈ S²` obey
   `4 * η ^ 6 ≤ bondLongitudinalNormSq (B_e(x)) nvec * (frobSq3 (B_e(x)) - bondLongitudinalNormSq (B_e(x)) nvec) ^ 2`,
   forcing strictly positive longitudinal and transverse bond masses whenever `0 < η`.
3. Every orthogonally rotated configuration `rotateLabels R n w` (`Rᵀ * R = 1`) whose pre-rotated
   bond `a` has transverse columns bounded by `δ ≥ 0` and longitudinal column bounded by `M ≥ 0`
   satisfies `|det B_a(u)| ≤ 3 * √3 * M * δ ^ 2 ≤ 6 * M * δ ^ 2`, and is strictly excluded from
   `bondRankThreeFieldEvent n η` whenever `6 * M * δ ^ 2 < η ^ 3`. -/
theorem rk3_hadamard_transverse_rigidity_and_sector_excision :
    (∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (nvec : Fin 3 → ℝ),
      nvec 0 ^ 2 + nvec 1 ^ 2 + nvec 2 ^ 2 = 1 →
        0 ≤ frobSq3 B - bondLongitudinalNormSq B nvec ∧
        4 * B.det ^ 2 ≤
          bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2 ∧
        4 * B.det ^ 2 ≤
          bondLongitudinalNormSq Bᵀ nvec * (frobSq3 B - bondLongitudinalNormSq Bᵀ nvec) ^ 2) ∧
    (∀ (n : ℕ) {η : ℝ}, 0 ≤ η → ∀ x ∈ bondRankThreeFieldEvent n η,
      ∀ (e : Fin (n + 1)) (nvec : Fin 3 → ℝ),
        nvec 0 ^ 2 + nvec 1 ^ 2 + nvec 2 ^ 2 = 1 →
        let B := bondMatrixOfPrefix n x e
        4 * η ^ 6 ≤
          bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2 ∧
        (0 < η → 0 < bondLongitudinalNormSq B nvec ∧ bondLongitudinalNormSq B nvec < frobSq3 B)) ∧
    (∀ (n : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ), Rᵀ * R = 1 →
      ∀ (w : PathLabel n → ℝ) (a : Fin (n + 1)) {δ M η : ℝ},
        0 ≤ δ → 0 ≤ M →
        (∀ p : Fin 3, |w (.inr (a, p, 0))| ≤ δ ∧ |w (.inr (a, p, 1))| ≤ δ) →
        (∀ p : Fin 3, |w (.inr (a, p, 2))| ≤ M) →
        let u : PrefixIndex n → ℝ := fun i => rotateLabels R n w (pathCoeffEquiv n i)
        |(bondMatrixOfPrefix n u a).det| ≤ 3 * Real.sqrt 3 * M * δ ^ 2 ∧
        |(bondMatrixOfPrefix n u a).det| ≤ 6 * M * δ ^ 2 ∧
        (6 * M * δ ^ 2 < η ^ 3 → u ∉ bondRankThreeFieldEvent n η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B nvec hn
    obtain ⟨hnn, hright⟩ := four_det3_sq_le_longitudinal_mul_transverse_sq B hn
    obtain ⟨_, hleft⟩ := four_det3_sq_le_longitudinal_mul_transverse_sq Bᵀ hn
    rw [Matrix.det_transpose, frobSq3_transpose] at hleft
    exact ⟨hnn, hright, hleft⟩
  · intro n η hη x hx e nvec hn B
    obtain ⟨hnn, hhad⟩ := four_det3_sq_le_longitudinal_mul_transverse_sq B hn
    have hdet_ge : η ^ 3 ≤ |B.det| := hx.1 e
    have hpow6 : (η ^ 3) ^ 2 ≤ B.det ^ 2 := by
      rw [← sq_abs B.det]
      exact pow_le_pow_left₀ (pow_nonneg hη 3) hdet_ge 2
    have hfloor : 4 * η ^ 6 ≤
        bondLongitudinalNormSq B nvec * (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2 := by
      calc 4 * η ^ 6 = 4 * (η ^ 3) ^ 2 := by ring
        _ ≤ 4 * B.det ^ 2 := mul_le_mul_of_nonneg_left hpow6 (by norm_num)
        _ ≤ _ := hhad
    refine ⟨hfloor, fun hη_pos => ?_⟩
    have hpos6 : 0 < 4 * η ^ 6 := by positivity
    have hprod_pos : 0 < bondLongitudinalNormSq B nvec *
        (frobSq3 B - bondLongitudinalNormSq B nvec) ^ 2 := hpos6.trans_le hfloor
    have hlong_nn : 0 ≤ bondLongitudinalNormSq B nvec :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlong_pos : 0 < bondLongitudinalNormSq B nvec := by
      by_contra! hle0
      have hz : bondLongitudinalNormSq B nvec = 0 := le_antisymm hle0 hlong_nn
      rw [hz, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    have hdiff_pos : 0 < frobSq3 B - bondLongitudinalNormSq B nvec := by
      by_contra! hle0
      have hz : frobSq3 B - bondLongitudinalNormSq B nvec = 0 := le_antisymm hle0 hnn
      rw [hz, zero_pow two_ne_zero, mul_zero] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    exact ⟨hlong_pos, sub_pos.mp hdiff_pos⟩
  · intro n R hR w a δ M η hδ hM htrans hlong u
    have h1 := abs_det_rotated_transverse_le R hR w a hδ hM htrans hlong
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    have h2 : 3 * Real.sqrt 3 * M * δ ^ 2 ≤ 6 * M * δ ^ 2 := by
      have hm : 0 ≤ M * δ ^ 2 := by positivity
      nlinarith only [hsqrt3_le, hm]
    refine ⟨h1, h1.trans h2, fun hlt hmem => ?_⟩
    exact (h1.trans h2).not_gt (hlt.trans_le (hmem.1 a))

/-! ## Section 2: Isotropic Heisenberg Cube, HHKL Capture Floor, and Unsigned Entropy Barrier -/

private def isoRk3Center (n : ℕ) (i : PrefixIndex n) : ℝ :=
  match pathCoeffEquiv n i with
  | .inl (_, a) => if a = 2 then 3 / 4 else 0
  | .inr (_, (p, q)) => if p = q then 3 / 4 else 0

private def isoRk3Cube (n : ℕ) : Set (PrefixIndex n → ℝ) :=
  univ.pi fun i => Icc (isoRk3Center n i - 1 / 12) (isoRk3Center n i + 1 / 12)

private theorem card_prefixIndex_eq (n : ℕ) : Fintype.card (PrefixIndex n) = 12 * n + 15 := by
  have hc : Fintype.card (ChainLabel (n + 2)) = Fintype.card (PathLabel n) :=
    (Fintype.card_congr (pathLabelEquiv n)).symm
  rw [Fintype.card_fin, hc]
  dsimp only [PathLabel]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  omega

private theorem gaussianReal_shifted_Icc_lower_aux {c ρ : ℝ}
    (hlo : -1 ≤ c - ρ) (hhi : c + ρ ≤ 1) :
    ENNReal.ofReal (gaussianDensityFloor * (2 * ρ)) ≤
      ProbabilityTheory.gaussianReal 0 1 (Icc (c - ρ) (c + ρ)) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ measurableSet_Icc]
  have hfloor : ∀ x ∈ Icc (c - ρ) (c + ρ),
      ENNReal.ofReal gaussianDensityFloor ≤ ProbabilityTheory.gaussianPDF 0 1 x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal (gaussianPDFReal_ge_floor ?_)
    rw [abs_le]
    exact ⟨by linarith only [hlo, hx.1], by linarith only [hhi, hx.2]⟩
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hfloor)
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul gaussianDensityFloor_pos.le]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem isoRk3Cube_props (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    MeasurableSet (isoRk3Cube n) ∧
    isoRk3Cube n ⊆ bondRankThreeFieldEvent n η ∧
    (∀ x ∈ isoRk3Cube n, ∀ i, |x i| ≤ 1) ∧
    (gaussianDensityFloor / 6) ^ (12 * n + 15) ≤
      (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real (isoRk3Cube n) := by
  have hlo (i : PrefixIndex n) : -1 ≤ isoRk3Center n i - 1 / 12 := by
    unfold isoRk3Center
    rcases pathCoeffEquiv n i with ⟨_, a⟩ | ⟨_, p, q⟩ <;> dsimp only <;> split_ifs <;> norm_num
  have hhi (i : PrefixIndex n) : isoRk3Center n i + 1 / 12 ≤ 1 := by
    unfold isoRk3Center
    rcases pathCoeffEquiv n i with ⟨_, a⟩ | ⟨_, p, q⟩ <;> dsimp only <;> split_ifs <;> norm_num
  have hmeas : MeasurableSet (isoRk3Cube n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun e => ?_, fun v => ?_⟩
    · let B := bondMatrixOfPrefix n x e
      have hdiag (p : Fin 3) : B p p ∈ Icc (2 / 3 : ℝ) (5 / 6) := by
        have hi := hx ((pathCoeffEquiv n).symm (.inr (e, p, p))) (mem_univ _)
        simp only [isoRk3Center, Equiv.apply_symm_apply, ↓reduceIte] at hi
        change B p p ∈ Icc (3 / 4 - 1 / 12) (3 / 4 + 1 / 12) at hi
        exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
      have hoff {p q : Fin 3} (hpq : p ≠ q) : |B p q| ≤ 1 / 12 := by
        have hi := hx ((pathCoeffEquiv n).symm (.inr (e, p, q))) (mem_univ _)
        simp only [isoRk3Center, Equiv.apply_symm_apply, if_neg hpq] at hi
        change B p q ∈ Icc (0 - 1 / 12) (0 + 1 / 12) at hi
        rw [abs_le]
        exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
      have hprod_diag : (2 / 3 : ℝ) ^ 3 ≤ B 0 0 * B 1 1 * B 2 2 := by
        have h0 := (hdiag 0).1
        have h1 := (hdiag 1).1
        have h2 := (hdiag 2).1
        have h01 : (2 / 3 : ℝ) * (2 / 3) ≤ B 0 0 * B 1 1 :=
          mul_le_mul h0 h1 (by norm_num) (by linarith only [h0])
        exact (by norm_num : (2 / 3 : ℝ) ^ 3 = (2 / 3) * (2 / 3) * (2 / 3)).trans_le
          (mul_le_mul h01 h2 (by norm_num) (by positivity))
      have h3_off (p q r : Fin 3) (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) :
          |B p q * B q r * B r p| ≤ (1 / 12 : ℝ) ^ 3 := by
        rw [abs_mul, abs_mul]
        have h12 : |B p q| * |B q r| ≤ (1 / 12 : ℝ) * (1 / 12) :=
          mul_le_mul (hoff hpq) (hoff hqr) (abs_nonneg _) (by norm_num)
        exact (mul_le_mul h12 (hoff hrp) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have h2_off (p : Fin 3) {q r : Fin 3} (hqr : q ≠ r) :
          |B p p * B q r * B r q| ≤ (5 / 6 : ℝ) * (1 / 12) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [(hdiag p).1] : 0 ≤ B p p)]
        have h1 : B p p * |B q r| ≤ (5 / 6 : ℝ) * (1 / 12) :=
          mul_le_mul (hdiag p).2 (hoff hqr) (abs_nonneg _) (by norm_num)
        exact (mul_le_mul h1 (hoff hqr.symm) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have ht1 := (abs_le.mp (h3_off 0 1 2 (by decide) (by decide) (by decide))).1
      have ht2 := (abs_le.mp (h3_off 0 2 1 (by decide) (by decide) (by decide))).1
      have hm0 := (abs_le.mp (h2_off 0 (q := 1) (r := 2) (by decide))).2
      have hm1 := (abs_le.mp (h2_off 1 (q := 0) (r := 2) (by decide))).2
      have hm2 := (abs_le.mp (h2_off 2 (q := 0) (r := 1) (by decide))).2
      have hdet_val : B.det = B 0 0 * B 1 1 * B 2 2 + B 0 1 * B 1 2 * B 2 0 +
          B 0 2 * B 1 0 * B 2 1 - B 0 0 * B 1 2 * B 2 1 -
          B 1 1 * B 0 2 * B 2 0 - B 2 2 * B 0 1 * B 1 0 := by
        rw [Matrix.det_fin_three]; ring
      have hdet_gt : (1 / 8 : ℝ) ≤ B.det := by
        linarith only [hdet_val, hprod_diag, ht1, ht2, hm0, hm1, hm2]
      have hη3 : η ^ 3 ≤ 1 / 8 :=
        (pow_le_pow_left₀ hη0 hη 3).trans_eq (by norm_num)
      exact hη3.trans (hdet_gt.trans (le_abs_self _))
    · have hv2 := hx ((pathCoeffEquiv n).symm (.inl (v, 2))) (mem_univ _)
      simp only [isoRk3Center, Equiv.apply_symm_apply, ↓reduceIte] at hv2
      have hge : (2 / 3 : ℝ) ≤ onsiteVecOfPrefix n x v 2 := by
        dsimp only [onsiteVecOfPrefix]; linarith only [hv2.1]
      have hsq : (4 / 9 : ℝ) ≤ onsiteNormSq (onsiteVecOfPrefix n x v) := by
        simp only [onsiteNormSq, Fin.sum_univ_three]
        have h2sq : (2 / 3 : ℝ) ^ 2 ≤ (onsiteVecOfPrefix n x v 2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hge 2
        nlinarith only [h2sq, sq_nonneg (onsiteVecOfPrefix n x v 0),
          sq_nonneg (onsiteVecOfPrefix n x v 1)]
      have hη2 : η ^ 2 ≤ 4 / 9 :=
        (pow_le_pow_left₀ hη0 hη 2).trans (by norm_num)
      exact hη2.trans hsq
  · intro x hx i
    have hi := hx i (mem_univ i)
    rw [abs_le]
    exact ⟨by linarith only [hlo i, hi.1], by linarith only [hhi i, hi.2]⟩
  · let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
    haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    have hbase : 0 ≤ gaussianDensityFloor / 6 :=
      div_nonneg gaussianDensityFloor_pos.le (by norm_num)
    have hstep : ENNReal.ofReal ((gaussianDensityFloor / 6) ^ Fintype.card (PrefixIndex n)) ≤
        μ (isoRk3Cube n) := by
      dsimp only [μ, isoRk3Cube]
      rw [Measure.pi_pi]
      have hprod : ∏ _i : PrefixIndex n, ENNReal.ofReal (gaussianDensityFloor * (2 * (1 / 12))) ≤
          ∏ i : PrefixIndex n,
            gaussianReal 0 1 (Icc (isoRk3Center n i - 1 / 12) (isoRk3Center n i + 1 / 12)) :=
        Finset.prod_le_prod' fun i _ => gaussianReal_shifted_Icc_lower_aux (hlo i) (hhi i)
      have hval_eq : gaussianDensityFloor * (2 * (1 / 12)) = gaussianDensityFloor / 6 := by ring
      simp only [hval_eq] at hprod
      refine le_trans (le_of_eq ?_) hprod
      rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hbase]
    have hreal := ENNReal.toReal_mono (measure_ne_top μ _) hstep
    rwa [ENNReal.toReal_ofReal (pow_nonneg hbase _), card_prefixIndex_eq] at hreal

private theorem floor_div_six_gt_two_pow_neg_six :
    (1 / 2 : ℝ) ^ (6 : ℕ) < gaussianDensityFloor / 6 := by
  have h2pi_lt : 2 * Real.pi < (3 : ℝ) ^ 2 := by linarith only [Real.pi_lt_four]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr h2pi_lt
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ hsqrt_pos hsqrt_lt
  have hexp1_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans_le (by norm_num)
  have hexp_half_gt : (1 / 3 : ℝ) < Real.exp (-(1 : ℝ) / 2) := by
    have hle : Real.exp (-1 : ℝ) ≤ Real.exp (-(1 : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hgt : (1 / 3 : ℝ) < Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) hexp1_lt
    exact hgt.trans_le hle
  unfold gaussianDensityFloor
  have hprod : (1 / 3 : ℝ) * (1 / 3) < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2) :=
    mul_lt_mul'' hinv_gt hexp_half_gt (by norm_num) (by norm_num)
  linarith only [hprod]

private theorem linear_lt_two_pow_large {K : ℕ} (hK : 10 ≤ K) :
    72 * K + 3 ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private theorem four_mul_half_pow_two_pow_lt_iso_floor {K : ℕ} (hK : 10 ≤ K) :
    4 * (1 / 2 : ℝ) ^ (2 ^ K : ℕ) < (gaussianDensityFloor / 6) ^ (12 * K - 9) := by
  have hexp : 6 * (12 * K - 9) + 3 ≤ 2 ^ K := by
    have h := linear_lt_two_pow_large hK
    omega
  have hpow1 : 4 * (1 / 2 : ℝ) ^ (2 ^ K : ℕ) ≤
      4 * (1 / 2 : ℝ) ^ (6 * (12 * K - 9) + 3) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hpow2 : 4 * (1 / 2 : ℝ) ^ (6 * (12 * K - 9) + 3) <
      ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * K - 9) := by
    have h6 : (1 / 2 : ℝ) ^ (6 * (12 * K - 9) + 3) =
        ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * K - 9) * (1 / 8) := by
      rw [pow_add, pow_mul]
      norm_num
    have hpos : 0 < ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * K - 9) := by positivity
    rw [h6]
    linarith only [hpos]
  have hpow3 : ((1 / 2 : ℝ) ^ (6 : ℕ)) ^ (12 * K - 9) <
      (gaussianDensityFloor / 6) ^ (12 * K - 9) :=
    pow_lt_pow_left₀ floor_div_six_gt_two_pow_neg_six (by norm_num) (by omega)
  exact (hpow1.trans_lt hpow2).trans hpow3

private theorem circuit_entropy_lower_general (K s : ℕ) (hK : 2 ≤ K) :
    (2 : ℝ) ^ s ≤ atMostQuarterCircuitEntropyBound K s := by
  let B : ℝ := ((K * K : ℕ) : ℝ)
  have hB : 2 ≤ B := by
    dsimp only [B]
    exact_mod_cast (show 2 ≤ K * K by nlinarith only [hK])
  have hpow : 1 ≤ (1 + 16 * (s : ℝ)) ^ (32 * s) :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  calc (2 : ℝ) ^ s ≤ B ^ s := pow_le_pow_left₀ (by norm_num) hB s
    _ ≤ B ^ s * (1 + 16 * (s : ℝ)) ^ (32 * s) :=
          le_mul_of_one_le_right (by positivity) hpow
    _ ≤ 1 + B ^ s * (1 + 16 * (s : ℝ)) ^ (32 * s) := le_add_of_nonneg_left zero_le_one
    _ ≤ _ := Finset.single_le_sum
          (f := fun j : ℕ => 1 + B ^ j * (1 + 16 * (j : ℝ)) ^ (32 * j))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))

/-- **Theorem 2 (HHKL Capture Floor on `Ω_rk3(n, η)` & Multi-Field Unsigned Entropy Barrier).**
1. For every `n : ℕ` and `η ∈ [0, 1 / 2]`, `Ω_rk3(n, η)` contains an explicit coordinate cube inside
   `[-1, 1]^(12n + 15)` of product-Gaussian measure at least `(gaussianDensityFloor / 6) ^ (12n + 15)`.
2. For every `k : ℕ` with `128 ≤ (k + 3).sqrt` (`K = k + 3`, `D = 2 ^ K`) and every
   `|t| ≤ localCrossingWidth K`:
   - at any fixed `η ∈ [0, 1 / 2]`, the `(9 / 80, D / (32 * (K + 1)))` projective capture event
     inside `Ω_rk3(k + 1, η)` has Gaussian probability strictly exceeding `4 * (1 / 2) ^ D`;
   - whenever `η ∈ [0, 1]` satisfies `(38 * (k + 1) + 39) * η ^ 2 ≤ 1 / 4`, that same `Ω_rk3`
     capture probability strictly exceeds `1 / 2`.
3. Across any finite parameter set `J`, eigenstate weights `w : I → ℝ` (`0 ≤ w_i`, `∑ w_i = 1`),
   bounded slopes `|v l i| ≤ 1`, moment order `q`, gate budget `s`, threshold `τ ∈ (0, 1)`, and
   small-ball radius `ρ ∈ [0, 1]` with `|J| * ρ * |L| ≤ 1 - τ` (`2 ≤ K`), multiplying the
   `J`-dimensional Gaussian oscillatory moment by `atMostQuarterCircuitEntropyBound K s` retains
   the floor `2 ^ s * (2 * gaussianDensityFloor * ρ) ^ |J|`. -/
theorem rk3_hhkl_capture_and_unsigned_vdc_dichotomy :
    (∀ (n : ℕ) {η : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
      ∃ Q : Set (PrefixIndex n → ℝ), MeasurableSet Q ∧
        Q ⊆ bondRankThreeFieldEvent n η ∧
        (∀ x ∈ Q, ∀ i, |x i| ≤ 1) ∧
        (gaussianDensityFloor / 6) ^ (12 * n + 15) ≤
          (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real Q) ∧
    (∀ {k : ℕ}, 128 ≤ (k + 3).sqrt →
      let n := k + 1
      let K := k + 3
      let D := 2 ^ K
      let μ := Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1
      ∀ {t : ℝ}, |t| ≤ localCrossingWidth K →
        (∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
          4 * (1 / 2 : ℝ) ^ D <
            μ.real {x | x ∈ bondRankThreeFieldEvent n η ∧
              HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
                (unitaryEvolution (numberedGenerator n x) t)}) ∧
        (∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → ((38 * n + 39 : ℕ) : ℝ) * η ^ 2 ≤ 1 / 4 →
          1 / 2 <
            μ.real {x | x ∈ bondRankThreeFieldEvent n η ∧
              HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
                (unitaryEvolution (numberedGenerator n x) t)})) ∧
    (∀ {I J : Type*} [Fintype I] [Fintype J] {K : ℕ}, 2 ≤ K →
      ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      ∀ (v : J → I → ℝ), (∀ l i, |v l i| ≤ 1) →
      ∀ (q s : ℕ) {τ ρ L : ℝ}, 0 < τ → ρ ∈ Icc (0 : ℝ) 1 →
        (Fintype.card J : ℝ) * ρ * |L| ≤ 1 - τ →
        let μJ := Measure.pi fun _ : J => gaussianReal 0 1
        (2 : ℝ) ^ s * (2 * gaussianDensityFloor * ρ) ^ Fintype.card J ≤
          atMostQuarterCircuitEntropyBound K s *
            (∫ g : J → ℝ,
              ‖∑ i : I, (w i : ℂ) *
                Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I)‖ ^ (2 * q)
              ∂μJ) / τ ^ (2 * q)) := by
  refine ⟨fun n η hη0 hη => ⟨isoRk3Cube n, isoRk3Cube_props n hη0 hη⟩, ?_, ?_⟩
  · intro k hs n K D μ t ht
    haveI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
    have hK_ge : 16384 ≤ K := by
      have hsq := Nat.sqrt_le K
      have h128 : 128 * 128 ≤ K.sqrt * K.sqrt := Nat.mul_le_mul hs hs
      dsimp only [K] at hsq h128 ⊢
      omega
    have hbudget_le : nearHilbertContinuousCircuitBudget K / 2 ≤ D / (32 * (K + 1)) := by
      have h1 : nearHilbertContinuousCircuitBudget K / 2 ≤ nearHilbertContinuousCircuitBudget K :=
        Nat.div_le_self _ 2
      have h2 : nearHilbertContinuousCircuitBudget K ≤ D / (32 * (K + 1)) := by
        change 2 ^ K / (64 * (K + 1)) ≤ 2 ^ K / (32 * (K + 1))
        exact Nat.div_le_div_left (by omega) (by positivity)
      exact h1.trans h2
    have hcap_fit : ∀ x : PrefixIndex n → ℝ, (∀ i, |x i| ≤ 2 * (K : ℝ)) →
        HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
          (unitaryEvolution (numberedGenerator n x) t) := by
      intro x hcap
      have hR : 0 < 2 * (K : ℝ) := by dsimp only [K]; positivity
      have hprod : (2 * (K : ℝ)) * |t| ≤ travelProduct K := by
        dsimp only [travelProduct]
        exact mul_le_mul_of_nonneg_left ht hR.le
      have hd := capped_increment (n := n) x t hs hR hcap hprod
      obtain ⟨z, hz, C, hC, herr⟩ :=
        (hasProjectiveCircuitApproximation_iff_infDist
          (unitaryEvolution (numberedGenerator n x) t)
          (nearHilbertContinuousCircuitBudget K / 2) (1 / 100 : ℝ)).mpr hd
      exact ⟨z, hz, C, hC.trans hbudget_le, herr.trans (by norm_num)⟩
    refine ⟨?_, ?_⟩
    · intro η hη0 hη
      obtain ⟨_hmeas, hsub_rk3, hsub_box, hmass⟩ := isoRk3Cube_props n hη0 hη
      have h1_le_2K : (1 : ℝ) ≤ 2 * (K : ℝ) := by
        have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
        linarith only [hk1]
      have hsub_ev : isoRk3Cube n ⊆ {x | x ∈ bondRankThreeFieldEvent n η ∧
          HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
            (unitaryEvolution (numberedGenerator n x) t)} := fun x hx =>
        ⟨hsub_rk3 hx, hcap_fit x fun i => (hsub_box x hx i).trans h1_le_2K⟩
      have hmn : 12 * n + 15 = 12 * K - 9 := by dsimp only [n, K]; omega
      rw [hmn] at hmass
      exact (four_mul_half_pow_two_pow_lt_iso_floor (by omega : 10 ≤ K)).trans_le
        (hmass.trans (measureReal_mono hsub_ev))
    · intro η hη0 hη1 hη_prob
      let B1 : Set (PrefixIndex n → ℝ) := (bondRankThreeFieldEvent n η)ᶜ
      let B2 : Set (PrefixIndex n → ℝ) := ⋃ i : PrefixIndex n, {x | 2 * (K : ℝ) ≤ |x i|}
      have hB1 : μ.real B1 ≤ 1 / 4 :=
        ((bondRankThreeFieldEvent_compl_prob_le n hη0).2 hη1).trans hη_prob
      have hcoord (i : PrefixIndex n) :
          μ.real {x : PrefixIndex n → ℝ | 2 * (K : ℝ) ≤ |x i|} ≤
            2 * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2) := by
        have hmp := measurePreserving_eval (fun _ : PrefixIndex n => gaussianReal 0 1) i
        exact measureReal_abs_ge_le_of_standardGaussian hmp.measurable.aemeasurable
          hmp.map_eq (by positivity)
      have hB2_le : μ.real B2 ≤
          (Fintype.card (PrefixIndex n) : ℝ) * (2 * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2)) := by
        refine (measureReal_iUnion_fintype_le _).trans ?_
        refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hB2_lt : μ.real B2 < 1 / 4 := by
        rw [card_prefixIndex_eq] at hB2_le
        have hcard_le : ((12 * n + 15 : ℕ) : ℝ) ≤ 12 * (K : ℝ) := by
          exact_mod_cast (show 12 * n + 15 ≤ 12 * K by dsimp only [n, K]; omega)
        have hexp_gt : 96 * (K : ℝ) < Real.exp (2 * (K : ℝ) ^ 2) := by
          have hlin := Real.add_one_le_exp (2 * (K : ℝ) ^ 2)
          have hk16 : (16384 : ℝ) ≤ K := by exact_mod_cast hK_ge
          nlinarith only [hlin, hk16]
        have hexp_lt : Real.exp (-(2 * (K : ℝ)) ^ 2 / 2) < 1 / (96 * (K : ℝ)) := by
          rw [show -(2 * (K : ℝ)) ^ 2 / 2 = -(2 * (K : ℝ) ^ 2) by ring, Real.exp_neg, one_div]
          exact inv_strictAnti₀ (by positivity) hexp_gt
        have hprod_lt : ((12 * n + 15 : ℕ) : ℝ) * (2 * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2)) <
            1 / 4 := by
          have hc_pos : 0 < ((12 * n + 15 : ℕ) : ℝ) := by positivity
          calc ((12 * n + 15 : ℕ) : ℝ) * (2 * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2))
              < ((12 * n + 15 : ℕ) : ℝ) * (2 * (1 / (96 * (K : ℝ)))) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_lt two_pos) hc_pos
            _ ≤ (12 * (K : ℝ)) * (2 * (1 / (96 * (K : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = 1 / 4 := by
                have hK0 : (K : ℝ) ≠ 0 := by positivity
                field_simp [hK0]; ring
        exact hB2_le.trans_lt hprod_lt
      let G : Set (PrefixIndex n → ℝ) := {x | x ∈ bondRankThreeFieldEvent n η ∧
        HasProjectiveCircuitApproximation K (9 / 80) (D / (32 * (K + 1)))
          (unitaryEvolution (numberedGenerator n x) t)}
      have huniv_sub : (univ : Set (PrefixIndex n → ℝ)) ⊆ G ∪ (B1 ∪ B2) := by
        intro x _
        by_cases hx1 : x ∈ bondRankThreeFieldEvent n η
        · by_cases hx2 : ∀ i, |x i| ≤ 2 * (K : ℝ)
          · exact Or.inl ⟨hx1, hcap_fit x hx2⟩
          · push Not at hx2
            obtain ⟨i, hi⟩ := hx2
            exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, hi.le⟩))
        · exact Or.inr (Or.inl hx1)
      have h1_le : 1 ≤ μ.real G + (μ.real B1 + μ.real B2) := by
        have hu : (1 : ℝ) = μ.real univ := probReal_univ.symm
        rw [hu]
        exact (measureReal_mono huniv_sub).trans
          ((measureReal_union_le G (B1 ∪ B2)).trans
            (add_le_add_right (measureReal_union_le B1 B2) (μ.real G)))
      linarith only [h1_le, hB1, hB2_lt]
  · intro I J _ _ K hK w hw hsum v hv q s τ ρ L hτ hρ hbox μJ
    haveI : IsProbabilityMeasure μJ := by dsimp only [μJ]; infer_instance
    let C : Set (J → ℝ) := univ.pi fun _ => Icc (-ρ) ρ
    have hC_meas : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hc_nn : 0 ≤ 2 * gaussianDensityFloor * ρ :=
      mul_nonneg (mul_nonneg two_pos.le gaussianDensityFloor_pos.le) hρ.1
    have hC_mass : (2 * gaussianDensityFloor * ρ) ^ Fintype.card J ≤ μJ.real C := by
      have h1d : ENNReal.ofReal (2 * gaussianDensityFloor * ρ) ≤
          gaussianReal 0 1 (Icc (-ρ) ρ) := by
        simpa only [show 2 * gaussianDensityFloor * ρ = gaussianDensityFloor * (2 * ρ) by ring]
          using gaussianReal_Icc_lower hρ.2
      have hprod : ENNReal.ofReal ((2 * gaussianDensityFloor * ρ) ^ Fintype.card J) ≤ μJ C := by
        dsimp only [μJ, C]
        rw [Measure.pi_pi]
        refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' fun _ _ => h1d)
        rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow hc_nn]
      have hr := ENNReal.toReal_mono (measure_ne_top μJ C) hprod
      rwa [ENNReal.toReal_ofReal (pow_nonneg hc_nn _)] at hr
    let F : (J → ℝ) → ℝ := fun g =>
      ‖∑ i : I, (w i : ℂ) *
        Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I)‖ ^ (2 * q)
    have hF_cont : Continuous F := by fun_prop
    have hF_int : Integrable F μJ := by
      refine Integrable.mono' (integrable_const ((∑ i : I, w i) ^ (2 * q)))
        hF_cont.aestronglyMeasurable ?_
      filter_upwards with g
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (2 * q)
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hw i)]
    have hF_floor : ∀ g ∈ C, τ ^ (2 * q) ≤ F g := by
      intro g hg
      have hg_abs (l : J) : |g l| ≤ ρ := abs_le.mpr (hg l (mem_univ l))
      have hphase_i (i : I) :
          ‖Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 1 - τ := by
        have hexp := norm_exp_ofReal_mul_I_sub_le ((∑ l : J, g l * v l i) * L) 0
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero] at hexp
        have hsum_le : |∑ l : J, g l * v l i| ≤ (Fintype.card J : ℝ) * ρ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hl (l : J) : |g l * v l i| ≤ ρ := by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hv l i)).trans (hg_abs l)
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) fun l _ => hl l
        rw [abs_mul] at hexp
        exact hexp.trans ((mul_le_mul_of_nonneg_right hsum_le (abs_nonneg L)).trans hbox)
      have hsum_c : (∑ i : I, (w i : ℂ)) = 1 := by exact_mod_cast hsum
      let S : ℂ := ∑ i : I, (w i : ℂ) *
        Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I)
      have hdist : ‖S - 1‖ ≤ 1 - τ := by
        rw [← hsum_c, show S - ∑ i : I, (w i : ℂ) =
          ∑ i : I, (w i : ℂ) *
            (Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I) - 1) by
          simp only [S, mul_sub, mul_one, Finset.sum_sub_distrib]]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : I, ‖(w i : ℂ) *
              (Complex.exp ((((∑ l : J, g l * v l i) * L : ℝ) : ℂ) * Complex.I) - 1)‖
            ≤ ∑ i : I, w i * (1 - τ) := Finset.sum_le_sum fun i _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
              exact mul_le_mul_of_nonneg_left (hphase_i i) (hw i)
          _ = 1 - τ := by rw [← Finset.sum_mul, hsum, one_mul]
      have ht := norm_sub_norm_le (1 : ℂ) S
      rw [norm_one, norm_sub_rev] at ht
      have hS_ge : τ ≤ ‖S‖ := by linarith only [hdist, ht]
      exact pow_le_pow_left₀ hτ.le hS_ge (2 * q)
    have hint_ge : τ ^ (2 * q) * μJ.real C ≤ ∫ g, F g ∂μJ := by
      calc τ ^ (2 * q) * μJ.real C
          = ∫ _ in C, τ ^ (2 * q) ∂μJ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ g in C, F g ∂μJ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μJ C))
              hF_int.integrableOn hC_meas hF_floor
        _ ≤ ∫ g, F g ∂μJ :=
            setIntegral_le_integral hF_int
              (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    have hdiv : (2 * gaussianDensityFloor * ρ) ^ Fintype.card J ≤
        (∫ g, F g ∂μJ) / τ ^ (2 * q) :=
      (le_div_iff₀ (pow_pos hτ (2 * q))).mpr
        ((mul_comm _ (τ ^ (2 * q))).trans_le
          ((mul_le_mul_of_nonneg_left hC_mass (pow_nonneg hτ.le _)).trans hint_ge))
    rw [mul_div_assoc]
    exact mul_le_mul (circuit_entropy_lower_general K s hK) hdiv (pow_nonneg hc_nn _)
      (le_trans (by positivity) (circuit_entropy_lower_general K s hK))

/-! ## Section 3: Explicit `Nat.find`-Free Nonstationary-Phase & Torus-Fourier Capture Law -/

private theorem norm_integral_cexp_nonstationary_phase_le_aux {a b T φ m : ℝ}
    (hab : a ≤ b) (hT : 0 < T) (hm : 0 < m)
    {g g' ξ ξ' ξ'' : ℝ → ℝ}
    (hg : ∀ y ∈ Icc a b, HasDerivAt g (g' y) y)
    (hgc : ContinuousOn g (Icc a b)) (hg'c : ContinuousOn g' (Icc a b))
    (hξ : ∀ y ∈ Icc a b, HasDerivAt ξ (ξ' y) y) (hξ'c : ContinuousOn ξ' (Icc a b))
    (hξ'd : ∀ y ∈ Icc a b, HasDerivAt ξ' (ξ'' y) y) (hξ''c : ContinuousOn ξ'' (Icc a b))
    (hlow : ∀ y ∈ Icc a b, m ≤ |ξ' y|) :
    ‖∫ y in a..b, (g y : ℂ) * Complex.exp (((T * ξ y + φ : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt 2 * ((|g a| / m + |g b| / m +
        ∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ))) / T) := by
  have hξc : ContinuousOn ξ (Icc a b) := fun y hy => (hξ y hy).continuousAt.continuousWithinAt
  let f : ℝ → ℂ := fun y => (g y : ℂ) * Complex.exp (((T * ξ y + φ : ℝ) : ℂ) * Complex.I)
  have hfc : ContinuousOn f (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hgc).mul
      (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          ((hξc.const_smul T).add continuousOn_const)).mul continuousOn_const))
  have hf_int : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  let B : ℝ := (|g a| / m + |g b| / m +
    ∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ))) / T
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    refine div_nonneg (add_nonneg (by positivity) ?_) hT.le
    exact intervalIntegral.integral_nonneg hab fun y _ => by positivity
  have hre_eq : (∫ y in a..b, f y).re = ∫ y in a..b, g y * Real.cos (T * ξ y + φ) := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm hf_int
    simp only [Complex.reCLM_apply] at hre
    rw [← hre]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [f]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  have him_eq : (∫ y in a..b, f y).im =
      ∫ y in a..b, g y * Real.cos (T * ξ y + (φ - Real.pi / 2)) := by
    have him := Complex.imCLM.intervalIntegral_comp_comm hf_int
    simp only [Complex.imCLM_apply] at him
    rw [← him]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hcos : Real.cos (T * ξ y + (φ - Real.pi / 2)) = Real.sin (T * ξ y + φ) := by
      rw [show T * ξ y + (φ - Real.pi / 2) = (T * ξ y + φ) - Real.pi / 2 by ring,
        Real.cos_sub_pi_div_two]
    dsimp only [f]
    rw [hcos, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]
    ring
  have hre_le : |(∫ y in a..b, f y).re| ≤ B := by
    rw [hre_eq]
    exact abs_integral_mul_cos_phase_le_on hab hT hm hg hgc hg'c hξ hξ'c hξ'd hξ''c hlow
  have him_le : |(∫ y in a..b, f y).im| ≤ B := by
    rw [him_eq]
    exact abs_integral_mul_cos_phase_le_on hab hT hm hg hgc hg'c hξ hξ'c hξ'd hξ''c hlow
  let Z := ∫ y in a..b, f y
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : Z.re * Z.re + Z.im * Z.im ≤ (Real.sqrt 2 * B) ^ 2 := by
    have h1 : Z.re * Z.re ≤ B ^ 2 := by
      rw [← sq]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB_nn])
    have h2 : Z.im * Z.im ≤ B ^ 2 := by
      rw [← sq]
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg hB_nn])
    have hsqrt2 : (Real.sqrt 2 * B) ^ 2 = 2 * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [h1, h2, hsqrt2]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private theorem hasDerivAt_gaussianPDFReal_std (y : ℝ) :
    HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
      (-y * ProbabilityTheory.gaussianPDFReal 0 1 y) y := by
  have hfun : ProbabilityTheory.gaussianPDFReal 0 1 =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    funext x
    unfold ProbabilityTheory.gaussianPDFReal
    norm_num
  rw [hfun]
  have hq : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-y) y := by
    have hp := ((hasDerivAt_pow 2 y).neg).div_const (2 : ℝ)
    refine hp.congr_deriv ?_
    ring
  refine (hq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
  ring

private theorem gaussianPDFReal_std_le_zero (y : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 y ≤ ProbabilityTheory.gaussianPDFReal 0 1 0 := by
  have hval (x : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    unfold ProbabilityTheory.gaussianPDFReal
    norm_num
  rw [hval y, hval 0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg y])

private theorem gaussianPDFReal_variation_le {a b : ℝ} (hab : a ≤ b) :
    let g := ProbabilityTheory.gaussianPDFReal 0 1
    |g a| + |g b| + ∫ y in a..b, |-y * g y| ≤ 2 * g 0 := by
  intro g
  have hnn (y : ℝ) : 0 ≤ g y := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
  have hcont_g : Continuous g := by
    have hfun : g = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; dsimp only [g]; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hfun]; fun_prop
  have hcont_abs : Continuous fun y : ℝ => |-y * g y| := by fun_prop
  rw [abs_of_nonneg (hnn a), abs_of_nonneg (hnn b)]
  have hnonneg_int {u v : ℝ} (huv : u ≤ v) (hu : 0 ≤ u) :
      (∫ y in u..v, |-y * g y|) = g u - g v := by
    have hcongr : EqOn (fun y => |-y * g y|) (fun y => -(-y * g y)) (uIcc u v) := by
      intro y hy
      rw [uIcc_of_le huv] at hy
      dsimp only
      rw [abs_mul, abs_neg, abs_of_nonneg (hu.trans hy.1), abs_of_nonneg (hnn y)]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -g y) (f' := fun y => -(-y * g y))
      (fun y _ => (hasDerivAt_gaussianPDFReal_std y).neg)
      (((continuous_id.neg.mul hcont_g).neg).intervalIntegrable u v)
    linarith only [hftc]
  have hnonpos_int {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
      (∫ y in u..v, |-y * g y|) = g v - g u := by
    have hcongr : EqOn (fun y => |-y * g y|) (fun y => -y * g y) (uIcc u v) := by
      intro y hy
      rw [uIcc_of_le huv] at hy
      dsimp only
      rw [abs_mul, abs_neg, abs_of_nonpos (hy.2.trans hv), abs_of_nonneg (hnn y)]
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (f' := fun y => -y * g y)
      (fun y _ => hasDerivAt_gaussianPDFReal_std y)
      ((continuous_id.neg.mul hcont_g).intervalIntegrable u v)
  by_cases ha0 : 0 ≤ a
  · rw [hnonneg_int hab ha0]
    linarith only [gaussianPDFReal_std_le_zero a]
  · by_cases hb0 : b ≤ 0
    · rw [hnonpos_int hab hb0]
      linarith only [gaussianPDFReal_std_le_zero b]
    · push Not at ha0 hb0
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable a 0) (hcont_abs.intervalIntegrable 0 b)]
      rw [hnonpos_int ha0.le le_rfl, hnonneg_int hb0.le le_rfl]
      ring_nf
      exact le_rfl

private theorem gaussianPDFReal_intervalIntegral_eq_real {a b : ℝ} (hab : a ≤ b) :
    (∫ y in a..b, ProbabilityTheory.gaussianPDFReal 0 1 y) =
      (gaussianReal 0 1).real (Icc a b) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    Measure.real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Icc]
  have hcont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    have hfun : ProbabilityTheory.gaussianPDFReal 0 1 =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hfun]; fun_prop
  have hint : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Icc a b) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  rw [show (ProbabilityTheory.gaussianPDF 0 1 : ℝ → ℝ≥0∞) =
      fun x => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
    ENNReal.toReal_ofReal
      (integral_nonneg fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)]

private theorem norm_gaussianPDF_nonstationary_phase_le_aux {a b T φ m κ : ℝ}
    (hab : a ≤ b) (hT : 0 < T) (hm : 0 < m) (hκ : 0 ≤ κ)
    {ξ ξ' ξ'' : ℝ → ℝ}
    (hξ : ∀ y ∈ Icc a b, HasDerivAt ξ (ξ' y) y) (hξ'c : ContinuousOn ξ' (Icc a b))
    (hξ'd : ∀ y ∈ Icc a b, HasDerivAt ξ' (ξ'' y) y) (hξ''c : ContinuousOn ξ'' (Icc a b))
    (hlow : ∀ y ∈ Icc a b, m ≤ |ξ' y|)
    (hcurv : ∀ y ∈ Icc a b, |ξ'' y| ≤ κ) :
    ‖∫ y in a..b, (ProbabilityTheory.gaussianPDFReal 0 1 y : ℂ) *
        Complex.exp (((T * ξ y + φ : ℝ) : ℂ) * Complex.I)‖ ≤
      (2 + Real.sqrt 2 * κ / m) / (T * m) := by
  let g := ProbabilityTheory.gaussianPDFReal 0 1
  let g' : ℝ → ℝ := fun y => -y * g y
  have hgc : Continuous g := by
    have hfun : g = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; dsimp only [g]; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hfun]; fun_prop
  have hg'c : Continuous g' := (continuous_id.neg).mul hgc
  have hbase := norm_integral_cexp_nonstationary_phase_le_aux (φ := φ) hab hT hm
    (fun y _ => hasDerivAt_gaussianPDFReal_std y) hgc.continuousOn hg'c.continuousOn
    hξ hξ'c hξ'd hξ''c hlow
  refine hbase.trans ?_
  have hint_split : (∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ))) ≤
      (∫ y in a..b, |g' y|) / m + κ * (∫ y in a..b, g y) / m ^ (2 : ℕ) := by
    have hpt : ∀ y ∈ Icc a b,
        |g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ) ≤
          |g' y| / m + κ * g y / m ^ (2 : ℕ) := by
      intro y hy
      have hgnn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
      rw [abs_of_nonneg hgnn, mul_comm (g y) |ξ'' y|]
      gcongr
      exact hcurv y hy
    have h_lhs_int : IntervalIntegrable
        (fun y => |g' y| / m + |g y| * |ξ'' y| / m ^ 2) volume a b :=
      (((hg'c.continuousOn.abs.div_const m).add
        ((hgc.continuousOn.abs.mul hξ''c.abs).div_const (m ^ 2))).intervalIntegrable_of_Icc hab)
    have h_rhs_int : IntervalIntegrable
        (fun y => |g' y| / m + κ * g y / m ^ 2) volume a b :=
      (((hg'c.abs.div_const m).add ((hgc.const_mul κ).div_const (m ^ 2))).intervalIntegrable a b)
    have hmono := intervalIntegral.integral_mono_on hab h_lhs_int h_rhs_int hpt
    rw [intervalIntegral.integral_add (hg'c.abs.div_const m |>.intervalIntegrable a b)
      ((hgc.const_mul κ).div_const (m ^ 2) |>.intervalIntegrable a b),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  have hvar := gaussianPDFReal_variation_le hab
  have hint_g : (∫ y in a..b, g y) ≤ 1 :=
    (gaussianPDFReal_intervalIntegral_eq_real hab).trans_le
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hg0_bound : Real.sqrt 2 * (2 * g 0) ≤ 2 := by
    have hg0_eq : g 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
      dsimp only [g]; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hg0_eq]
    have hle_sqrt : Real.sqrt 2 ≤ Real.sqrt (2 * Real.pi) :=
      Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
    have hmul_le : Real.sqrt 2 * (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by simpa using hle_sqrt)
    linarith only [hmul_le]
  have hnum_le : |g a| / m + |g b| / m +
      (∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ))) ≤
      (2 * g 0 + κ / m) / m := by
    have h1 : (|g a| + |g b| + ∫ y in a..b, |g' y|) / m ≤ (2 * g 0) / m :=
      div_le_div_of_nonneg_right hvar hm.le
    have h2 : κ * (∫ y in a..b, g y) / m ^ (2 : ℕ) ≤ (κ / m) / m := by
      rw [div_div, ← sq]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg m)
      exact mul_le_of_le_one_right hκ hint_g
    calc |g a| / m + |g b| / m + (∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ)))
        ≤ |g a| / m + |g b| / m + ((∫ y in a..b, |g' y|) / m + κ * (∫ y in a..b, g y) / m ^ 2) :=
          add_le_add le_rfl hint_split
      _ = (|g a| + |g b| + ∫ y in a..b, |g' y|) / m + κ * (∫ y in a..b, g y) / m ^ 2 := by ring
      _ ≤ (2 * g 0) / m + (κ / m) / m := add_le_add h1 h2
      _ = (2 * g 0 + κ / m) / m := by ring
  calc Real.sqrt 2 * ((|g a| / m + |g b| / m +
        ∫ y in a..b, (|g' y| / m + |g y| * |ξ'' y| / m ^ (2 : ℕ))) / T)
      ≤ Real.sqrt 2 * (((2 * g 0 + κ / m) / m) / T) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le hT.le) (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * (2 * g 0) + Real.sqrt 2 * κ / m) / (T * m) := by
        field_simp [hm.ne', hT.ne']
    _ ≤ (2 + Real.sqrt 2 * κ / m) / (T * m) :=
        div_le_div_of_nonneg_right (add_le_add hg0_bound le_rfl) (mul_pos hT hm).le

private theorem norm_physicalPacket_sub_torus_eq_aux {I : Type} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} {E : I → ℝ} {e : I → I → ℂ}
    (he : IsOrthoEigenBasis H e E) (hi : Function.Injective E) (r : I)
    (u v : UnitAddTorus {j // j ≠ r}) :
    ‖physicalPacket H E r u - physicalPacket H E r v‖ =
      ‖fun j : {j : I // j ≠ r} => (fourier 1 (u j) : ℂ) - (fourier 1 (v j) : ℂ)‖ := by
  let U : Matrix I I ℂ := fun x j => e j x
  have hstarU_U : star U * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, finiteComplexInner] using he.orth j k
  have hU_unit : U ∈ unitary (Matrix I I ℂ) := ⟨hstarU_U, mul_eq_one_comm.mp hstarU_U⟩
  let d : I → ℂ := fun j => phaseWeight r u j - phaseWeight r v j
  have hdiag_eq : (physicalPacket H E r u - physicalPacket H E r v) * U = U * Matrix.diagonal d := by
    ext x j
    have hcol : ((physicalPacket H E r u - physicalPacket H E r v) * U) x j =
        ((physicalPacket H E r u - physicalPacket H E r v) *ᵥ e j) x := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U]
    rw [hcol, Matrix.sub_mulVec, packet_on_eigenline he hi r u j,
      packet_on_eigenline he hi r v j, ← sub_smul]
    simp [Matrix.mul_diagonal, U, d, mul_comm]
  have hnorm_eq : ‖physicalPacket H E r u - physicalPacket H E r v‖ = ‖d‖ := by
    calc ‖physicalPacket H E r u - physicalPacket H E r v‖
        = ‖(physicalPacket H E r u - physicalPacket H E r v) * U‖ :=
          (CStarRing.norm_mul_mem_unitary _ hU_unit).symm
      _ = ‖U * Matrix.diagonal d‖ := by rw [hdiag_eq]
      _ = ‖(Matrix.diagonal d : Matrix I I ℂ)‖ := CStarRing.norm_mem_unitary_mul _ hU_unit
      _ = ‖d‖ := Matrix.l2_opNorm_diagonal d
  rw [hnorm_eq]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    by_cases hj : j = r
    · subst hj
      simp [d, phaseWeight, relativeUnitPhasePacket]
    · have hd_j : d j = (fourier 1 (u ⟨j, hj⟩) : ℂ) - (fourier 1 (v ⟨j, hj⟩) : ℂ) := by
        simp [d, phaseWeight, relativeUnitPhasePacket, hj]
      rw [hd_j]
      exact norm_le_pi_norm
        (fun q : {q : I // q ≠ r} => (fourier 1 (u q) : ℂ) - (fourier 1 (v q) : ℂ)) ⟨j, hj⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg d)).mpr fun q => ?_
    have hd_q : (fourier 1 (u q) : ℂ) - (fourier 1 (v q) : ℂ) = d q.val := by
      simp [d, phaseWeight, relativeUnitPhasePacket, q.property]
    rw [hd_q]
    exact norm_le_pi_norm d q.val

/-- **Theorem 3 (`Nat.find`-Free Quantitative Nonstationary-Phase & Torus-Fourier Capture Law).**
1. **Explicit Gaussian Nonstationary-Phase Bound:** On any interval `[a, b]` where a `C²` phase
   `ξ` satisfies `m ≤ |ξ'(y)|` (`m > 0`) and `|ξ''(y)| ≤ κ` (`κ ≥ 0`), for all `T > 0` and `φ ∈ ℝ`,
   `‖∫_{a..b} gaussianPDFReal 0 1 y * exp(i * (T * ξ y + φ)) dy‖ ≤ (2 + √2 * κ / m) / (T * m)`.
2. **Exact Dimension-Free Torus Isometry:** For any simple Hermitian matrix `H` with orthonormal
   eigenbasis `e`, `‖physicalPacket H E r u - physicalPacket H E r v‖` equals the `ℓ^∞` character
   distance `‖fun j : {j // j ≠ r} => fourier 1 (u j) - fourier 1 (v j)‖` with no `2 ^ K` loss.
3. **Closed-Form `Nat.find`-Free Capture & Grid Threshold:** Given `M_frz` Kato-frozen subintervals
   `[a_j, b_j]` with midpoint packet error `< 1 / 80`, trigonometric majorants
   `1_{packetCapture} u ≤ c_{j,0} + ∑_{ν ∈ Λ_j} Re(d_{j,ν} mFourier ν u)`, and character detuning
   bounds `m ≤ |ξ'_{j,ν}|`, `|ξ''_{j,ν}| ≤ κ`, for every `o ≥ 0`, `ε_osc > 0`, and explicit delay
   `T ≥ max 1 (((∑_j ∑_{ν ∈ Λ_j} ‖d_{j,ν}‖) * (2 + √2 * κ / m)) / (m * ε_osc))`,
   the `(9 / 80, s)` capture probability on `⋃_j [a_j, b_j]` is at most
   `∑_j c_{j,0} * (gaussianReal 0 1).real [a_j, b_j] + ε_osc`, and at most `4 * (1 / 2) ^ (2 ^ K)`
   across all `2 ^ (2 ^ K) + 1` grid shifts `o + T + i` when the zero-mode and oscillation budgets
   are bounded by `(3 / 2) * (1 / 4) ^ (2 ^ K)` and `(1 / 2) * (1 / 4) ^ (2 ^ K)`. -/
theorem quantitative_natFindFree_nonstationary_capture_bound :
    (∀ {a b T φ m κ : ℝ}, a ≤ b → 0 < T → 0 < m → 0 ≤ κ →
      ∀ {ξ ξ' ξ'' : ℝ → ℝ},
        (∀ y ∈ Icc a b, HasDerivAt ξ (ξ' y) y) → ContinuousOn ξ' (Icc a b) →
        (∀ y ∈ Icc a b, HasDerivAt ξ' (ξ'' y) y) → ContinuousOn ξ'' (Icc a b) →
        (∀ y ∈ Icc a b, m ≤ |ξ' y|) → (∀ y ∈ Icc a b, |ξ'' y| ≤ κ) →
        ‖∫ y in a..b, (ProbabilityTheory.gaussianPDFReal 0 1 y : ℂ) *
            Complex.exp (((T * ξ y + φ : ℝ) : ℂ) * Complex.I)‖ ≤
          (2 + Real.sqrt 2 * κ / m) / (T * m)) ∧
    (∀ {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {E : I → ℝ} {e : I → I → ℂ},
      IsOrthoEigenBasis H e E → Function.Injective E → ∀ (r : I)
        (u v : UnitAddTorus {j // j ≠ r}),
        ‖physicalPacket H E r u - physicalPacket H E r v‖ =
          ‖fun j : {j : I // j ≠ r} => (fourier 1 (u j) : ℂ) - (fourier 1 (v j) : ℂ)‖) ∧
    (∀ {K s M_frz : ℕ} (H : ℝ → Reg K) (E : ℝ → (Fin K → Bool) → ℝ)
      (e_basis : ℝ → (Fin K → Bool) → (Fin K → Bool) → ℂ) (r : Fin K → Bool)
      (a b c : Fin M_frz → ℝ)
      (Λ : Fin M_frz → Finset ({i : Fin K → Bool // i ≠ r} → ℤ))
      (c0 : Fin M_frz → ℝ) (d_coef : Fin M_frz → ({i : Fin K → Bool // i ≠ r} → ℤ) → ℂ)
      (ξ' ξ'' : Fin M_frz → ({i : Fin K → Bool // i ≠ r} → ℤ) → ℝ → ℝ)
      {m κ : ℝ},
      0 < m → 0 ≤ κ →
      (∀ j, a j ≤ b j ∧ 0 ≤ c0 j) →
      (∀ j, ∀ y ∈ Icc (a j) (b j),
        IsOrthoEigenBasis (H y) (e_basis y) (E y) ∧ Function.Injective (E y) ∧
        ∀ u, ‖physicalPacket (H y) (E y) r u - physicalPacket (H (c j)) (E (c j)) r u‖ < 1 / 80) →
      (∀ j, ∀ u : UnitAddTorus {i : Fin K → Bool // i ≠ r},
        (packetCapture (H (c j)) (E (c j)) r s (1 / 8)).indicator (fun _ => (1 : ℝ)) u ≤
          c0 j + ∑ ν ∈ Λ j, (d_coef j ν * UnitAddTorus.mFourier ν u).re) →
      (∀ j, ∀ ν ∈ Λ j,
        let ξ := fun y => finiteTorusCharacterDetuning ν (projectiveFrequency (fun i => -E y i) r)
        (∀ y ∈ Icc (a j) (b j), HasDerivAt ξ (ξ' j ν y) y) ∧
        ContinuousOn (ξ' j ν) (Icc (a j) (b j)) ∧
        (∀ y ∈ Icc (a j) (b j), HasDerivAt (ξ' j ν) (ξ'' j ν y) y) ∧
        ContinuousOn (ξ'' j ν) (Icc (a j) (b j)) ∧
        (∀ y ∈ Icc (a j) (b j), m ≤ |ξ' j ν y|) ∧
        (∀ y ∈ Icc (a j) (b j), |ξ'' j ν y| ≤ κ)) →
      ∀ {o ε_osc T : ℝ}, 0 ≤ o → 0 < ε_osc →
        max 1 (((∑ j : Fin M_frz, ∑ ν ∈ Λ j, ‖d_coef j ν‖) * (2 + Real.sqrt 2 * κ / m)) /
          (m * ε_osc)) ≤ T →
        let U_loc : Set ℝ := ⋃ j : Fin M_frz, Icc (a j) (b j)
        (gaussianReal 0 1).real
          {y ∈ U_loc | HasProjectiveCircuitApproximation K (9 / 80) s
            (unitaryEvolution (H y) (o + T))} ≤
          (∑ j : Fin M_frz, c0 j * (gaussianReal 0 1).real (Icc (a j) (b j))) + ε_osc ∧
        ((∑ j : Fin M_frz, c0 j * (gaussianReal 0 1).real (Icc (a j) (b j))) ≤
            (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ K : ℕ) →
          ε_osc ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (2 ^ K : ℕ) →
          (gaussianReal 0 1).real
            {y ∈ U_loc | ∃ i : Fin (2 ^ (2 ^ K) + 1),
              HasProjectiveCircuitApproximation K (9 / 80) s
                (unitaryEvolution (H y) (o + T + (i.val : ℝ)))} ≤
            4 * (1 / 2 : ℝ) ^ (2 ^ K : ℕ))) := by
  refine ⟨fun hab hT hm hκ _ _ _ h1 h2 h3 h4 h5 h6 =>
    norm_gaussianPDF_nonstationary_phase_le_aux hab hT hm hκ h1 h2 h3 h4 h5 h6,
    fun he hi r u v => norm_physicalPacket_sub_torus_eq_aux he hi r u v, ?_⟩
  intro K s M_frz H E e_basis r a b c Λ c0 d_coef ξ' ξ'' m κ hm hκ habc hfrz hmaj hdetun
    o ε_osc T ho hε hT_ge U_loc
  have hT_one : 1 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_one
  have hT_eff : ((∑ j : Fin M_frz, ∑ ν ∈ Λ j, ‖d_coef j ν‖) * (2 + Real.sqrt 2 * κ / m)) /
      (m * ε_osc) ≤ T := (le_max_right _ _).trans hT_ge
  let g := ProbabilityTheory.gaussianPDFReal 0 1
  have hgc : Continuous g := by
    have hfun : g = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      funext x; dsimp only [g]; unfold ProbabilityTheory.gaussianPDFReal; norm_num
    rw [hfun]; fun_prop
  have hsingle : ∀ {t_obs : ℝ}, T ≤ t_obs →
      (gaussianReal 0 1).real
        {y ∈ U_loc | HasProjectiveCircuitApproximation K (9 / 80) s
          (unitaryEvolution (H y) t_obs)} ≤
        (∑ j : Fin M_frz, c0 j * (gaussianReal 0 1).real (Icc (a j) (b j))) + ε_osc := by
    intro t_obs ht_obs
    have ht_pos : 0 < t_obs := hT_pos.trans_le ht_obs
    let ξ (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (y : ℝ) :=
      finiteTorusCharacterDetuning ν (projectiveFrequency (fun i => -E y i) r)
    let Ψ (j : Fin M_frz) (y : ℝ) : ℝ := c0 j + ∑ ν ∈ Λ j,
      (d_coef j ν * Complex.exp (((t_obs * ξ ν y : ℝ) : ℂ) * Complex.I)).re
    have hΨ_eq_torus (j : Fin M_frz) (y : ℝ) :
        Ψ j y = c0 j + ∑ ν ∈ Λ j,
          (d_coef j ν * UnitAddTorus.mFourier ν
            (finiteClockPhasePoint (projectiveFrequency (fun i => -E y i) r) t_obs)).re := by
      dsimp only [Ψ]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mFourier_finiteClockPhasePoint]
    have hΨ_nn (j : Fin M_frz) (y : ℝ) : 0 ≤ Ψ j y := by
      rw [hΨ_eq_torus]
      exact le_trans (indicator_nonneg (fun _ _ => zero_le_one) _)
        (hmaj j (finiteClockPhasePoint (projectiveFrequency (fun i => -E y i) r) t_obs))
    let Bset (j : Fin M_frz) : Set ℝ := Icc (a j) (b j) ∩ {y | 1 ≤ Ψ j y}
    have hsub_union : {y ∈ U_loc | HasProjectiveCircuitApproximation K (9 / 80) s
        (unitaryEvolution (H y) t_obs)} ⊆ ⋃ j : Fin M_frz, Bset j := by
      rintro y ⟨hyU, hyfit⟩
      obtain ⟨j, hyj⟩ := mem_iUnion.mp hyU
      refine mem_iUnion.mpr ⟨j, hyj, ?_⟩
      obtain ⟨he_y, hi_y, hfr_y⟩ := hfrz j y hyj
      let u_y := finiteClockPhasePoint (projectiveFrequency (fun i => -E y i) r) t_obs
      let anc := anchorPhase (E y) r t_obs
      have hanc_norm : ‖anc‖ = 1 := by simp [anc, anchorPhase, Complex.norm_exp]
      have hanc_ne : anc ≠ 0 := fun h => by simp [h] at hanc_norm
      rw [evolution_eq_physicalPacket he_y hi_y r t_obs] at hyfit
      have hraw := move_phase (a := anc⁻¹) (by rw [norm_inv, hanc_norm, inv_one]) hyfit
      change HasProjectiveCircuitApproximation K (9 / 80) s
        (anc⁻¹ • anc • physicalPacket (H y) (E y) r u_y) at hraw
      rw [smul_smul, inv_mul_cancel₀ hanc_ne, one_smul] at hraw
      have hmemP : u_y ∈ packetCapture (H (c j)) (E (c j)) r s (1 / 8) :=
        transfer_capture hraw
          ((hfr_y u_y).trans_eq (by norm_num : (1 / 80 : ℝ) = 1 / 8 - 9 / 80))
      have hind := hmaj j u_y
      rw [indicator_of_mem hmemP, ← hΨ_eq_torus j y] at hind
      exact hind
    have hcell_bound (j : Fin M_frz) :
        (gaussianReal 0 1).real (Bset j) ≤
          c0 j * (gaussianReal 0 1).real (Icc (a j) (b j)) +
            ∑ ν ∈ Λ j, ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m)) := by
      have hξ_cont (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (hν : ν ∈ Λ j) :
          ContinuousOn (ξ ν) (Icc (a j) (b j)) :=
        fun y hy => ((hdetun j ν hν).1 y hy).continuousAt.continuousWithinAt
      have hΨ_cont : ContinuousOn (Ψ j) (Icc (a j) (b j)) := by
        refine continuousOn_const.add (continuousOn_finsetSum (Λ j) fun ν hν => ?_)
        exact Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn
              ((hξ_cont ν hν).const_smul t_obs)).mul continuousOn_const)))
      have hB_meas : MeasurableSet (Bset j) := by
        have hEq : Bset j = (Subtype.val : Icc (a j) (b j) → ℝ) ''
            {z : Icc (a j) (b j) | 1 ≤ Ψ j z.val} := by
          ext y
          simp only [Bset, mem_inter_iff, mem_setOf_eq, mem_image, Subtype.exists]
          exact ⟨fun ⟨h1, h2⟩ => ⟨y, h1, h2, rfl⟩,
            fun ⟨z, hz1, hz2, hzy⟩ => hzy ▸ ⟨hz1, hz2⟩⟩
        have hcl_sub : IsClosed {z : Icc (a j) (b j) | 1 ≤ Ψ j z.val} :=
          isClosed_le continuous_const
            (hΨ_cont.comp_continuous continuous_subtype_val Subtype.prop)
        rw [hEq]
        exact (hcl_sub.isCompact.image continuous_subtype_val).isClosed.measurableSet
      have hB_eq_int : (gaussianReal 0 1).real (Bset j) = ∫ y in Bset j, g y := by
        rw [Measure.real, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          withDensity_apply _ hB_meas]
        have hint : IntegrableOn g (Bset j) volume :=
          (hgc.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left
        rw [show (ProbabilityTheory.gaussianPDF 0 1 : ℝ → ℝ≥0∞) =
            fun x => ENNReal.ofReal (g x) from rfl,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
          ENNReal.toReal_ofReal
            (integral_nonneg fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)]
      have hB_le_int : (gaussianReal 0 1).real (Bset j) ≤
          ∫ y in (a j)..(b j), g y * Ψ j y := by
        rw [hB_eq_int, intervalIntegral.integral_of_le (habc j).1,
          ← integral_Icc_eq_integral_Ioc]
        have hgΨ_int : IntegrableOn (fun y => g y * Ψ j y) (Icc (a j) (b j)) volume :=
          (hgc.continuousOn.mul hΨ_cont).integrableOn_compact isCompact_Icc
        have h_ind_eq : ∫ y in Bset j, g y =
            ∫ y in Icc (a j) (b j), (Bset j).indicator g y := by
          rw [← MeasureTheory.integral_indicator hB_meas]
          symm
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
            indicator_of_notMem (fun hB : y ∈ Bset j => hy hB.1) g
        rw [h_ind_eq]
        refine setIntegral_mono_on
          ((hgc.continuousOn.integrableOn_compact isCompact_Icc).indicator hB_meas)
          hgΨ_int measurableSet_Icc fun y _hy => ?_
        have hgnn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
        by_cases hyB : y ∈ Bset j
        · rw [indicator_of_mem hyB]
          exact le_mul_of_one_le_right hgnn hyB.2
        · rw [indicator_of_notMem hyB]
          exact mul_nonneg hgnn (hΨ_nn j y)
      let term (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (y : ℝ) : ℝ :=
        (d_coef j ν * ((g y : ℂ) * Complex.exp (((t_obs * ξ ν y : ℝ) : ℂ) * Complex.I))).re
      have hterm_cont (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (hν : ν ∈ Λ j) :
          ContinuousOn (term ν) (Icc (a j) (b j)) :=
        Complex.reCLM.continuous.comp_continuousOn
          (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hgc.continuousOn).mul
            (Complex.continuous_exp.comp_continuousOn
              ((Complex.continuous_ofReal.comp_continuousOn
                ((hξ_cont ν hν).const_smul t_obs)).mul continuousOn_const))))
      have hterm_int (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (hν : ν ∈ Λ j) :
          IntervalIntegrable (term ν) volume (a j) (b j) :=
        (hterm_cont ν hν).intervalIntegrable_of_Icc (habc j).1
      have hsum_term_int : IntervalIntegrable (fun y => ∑ ν ∈ Λ j, term ν y) volume (a j) (b j) :=
        (continuousOn_finsetSum (Λ j) hterm_cont).intervalIntegrable_of_Icc (habc j).1
      have hexpand : (∫ y in (a j)..(b j), g y * Ψ j y) =
          c0 j * (gaussianReal 0 1).real (Icc (a j) (b j)) +
            ∑ ν ∈ Λ j, ∫ y in (a j)..(b j), term ν y := by
        have hcongr : ∀ y : ℝ, g y * Ψ j y = c0 j * g y + ∑ ν ∈ Λ j, term ν y := by
          intro y
          dsimp only [Ψ, term]
          rw [mul_add, mul_comm (g y) (c0 j), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun ν _ => ?_
          have hre : g y * (d_coef j ν * Complex.exp (((t_obs * ξ ν y : ℝ) : ℂ) * Complex.I)).re =
              ((g y : ℂ) * (d_coef j ν * Complex.exp (((t_obs * ξ ν y : ℝ) : ℂ) * Complex.I))).re := by
            simp [Complex.mul_re]
          rw [hre, ← mul_assoc, mul_comm (g y : ℂ) (d_coef j ν), mul_assoc]
        simp_rw [hcongr]
        rw [intervalIntegral.integral_add
          ((hgc.const_mul (c0 j)).intervalIntegrable (a j) (b j)) hsum_term_int,
          intervalIntegral.integral_const_mul, gaussianPDFReal_intervalIntegral_eq_real (habc j).1,
          intervalIntegral.integral_finsetSum fun ν hν => hterm_int ν hν]
      have hmode_bound (ν : {i : Fin K → Bool // i ≠ r} → ℤ) (hν : ν ∈ Λ j) :
          (∫ y in (a j)..(b j), term ν y) ≤
            ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m)) := by
        let cfun (y : ℝ) : ℂ :=
          (g y : ℂ) * Complex.exp (((t_obs * ξ ν y + 0 : ℝ) : ℂ) * Complex.I)
        have hcfun_int : IntervalIntegrable cfun volume (a j) (b j) :=
          (((Complex.continuous_ofReal.comp_continuousOn hgc.continuousOn).mul
            (Complex.continuous_exp.comp_continuousOn
              ((Complex.continuous_ofReal.comp_continuousOn
                (((hξ_cont ν hν).const_smul t_obs).add continuousOn_const)).mul
                continuousOn_const)))).intervalIntegrable_of_Icc (habc j).1
        have hre_pull : (∫ y in (a j)..(b j), term ν y) =
            (d_coef j ν * ∫ y in (a j)..(b j), cfun y).re := by
          have hd_int : IntervalIntegrable (fun y => d_coef j ν * cfun y) volume (a j) (b j) :=
            hcfun_int.const_mul (d_coef j ν)
          have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hd_int
          simp only [Complex.reCLM_apply] at hre_comm
          rw [← intervalIntegral.integral_const_mul, ← hre_comm]
          refine intervalIntegral.integral_congr fun y _ => ?_
          simp [term, cfun]
        obtain ⟨hd1, hc1, hd2, hc2, hlo_m, hcu_κ⟩ := hdetun j ν hν
        have hosc := norm_gaussianPDF_nonstationary_phase_le_aux (φ := 0) (habc j).1 ht_pos hm hκ
          hd1 hc1 hd2 hc2 hlo_m hcu_κ
        have hmono_T : (2 + Real.sqrt 2 * κ / m) / (t_obs * m) ≤
            (2 + Real.sqrt 2 * κ / m) / (T * m) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hT_pos hm)
            (mul_le_mul_of_nonneg_right ht_obs hm.le)
        rw [hre_pull]
        calc (d_coef j ν * ∫ y in (a j)..(b j), cfun y).re
            ≤ ‖d_coef j ν * ∫ y in (a j)..(b j), cfun y‖ := Complex.re_le_norm _
          _ = ‖d_coef j ν‖ * ‖∫ y in (a j)..(b j), cfun y‖ := norm_mul _ _
          _ ≤ ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m)) :=
              mul_le_mul_of_nonneg_left (hosc.trans hmono_T) (norm_nonneg _)
      exact hB_le_int.trans (hexpand.trans_le
        (add_le_add le_rfl (Finset.sum_le_sum hmode_bound)))
    have hunion_le : (gaussianReal 0 1).real
        {y ∈ U_loc | HasProjectiveCircuitApproximation K (9 / 80) s
          (unitaryEvolution (H y) t_obs)} ≤
        ∑ j : Fin M_frz, (gaussianReal 0 1).real (Bset j) :=
      (measureReal_mono hsub_union).trans (measureReal_iUnion_fintype_le Bset)
    have hsum_cells : (∑ j : Fin M_frz, (gaussianReal 0 1).real (Bset j)) ≤
        (∑ j : Fin M_frz, c0 j * (gaussianReal 0 1).real (Icc (a j) (b j))) +
          ∑ j : Fin M_frz, ∑ ν ∈ Λ j,
            ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hcell_bound j
    have hsum_osc : (∑ j : Fin M_frz, ∑ ν ∈ Λ j,
        ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m))) ≤ ε_osc := by
      have hfactor : (∑ j : Fin M_frz, ∑ ν ∈ Λ j,
          ‖d_coef j ν‖ * ((2 + Real.sqrt 2 * κ / m) / (T * m))) =
          ((∑ j : Fin M_frz, ∑ ν ∈ Λ j, ‖d_coef j ν‖) * (2 + Real.sqrt 2 * κ / m)) /
            (T * m) := by
        simp_rw [← Finset.sum_mul, mul_div_assoc]
      rw [hfactor, div_le_iff₀ (mul_pos hT_pos hm)]
      have hmul := (div_le_iff₀ (mul_pos hm hε)).mp hT_eff
      linarith only [hmul, show T * (m * ε_osc) = ε_osc * (T * m) by ring]
    exact hunion_le.trans (hsum_cells.trans (add_le_add le_rfl hsum_osc))
  refine ⟨hsingle (by linarith only [ho]), fun hc0_le hε_le => ?_⟩
  let L := 2 ^ (2 ^ K) + 1
  let G_i (i : Fin L) : Set ℝ :=
    {y ∈ U_loc | HasProjectiveCircuitApproximation K (9 / 80) s
      (unitaryEvolution (H y) (o + T + (i.val : ℝ)))}
  have hgrid_eq : {y ∈ U_loc | ∃ i : Fin L,
      HasProjectiveCircuitApproximation K (9 / 80) s
        (unitaryEvolution (H y) (o + T + (i.val : ℝ)))} = ⋃ i : Fin L, G_i i := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, G_i]
    exact ⟨fun ⟨hy, i, hi⟩ => ⟨i, hy, hi⟩, fun ⟨i, hy, hi⟩ => ⟨hy, i, hi⟩⟩
  rw [hgrid_eq]
  have hi_le (i : Fin L) : (gaussianReal 0 1).real (G_i i) ≤
      2 * (1 / 4 : ℝ) ^ (2 ^ K : ℕ) := by
    have ht_i : T ≤ o + T + (i.val : ℝ) := by
      have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
      linarith only [ho, hi0]
    exact (hsingle ht_i).trans (by linarith only [hc0_le, hε_le])
  have hL_le : (L : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ K : ℕ) := by
    have h1 : 1 ≤ (2 : ℝ) ^ (2 ^ K : ℕ) := one_le_pow₀ (by norm_num)
    dsimp only [L]; push_cast; linarith only [h1]
  calc (gaussianReal 0 1).real (⋃ i : Fin L, G_i i)
      ≤ ∑ i : Fin L, (gaussianReal 0 1).real (G_i i) := measureReal_iUnion_fintype_le G_i
    _ ≤ ∑ _i : Fin L, (2 * (1 / 4 : ℝ) ^ (2 ^ K : ℕ)) := Finset.sum_le_sum fun i _ => hi_le i
    _ = (L : ℝ) * (2 * (1 / 4 : ℝ) ^ (2 ^ K : ℕ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 * (2 : ℝ) ^ (2 ^ K : ℕ)) * (2 * (1 / 4 : ℝ) ^ (2 ^ K : ℕ)) :=
        mul_le_mul_of_nonneg_right hL_le (by positivity)
    _ = 4 * (1 / 2 : ℝ) ^ (2 ^ K : ℕ) := by
        rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]; ring

/-! ## Section 4: Positive-Ray Homogeneity & Polar Disintegration on `Ω_rk3(n, η)` -/

private theorem bondMatrixOfPrefix_smul_det (n : ℕ) (r : ℝ) (x : PrefixIndex n → ℝ)
    (e : Fin (n + 1)) :
    (bondMatrixOfPrefix n (r • x) e).det = r ^ 3 * (bondMatrixOfPrefix n x e).det := by
  have hmat : bondMatrixOfPrefix n (r • x) e = r • bondMatrixOfPrefix n x e := by
    ext p q; rfl
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

private theorem onsiteNormSq_smul (n : ℕ) (r : ℝ) (x : PrefixIndex n → ℝ) (v : Fin (n + 2)) :
    onsiteNormSq (onsiteVecOfPrefix n (r • x) v) =
      r ^ 2 * onsiteNormSq (onsiteVecOfPrefix n x v) := by
  simp only [onsiteNormSq, onsiteVecOfPrefix, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem smul_mem_bondRankThreeFieldEvent_iff (n : ℕ) {r η : ℝ} (hr : 0 < r)
    (_hη : 0 ≤ η) (x : PrefixIndex n → ℝ) :
    r • x ∈ bondRankThreeFieldEvent n η ↔ x ∈ bondRankThreeFieldEvent n (η / r) := by
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  refine and_congr (forall_congr' fun e => ?_) (forall_congr' fun v => ?_)
  · rw [bondMatrixOfPrefix_smul_det, abs_mul, abs_pow, abs_of_pos hr, div_pow,
      div_le_iff₀ hr3, mul_comm (r ^ 3)]
  · rw [onsiteNormSq_smul, div_pow, div_le_iff₀ hr2, mul_comm (r ^ 2)]

private theorem measurableSet_bondRankThreeFieldEvent (n : ℕ) (η : ℝ) :
    MeasurableSet (bondRankThreeFieldEvent n η) := by
  unfold bondRankThreeFieldEvent
  simp only [setOf_and, setOf_forall]
  refine (MeasurableSet.iInter fun e => ?_).inter (MeasurableSet.iInter fun v => ?_)
  · have hcont : Continuous fun x : PrefixIndex n → ℝ => |(bondMatrixOfPrefix n x e).det| := by
      simp only [bondMatrixOfPrefix, Matrix.det_fin_three]
      fun_prop
    exact measurableSet_le measurable_const hcont.measurable
  · have hcont : Continuous fun x : PrefixIndex n → ℝ =>
        onsiteNormSq (onsiteVecOfPrefix n x v) := by
      simp only [onsiteNormSq, onsiteVecOfPrefix, Fin.sum_univ_three]
      fun_prop
    exact measurableSet_le measurable_const hcont.measurable

/-- **Theorem 4 (Positive-Ray Homogeneity, Polar Disintegration, & Angular Ray Obstruction on `Ω_rk3`).**
1. Every bond determinant scales by `r ^ 3`, every squared onsite norm scales by `r ^ 2`, and for
   `r > 0`, `η ≥ 0`, `r • x ∈ Ω_rk3(n, η) ↔ x ∈ Ω_rk3(n, η / r)`.
2. Under the standard product-Gaussian law on `PrefixIndex n → ℝ`, the joint early-onset /
   late-return probability inside `Ω_rk3(n, η)` disintegrates into the product of
   `gaussianAngularMeasure m` and `gaussianRadiusMeasure m` on `S^(m - 1) × (0, ∞)` (`m = 12n + 15`)
   via `θ ∈ Ω_rk3(n, η / r) ∧ σ θ ≤ A * r ∧ B * r ≤ Δ θ`.
3. When `A > 0`, `B > 0`, `η ≥ 0`, any positive radius `r > 0` realizing
   `r • θ ∈ Ω_rk3(n, η) ∧ σ (r • θ) ≤ A ∧ B ≤ Δ (r • θ)` forces
   `B * σ θ ≤ A * Δ θ`, `(η * B) ^ 3 ≤ Δ θ ^ 3 * |det B_e(θ)|` for every bond `e`, and
   `(η * B) ^ 2 ≤ Δ θ ^ 2 * onsiteNormSq (h_v(θ))` for every site `v`. -/
theorem rk3_polar_disintegration_and_ray_obstruction (n j s : ℕ) :
    let m := Fintype.card (ChainLabel (n + 2))
    let σ := crossingOrigin n j (9 / 80)
    let Δ := crossingWait n j s
    let μ := Measure.pi (fun _ : PrefixIndex n => gaussianReal 0 1)
    (∀ (r : ℝ) (x : PrefixIndex n → ℝ),
      (∀ e, (bondMatrixOfPrefix n (r • x) e).det = r ^ 3 * (bondMatrixOfPrefix n x e).det) ∧
      (∀ v, onsiteNormSq (onsiteVecOfPrefix n (r • x) v) =
        r ^ 2 * onsiteNormSq (onsiteVecOfPrefix n x v)) ∧
      (0 < r → ∀ {η : ℝ}, 0 ≤ η →
        (r • x ∈ bondRankThreeFieldEvent n η ↔ x ∈ bondRankThreeFieldEvent n (η / r)))) ∧
    (∀ {η : ℝ}, 0 ≤ η → ∀ (A B : ℝ),
      μ.real {x | x ∈ bondRankThreeFieldEvent n η ∧ σ x ≤ A ∧ B ≤ Δ x} =
        ((gaussianAngularMeasure m).prod (gaussianRadiusMeasure m)).real
          {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Ioi (0 : ℝ) |
            p.1.val.ofLp ∈ bondRankThreeFieldEvent n (η / p.2.val) ∧
              σ p.1.val.ofLp ≤ A * p.2.val ∧ B * p.2.val ≤ Δ p.1.val.ofLp}) ∧
    (∀ {A B η : ℝ}, 0 < A → 0 < B → 0 ≤ η →
      ∀ (θ : PrefixIndex n → ℝ) {r : ℝ}, 0 < r →
        r • θ ∈ bondRankThreeFieldEvent n η → σ (r • θ) ≤ A → B ≤ Δ (r • θ) →
        B * σ θ ≤ A * Δ θ ∧
        (∀ e, (η * B) ^ 3 ≤ Δ θ ^ 3 * |(bondMatrixOfPrefix n θ e).det|) ∧
        (∀ v, (η * B) ^ 2 ≤ Δ θ ^ 2 * onsiteNormSq (onsiteVecOfPrefix n θ v))) := by
  classical
  intro m σ Δ μ
  refine ⟨fun r x => ⟨bondMatrixOfPrefix_smul_det n r x, onsiteNormSq_smul n r x,
    fun hr η hη => smul_mem_bondRankThreeFieldEvent_iff n hr hη x⟩, ?_, ?_⟩
  · intro η hη A B
    have hi := ((pathCoeffEquiv n).symm (Sum.inl (0, 0))).isLt
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hi
    let Ω := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 × Ioi (0 : ℝ)
    let x_of (p : Ω) : PrefixIndex n → ℝ := p.1.val.ofLp
    let r_of (p : Ω) : ℝ := p.2.val
    have hx_meas : Measurable x_of :=
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable.comp
        (measurable_subtype_coe.comp measurable_fst)
    have hr_meas : Measurable r_of := measurable_subtype_coe.comp measurable_snd
    have hσ_meas := measurable_crossingOrigin n j (9 / 80)
    have hΔ_meas := measurable_crossingWait n j s
    let E_cart : Set (PrefixIndex n → ℝ) :=
      {y | y ∈ bondRankThreeFieldEvent n η ∧ σ y ≤ A ∧ B ≤ Δ y}
    let S_pol : Set Ω :=
      {p : Ω | x_of p ∈ bondRankThreeFieldEvent n (η / r_of p) ∧
        σ (x_of p) ≤ A * r_of p ∧ B * r_of p ≤ Δ (x_of p)}
    have hE_meas : MeasurableSet E_cart :=
      (measurableSet_bondRankThreeFieldEvent n η).inter
        ((measurableSet_le hσ_meas measurable_const).inter
          (measurableSet_le measurable_const hΔ_meas))
    have hS_rk3 : MeasurableSet {p : Ω | x_of p ∈ bondRankThreeFieldEvent n (η / r_of p)} := by
      have heq : {p : Ω | x_of p ∈ bondRankThreeFieldEvent n (η / r_of p)} =
          (⋂ e : Fin (n + 1), {p : Ω | (η / r_of p) ^ 3 ≤
            |(bondMatrixOfPrefix n (x_of p) e).det|}) ∩
          (⋂ v : Fin (n + 2), {p : Ω | (η / r_of p) ^ 2 ≤
            onsiteNormSq (onsiteVecOfPrefix n (x_of p) v)}) := by
        ext p; simp [bondRankThreeFieldEvent]
      rw [heq]
      refine (MeasurableSet.iInter fun e => ?_).inter (MeasurableSet.iInter fun v => ?_)
      · have hdet_m : Measurable fun y : PrefixIndex n → ℝ => |(bondMatrixOfPrefix n y e).det| := by
          have hc : Continuous fun y : PrefixIndex n → ℝ => |(bondMatrixOfPrefix n y e).det| := by
            simp only [bondMatrixOfPrefix, Matrix.det_fin_three]; fun_prop
          exact hc.measurable
        exact measurableSet_le ((measurable_const.div hr_meas).pow_const 3) (hdet_m.comp hx_meas)
      · have hsite_m : Measurable fun y : PrefixIndex n → ℝ =>
            onsiteNormSq (onsiteVecOfPrefix n y v) := by
          have hc : Continuous fun y : PrefixIndex n → ℝ =>
              onsiteNormSq (onsiteVecOfPrefix n y v) := by
            simp only [onsiteNormSq, onsiteVecOfPrefix, Fin.sum_univ_three]; fun_prop
          exact hc.measurable
        exact measurableSet_le ((measurable_const.div hr_meas).pow_const 2) (hsite_m.comp hx_meas)
    have hS_meas : MeasurableSet S_pol :=
      hS_rk3.inter ((measurableSet_le (hσ_meas.comp hx_meas) (hr_meas.const_mul A)).inter
        (measurableSet_le (hr_meas.const_mul B) (hΔ_meas.comp hx_meas)))
    rw [← integral_indicator_one hE_meas, ← integral_indicator_one hS_meas]
    let F (z : EuclideanSpace ℝ (Fin m)) : ℝ := E_cart.indicator (fun _ => (1 : ℝ)) z.ofLp
    have hone_E : E_cart.indicator (1 : (PrefixIndex n → ℝ) → ℝ) =
        E_cart.indicator (fun _ => (1 : ℝ)) := rfl
    have hone_S : S_pol.indicator (1 : Ω → ℝ) = S_pol.indicator (fun _ => (1 : ℝ)) := rfl
    rw [hone_E, hone_S]
    have hmap_eq : (∫ y, E_cart.indicator (fun _ => (1 : ℝ)) y ∂μ) =
        ∫ z, F z ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
      dsimp only [μ]
      rw [← map_pi_eq_stdGaussian, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
      rfl
    rw [hmap_eq, integral_stdGaussian_independent_polar hm F]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hp_pos : 0 < r_of p := p.2.property
    have hσ_sc := smul_crossingOrigin n j (9 / 80) hp_pos (x_of p)
    have hΔ_sc := smul_crossingWait n j s hp_pos (x_of p)
    have hiff : r_of p • x_of p ∈ E_cart ↔ p ∈ S_pol := by
      dsimp only [E_cart, S_pol, mem_setOf_eq, σ, Δ]
      refine and_congr (smul_mem_bondRankThreeFieldEvent_iff n hp_pos hη (x_of p))
        (and_congr ?_ ?_)
      · rw [(eq_div_iff hp_pos.ne').mpr ((mul_comm _ (r_of p)).trans hσ_sc), div_le_iff₀ hp_pos]
      · rw [(eq_div_iff hp_pos.ne').mpr ((mul_comm _ (r_of p)).trans hΔ_sc), le_div_iff₀ hp_pos]
    change E_cart.indicator (fun _ => (1 : ℝ)) (r_of p • x_of p) =
      S_pol.indicator (fun _ => (1 : ℝ)) p
    by_cases hpS : p ∈ S_pol
    · rw [indicator_of_mem (hiff.mpr hpS), indicator_of_mem hpS]
    · rw [indicator_of_notMem (fun h => hpS (hiff.mp h)), indicator_of_notMem hpS]
  · intro A B η hA hB hη θ r hr hrk3 hσ_le hΔ_ge
    have hσ_sc : σ θ ≤ A * r := by
      dsimp only [σ] at hσ_le ⊢
      rw [← smul_crossingOrigin n j (9 / 80) hr θ, mul_comm A r]
      exact mul_le_mul_of_nonneg_left hσ_le hr.le
    have hΔ_sc : B * r ≤ Δ θ := by
      dsimp only [Δ] at hΔ_ge ⊢
      rw [← smul_crossingWait n j s hr θ, mul_comm B r]
      exact mul_le_mul_of_nonneg_left hΔ_ge hr.le
    have hΔ_pos : 0 < Δ θ := (mul_pos hB hr).trans_le hΔ_sc
    have hratio : B * σ θ ≤ A * Δ θ := by
      calc B * σ θ ≤ B * (A * r) := mul_le_mul_of_nonneg_left hσ_sc hB.le
        _ = A * (B * r) := by ring
        _ ≤ A * Δ θ := mul_le_mul_of_nonneg_left hΔ_sc hA.le
    have hθ_rk3 := (smul_mem_bondRankThreeFieldEvent_iff n hr hη θ).mp hrk3
    have hηB_le : η * B ≤ Δ θ * (η / r) := by
      have hdiv : B ≤ Δ θ / r := (le_div_iff₀ hr).mpr hΔ_sc
      calc η * B ≤ η * (Δ θ / r) := mul_le_mul_of_nonneg_left hdiv hη
        _ = Δ θ * (η / r) := by ring
    refine ⟨hratio, fun e => ?_, fun v => ?_⟩
    · calc (η * B) ^ 3 ≤ (Δ θ * (η / r)) ^ 3 := pow_le_pow_left₀ (by positivity) hηB_le 3
        _ = Δ θ ^ 3 * (η / r) ^ 3 := mul_pow _ _ 3
        _ ≤ Δ θ ^ 3 * |(bondMatrixOfPrefix n θ e).det| :=
            mul_le_mul_of_nonneg_left (hθ_rk3.1 e) (pow_nonneg hΔ_pos.le 3)
    · calc (η * B) ^ 2 ≤ (Δ θ * (η / r)) ^ 2 := pow_le_pow_left₀ (by positivity) hηB_le 2
        _ = Δ θ ^ 2 * (η / r) ^ 2 := mul_pow _ _ 2
        _ ≤ Δ θ ^ 2 * onsiteNormSq (onsiteVecOfPrefix n θ v) :=
            mul_le_mul_of_nonneg_left (hθ_rk3.2 v) (pow_nonneg hΔ_pos.le 2)

/-! ## Section 5: Summable-Tail Super-Exponential Onset Clearance & Choi Regime Separation -/

private theorem rk3_early_failure_bound :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 0 < t →
      let n := k + 1
      let K := k + 3
      let P := nearHilbertContinuousCircuitBudget K
      let η_k : ℝ := ((K : ℕ) : ℝ)⁻¹ ^ 2
      pathPauliDisorderLaw.real
        {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent n η_k ∨
          crossingOrigin n P (9 / 80) (prefixPoint k ω) ≤ t ∨
          ∃ s ≤ P / 2, crossingWait n P s (prefixPoint k ω) ≤ t} ≤
        ((38 * n + 39 : ℕ) : ℝ) / (K : ℝ) ^ 4 +
          2 * ((12 * K - 9 : ℕ) : ℝ) * Real.exp (-(travelProduct K / t) ^ 2 / 2) := by
  filter_upwards [gaussian_early_first_passage_tail, eventually_ge_atTop 1] with k htail _hk t ht
  intro n K P η_k
  let A_rk3 : Set PathPauliDisorder := {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent n η_k}
  let A_early : Set PathPauliDisorder :=
    {ω | crossingOrigin n P (9 / 80) (prefixPoint k ω) ≤ t ∨
      ∃ s ≤ P / 2, crossingWait n P s (prefixPoint k ω) ≤ t}
  have hmp := gaussian_pauli_prefix_coordinates_law n
  have hη0 : 0 ≤ η_k := by dsimp only [η_k]; positivity
  have hη1 : η_k ≤ 1 := by
    dsimp only [η_k]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by dsimp only [K]; omega)
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hK1)
  have hmeas_compl : MeasurableSet (bondRankThreeFieldEvent n η_k)ᶜ :=
    (measurableSet_bondRankThreeFieldEvent n η_k).compl
  have hA_rk3_eq : pathPauliDisorderLaw.real A_rk3 =
      (Measure.pi fun _ : PrefixIndex n => gaussianReal 0 1).real
        (bondRankThreeFieldEvent n η_k)ᶜ :=
    hmp.measureReal_preimage hmeas_compl.nullMeasurableSet
  have hA_rk3_le : pathPauliDisorderLaw.real A_rk3 ≤ ((38 * n + 39 : ℕ) : ℝ) / (K : ℝ) ^ 4 := by
    rw [hA_rk3_eq]
    refine ((bondRankThreeFieldEvent_compl_prob_le n hη0).2 hη1).trans_eq ?_
    dsimp only [η_k]
    rw [div_eq_mul_inv]
    ring
  have hcard_m : Fintype.card (ChainLabel K) = 12 * K - 9 := by
    have hc := card_prefixIndex_eq n
    dsimp only [PrefixIndex] at hc
    rw [Fintype.card_fin] at hc
    have hm : 12 * n + 15 = 12 * K - 9 := by dsimp only [n, K]; omega
    exact hc.trans hm
  have hA_early_le : pathPauliDisorderLaw.real A_early ≤
      2 * ((12 * K - 9 : ℕ) : ℝ) * Real.exp (-(travelProduct K / t) ^ 2 / 2) := by
    have h := htail t ht
    dsimp only at h
    rwa [hcard_m] at h
  have hunion : {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent n η_k ∨
      crossingOrigin n P (9 / 80) (prefixPoint k ω) ≤ t ∨
      ∃ s ≤ P / 2, crossingWait n P s (prefixPoint k ω) ≤ t} = A_rk3 ∪ A_early := rfl
  rw [hunion]
  exact (measureReal_union_le A_rk3 A_early).trans (add_le_add hA_rk3_le hA_early_le)

private theorem exp_decay_le_inv_cube {K : ℕ} (hK : 10 ≤ K) :
    2 * ((12 * K - 9 : ℕ) : ℝ) * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2) ≤
      1 / (K : ℝ) ^ 3 := by
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK10 : (10 : ℝ) ≤ K := by exact_mod_cast hK
  have hcard_le : ((12 * K - 9 : ℕ) : ℝ) ≤ 12 * (K : ℝ) := by
    exact_mod_cast (show 12 * K - 9 ≤ 12 * K by omega)
  have hexp_ge : 24 * (K : ℝ) ^ 4 ≤ Real.exp (2 * (K : ℝ) ^ 2) := by
    have h1 := Real.add_one_le_exp (2 * (K : ℝ) ^ 2 / 3)
    have hbase : 2 * (K : ℝ) ^ 2 / 3 ≤ Real.exp (2 * (K : ℝ) ^ 2 / 3) := by linarith only [h1]
    have hpow := pow_le_pow_left₀ (by positivity) hbase 3
    rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 * (K : ℝ) ^ 2 / 3) = 2 * (K : ℝ) ^ 2 by
      push_cast; ring] at hpow
    have hpoly : 24 * (K : ℝ) ^ 4 ≤ (2 * (K : ℝ) ^ 2 / 3) ^ 3 := by
      have hsq : 100 ≤ (K : ℝ) ^ 2 := by nlinarith only [hK10]
      have h4 : 0 ≤ (K : ℝ) ^ 4 := by positivity
      nlinarith only [hsq, h4]
    exact hpoly.trans hpow
  have hexp_le : Real.exp (-(2 * (K : ℝ)) ^ 2 / 2) ≤ 1 / (24 * (K : ℝ) ^ 4) := by
    rw [show -(2 * (K : ℝ)) ^ 2 / 2 = -(2 * (K : ℝ) ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hexp_ge
  calc 2 * ((12 * K - 9 : ℕ) : ℝ) * Real.exp (-(2 * (K : ℝ)) ^ 2 / 2)
      ≤ 2 * (12 * (K : ℝ)) * (1 / (24 * (K : ℝ) ^ 4)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcard_le two_pos.le) hexp_le
          (by positivity) (by positivity)
    _ = 1 / (K : ℝ) ^ 3 := by
        field_simp [hK_pos.ne']; ring

/-- **Theorem 5 (Summable-Tail `Ω_rk3` Crossing-Onset Clearance & Choi Regime Separation).**
1. Eventually in `k`, for every `t > 0`, the joint failure probability that either
   `prefixPoint k ω ∉ Ω_rk3(k + 1, (k + 3)⁻²)`, `σ_k(ω) ≤ t`, or some `s ≤ P / 2` satisfies
   `Δ_{k,s}(ω) ≤ t` is at most `(38 * (k + 1) + 39) / (k + 3) ^ 4 + 2 * (12K - 9) * exp(-(travelProduct K / t)² / 2)`.
2. At `t_k = localCrossingWidth (k + 3)`, the failure probabilities are summable over `k : ℕ`, and
   for `pathPauliDisorderLaw`-almost every `ω`, eventually in `k`:
   - `prefixPoint k ω ∈ Ω_rk3(k + 1, (k + 3)⁻²)`;
   - `localCrossingWidth K < σ_k(ω)` (closing `{0 ≤ σ_k(ω) ≤ localCrossingWidth K}`) and
     `∀ s ≤ P / 2, localCrossingWidth K < Δ_{k,s}(ω)`;
   - simultaneously, `H_K(ω)` has a strictly positive degree-`r` collective energy gap `Γ > 0`
     (`r = 192 * K * Nat.log 2 K`) and a unit-norm `(K * (2K - 1) + 1)`-gate Choi annihilator `W`
     exceeding `√((2^(K r) * 2)⁻¹)` on `[0, 104 / Γ]` and occupying at least `(2^(K r) * 2)⁻¹ * T`
     of every interval `[a, a + T]` of length `T ≥ 208 / Γ`. -/
theorem rk3_summable_crossing_onset_and_choi_regime_separation :
    (∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 0 < t →
      let n := k + 1
      let K := k + 3
      let P := nearHilbertContinuousCircuitBudget K
      pathPauliDisorderLaw.real
        {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent n (((K : ℕ) : ℝ)⁻¹ ^ 2) ∨
          crossingOrigin n P (9 / 80) (prefixPoint k ω) ≤ t ∨
          ∃ s ≤ P / 2, crossingWait n P s (prefixPoint k ω) ≤ t} ≤
        ((38 * n + 39 : ℕ) : ℝ) / (K : ℝ) ^ 4 +
          2 * ((12 * K - 9 : ℕ) : ℝ) * Real.exp (-(travelProduct K / t) ^ 2 / 2)) ∧
    ((∑' k : ℕ, pathPauliDisorderLaw
        {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent (k + 1) (((k + 3 : ℕ) : ℝ)⁻¹ ^ 2) ∨
          crossingOrigin (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) (9 / 80)
            (prefixPoint k ω) ≤ localCrossingWidth (k + 3) ∨
          ∃ s ≤ nearHilbertContinuousCircuitBudget (k + 3) / 2,
            crossingWait (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) s
              (prefixPoint k ω) ≤ localCrossingWidth (k + 3)}) ≠ ⊤ ∧
      ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
        let n := k + 1
        let K := k + 3
        let P := nearHilbertContinuousCircuitBudget K
        let H : selfAdjoint (Reg K) :=
          ⟨pathHamiltonian (pathPauliDisorderShell ω n), isSelfAdjoint_pathHamiltonian _⟩
        let s_mg := K * (2 * K - 1) + 1
        let r := 192 * K * Nat.log 2 K
        prefixPoint k ω ∈ bondRankThreeFieldEvent n (((K : ℕ) : ℝ)⁻¹ ^ 2) ∧
        localCrossingWidth K < crossingOrigin n P (9 / 80) (prefixPoint k ω) ∧
        (∀ s ≤ P / 2, localCrossingWidth K < crossingWait n P s (prefixPoint k ω)) ∧
        ∃ Γ > (0 : ℝ), HasCollectiveEnergyGap H.2.isHermitian.eigenvalues r Γ ∧
          ∃ W : EuclideanSpace ℂ (Fin r → (Fin K → Bool) × (Fin K → Bool)),
            ‖W‖ = 1 ∧
            (∀ (C : TwoQubitCircuit K), C.gateCount ≤ s_mg → ∀ z : ℂ,
              evalHomogeneousChoiPoly W (z • (C.eval : Reg K)) = 0) ∧
            (∃ t_star ∈ Icc (0 : ℝ) (104 / Γ),
              Real.sqrt (((2 : ℝ) ^ (K * r) * 2)⁻¹) ≤
                ‖evalHomogeneousChoiPoly W (unitaryEvolution H.val t_star)‖) ∧
            (∀ a T : ℝ, 208 / Γ ≤ T →
              (((2 : ℝ) ^ (K * r) * 2)⁻¹) * T ≤
                (volume {t ∈ Icc a (a + T) |
                  Real.sqrt (((2 : ℝ) ^ (K * r))⁻¹) / 2 <
                    ‖evalHomogeneousChoiPoly W (unitaryEvolution H.val t)‖}).toReal)) := by
  refine ⟨rk3_early_failure_bound, ?_⟩
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by
    unfold pathPauliDisorderLaw; infer_instance
  let F_ev (k : ℕ) : Set PathPauliDisorder :=
    {ω | prefixPoint k ω ∉ bondRankThreeFieldEvent (k + 1) (((k + 3 : ℕ) : ℝ)⁻¹ ^ 2) ∨
      crossingOrigin (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) (9 / 80)
        (prefixPoint k ω) ≤ localCrossingWidth (k + 3) ∨
      ∃ s ≤ nearHilbertContinuousCircuitBudget (k + 3) / 2,
        crossingWait (k + 1) (nearHilbertContinuousCircuitBudget (k + 3)) s
          (prefixPoint k ω) ≤ localCrossingWidth (k + 3)}
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp rk3_early_failure_bound
  let N₁ := max N₀ 10
  have hterm_le (k : ℕ) : pathPauliDisorderLaw (F_ev k) ≤
      (if k < N₁ then (1 : ℝ≥0∞) else 0) +
        ENNReal.ofReal (40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
    by_cases hk : k < N₁
    · rw [if_pos hk]
      exact (prob_le_one (μ := pathPauliDisorderLaw)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hk, zero_add]
      have hk_ge : N₁ ≤ k := Nat.le_of_not_lt hk
      have hk0 : N₀ ≤ k := (le_max_left _ _).trans hk_ge
      have hK10 : 10 ≤ k + 3 := by omega
      have hlw_pos : 0 < localCrossingWidth (k + 3) := by
        dsimp only [localCrossingWidth]; positivity
      have hreal_le := hN₀ k hk0 (localCrossingWidth (k + 3)) hlw_pos
      dsimp only at hreal_le
      have hratio : travelProduct (k + 3) / localCrossingWidth (k + 3) =
          2 * ((k + 3 : ℕ) : ℝ) := by
        dsimp only [travelProduct]
        exact mul_div_cancel_right₀ _ hlw_pos.ne'
      rw [hratio] at hreal_le
      have h1 : ((38 * (k + 1) + 39 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 4 ≤
          39 / ((k + 3 : ℕ) : ℝ) ^ 3 := by
        have hK_pos : 0 < ((k + 3 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ (pow_pos hK_pos 4) (pow_pos hK_pos 3)]
        have hnum : ((38 * (k + 1) + 39 : ℕ) : ℝ) ≤ 39 * ((k + 3 : ℕ) : ℝ) := by
          exact_mod_cast (show 38 * (k + 1) + 39 ≤ 39 * (k + 3) by omega)
        calc ((38 * (k + 1) + 39 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ^ 3
            ≤ (39 * ((k + 3 : ℕ) : ℝ)) * ((k + 3 : ℕ) : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = 39 * ((k + 3 : ℕ) : ℝ) ^ 4 := by ring
      have h2 := exp_decay_le_inv_cube hK10
      have htot : pathPauliDisorderLaw.real (F_ev k) ≤
          40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by
        calc pathPauliDisorderLaw.real (F_ev k)
            ≤ 39 / ((k + 3 : ℕ) : ℝ) ^ 3 + 1 / ((k + 3 : ℕ) : ℝ) ^ 3 :=
              hreal_le.trans (add_le_add h1 h2)
          _ = 40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹ := by ring
      rw [← ENNReal.ofReal_toReal (measure_ne_top pathPauliDisorderLaw (F_ev k))]
      exact ENNReal.ofReal_le_ofReal htot
  have htsum_ne_top : (∑' k : ℕ, pathPauliDisorderLaw (F_ev k)) ≠ ⊤ := by
    have hsum_real : Summable (fun k : ℕ => 40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
      have hbase : Summable (fun k : ℕ => 40 * (((k : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).mul_left 40
      exact (summable_nat_add_iff 3).mpr hbase
    have htsum_fin1 : (∑' k : ℕ, (if k < N₁ then (1 : ℝ≥0∞) else 0)) < ⊤ := by
      rw [tsum_eq_sum (s := Finset.range N₁) fun k hk => by
        rw [Finset.mem_range, not_lt] at hk
        exact if_neg (not_lt.mpr hk)]
      exact ENNReal.sum_lt_top.mpr fun k hk => by
        rw [if_pos (Finset.mem_range.mp hk)]
        exact ENNReal.one_lt_top
    have htsum_fin2 :
        (∑' k : ℕ, ENNReal.ofReal (40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    have hle_sum : (∑' k : ℕ, pathPauliDisorderLaw (F_ev k)) ≤
        (∑' k : ℕ, (if k < N₁ then (1 : ℝ≥0∞) else 0)) +
          ∑' k : ℕ, ENNReal.ofReal (40 * (((k + 3 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum hterm_le
    exact (lt_of_le_of_lt hle_sum (ENNReal.add_lt_top.mpr ⟨htsum_fin1, htsum_fin2⟩)).ne
  refine ⟨htsum_ne_top, ?_⟩
  filter_upwards [ae_eventually_notMem htsum_ne_top,
    gaussian_path_all_prefixes_maximally_projective] with ω hbc hmax
  filter_upwards [hbc, eventually_ge_atTop 64] with k hk_not hk64
  intro n K P H s_mg r
  have hK64 : 64 ≤ K := by dsimp only [K]; omega
  have hL6 : 6 ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hK64)
  have hr1 : 1 ≤ r := by dsimp only [r]; nlinarith only [hK64, hL6]
  have hrk3 : prefixPoint k ω ∈ bondRankThreeFieldEvent n (((K : ℕ) : ℝ)⁻¹ ^ 2) := by
    by_contra hnot
    exact hk_not (Or.inl hnot)
  have hσ_gt : localCrossingWidth K < crossingOrigin n P (9 / 80) (prefixPoint k ω) := by
    by_contra! hle
    exact hk_not (Or.inr (Or.inl hle))
  have hΔ_gt : ∀ s ≤ P / 2, localCrossingWidth K < crossingWait n P s (prefixPoint k ω) := by
    intro s hs
    by_contra! hle
    exact hk_not (Or.inr (Or.inr ⟨s, hs, hle⟩))
  obtain ⟨Γ, hΓ_pos, hΓ_gap⟩ :=
    exists_pos_collectiveEnergyGap_of_maximallyProjective (by omega : 1 ≤ K) hr1 (hmax k)
  obtain ⟨W, hW_norm, hW_van, hW_bounds⟩ :=
    quantitative_turanNazarov_choiAnnihilator_past_matchgate hK64 H
  obtain ⟨ht_star, hocc, _hturan⟩ := hW_bounds Γ hΓ_pos hΓ_gap
  exact ⟨hrk3, hσ_gt, hΔ_gt, Γ, hΓ_pos, hΓ_gap, W, hW_norm, hW_van, ht_star, hocc⟩

#print axioms rk3_hadamard_transverse_rigidity_and_sector_excision
#print axioms rk3_hhkl_capture_and_unsigned_vdc_dichotomy
#print axioms quantitative_natFindFree_nonstationary_capture_bound
#print axioms rk3_polar_disintegration_and_ray_obstruction
#print axioms rk3_summable_crossing_onset_and_choi_regime_separation

end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
