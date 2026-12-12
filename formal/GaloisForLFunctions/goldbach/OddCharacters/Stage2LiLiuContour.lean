import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2HighTransportAndZeroFree
import GaloisForLFunctions.goldbach.OddCharacters.ParityDeficitPairing
import GaloisForLFunctions.goldbach.OddCharacters.Stage2LiLiuContourEngine

/-!
# Unconditional Stage-2 Li–Liu residual contour theorem and Hardy-space realization

Discharging `Stage2DirichletZeroFree` against the unconditional zero-free half-plane
`Re w > 139987 / 160000` (`Stage2HighTransportAndZeroFree`) removes `modulusGRH` completely from
Li–Liu's Mellin residual contour identity and compact self-adjoint Hardy-space operator realization
across the open strip `59987 / 160000 < a < 1 / 2`:

1. `unconditional_character_contour_shift` and `unconditional_characterMoment_integral`:
   every nonprincipal character contour shifts unconditionally to any `a ∈ (59987 / 160000, 1]`.
2. `unconditional_residual_contour_integral`: for every `k + 2 ≥ 4`, `φ : TestWeight`, and
   `a ∈ (59987 / 160000, 1 / 2)` (in particular at `a = 3 / 8`), the double-Mellin residual
   integral equals `φ.mass * singularSeries (k + 2) - correlation φ (k + 2)`.
3. `unconditionalHardyOperator` and `unconditional_goldbach_error_le_hardyOperator`: on every
   closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`, quadratic damping yields an unconditional
   compact, Hilbert–Schmidt, self-adjoint operator on `hardySpace a b` satisfying
   `|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤ C_{φ, a} (k + 2)^{2a} ‖T_{k+2, a, b}‖`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex MeasureTheory HTGeometry
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace

noncomputable section
set_option autoImplicit false

/-- Unconditional Stage-2 nonvanishing of all nonprincipal Dirichlet `L`-functions on
`Re w > 139987 / 160000`. -/
theorem stage2DirichletZeroFree_unconditional : Stage2DirichletZeroFree :=
  fun _q _hq χ _s hs hχ =>
    _root_.GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.DirichletCharacter.LFunction_ne_zero_of_stage2_vertex_lt_re
      χ hs (fun h => hχ h.1)

/-- **Unconditional character contour shift** to any abscissa `a ∈ (59987 / 160000, 1]`. -/
theorem unconditional_character_contour_shift {n : ℕ} (φ : TestWeight)
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    (∫ t : ℝ, characterIntegrand φ χ ((a : ℂ) + t * I)) =
      ∫ t : ℝ, characterIntegrand φ χ (1 + t * I) :=
  stage2_character_contour_shift stage2DirichletZeroFree_unconditional φ hχ ha ha1

/-- **Unconditional odd-character second-moment Mellin identity** on any line
`a ∈ (59987 / 160000, 1]`. -/
theorem unconditional_characterMoment_integral {n : ℕ} (φ : TestWeight)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (characterTestKernel (n + 1) φ a) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, characterTestKernel (n + 1) φ a p) =
        (oddMoment φ n : ℂ) :=
  stage2_characterMoment_integral stage2DirichletZeroFree_unconditional φ ha ha1

/-- **Unconditional Li–Liu double-Mellin residual contour identity** across the open strip
`59987 / 160000 < a < 1 / 2`. -/
theorem unconditional_residual_contour_integral {k : ℕ} (hN : 4 ≤ k + 2) (φ : TestWeight)
    {a : ℝ} (ha : stage2StripEdge < a) (ht : a < 1 / 2) :
    (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ x : ℝ, ∫ y : ℝ,
          (mellinMultiplier (k + 2) φ (mellinLine a x) *
            conj (mellinMultiplier (k + 2) φ (mellinLine a y))) *
          residualKernel (k + 2) (mellinLine a x) (mellinLine a y)) =
      ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) :=
  stage2_residual_contour_integral stage2DirichletZeroFree_unconditional hN φ ha ht

/-- Concrete specialization of `unconditional_residual_contour_integral` at abscissa `a = 3 / 8`. -/
theorem unconditional_residual_contour_integral_three_eighths {k : ℕ} (hN : 4 ≤ k + 2)
    (φ : TestWeight) :
    (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ x : ℝ, ∫ y : ℝ,
          (mellinMultiplier (k + 2) φ (mellinLine (3 / 8) x) *
            conj (mellinMultiplier (k + 2) φ (mellinLine (3 / 8) y))) *
          residualKernel (k + 2) (mellinLine (3 / 8) x) (mellinLine (3 / 8) y)) =
      ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) :=
  unconditional_residual_contour_integral hN φ
    (by unfold stage2StripEdge; norm_num) (by norm_num)

/-- **Unconditional compact self-adjoint arithmetic Hardy operator** on `hardySpace a b` for any
closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`. -/
def unconditionalHardyOperator {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    hardySpace a b →L[ℂ] hardySpace a b :=
  stage2HardyOperator stage2DirichletZeroFree_unconditional hN ha hab hb

theorem unconditionalHardyOperator_hilbertSchmidt {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (unconditionalHardyOperator hN ha hab hb).IsHilbertSchmidt :=
  stage2HardyOperator_hilbertSchmidt stage2DirichletZeroFree_unconditional hN ha hab hb

theorem unconditionalHardyOperator_compact {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    IsCompactOperator (unconditionalHardyOperator hN ha hab hb) :=
  stage2HardyOperator_compact stage2DirichletZeroFree_unconditional hN ha hab hb

theorem unconditionalHardyOperator_symmetric {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (unconditionalHardyOperator hN ha hab hb).IsSymmetric :=
  stage2HardyOperator_symmetric stage2DirichletZeroFree_unconditional hN ha hab hb

/-- **Unconditional Hardy-operator bound on the weighted Goldbach error** across
`[a, b] ⊂ (59987 / 160000, 1 / 2)`. -/
theorem unconditional_goldbach_error_le_hardyOperator (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (hN : 4 ≤ k + 2),
      |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
        C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN ha hab.le hb‖ :=
  goldbach_error_le_stage2HardyOperator stage2DirichletZeroFree_unconditional φ ha hab hb

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_character_contour_shift
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_characterMoment_integral
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_residual_contour_integral
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_residual_contour_integral_three_eighths
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.integral_norm_sq_quadBoundaryTest_eq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_hilbertSchmidt
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_symmetric
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_goldbach_error_le_hardyOperator
