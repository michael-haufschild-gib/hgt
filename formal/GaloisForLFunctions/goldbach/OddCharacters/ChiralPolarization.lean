import GaloisForLFunctions.goldbach.OddCharacters.Stage2LiLiuContour
import GaloisForLFunctions.goldbach.LiLiu.Spectral.EigenvalueProduct

/-!
# Chiral half-scale isotropic annihilation, split-lobe polarization, and doubled Hilbert–Schmidt budget

Dropping the reflection-symmetry hypothesis `φ (1 - u) = φ u` from `TestWeight` defines the class
`CentralProfile` of smooth `[0, 1]`-valued weights supported in `[1 / 3, 2 / 3]`. Across every
closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)` and every modulus `k + 2 ≥ 4`:

1. `integral_chiralSignedProfile_Ioi`, `chiralSignedBeta_mellin_identity`, and
   `unconditional_chiral_residual_contour_integral`: Fubini cancellation
   `∫_{y > 0} (2 C_ψ(y) - J_ψ(y)) dy = (∫ ψ)² - (∫ ψ)² = 0` removes the `ζ(w)` pole at `w = 1`
   without reflection symmetry, evaluating the double-Mellin residual integral of any
   `ψ : CentralProfile` at full Goldbach scale `N = k + 2` to
   `-correlation ψ (k + 2) - ∑'_{j ≥ 1} singularSeries (j * (k + 2)) * chiralSignedProfile ψ j`.
2. `unconditionalHardyOperator_leftChiral_isotropic` and
   `unconditionalHardyOperator_rightChiral_isotropic`: every left-chiral profile supported in
   `(1 / 3, 1 / 2)` and every right-chiral profile supported in `(1 / 2, 2 / 3)` produces an exact
   isotropic vector of `unconditionalHardyOperator` at full scale `N = k + 2`:
   `⟪v_-, T v_-⟫_ℂ = 0` and `⟪v_+, T v_+⟫_ℂ = 0`.
3. `chiral_goldbach_polarization`, `chiral_antisymmetric_quadratic_form`, and
   `chiral_goldbach_error_le_polarized_norm`: for any nonzero left-chiral `ψ` and its reflection
   `ψ.reflect`, `φ = splitTestWeight ψ` is an admissible symmetric `TestWeight` supported away from
   `1 / 2`, with `v(φ) = v_- + v_+` and
   `φ.mass * singularSeries N - correlation φ N = 2 * Re ⟪v_-, T v_+⟫_ℂ = -⟪v_- - v_+, T (v_- - v_+)⟫_ℂ`.
4. `exists_opposite_sign_eigenvalues` and `chiral_goldbach_error_sq_le_half_hsNormSq`: whenever
   `correlation φ N ≠ φ.mass * singularSeries N`, `unconditionalHardyOperator` possesses both a
   strictly positive and a strictly negative eigenvalue bounded away from `0` by the symmetric and
   antisymmetric Rayleigh quotients, yielding the doubled Hilbert–Schmidt budget
   `2 * |correlation φ N - φ.mass * singularSeries N| ^ 2 ≤ (‖v_-‖ ^ 2 + ‖v_+‖ ^ 2) ^ 2 * hsNormSq T`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.CubicEisenstein
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators ContDiff

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharChiral (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

/-! ## Symmetry-free central profiles, chiral lobes, and split-lobe test weights -/

/-- Smooth `[0, 1]`-valued weight supported in `[1 / 3, 2 / 3]` without reflection symmetry. -/
structure CentralProfile where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  values : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  supported : Function.support toFun ⊆ Icc (1 / 3 : ℝ) (2 / 3)

instance : CoeFun CentralProfile (fun _ => ℝ → ℝ) := ⟨CentralProfile.toFun⟩

/-- Forgetful coercion from a symmetric `TestWeight` to `CentralProfile`. -/
def _root_.GaloisForLFunctions.Goldbach.LiLiu.TestWeight.toCentralProfile
    (φ : TestWeight) : CentralProfile :=
  ⟨φ.toFun, φ.smooth, φ.values, φ.supported⟩

/-- Reflection `x ↦ ψ (1 - x)` across the Goldbach midpoint `1 / 2`. -/
def CentralProfile.reflect (ψ : CentralProfile) : CentralProfile where
  toFun x := ψ (1 - x)
  smooth := ψ.smooth.comp (contDiff_const.sub contDiff_id)
  values x := ψ.values (1 - x)
  supported := by
    intro x hx
    have h := ψ.supported hx
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

@[simp]
theorem CentralProfile.reflect_apply (ψ : CentralProfile) (x : ℝ) :
    ψ.reflect x = ψ (1 - x) := rfl

/-- Left-chiral profiles have open support strictly below the Goldbach midpoint `1 / 2`. -/
def IsLeftChiral (ψ : CentralProfile) : Prop :=
  Function.support ψ ⊆ Ioo (1 / 3 : ℝ) (1 / 2)

/-- Right-chiral profiles have open support strictly above the Goldbach midpoint `1 / 2`. -/
def IsRightChiral (ψ : CentralProfile) : Prop :=
  Function.support ψ ⊆ Ioo (1 / 2 : ℝ) (2 / 3)

theorem IsLeftChiral.reflect {ψ : CentralProfile} (h : IsLeftChiral ψ) :
    IsRightChiral ψ.reflect := by
  intro x hx
  have hx' := h hx
  exact ⟨by linarith only [hx'.2], by linarith only [hx'.1]⟩

theorem IsLeftChiral.disjoint_reflect {ψ : CentralProfile} (h : IsLeftChiral ψ) (x : ℝ) :
    ψ x = 0 ∨ ψ.reflect x = 0 := by
  by_cases hx : ψ x = 0
  · exact Or.inl hx
  · right
    by_contra hrx
    have h1 := (h hx).2
    have h2 := (h.reflect hrx).1
    linarith only [h1, h2]

/-- Symmetric split-lobe `TestWeight` `x ↦ ψ x + ψ (1 - x)` formed from a nonzero left-chiral lobe. -/
def splitTestWeight (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) : TestWeight where
  toFun x := ψ x + ψ (1 - x)
  smooth := ψ.smooth.add ψ.reflect.smooth
  values x := by
    rcases hleft.disjoint_reflect x with hx | hx
    · rw [hx, zero_add]
      exact ψ.values (1 - x)
    · change ψ (1 - x) = 0 at hx
      rw [hx, add_zero]
      exact ψ.values x
  supported := by
    intro x hx
    by_cases h1 : ψ x ≠ 0
    · exact ⟨(hleft h1).1.le, (hleft h1).2.le.trans (by norm_num)⟩
    · have h1' : ψ x = 0 := not_ne_iff.mp h1
      have h2 : ψ.reflect x ≠ 0 := fun h0 => by
        apply hx
        change ψ x + ψ (1 - x) = 0
        change ψ (1 - x) = 0 at h0
        rw [h1', h0, add_zero]
      exact ⟨(by norm_num : (1 / 3 : ℝ) ≤ 1 / 2).trans (hleft.reflect h2).1.le,
        (hleft.reflect h2).2.le⟩
  symmetric x := by
    rw [sub_sub_cancel, add_comm]
  nonzero := by
    obtain ⟨x, hx⟩ := hnz
    refine ⟨x, ?_⟩
    have hnn := (ψ.values (1 - x)).1
    have hpos : 0 < ψ x := lt_of_le_of_ne (ψ.values x).1 (Ne.symm hx)
    linarith only [hnn, hpos]

@[simp]
theorem splitTestWeight_apply (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) (x : ℝ) :
    splitTestWeight ψ hleft hnz x = ψ x + ψ (1 - x) := rfl

theorem splitTestWeight_midpoint_zero (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) :
    splitTestWeight ψ hleft hnz (1 / 2) = 0 := by
  have hz : ψ (1 / 2) = 0 := Function.notMem_support.mp fun h => (hleft h).2.ne rfl
  rw [splitTestWeight_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hz, add_zero]

theorem splitTestWeight_mass (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) :
    (splitTestWeight ψ hleft hnz).mass = 2 * ∫ u : ℝ, ψ u ^ 2 := by
  unfold TestWeight.mass
  have hc2 : HasCompactSupport (fun u : ℝ => ψ u ^ 2) :=
    HasCompactSupport.intro isCompact_Icc fun u hx => by
      have h0 : ψ u = 0 := Function.notMem_support.mp fun hu => hx (ψ.supported hu)
      simp [h0]
  have hi1 : Integrable (fun u : ℝ => ψ u ^ 2) :=
    (ψ.smooth.continuous.pow 2).integrable_of_hasCompactSupport hc2
  have hi2 : Integrable (fun u : ℝ => ψ (1 - u) ^ 2) :=
    hi1.comp_sub_left 1
  have hpt : ∀ u : ℝ, splitTestWeight ψ hleft hnz u ^ 2 = ψ u ^ 2 + ψ (1 - u) ^ 2 := by
    intro u
    rw [splitTestWeight_apply]
    rcases hleft.disjoint_reflect u with hu | hu
    · rw [hu, zero_add, zero_pow two_ne_zero, zero_add]
    · simp only [CentralProfile.reflect_apply] at hu
      rw [hu, add_zero, zero_pow two_ne_zero, add_zero]
  simp_rw [hpt]
  rw [integral_add hi1 hi2, integral_sub_left_eq_self (fun u : ℝ => ψ u ^ 2) volume 1]
  ring

/-- Concrete unconditional left-chiral smooth bump centered at `5 / 12` with outer radius `1 / 18`,
supported inside `(13 / 36, 17 / 36) ⊂ (1 / 3, 1 / 2)`. -/
def leftChiralBump : CentralProfile := by
  let b : ContDiffBump (5 / 12 : ℝ) := ⟨1 / 36, 1 / 18, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
  rw [b.support_eq]
  intro u hu
  change dist u (5 / 12) < 1 / 18 at hu
  rw [Real.dist_eq, abs_lt] at hu
  exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

theorem isLeftChiral_leftChiralBump : IsLeftChiral leftChiralBump := by
  let b : ContDiffBump (5 / 12 : ℝ) := ⟨1 / 36, 1 / 18, by norm_num, by norm_num⟩
  change Function.support b ⊆ Ioo (1 / 3 : ℝ) (1 / 2)
  rw [b.support_eq]
  intro u hu
  change dist u (5 / 12) < 1 / 18 at hu
  rw [Real.dist_eq, abs_lt] at hu
  exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

theorem leftChiralBump_nonzero : ∃ x : ℝ, leftChiralBump x ≠ 0 := by
  let b : ContDiffBump (5 / 12 : ℝ) := ⟨1 / 36, 1 / 18, by norm_num, by norm_num⟩
  exact ⟨5 / 12, (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne'⟩

/-- Concrete split-lobe `TestWeight` vanishing identically on `[17 / 36, 19 / 36]` around `1 / 2`. -/
def splitCentralBump : TestWeight :=
  splitTestWeight leftChiralBump isLeftChiral_leftChiralBump leftChiralBump_nonzero

/-! ## Symmetry-free Mellin companions, boundary tests, and Hardy vectors -/

/-- Mellin companion `u ↦ √u ψ(u)` of a `CentralProfile`. -/
def chiralCompanion (ψ : CentralProfile) : ℝ → ℂ :=
  Vstar (fun u => (ψ u : ℂ))

private lemma chiralCast_support (ψ : CentralProfile) :
    Function.support (fun u => (ψ u : ℂ)) ⊆ Icc (1 / 3 : ℝ) (2 / 3) :=
  fun _ hu => ψ.supported fun he => hu (by simp [he])

theorem chiralCompanion_support (ψ : CentralProfile) :
    Function.support (chiralCompanion ψ) ⊆ Icc (1 / 3 : ℝ) (2 / 3) :=
  Vstar_support _ _ _ (chiralCast_support ψ)

theorem chiralCompanion_smooth (ψ : CentralProfile) :
    ContDiff ℝ ∞ (chiralCompanion ψ) :=
  Vstar_contDiff _ _ _ (by norm_num) (chiralCast_support ψ)
    (Complex.ofRealCLM.contDiff.comp ψ.smooth)

theorem mellin_chiralCompanion_differentiable (ψ : CentralProfile) :
    Differentiable ℂ (mellin (chiralCompanion ψ)) :=
  compact_source_mellin_differentiable _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ)

theorem chiralCompanion_inversion (ψ : CentralProfile) (σ x : ℝ) (hx : 0 < x) :
    chiralCompanion ψ x = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ (-((σ : ℂ) + t * I)) * mellin (chiralCompanion ψ) ((σ : ℂ) + t * I) :=
  compactMellin_inversion _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) σ x hx

/-- Scaled Mellin multiplier `N^s · M(chiralCompanion ψ)(s)` without reflection symmetry. -/
def chiralMellinMultiplier (N : ℕ) (ψ : CentralProfile) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * mellin (chiralCompanion ψ) s

theorem mellin_chiralCompanion_conj (ψ : CentralProfile) (s : ℂ) :
    mellin (chiralCompanion ψ) (conj s) = conj (mellin (chiralCompanion ψ) s) := by
  simp only [mellin, smul_eq_mul, ← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change (x : ℂ) ^ (conj s - 1) * chiralCompanion ψ x =
    conj ((x : ℂ) ^ (s - 1) * chiralCompanion ψ x)
  rw [map_mul, show conj s - 1 = conj (s - 1) by simp,
    _root_.RHTower.GaussZeroSum.ofReal_cpow_conj hx]
  simp [chiralCompanion, Vstar]

theorem chiralMellinMultiplier_conj (N : ℕ) (hN : 0 < N) (ψ : CentralProfile) (s : ℂ) :
    chiralMellinMultiplier N ψ (conj s) = conj (chiralMellinMultiplier N ψ s) := by
  rw [chiralMellinMultiplier, chiralMellinMultiplier, mellin_chiralCompanion_conj, map_mul]
  congr 1
  simpa only [Complex.ofReal_natCast] using
    _root_.RHTower.GaussZeroSum.ofReal_cpow_conj (Nat.cast_pos.mpr hN) s

theorem chiralMellinMultiplier_continuous (N : ℕ) (hN : 0 < N) (ψ : CentralProfile) :
    Continuous (chiralMellinMultiplier N ψ) :=
  (continuous_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN.ne'))).mul
    (mellin_chiralCompanion_differentiable ψ).continuous

theorem chiralMellinMultiplier_integrable (N : ℕ) (hN : 0 < N) (ψ : CentralProfile) (σ : ℝ) :
    Integrable (fun t => chiralMellinMultiplier N ψ (mellinLine σ t)) := by
  have hm := compactMellin_vertical_integrable _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) σ
  simpa only [chiralMellinMultiplier, mellinLine, Complex.ofReal_natCast] using
    vertical_power_mul_integrable _ hm (N : ℝ) σ (Nat.cast_pos.mpr hN)

theorem chiralMellinMultiplier_linear_integrable (N : ℕ) (hN : 0 < N)
    (ψ : CentralProfile) (σ : ℝ) :
    Integrable (fun t : ℝ => (1 + |t|) * ‖chiralMellinMultiplier N ψ (mellinLine σ t)‖) := by
  obtain ⟨D, _hD, hd⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) σ σ 3
  have hc : Continuous (mellinLine σ) := mellinLine_continuous σ
  have hv := ((chiralMellinMultiplier_continuous N hN ψ).comp hc).norm
  have hl : Continuous (fun t : ℝ => 1 + |t|) := continuous_const.add continuous_abs
  let P := (N : ℝ) ^ σ
  have hP : 0 < P := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  apply (integrable_inv_one_add_sq.const_mul (P * D)).mono' (hl.mul hv).aestronglyMeasurable
  filter_upwards with t
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith only [sq_abs t, abs_nonneg t]
  have hM : (1 + |t|) ^ 3 * ‖mellin (chiralCompanion ψ) (mellinLine σ t)‖ ≤ D :=
    hd σ ⟨le_rfl, le_rfl⟩ t
  have hpow : ‖(N : ℂ) ^ mellinLine σ t‖ = P := by
    simp [mellinLine, P, Complex.norm_natCast_cpow_of_pos hN]
  change ‖(1 + |t|) * ‖chiralMellinMultiplier N ψ (mellinLine σ t)‖‖ ≤ P * D * (1 + t ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), chiralMellinMultiplier, norm_mul, hpow]
  calc
    (1 + |t|) * (P * ‖mellin (chiralCompanion ψ) (mellinLine σ t)‖) * (1 + t ^ 2)
      ≤ (1 + |t|) * (P * ‖mellin (chiralCompanion ψ) (mellinLine σ t)‖) * (1 + |t|) ^ 2 := by
        gcongr
    _ = P * ((1 + |t|) ^ 3 * ‖mellin (chiralCompanion ψ) (mellinLine σ t)‖) := by ring
    _ ≤ P * D := mul_le_mul_of_nonneg_left hM hP.le

/-- Quadratic-damped boundary test `V_{N, ψ}(a + it) · (1 + a + it)²` for `ψ : CentralProfile`. -/
def chiralQuadBoundaryTest (ψ : CentralProfile) (N : ℕ) (a t : ℝ) : ℂ :=
  chiralMellinMultiplier N ψ (mellinLine a t) * (1 + mellinLine a t) ^ 2

theorem chiralQuadBoundaryTest_continuous (ψ : CentralProfile) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    Continuous (chiralQuadBoundaryTest ψ N a) := by
  unfold chiralQuadBoundaryTest
  exact ((chiralMellinMultiplier_continuous N hN ψ).comp (mellinLine_continuous a)).mul
    ((continuous_const.add (mellinLine_continuous a)).pow 2)

theorem chiralQuadBoundaryTest_memLp (ψ : CentralProfile) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    MemLp (chiralQuadBoundaryTest ψ N a) 2 volume := by
  obtain ⟨D, _hD, hd⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) a a 3
  have hc := chiralQuadBoundaryTest_continuous ψ hN a
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hg : Integrable (fun t : ℝ =>
      (((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2) * (1 + |t|) ^ (-2 : ℝ)) :=
    (HTGeometry.TestFunctionPerron.integrable_one_add_abs_rpow (by norm_num)).const_mul _
  apply hg.mono' (hc.norm.pow 2).aestronglyMeasurable
  filter_upwards with t
  have hp : 0 < 1 + |t| := by positivity
  have h1s : ‖1 + mellinLine a t‖ ≤ (1 + |a| + 1) * (1 + |t|) := by
    have htri1 := norm_add_le (1 : ℂ) (mellinLine a t)
    have htri2 := norm_add_le (a : ℂ) ((t : ℂ) * I)
    simp only [mellinLine, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at htri1 htri2 ⊢
    nlinarith only [htri1, htri2, abs_nonneg a, abs_nonneg t]
  have h1s_sq : ‖1 + mellinLine a t‖ ^ 2 ≤ (1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2 := by
    calc
      ‖1 + mellinLine a t‖ ^ 2
        ≤ ((1 + |a| + 1) * (1 + |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1s 2
      _ = (1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2 := by ring
  have hM : (1 + |t|) ^ 3 * ‖mellin (chiralCompanion ψ) (mellinLine a t)‖ ≤ D :=
    hd a ⟨le_rfl, le_rfl⟩ t
  have hpt : (1 + |t|) * ‖chiralQuadBoundaryTest ψ N a t‖ ≤
      (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) := by
    unfold chiralQuadBoundaryTest chiralMellinMultiplier
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos hN, mellinLine_re]
    calc
      (1 + |t|) * ((N : ℝ) ^ a * ‖mellin (chiralCompanion ψ) (mellinLine a t)‖ *
          ‖1 + mellinLine a t‖ ^ 2)
        ≤ (1 + |t|) * ((N : ℝ) ^ a * ‖mellin (chiralCompanion ψ) (mellinLine a t)‖ *
            ((1 + |a| + 1) ^ 2 * (1 + |t|) ^ 2)) := by gcongr
      _ = (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 *
            ((1 + |t|) ^ 3 * ‖mellin (chiralCompanion ψ) (mellinLine a t)‖)) := by ring
      _ ≤ (N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
  rw [mul_comm] at hpt
  have hs := pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀ hp).mpr hpt) 2
  change ‖‖chiralQuadBoundaryTest ψ N a t‖ ^ 2‖ ≤
    ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2 * (1 + |t|) ^ (-2 : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖chiralQuadBoundaryTest ψ N a t‖ ^ 2
      ≤ ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D) / (1 + |t|)) ^ 2 := hs
    _ = ((N : ℝ) ^ a * ((1 + |a| + 1) ^ 2 * D)) ^ 2 * (1 + |t|) ^ (-2 : ℝ) := by
        rw [div_pow, div_eq_mul_inv,
          show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_two]

theorem conjugateChiralQuadBoundaryTest_memLp (ψ : CentralProfile) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    MemLp (fun t => conj (chiralQuadBoundaryTest ψ N a t)) 2 volume := by
  have hi := chiralQuadBoundaryTest_memLp ψ hN a
  exact hi.of_le (continuous_conj.comp_aestronglyMeasurable hi.1)
    (Eventually.of_forall fun t => (RCLike.norm_conj _).le)

/-- Projected Hardy boundary vector of `ψ : CentralProfile` at full target scale `N`. -/
def chiralHardyVector (ψ : CentralProfile) (N : ℕ) (hN : 0 < N)
    {a b : ℝ} (hab : a < b) : hardySpace a b :=
  let hm : Measurable (fun t => conj (chiralQuadBoundaryTest ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hN a).measurable
  let hi := conjugateChiralQuadBoundaryTest_memLp ψ hN a
  (1 / (2 * Real.pi) : ℂ) •
    (hardySpace a b).orthogonalProjectionOnto
      ((leftLift_memLp hab hm hi).toLp
        (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t))))

theorem mellin_chiralCompanion_integrable (ψ : CentralProfile) (s : ℂ) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • chiralCompanion ψ x) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • chiralCompanion ψ x)
      (Icc (1 / 3 : ℝ) (2 / 3)) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hx.1).ne'
    exact ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx0)).smul
      (chiralCompanion_smooth ψ).continuous.continuousAt).continuousWithinAt
  have hint_Icc : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • chiralCompanion ψ x)
      (Icc (1 / 3 : ℝ) (2 / 3)) :=
    hcont.integrableOn_compact isCompact_Icc
  refine (hint_Icc.integrable_indicator measurableSet_Icc).integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx
  by_cases hmem : x ∈ Icc (1 / 3 : ℝ) (2 / 3)
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have h0 : chiralCompanion ψ x = 0 :=
      Function.notMem_support.mp fun hs => hmem (chiralCompanion_support ψ hs)
    rw [h0, smul_zero]

theorem chiralHardyVector_splitTestWeight_eq_add (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    chiralHardyVector (splitTestWeight ψ hleft hnz).toCentralProfile N hN hab =
      chiralHardyVector ψ N hN hab + chiralHardyVector ψ.reflect N hN hab := by
  let φ := splitTestWeight ψ hleft hnz
  have hcomp : chiralCompanion φ.toCentralProfile =
      fun u => chiralCompanion ψ u + chiralCompanion ψ.reflect u := by
    ext u
    change (Real.sqrt u : ℂ) * ((ψ u + ψ (1 - u) : ℝ) : ℂ) =
      (Real.sqrt u : ℂ) * (ψ u : ℂ) + (Real.sqrt u : ℂ) * (ψ (1 - u) : ℂ)
    push_cast
    ring
  have hmellin : ∀ s : ℂ, mellin (chiralCompanion φ.toCentralProfile) s =
      mellin (chiralCompanion ψ) s + mellin (chiralCompanion ψ.reflect) s := by
    intro s
    simp only [mellin, hcomp, smul_add]
    exact integral_add (mellin_chiralCompanion_integrable ψ s)
      (mellin_chiralCompanion_integrable ψ.reflect s)
  have htest : ∀ t : ℝ, conj (chiralQuadBoundaryTest φ.toCentralProfile N a t) =
      conj (chiralQuadBoundaryTest ψ N a t) +
        conj (chiralQuadBoundaryTest ψ.reflect N a t) := by
    intro t
    simp only [chiralQuadBoundaryTest, chiralMellinMultiplier, hmellin, map_mul, map_add]
    ring
  have hlift : leftLift a (fun t => conj (chiralQuadBoundaryTest φ.toCentralProfile N a t)) =
      leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)) +
        leftLift a (fun t => conj (chiralQuadBoundaryTest ψ.reflect N a t)) := by
    ext z
    by_cases hz : z.re = a <;> simp [leftLift, hz, htest]
  let hmφ : Measurable (fun t => conj (chiralQuadBoundaryTest φ.toCentralProfile N a t)) :=
    continuous_conj.measurable.comp
      (chiralQuadBoundaryTest_continuous φ.toCentralProfile hN a).measurable
  let hm1 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hN a).measurable
  let hm2 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ.reflect N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ.reflect hN a).measurable
  let hiφ := leftLift_memLp hab hmφ (conjugateChiralQuadBoundaryTest_memLp φ.toCentralProfile hN a)
  let hi1 := leftLift_memLp hab hm1 (conjugateChiralQuadBoundaryTest_memLp ψ hN a)
  let hi2 := leftLift_memLp hab hm2 (conjugateChiralQuadBoundaryTest_memLp ψ.reflect hN a)
  have htoLp : hiφ.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest φ.toCentralProfile N a t))) =
      hi1.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t))) +
        hi2.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ.reflect N a t))) := by
    rw [← MemLp.toLp_add hi1 hi2]
    exact MemLp.toLp_congr hiφ (hi1.add hi2) (Eventually.of_forall (congrFun hlift))
  unfold chiralHardyVector
  change (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hiφ.toLp _) =
    (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hi1.toLp _) +
      (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hi2.toLp _)
  rw [htoLp, map_add, smul_add]

/-! ## Symmetry-free Beta–Mellin identity and removable `ζ(1)` pole -/

/-- Oriented real self-convolution: `d = 1` is `J_ψ(y) = ∫ ψ(r) ψ(y - r) dr`,
`d = -1` is `C_ψ(y) = ∫ ψ(r) ψ(r - y) dr`. -/
def chiralOrientedProfile (ψ : CentralProfile) (d y : ℝ) : ℝ :=
  ∫ r : ℝ, ψ r * ψ (d * (y - r))

/-- Symmetry-free signed continuous profile `2 C_ψ(y) - J_ψ(y)`. -/
def chiralSignedProfile (ψ : CentralProfile) (y : ℝ) : ℝ :=
  2 * chiralOrientedProfile ψ (-1) y - chiralOrientedProfile ψ 1 y

theorem chiralOrientedProfile_smooth (ψ : CentralProfile) {d : ℝ} (hd : d ^ 2 = 1) :
    ContDiff ℝ ∞ (chiralOrientedProfile ψ d) := by
  have hc : HasCompactSupport ψ.toFun := HasCompactSupport.intro isCompact_Icc
    fun _ hx => Function.notMem_support.mp fun hu => hx (ψ.supported hu)
  rcases sq_eq_one_iff.mp hd with rfl | rfl
  · have hconv : chiralOrientedProfile ψ 1 =
        fun y => ∫ r : ℝ, ψ r * ψ (y - r) := by
      ext y; simp [chiralOrientedProfile]
    rw [hconv]
    exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      ψ.smooth.continuous.locallyIntegrable ψ.smooth
  · have hc_refl : HasCompactSupport ψ.reflect.toFun := HasCompactSupport.intro isCompact_Icc
      fun _ hx => Function.notMem_support.mp fun hu => hx (ψ.reflect.supported hu)
    have hconv : chiralOrientedProfile ψ (-1) =
        (fun z => ∫ r : ℝ, ψ r * ψ.reflect (z - r)) ∘ fun y => 1 + y := by
      ext y
      dsimp only [Function.comp_apply, chiralOrientedProfile, CentralProfile.reflect_apply]
      congr 1
      ext r
      rw [show 1 - (1 + y - r) = -1 * (y - r) by ring]
    rw [hconv]
    exact (hc_refl.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      ψ.smooth.continuous.locallyIntegrable ψ.reflect.smooth).comp
        (contDiff_const.add contDiff_id)

theorem chiralSignedProfile_smooth (ψ : CentralProfile) :
    ContDiff ℝ ∞ (chiralSignedProfile ψ) :=
  (contDiff_const.mul (chiralOrientedProfile_smooth ψ (by norm_num))).sub
    (chiralOrientedProfile_smooth ψ (by norm_num))

private lemma chiralOrientedProfile_add_zero (ψ : CentralProfile) {y : ℝ}
    (hy : y ∉ Icc (2 / 3 : ℝ) (4 / 3)) :
    chiralOrientedProfile ψ 1 y = 0 := by
  unfold chiralOrientedProfile
  apply integral_eq_zero_of_ae
  filter_upwards with r
  by_contra! h
  obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp h
  have a := ψ.supported hr
  rw [one_mul] at hs
  have b := ψ.supported hs
  exact hy ⟨by linarith only [a.1, b.1], by linarith only [a.2, b.2]⟩

private lemma chiralOrientedProfile_sub_zero (ψ : CentralProfile) {y : ℝ}
    (hy : y ∉ Icc (-1 / 3 : ℝ) (1 / 3)) :
    chiralOrientedProfile ψ (-1) y = 0 := by
  unfold chiralOrientedProfile
  apply integral_eq_zero_of_ae
  filter_upwards with r
  by_contra! h
  obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp h
  have a := ψ.supported hr
  have b := ψ.supported hs
  exact hy ⟨by linarith only [a.1, b.2], by linarith only [a.2, b.1]⟩

private lemma chiralOrientedProfile_sub_even (ψ : CentralProfile) (y : ℝ) :
    chiralOrientedProfile ψ (-1) (-y) = chiralOrientedProfile ψ (-1) y := by
  unfold chiralOrientedProfile
  rw [← integral_sub_right_eq_self (fun r : ℝ => ψ r * ψ (-1 * (-y - r))) y]
  apply integral_congr_ae
  filter_upwards with r
  rw [show -1 * (-y - (r - y)) = r by ring, show r - y = -1 * (y - r) by ring, mul_comm]

theorem chiralSignedProfile_zero_above (ψ : CentralProfile) {y : ℝ} (hy : 3 / 2 < y) :
    chiralSignedProfile ψ y = 0 := by
  rw [chiralSignedProfile,
    chiralOrientedProfile_sub_zero ψ (fun h => by linarith only [h.2, hy]),
    chiralOrientedProfile_add_zero ψ (fun h => by linarith only [h.2, hy]),
    mul_zero, sub_zero]

/-- **Symmetry-free removable-pole cancellation:** `∫_{y > 0} (2 C_ψ(y) - J_ψ(y)) dy = 0`
for every `ψ : CentralProfile` without reflection symmetry. -/
theorem integral_chiralSignedProfile_Ioi (ψ : CentralProfile) :
    (∫ y in Ioi (0 : ℝ), chiralSignedProfile ψ y) = 0 := by
  have hc : HasCompactSupport ψ.toFun := HasCompactSupport.intro isCompact_Icc
    fun _ hx => Function.notMem_support.mp fun hu => hx (ψ.supported hu)
  have hψ_int : Integrable ψ.toFun := ψ.smooth.continuous.integrable_of_hasCompactSupport hc
  let I : ℝ := ∫ u : ℝ, ψ u
  have hJ_all : (∫ y : ℝ, chiralOrientedProfile ψ 1 y) = I ^ 2 := by
    let F : ℝ × ℝ → ℝ := fun p => ψ p.2 * ψ (p.1 - p.2)
    have hF_swap : Integrable (fun p : ℝ × ℝ => ψ p.1 * ψ (p.2 - p.1)) := by
      have hcont_F : Continuous (fun p : ℝ × ℝ => ψ p.1 * ψ (p.2 - p.1)) :=
        (ψ.smooth.continuous.comp continuous_fst).mul
          (ψ.smooth.continuous.comp (continuous_snd.sub continuous_fst))
      refine (integrable_prod_iff hcont_F.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact Eventually.of_forall fun r => (hψ_int.comp_sub_right r).const_mul (ψ r)
      · have heq : (fun r : ℝ => ∫ y : ℝ, ‖ψ r * ψ (y - r)‖) =
            fun r : ℝ => ‖ψ r‖ * ∫ u : ℝ, ‖ψ u‖ := by
          ext r
          simp_rw [norm_mul]
          rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => ‖ψ u‖) r]
        rw [heq]
        exact hψ_int.norm.mul_const _
    have hF_int : Integrable F := hF_swap.swap
    calc
      (∫ y : ℝ, chiralOrientedProfile ψ 1 y)
        = ∫ y : ℝ, ∫ r : ℝ, ψ r * ψ (y - r) := by simp [chiralOrientedProfile]
      _ = ∫ r : ℝ, ∫ y : ℝ, ψ r * ψ (y - r) := integral_integral_swap hF_int
      _ = ∫ r : ℝ, ψ r * I := by
          refine integral_congr_ae (Eventually.of_forall fun r => ?_)
          dsimp only
          rw [integral_const_mul, integral_sub_right_eq_self ψ.toFun r]
      _ = I ^ 2 := by rw [integral_mul_const, sq]
  have hJ_Ioi : (∫ y in Ioi (0 : ℝ), chiralOrientedProfile ψ 1 y) = I ^ 2 := by
    rw [← hJ_all]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hy0 : y ≤ 0 := not_lt.mp hy
    exact chiralOrientedProfile_add_zero ψ fun h => by linarith only [h.1, hy0]
  have hC_all : (∫ y : ℝ, chiralOrientedProfile ψ (-1) y) = I ^ 2 := by
    let G : ℝ × ℝ → ℝ := fun p => ψ p.2 * ψ (p.2 - p.1)
    have hG_swap : Integrable (fun p : ℝ × ℝ => ψ p.1 * ψ (p.1 - p.2)) := by
      have hcont_G : Continuous (fun p : ℝ × ℝ => ψ p.1 * ψ (p.1 - p.2)) :=
        (ψ.smooth.continuous.comp continuous_fst).mul
          (ψ.smooth.continuous.comp (continuous_fst.sub continuous_snd))
      refine (integrable_prod_iff hcont_G.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · exact Eventually.of_forall fun r => (hψ_int.comp_sub_left r).const_mul (ψ r)
      · have heq : (fun r : ℝ => ∫ y : ℝ, ‖ψ r * ψ (r - y)‖) =
            fun r : ℝ => ‖ψ r‖ * ∫ u : ℝ, ‖ψ u‖ := by
          ext r
          simp_rw [norm_mul]
          rw [integral_const_mul, integral_sub_left_eq_self (fun u : ℝ => ‖ψ u‖) volume r]
        rw [heq]
        exact hψ_int.norm.mul_const _
    have hG_int : Integrable G := hG_swap.swap
    calc
      (∫ y : ℝ, chiralOrientedProfile ψ (-1) y)
        = ∫ y : ℝ, ∫ r : ℝ, ψ r * ψ (r - y) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          unfold chiralOrientedProfile
          congr 1; ext r; rw [show -1 * (y - r) = r - y by ring]
      _ = ∫ r : ℝ, ∫ y : ℝ, ψ r * ψ (r - y) := integral_integral_swap hG_int
      _ = ∫ r : ℝ, ψ r * I := by
          refine integral_congr_ae (Eventually.of_forall fun r => ?_)
          dsimp only
          rw [integral_const_mul, integral_sub_left_eq_self ψ.toFun volume r]
      _ = I ^ 2 := by rw [integral_mul_const, sq]
  have hC_cont : Continuous (chiralOrientedProfile ψ (-1)) :=
    (chiralOrientedProfile_smooth ψ (by norm_num)).continuous
  have hC_Ioi : (∫ y in Ioi (0 : ℝ), chiralOrientedProfile ψ (-1) y) =
      ∫ y in (0 : ℝ)..2, chiralOrientedProfile ψ (-1) y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
    intro y hy
    have h2 : 2 < y := lt_of_not_ge fun h => hy.2 ⟨hy.1, h⟩
    exact chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, h2]
  have hC_full_int : (∫ y : ℝ, chiralOrientedProfile ψ (-1) y) =
      ∫ y in (-2 : ℝ)..2, chiralOrientedProfile ψ (-1) y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_cases hle : y ≤ -2
    · exact chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.1, hle]
    · have hgt : 2 < y := lt_of_not_ge fun h2 => hy ⟨lt_of_not_ge hle, h2⟩
      exact chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, hgt]
  have hC_split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-2 : ℝ)) (b := 0) (c := 2) (hC_cont.intervalIntegrable ..) (hC_cont.intervalIntegrable ..)
  have hC_neg : (∫ y in (-2 : ℝ)..0, chiralOrientedProfile ψ (-1) y) =
      ∫ y in (0 : ℝ)..2, chiralOrientedProfile ψ (-1) y := by
    calc
      (∫ y in (-2 : ℝ)..0, chiralOrientedProfile ψ (-1) y)
        = ∫ y in (-2 : ℝ)..0, chiralOrientedProfile ψ (-1) (-y) :=
          intervalIntegral.integral_congr fun y _ => (chiralOrientedProfile_sub_even ψ y).symm
      _ = ∫ y in (0 : ℝ)..2, chiralOrientedProfile ψ (-1) y := by
          rw [intervalIntegral.integral_comp_neg]
          norm_num
  have h2C : 2 * (∫ y in Ioi (0 : ℝ), chiralOrientedProfile ψ (-1) y) = I ^ 2 := by
    linarith only [hC_all, hC_Ioi, hC_full_int, hC_split, hC_neg]
  have hJ_cont : Continuous (chiralOrientedProfile ψ 1) :=
    (chiralOrientedProfile_smooth ψ (by norm_num)).continuous
  have hJ_intOn : IntegrableOn (chiralOrientedProfile ψ 1) (Ioi 0) := by
    refine ((hJ_cont.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator
      measurableSet_Icc).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases hm : y ∈ Icc (0 : ℝ) 2
    · simp [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have h2 : 2 < y := lt_of_not_ge fun h => hm ⟨hy.le, h⟩
      exact (chiralOrientedProfile_add_zero ψ fun h => by linarith only [h.2, h2]).symm
  have hC_intOn : IntegrableOn (chiralOrientedProfile ψ (-1)) (Ioi 0) := by
    refine ((hC_cont.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator
      measurableSet_Icc).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    by_cases hm : y ∈ Icc (0 : ℝ) 2
    · simp [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have h2 : 2 < y := lt_of_not_ge fun h => hm ⟨hy.le, h⟩
      exact (chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, h2]).symm
  unfold chiralSignedProfile
  rw [integral_sub (hC_intOn.const_mul 2) hJ_intOn, integral_const_mul, h2C, hJ_Ioi, sub_self]

/-- Mellin transform of `chiralSignedProfile ψ`. -/
def chiralProfileMellin (ψ : CentralProfile) : ℂ → ℂ :=
  mellin (fun t => (chiralSignedProfile ψ t : ℂ))

theorem chiralProfileMellin_one (ψ : CentralProfile) : chiralProfileMellin ψ 1 = 0 := by
  simp only [chiralProfileMellin, mellin, sub_self, Complex.cpow_zero, one_smul,
    integral_complex_ofReal, integral_chiralSignedProfile_Ioi, Complex.ofReal_zero]

theorem chiralSignedProfile_mellinConvergent (ψ : CentralProfile) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x => (chiralSignedProfile ψ x : ℂ)) s := by
  have hc : Continuous (fun x => (chiralSignedProfile ψ x : ℂ)) :=
    continuous_ofReal.comp (chiralSignedProfile_smooth ψ).continuous
  have he : (fun x => (chiralSignedProfile ψ x : ℂ)) =ᶠ[atTop] fun _ => 0 :=
    (eventually_gt_atTop (3 / 2 : ℝ)).mono fun _ hx => by
      simp [chiralSignedProfile_zero_above ψ hx]
  apply mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (he.isBigO.trans (Asymptotics.isBigO_zero _ _)) (by linarith only) _ hs
  simpa only [neg_zero, Real.rpow_zero] using
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

theorem chiralProfileMellin_differentiableAt (ψ : CentralProfile) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (chiralProfileMellin ψ) w := by
  have hc : Continuous (fun x => (chiralSignedProfile ψ x : ℂ)) :=
    continuous_ofReal.comp (chiralSignedProfile_smooth ψ).continuous
  have he : (fun x => (chiralSignedProfile ψ x : ℂ)) =ᶠ[atTop] fun _ => 0 :=
    (eventually_gt_atTop (3 / 2 : ℝ)).mono fun _ hx => by
      simp [chiralSignedProfile_zero_above ψ hx]
  exact mellin_differentiableAt_of_isBigO_rpow (a := w.re + 1) (b := 0)
    (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (he.isBigO.trans (Asymptotics.isBigO_zero _ _))
    (by linarith only)
    (by
      simpa only [neg_zero, Real.rpow_zero] using
        (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ) hw

private lemma truncatedMellin_step_chiral (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (h2 : f 2 = 0)
    {s : ℂ} (hs : 0 < s.re) :
    s * (∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s - 1) * f x) =
      -∫ x in (0 : ℝ)..2, (x : ℂ) ^ ((s + 1) - 1) * deriv f x := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at hs
  have hc : Continuous (fun x : ℝ => (x : ℂ) ^ s) :=
    continuous_iff_continuousAt.mpr fun x => continuousAt_ofReal_cpow_const x s (Or.inl hs)
  have hd := (contDiff_infty_iff_deriv.mp hf).1
  have hdc := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hp : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_cpow'
      (by simp only [Complex.sub_re, Complex.one_re]; linarith only [hs])
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 2) hc.continuousOn hf.continuous.continuousOn
    (u' := fun x : ℝ => s * (x : ℂ) ^ (s - 1)) (v' := deriv f)
    (fun x hx => hasDerivAt_ofReal_cpow_const (by simpa using hx.1.ne') hs0)
    (fun x _ => (hd x).hasDerivAt) (hp.const_mul s) (hdc.intervalIntegrable ..)
  simp only [h2, mul_zero, ofReal_zero, zero_cpow hs0, zero_mul, sub_zero, zero_sub,
    mul_assoc, intervalIntegral.integral_const_mul] at H
  simpa only [add_sub_cancel_right, neg_neg] using congrArg Neg.neg H.symm

theorem chiralProfileMellin_height_bound (ψ : CentralProfile) {b : ℝ} (_hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → s.re ≤ b → 1 ≤ |s.im| →
      |s.im| ^ 3 * ‖chiralProfileMellin ψ s‖ ≤ C := by
  let prof : ℝ → ℂ := fun x => (chiralSignedProfile ψ x : ℂ)
  have hprof : ContDiff ℝ ∞ prof :=
    Complex.ofRealCLM.contDiff.comp (chiralSignedProfile_smooth ψ)
  have hf := hprof.continuous_iteratedDeriv 3 (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 2) hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  refine ⟨2 * (2 ^ (b + 2) * M), by positivity, ?_⟩
  intro s hs hs' _ht
  have he : prof =ᶠ[𝓝 (2 : ℝ)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)] with x hx
    simp [prof, chiralSignedProfile_zero_above ψ hx]
  have he1 := he.deriv
  have he2 := he1.deriv
  have hf1 := (contDiff_infty_iff_deriv.mp hprof).2
  have hf2 := (contDiff_infty_iff_deriv.mp hf1).2
  have h0 := truncatedMellin_step_chiral _ hprof he.eq_of_nhds hs
  have h1 := truncatedMellin_step_chiral _ hf1 (by simpa using he1.eq_of_nhds) (s := s + 1)
    (by simpa using show 0 < s.re + 1 by linarith only [hs])
  have h2 := truncatedMellin_step_chiral _ hf2 (by simpa using he2.eq_of_nhds) (s := s + 2)
    (by simpa using show 0 < s.re + 2 by linarith only [hs])
  have hinterval : chiralProfileMellin ψ s = ∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s - 1) * prof x := by
    rw [chiralProfileMellin, mellin, intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [smul_eq_mul]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
    intro x hx
    have hx2 : 2 < x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    change (x : ℂ) ^ (s - 1) * (chiralSignedProfile ψ x : ℂ) = 0
    rw [chiralSignedProfile_zero_above ψ (by linarith only [hx2] : 3 / 2 < x),
      Complex.ofReal_zero, mul_zero]
  have hthird : s * (s + 1) * (s + 2) * chiralProfileMellin ψ s =
      -∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s + 2) * iteratedDeriv 3 prof x := by
    rw [hinterval]
    simp only [add_sub_cancel_right] at h0 h1 h2
    rw [show s + 2 - 1 = s + 1 by ring] at h2
    calc
      s * (s + 1) * (s + 2) * (∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s - 1) * prof x)
        = (s + 2) * ((s + 1) * (s * ∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s - 1) * prof x)) := by ring
      _ = (s + 2) * ∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s + 1) * deriv (deriv prof) x := by
          rw [h0, mul_neg, h1, neg_neg]
      _ = -∫ x in (0 : ℝ)..2, (x : ℂ) ^ (s + 2) * iteratedDeriv 3 prof x := by
          rw [h2]
          simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hpo : 0 < (s + 2).re := by simp; linarith only [hs]
  have hp : ∀ x ∈ Ioc (0 : ℝ) 2, ‖(x : ℂ) ^ (s + 2)‖ ≤ (2 : ℝ) ^ (b + 2) := by
    intro x hx
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    exact (Real.rpow_le_rpow hx.1.le hx.2 hpo.le).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using hs'))
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
    (C := (2 : ℝ) ^ (b + 2) * M) (f := fun x : ℝ => (x : ℂ) ^ (s + 2) * iteratedDeriv 3 prof x)
    (fun x hx => by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hx
      rw [norm_mul]
      exact mul_le_mul (hp x hx) (hM x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) (by positivity))
  have hnorm := congrArg norm hthird
  simp only [norm_mul, norm_neg] at hnorm
  have him : ∀ k : ℝ, |s.im| ≤ ‖s + k‖ := fun k => by simpa using abs_im_le_norm (s + (k : ℂ))
  calc
    |s.im| ^ 3 * ‖chiralProfileMellin ψ s‖
      ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖chiralProfileMellin ψ s‖ := by
        rw [pow_succ, sq]
        gcongr
        · exact abs_im_le_norm s
        · simpa using him 1
        · simpa using him 2
    _ ≤ 2 * (2 ^ (b + 2) * M) := by rw [hnorm]; simpa [mul_comm] using hI

private lemma extend_chiral_height_bound {a b D : ℝ} {F : ℂ → ℂ}
    (hc : ∀ s : ℂ, s.re ∈ Icc a b → ContinuousAt F s)
    (ht : ∀ s : ℂ, s.re ∈ Icc a b → 2 ≤ |s.im| → ‖F s‖ * (1 + s.im ^ 2) ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Icc a b → ‖F s‖ ≤ B / (1 + s.im ^ 2) := by
  let K := Icc a b ×ˢ Icc (-2 : ℝ) 2
  let f := fun x : ℝ × ℝ => ‖F ((x.1 : ℂ) + x.2 * I)‖ * (1 + x.2 ^ 2)
  have hcont : ContinuousOn f K := by
    intro x hx
    exact (((hc _ (by simpa using hx.1)).comp (by fun_prop)).norm.mul (by fun_prop)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max 0 (max C D), le_max_left .., fun s hs => (le_div_iff₀ (by positivity)).mpr ?_⟩
  apply le_trans _ (le_max_right ..)
  by_cases h : 2 ≤ |s.im|
  · exact (ht s hs h).trans (le_max_right ..)
  · have hb := hC (s.re, s.im) (show (s.re, s.im) ∈ K from ⟨hs, abs_le.mp (le_of_not_ge h)⟩)
    have h0 : 0 ≤ ‖F s‖ * (1 + s.im ^ 2) := by positivity
    simp only [f, Complex.re_add_im, Real.norm_eq_abs, abs_of_nonneg h0] at hb
    exact hb.trans (le_max_left ..)

theorem chiralProfileMellin_vertical_integrable (ψ : CentralProfile) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => chiralProfileMellin ψ ((σ : ℂ) + t * I)) := by
  obtain ⟨D, _hD, hd⟩ := chiralProfileMellin_height_bound ψ hσ
  have hc : ∀ s : ℂ, s.re ∈ Icc σ σ → ContinuousAt (chiralProfileMellin ψ) s :=
    fun _ hs => (chiralProfileMellin_differentiableAt ψ (hσ.trans_le hs.1)).continuousAt
  obtain ⟨B, _, hb⟩ := extend_chiral_height_bound (D := 2 * D) hc (by
    intro s hs ht
    have hpow : 1 + s.im ^ 2 ≤ 2 * |s.im| ^ 3 := by
      have hh := mul_nonneg (sq_nonneg |s.im|) (show 0 ≤ |s.im| - 1 by linarith only [ht])
      nlinarith only [hh, sq_abs s.im, ht, sq_nonneg (|s.im| - 1)]
    have H := mul_le_mul_of_nonneg_left hpow (norm_nonneg (chiralProfileMellin ψ s))
    linarith only [H, hd s (hσ.trans_le hs.1) hs.2 (by linarith only [ht])])
  have hcont : Continuous (fun t : ℝ => chiralProfileMellin ψ ((σ : ℂ) + t * I)) :=
    continuous_iff_continuousAt.mpr fun _ => (hc _ (by simp)).comp (by fun_prop)
  apply (integrable_inv_one_add_sq.const_mul B).mono' hcont.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa [div_eq_mul_inv] using hb ((σ : ℂ) + t * I) (by simp)

/-- Removable-singularity single-contour integrand for `ψ : CentralProfile`. -/
def continuedChiralDensity (N : ℕ) (ψ : CentralProfile) (w : ℂ) : ℂ :=
  (singularSeries N : ℂ) * densityEuler N w * _root_.RHTower.zetaEntire w *
    dslope (chiralProfileMellin ψ) 1 w

theorem continuedChiralDensity_eq {w : ℂ} (hw : w ≠ 1) (N : ℕ) (ψ : CentralProfile) :
    continuedChiralDensity N ψ w =
      (singularSeries N : ℂ) * riemannZeta w * densityEuler N w * chiralProfileMellin ψ w := by
  rw [continuedChiralDensity, _root_.RHTower.zetaEntire_eq hw, dslope_of_ne _ hw, slope_def_field,
    chiralProfileMellin_one, sub_zero]
  field_simp [sub_ne_zero.mpr hw]

theorem continuedChiralDensity_differentiableAt (N : ℕ) (ψ : CentralProfile)
    {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (continuedChiralDensity N ψ) w := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs : DifferentiableOn ℂ (dslope (chiralProfileMellin ψ) 1) U :=
    (Complex.differentiableOn_dslope (ho.mem_nhds (by norm_num [U]))).mpr
      fun _ hz => (chiralProfileMellin_differentiableAt ψ hz).differentiableWithinAt
  exact (((differentiableAt_const _).mul (densityEuler_differentiableAt N hw)).mul
    (_root_.RHTower.differentiable_zetaEntire w)).mul (hs.differentiableAt (ho.mem_nhds hw))

theorem continuedChiralDensity_strip_bound (N : ℕ) (ψ : CentralProfile) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, s.re ∈ Icc a (3 / 2) →
      ‖continuedChiralDensity N ψ s‖ ≤ B / (1 + s.im ^ 2) := by
  obtain ⟨D, _hD, hd⟩ := chiralProfileMellin_height_bound ψ (by norm_num : (0 : ℝ) < 3 / 2)
  obtain ⟨E, hE, he⟩ := densityEuler_norm_bound ha
  let C := singularSeries N * E * (1 + 2 / a)
  apply extend_chiral_height_bound (D := C * (2 * D))
    (fun s hs => (continuedChiralDensity_differentiableAt N ψ (ha.trans_le hs.1)).continuousAt)
  intro s hs ht
  have hne : s ≠ 1 := by intro H; norm_num [H] at ht
  have hζ := _root_.RHTower.norm_riemannZeta_le_of_re_pos (ha.trans_le hs.1)
    (by linarith only [hs.2]) ht
  rw [Complex.re_add_im] at hζ
  have hquot := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |s.im|) ha hs.1
  have hz : ‖riemannZeta s‖ ≤ (1 + 2 / a) * |s.im| := calc
    ‖riemannZeta s‖ ≤ 2 + 2 * |s.im| / s.re := hζ
    _ ≤ |s.im| + 2 * |s.im| / a := add_le_add ht hquot
    _ = (1 + 2 / a) * |s.im| := by ring
  have h2 : 1 + s.im ^ 2 ≤ 2 * |s.im| ^ 2 := by
    nlinarith only [sq_abs s.im, ht, sq_nonneg (|s.im| - 1)]
  rw [continuedChiralDensity_eq hne, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (singularSeries_pos _)]
  calc
    singularSeries N * ‖riemannZeta s‖ * ‖densityEuler N s‖ * ‖chiralProfileMellin ψ s‖ *
        (1 + s.im ^ 2)
      ≤ singularSeries N * ((1 + 2 / a) * |s.im|) * E * ‖chiralProfileMellin ψ s‖ *
          (2 * |s.im| ^ 2) := by
        have hS := (singularSeries_pos N).le
        have hEuler := he N s hs.1
        gcongr
    _ = C * (2 * (|s.im| ^ 3 * ‖chiralProfileMellin ψ s‖)) := by dsimp [C]; ring
    _ ≤ C * (2 * D) := by
        have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (singularSeries_pos N).le hE.le) (by positivity)
        gcongr
        exact hd s (ha.trans_le hs.1) hs.2 (by linarith only [ht])

private lemma affine_integral_chiral (f : ℝ → ℂ) {r d : ℝ} (hr : 0 < r) (hd : d ^ 2 = 1) :
    (∫ y : ℝ, f y) = (r : ℂ) * ∫ u : ℝ, f (r * (1 + d * u)) := by
  have hs := Measure.integral_comp_mul_left f r
  rw [abs_of_pos (inv_pos.mpr hr), Complex.real_smul, ofReal_inv] at hs
  have hscale : (∫ y : ℝ, f y) = (r : ℂ) * ∫ u : ℝ, f (r * u) := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hr.ne'), one_mul]
  rw [hscale]
  congr 1
  rcases sq_eq_one_iff.mp hd with rfl | rfl
  · simpa only [one_mul] using (integral_add_left_eq_self (fun u : ℝ => f (r * u)) 1).symm
  · simpa only [neg_one_mul, ← sub_eq_add_neg] using
      (integral_sub_left_eq_self (fun u : ℝ => f (r * u)) volume 1).symm

private lemma chiral_oriented_weight_integral (ψ : CentralProfile) {r d : ℝ} (hr : 0 < r)
    (hd : d ^ 2 = 1) (w : ℂ) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 1) * (ψ (d * (y - r)) : ℂ)) =
      (r : ℂ) ^ w * ∫ u in shapeDomain d, ((1 + d * u : ℝ) : ℂ) ^ (w - 1) * (ψ (r * u) : ℂ) := by
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ (w - 1) * (ψ (d * (y - r)) : ℂ)
  let g : ℝ → ℂ := fun u => ((1 + d * u : ℝ) : ℂ) ^ (w - 1) * (ψ (r * u) : ℂ)
  have hscale : ∀ u : ℝ, d * (r * (1 + d * u) - r) = r * u :=
    fun u => by linear_combination (r * u) * hd
  have ht : ∀ u : ℝ, (Ioi (0 : ℝ)).indicator f (r * (1 + d * u)) =
      (r : ℂ) ^ (w - 1) * (shapeDomain d).indicator g u := by
    intro u
    by_cases h : 0 < 1 + d * u
    · have hy : r * (1 + d * u) ∈ Ioi (0 : ℝ) := mul_pos hr h
      rw [indicator_of_mem hy]
      by_cases hu : 0 < u
      · rw [indicator_of_mem (show u ∈ shapeDomain d from ⟨hu, h⟩)]
        simp only [f, g, hscale, ofReal_mul, mul_cpow_ofReal_nonneg hr.le h.le, mul_assoc]
      · have hz : ψ (r * u) = 0 := by
          by_contra! hn
          have H := (ψ.supported hn).1
          linarith only [H, mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hu)]
        rw [indicator_of_notMem (show u ∉ shapeDomain d from fun H => hu H.1)]
        simp [f, hscale, hz]
    · have hy : r * (1 + d * u) ∉ Ioi (0 : ℝ) :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt h))
      rw [indicator_of_notMem hy,
        indicator_of_notMem (show u ∉ shapeDomain d from fun H => h H.2), mul_zero]
  change (∫ y in Ioi (0 : ℝ), f y) = (r : ℂ) ^ w * ∫ u in shapeDomain d, g u
  rw [← integral_indicator measurableSet_Ioi, affine_integral_chiral _ hr hd]
  simp_rw [ht]
  have he := cpow_add (1 : ℂ) (w - 1) (ofReal_ne_zero.mpr hr.ne')
  rw [show 1 + (w - 1) = w by ring, cpow_one] at he
  rw [integral_const_mul, integral_indicator (measurableSet_shapeDomain d), ← mul_assoc, ← he]

private lemma chiral_weight_inversion (ψ : CentralProfile) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (ψ x : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) * mellin (chiralCompanion ψ) (mellinLine σ t) := by
  have h0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hh : (Real.sqrt x : ℂ) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; push_cast; rfl
  calc
    (ψ x : ℂ) = (x : ℂ) ^ (-(1 / 2 : ℂ)) * chiralCompanion ψ x := by
      rw [chiralCompanion, Vstar, hh, ← mul_assoc, ← cpow_add _ _ h0, neg_add_cancel,
        cpow_zero, one_mul]
    _ = _ := by
      rw [chiralCompanion_inversion ψ σ x hx, mul_left_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [← mul_assoc, ← cpow_add _ _ h0]
      simp only [mellinLine, neg_add]

private lemma chiral_product_weight_inversion (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (ψ : CentralProfile) (σ : ℝ) {A B : ℝ → ℂ} (hA : Measurable A) (hB : Measurable B)
    (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (hI : Integrable (fun x => ‖A x‖ * x ^ (-(1 / 2 + σ))) μ)
    (hJ : Integrable (fun x => ‖B x‖ * x ^ (-(1 / 2 + σ))) ν) :
    Integrable (fun t : ℝ =>
        (∫ x, A x * (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ) *
        (∫ y, B y * (y : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂ν) *
        mellin (chiralCompanion ψ) (mellinLine σ t)) ∧
      (∫ x, ∫ y, A x * B y * (ψ (x * y) : ℂ) ∂ν ∂μ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (∫ x, A x * (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ) *
          (∫ y, B y * (y : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂ν) *
          mellin (chiralCompanion ψ) (mellinLine σ t) := by
  let M : ℝ → ℂ := fun t => mellin (chiralCompanion ψ) (mellinLine σ t)
  have hM : Integrable M := compactMellin_vertical_integrable _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) σ
  have hc : Continuous (mellinLine σ) := mellinLine_continuous σ
  have hm : Measurable M :=
    ((mellin_chiralCompanion_differentiable ψ).continuous.comp hc).measurable
  have hx : ∀ᵐ p ∂μ.prod ν, 0 < p.1 := Measure.quasiMeasurePreserving_fst.ae hμ
  have hy : ∀ᵐ p ∂μ.prod ν, 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae hν
  have hqp : ∀ᵐ p ∂μ.prod ν, 0 < p.1 * p.2 := (hx.and hy).mono fun _ h => mul_pos h.1 h.2
  let q : ℝ × ℝ → ℝ := fun p => p.1 * p.2
  let W : ℝ × ℝ → ℂ := fun p => A p.1 * B p.2
  let F : (ℝ × ℝ) → ℝ → ℂ := fun p t => W p * (q p : ℂ) ^ (-(1 / 2 + mellinLine σ t)) * M t
  have hW_meas : Measurable W := (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  have hq_meas : Measurable q := measurable_fst.mul measurable_snd
  have hF_meas : Measurable (Function.uncurry F) :=
    ((hW_meas.comp measurable_fst).mul
      ((continuous_ofReal.measurable.comp (hq_meas.comp measurable_fst)).pow
        ((measurable_const.add (hc.measurable.comp measurable_snd)).neg))).mul
      (hm.comp measurable_snd)
  have hW_int : Integrable (fun p : ℝ × ℝ => ‖W p‖ * (q p) ^ (-(1 / 2 + σ))) (μ.prod ν) := by
    apply (hI.mul_prod hJ).congr
    filter_upwards [hx, hy] with p hpx hpy
    change (‖A p.1‖ * p.1 ^ (-(1 / 2 + σ))) * (‖B p.2‖ * p.2 ^ (-(1 / 2 + σ))) =
      ‖A p.1 * B p.2‖ * (p.1 * p.2) ^ (-(1 / 2 + σ))
    simp only [norm_mul, Real.mul_rpow hpx.le hpy.le]
    ring
  have hpos_prod : ∀ᵐ p ∂(μ.prod ν).prod (volume : Measure ℝ), 0 < q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hqp
  have hFi : Integrable (Function.uncurry F) ((μ.prod ν).prod volume) := by
    apply (hW_int.mul_prod hM.norm).mono' hF_meas.aestronglyMeasurable
    filter_upwards [hpos_prod] with p hp
    simp only [Function.uncurry, F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp]
    have hre : (-(1 / 2 + mellinLine σ p.2)).re = -(1 / 2 + σ) := by norm_num [mellinLine]
    rw [hre]
  have he : (fun p : ℝ × ℝ => W p * (ψ (q p) : ℂ)) =ᵐ[μ.prod ν]
      fun p => (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F p t := by
    filter_upwards [hqp] with p hp
    dsimp only [F, M]
    rw [chiral_weight_inversion ψ σ hp]
    simp only [mul_assoc, integral_const_mul]
    ring
  have hsplit : ∀ s : ℂ, (∫ p : ℝ × ℝ, W p * ((q p : ℝ) : ℂ) ^ (-s) ∂μ.prod ν) =
      (∫ x, A x * (x : ℂ) ^ (-s) ∂μ) * ∫ y, B y * (y : ℂ) ^ (-s) ∂ν := by
    intro s
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [hx, hy] with p hpx hpy
    dsimp only [W, q]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpx.le hpy.le]
    ring
  have hsplit_line : ∀ t : ℝ,
      (∫ p : ℝ × ℝ, W p * ((q p : ℝ) : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ.prod ν) =
        (∫ x, A x * (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ) *
          ∫ y, B y * (y : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂ν :=
    fun t => hsplit (1 / 2 + mellinLine σ t)
  have hv : Integrable (fun t : ℝ =>
      (∫ x, A x * (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ) *
      (∫ y, B y * (y : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂ν) * M t) := by
    have h1 := hFi.integral_prod_right
    have hfun : (fun t : ℝ => ∫ p : ℝ × ℝ, Function.uncurry F (p, t) ∂μ.prod ν) =
        fun t : ℝ =>
          (∫ x, A x * (x : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂μ) *
            (∫ y, B y * (y : ℂ) ^ (-(1 / 2 + mellinLine σ t)) ∂ν) * M t := by
      ext t
      dsimp only [Function.uncurry, F]
      rw [integral_mul_const, hsplit_line t]
    rwa [hfun] at h1
  refine ⟨hv, ?_⟩
  have hi_prod : Integrable (fun p : ℝ × ℝ => W p * (ψ (q p) : ℂ)) (μ.prod ν) :=
    (hFi.integral_prod_left.const_mul _).congr he.symm
  calc
    (∫ x, ∫ y, A x * B y * (ψ (x * y) : ℂ) ∂ν ∂μ)
      = ∫ p : ℝ × ℝ, W p * (ψ (q p) : ℂ) ∂μ.prod ν := (integral_prod _ hi_prod).symm
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ p : ℝ × ℝ, ∫ t : ℝ, F p t ∂volume ∂μ.prod ν := by
        rw [← integral_const_mul]
        exact integral_congr_ae he
    _ = _ := by
        rw [integral_integral_swap hFi]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [F, M]
        rw [integral_mul_const, hsplit_line t]

private lemma chiral_ratioKernel_beta {d : ℝ} (hd : d ^ 2 = 1) {s w : ℂ}
    (hs : s.re < 1 / 2) (hw : 0 < w.re) (hw' : w.re < 1 / 2 + s.re) :
    IntegrableOn (fun u : ℝ => ((1 + d * u : ℝ) : ℂ) ^ (w - 1) * (u : ℂ) ^ (-(1 / 2 + s)))
        (shapeDomain d) ∧
      (∫ u in shapeDomain d,
          ((1 + d * u : ℝ) : ℂ) ^ (w - 1) * (u : ℂ) ^ (-(1 / 2 + s))) = shapeBeta d w s := by
  have ha : 0 < (1 / 2 - s : ℂ).re := by norm_num; linarith only [hs]
  have hb : 0 < (1 / 2 + s - w : ℂ).re := by norm_num; linarith only [hw']
  have he : (1 / 2 - s) - 1 = -(1 / 2 + s) := by ring
  rcases sq_eq_one_iff.mp hd with rfl | rfl
  · have H := halfLineBeta_integrable ha hb
    have E := halfLineBeta (1 / 2 - s) (1 / 2 + s - w)
    change IntegrableOn (fun u : ℝ => (u : ℂ) ^ ((1 / 2 - s) - 1) *
      (1 + (u : ℂ)) ^ (-((1 / 2 - s) + (1 / 2 + s - w)))) (Ioi 0) at H
    have he' : -((1 / 2 - s) + (1 / 2 + s - w)) = w - 1 := by ring
    rw [he, he'] at H E
    have hf : (fun u : ℝ => ((1 + 1 * u : ℝ) : ℂ) ^ (w - 1) * (u : ℂ) ^ (-(1 / 2 + s))) =
        fun u : ℝ => (u : ℂ) ^ (-(1 / 2 + s)) * (1 + (u : ℂ)) ^ (w - 1) := by
      funext u; simp [mul_comm]
    rw [← hf, ← shapeDomain_add] at H E
    rw [shapeBeta, if_pos rfl]
    exact ⟨H, E⟩
  · have H := (betaIntegral_convergent ha hw).1.mono_set Ioo_subset_Ioc_self
    have E : (∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ ((1 / 2 - s) - 1) * (1 - (u : ℂ)) ^ (w - 1)) =
        betaIntegral (1 / 2 - s) w := by
      rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [he] at H E
    have hf : (fun u : ℝ => ((1 + -1 * u : ℝ) : ℂ) ^ (w - 1) * (u : ℂ) ^ (-(1 / 2 + s))) =
        fun u : ℝ => (u : ℂ) ^ (-(1 / 2 + s)) * (1 - (u : ℂ)) ^ (w - 1) := by
      funext u; simp [sub_eq_add_neg, mul_comm]
    rw [← hf, ← shapeDomain_sub] at H E
    rw [shapeBeta, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
    exact ⟨H, E⟩

private lemma chiral_radial_moment (ψ : CentralProfile) (w s : ℂ) :
    (∫ r in centralInterval, ((r : ℂ) ^ w * (ψ r : ℂ)) * (r : ℂ) ^ (-(1 / 2 + s))) =
      mellin (chiralCompanion ψ) (w - s) := by
  rw [mellin]
  symm
  calc
    (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (w - s - 1) • chiralCompanion ψ r)
      = ∫ r in centralInterval, (r : ℂ) ^ (w - s - 1) • chiralCompanion ψ r := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun r hr => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hr.1)
        intro r hr
        exact smul_eq_zero_of_right _
          (Function.notMem_support.mp fun h => hr.2 (chiralCompanion_support ψ h))
    _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro r hr
        dsimp only
        have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hr.1
        have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
        have hh : (Real.sqrt r : ℂ) = (r : ℂ) ^ (1 / 2 : ℂ) := by
          rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr0.le]; push_cast; rfl
        rw [smul_eq_mul, chiralCompanion, Vstar, hh, ← mul_assoc, ← cpow_add _ _ h0,
          mul_right_comm _ (ψ r : ℂ), ← cpow_add _ _ h0]
        congr 2
        ring

private lemma chiralOrientedProfile_mellin (ψ : CentralProfile) {d : ℝ} (hd : d ^ 2 = 1)
    {w : ℂ} (hw : 0 < w.re) :
    mellin (fun y => (chiralOrientedProfile ψ d y : ℂ)) w =
      ∫ r in centralInterval, ∫ u in shapeDomain d,
        ((r : ℂ) ^ w * (ψ r : ℂ)) * ((1 + d * u : ℝ) : ℂ) ^ (w - 1) * (ψ (r * u) : ℂ) := by
  let F : ℝ → ℝ → ℂ := fun y r => (y : ℂ) ^ (w - 1) * (ψ r : ℂ) * (ψ (d * (y - r)) : ℂ)
  have hψ : ∀ x : ℝ, ‖(ψ x : ℂ)‖ ≤ 1 := fun x => by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ψ.values x).1] using
      (ψ.values x).2
  have hzero_above : ∀ {r y : ℝ}, r ∈ centralInterval → 2 < y → ψ (d * (y - r)) = 0 := by
    intro r y hr hy
    by_contra! hn
    obtain ⟨hl, hu⟩ := ψ.supported hn
    obtain ⟨_, hr'⟩ := hr
    rcases sq_eq_one_iff.mp hd with rfl | rfl <;> linarith only [hl, hu, hr', hy]
  have hmeas : Measurable (Function.uncurry F) := by
    have h := (Complex.continuous_ofReal.comp ψ.smooth.continuous).measurable
    exact (((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const _).mul
      (h.comp measurable_snd)).mul
      (h.comp (measurable_const.mul (measurable_fst.sub measurable_snd)))
  have hY : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (w - 1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_cpow'
      (by simp only [sub_re, one_re]; linarith only [hw])
  have hR : IntegrableOn (fun _ : ℝ => (1 : ℝ)) centralInterval :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hI : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) 2)).prod (volume.restrict centralInterval)) := by
    apply (hY.1.norm.mul_prod hR).mono' hmeas.aestronglyMeasurable
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (hψ _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hψ _))
  have hrow : ∀ y : ℝ, (y : ℂ) ^ (w - 1) * (chiralOrientedProfile ψ d y : ℂ) =
      ∫ r in centralInterval, F y r := by
    intro y
    rw [chiralOrientedProfile, ← integral_complex_ofReal]
    have hset : (∫ r : ℝ, ((ψ r * ψ (d * (y - r)) : ℝ) : ℂ)) =
        ∫ r in centralInterval, (ψ r : ℂ) * (ψ (d * (y - r)) : ℂ) := by
      symm
      simp_rw [← Complex.ofReal_mul]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      have h0 : ψ r = 0 := Function.notMem_support.mp fun hs => hr (ψ.supported hs)
      simp [h0]
    rw [hset, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
    dsimp only [F]
    ring
  have htail : ∀ {y : ℝ}, 2 < y → chiralOrientedProfile ψ d y = 0 := by
    intro y hy
    rcases sq_eq_one_iff.mp hd with rfl | rfl
    · exact chiralOrientedProfile_add_zero ψ fun h => by linarith only [h.2, hy]
    · exact chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, hy]
  rw [mellin]
  simp_rw [smul_eq_mul]
  calc
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 1) * (chiralOrientedProfile ψ d y : ℂ))
      = ∫ y in Ioc (0 : ℝ) 2, (y : ℂ) ^ (w - 1) * (chiralOrientedProfile ψ d y : ℂ) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
        intro y hy
        rw [htail (lt_of_not_ge fun h => hy.2 ⟨hy.1, h⟩), Complex.ofReal_zero, mul_zero]
    _ = ∫ r in centralInterval, ∫ y in Ioc (0 : ℝ) 2, F y r := by
        simp_rw [hrow]
        exact integral_integral_swap hI
    _ = _ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro r hr
        dsimp only
        have hr0 : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hr.1
        have hy : (∫ y in Ioi (0 : ℝ), F y r) = ∫ y in Ioc (0 : ℝ) 2, F y r := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ h => h.1)
          intro y hy
          simp [F, hzero_above hr (lt_of_not_ge fun h => hy.2 ⟨hy.1, h⟩)]
        rw [← hy]
        have he : ∀ y : ℝ, F y r =
            (ψ r : ℂ) * ((y : ℂ) ^ (w - 1) * (ψ (d * (y - r)) : ℂ)) := fun _ => by
          dsimp [F]; ring
        simp_rw [he]
        rw [integral_const_mul, chiral_oriented_weight_integral ψ hr0 hd w]
        simp only [mul_assoc, integral_const_mul]
        ring

private lemma chiralOrientedProfile_mellin_beta (ψ : CentralProfile) {d : ℝ} (hd : d ^ 2 = 1)
    {σ : ℝ} {w : ℂ} (hσ : σ < 1 / 2) (hw : 0 < w.re) (hw' : w.re < 1 / 2 + σ) :
    Integrable (fun t : ℝ =>
        mellin (chiralCompanion ψ) (w - mellinLine σ t) * shapeBeta d w (mellinLine σ t) *
          mellin (chiralCompanion ψ) (mellinLine σ t)) ∧
      mellin (fun y => (chiralOrientedProfile ψ d y : ℂ)) w =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          mellin (chiralCompanion ψ) (w - mellinLine σ t) * shapeBeta d w (mellinLine σ t) *
            mellin (chiralCompanion ψ) (mellinLine σ t) := by
  let A : ℝ → ℂ := fun r => (r : ℂ) ^ w * (ψ r : ℂ)
  let B : ℝ → ℂ := fun u => ((1 + d * u : ℝ) : ℂ) ^ (w - 1)
  let μ := volume.restrict centralInterval
  let ν := volume.restrict (shapeDomain d)
  have hA : Measurable A :=
    (continuous_ofReal.measurable.pow_const w).mul
      (continuous_ofReal.comp ψ.smooth.continuous).measurable
  have hB : Measurable B :=
    (continuous_ofReal.measurable.comp
      (measurable_const.add (measurable_const.mul measurable_id))).pow_const _
  have hμ : ∀ᵐ r ∂μ, 0 < r := (ae_restrict_mem measurableSet_Icc).mono fun _ hr =>
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hr.1
  have hν : ∀ᵐ u ∂ν, 0 < u :=
    (ae_restrict_mem (measurableSet_shapeDomain d)).mono fun _ h => h.1
  have hI : Integrable (fun r => ‖A r‖ * r ^ (-(1 / 2 + σ))) μ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hr.1).ne'
    exact (((continuousAt_ofReal_cpow_const _ _ (Or.inr hr0)).mul
      (continuous_ofReal.comp ψ.smooth.continuous).continuousAt).norm.mul
        (Real.continuousAt_rpow_const _ _ (Or.inl hr0))).continuousWithinAt
  have hJ : Integrable (fun u => ‖B u‖ * u ^ (-(1 / 2 + σ))) ν := by
    apply (chiral_ratioKernel_beta (s := (σ : ℂ)) hd (by simpa using hσ) hw
      (by simpa using hw')).1.norm.congr
    filter_upwards [hν] with u hu
    simp [B, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  obtain ⟨hv, he⟩ := chiral_product_weight_inversion μ ν ψ σ hA hB hμ hν hI hJ
  have H : ∀ t : ℝ,
      (∫ u in shapeDomain d, B u * (u : ℂ) ^ (-(1 / 2 + mellinLine σ t))) =
        shapeBeta d w (mellinLine σ t) :=
    fun t => (chiral_ratioKernel_beta (s := mellinLine σ t) hd
      (by simpa [mellinLine] using hσ) hw (by simpa [mellinLine] using hw')).2
  simp only [μ, ν, A, chiral_radial_moment, H] at hv he
  exact ⟨hv, (chiralOrientedProfile_mellin ψ hd hw).trans he⟩

/-- **Symmetry-free signed Beta–Mellin identity** on the product contour `w.re = 2 σ`. -/
theorem chiralSignedBeta_mellin_identity (ψ : CentralProfile) {σ : ℝ} (hσ : 0 < σ)
    (hσ' : σ < 1 / 2) {w : ℂ} (hw : w.re = 2 * σ) :
    chiralProfileMellin ψ w = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      mellin (chiralCompanion ψ) (mellinLine σ t) *
        mellin (chiralCompanion ψ) (w - mellinLine σ t) *
        signedBeta (mellinLine σ t) (w - mellinLine σ t) := by
  let s := mellinLine σ
  let M := mellin (chiralCompanion ψ)
  let F : ℝ → ℝ → ℂ := fun d t => M (w - s t) * shapeBeta d w (s t) * M (s t)
  have hw0 : 0 < w.re := by linarith only [hw, hσ]
  have htop : w.re < 1 / 2 + σ := by linarith only [hw, hσ']
  have hH : ∀ d : ℝ, d ^ 2 = 1 → Integrable (F d) ∧
      mellin (fun y => (chiralOrientedProfile ψ d y : ℂ)) w =
        (1 / (2 * Real.pi) : ℂ) * ∫ t, F d t :=
    fun d hd => chiralOrientedProfile_mellin_beta ψ hd hσ' hw0 htop
  obtain ⟨hC, eC⟩ := hH (-1) (by norm_num)
  obtain ⟨hJ, eJ⟩ := hH 1 (by norm_num)
  have hconv : ∀ d : ℝ, d ^ 2 = 1 →
      MellinConvergent (fun y => (chiralOrientedProfile ψ d y : ℂ)) w := by
    intro d hd
    have hc : Continuous (fun y => (chiralOrientedProfile ψ d y : ℂ)) :=
      continuous_ofReal.comp (chiralOrientedProfile_smooth ψ hd).continuous
    have hzero : (fun y => (chiralOrientedProfile ψ d y : ℂ)) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
      rcases sq_eq_one_iff.mp hd with rfl | rfl
      · rw [chiralOrientedProfile_add_zero ψ (fun h => by linarith only [h.2, hy]),
          Complex.ofReal_zero]
      · rw [chiralOrientedProfile_sub_zero ψ (fun h => by linarith only [h.2, hy]),
          Complex.ofReal_zero]
    apply mellinConvergent_of_isBigO_rpow (a := w.re + 1) (b := 0)
      (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (hzero.isBigO.trans (Asymptotics.isBigO_zero _ _)) (by linarith only) _ hw0
    simpa only [neg_zero, Real.rpow_zero] using
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have h₁ := hconv (-1) (by norm_num)
  have h₂ := hconv 1 (by norm_num)
  simp only [MellinConvergent, smul_eq_mul] at h₁ h₂
  have horient : chiralProfileMellin ψ w =
      2 * mellin (fun y => (chiralOrientedProfile ψ (-1) y : ℂ)) w -
        mellin (fun y => (chiralOrientedProfile ψ 1 y : ℂ)) w := by
    have hpt : ∀ x : ℝ, (x : ℂ) ^ (w - 1) * (chiralSignedProfile ψ x : ℂ) =
        2 * ((x : ℂ) ^ (w - 1) * (chiralOrientedProfile ψ (-1) x : ℂ)) -
          ((x : ℂ) ^ (w - 1) * (chiralOrientedProfile ψ 1 x : ℂ)) := by
      intro x
      simp only [chiralSignedProfile, ofReal_sub, ofReal_mul, ofReal_ofNat]
      ring
    simp only [chiralProfileMellin, mellin, smul_eq_mul, hpt,
      integral_sub (h₁.const_mul 2) h₂, integral_const_mul]
  have he : ∀ t : ℝ, F (-1) t + F (-1) (w.im - t) - F 1 t =
      M (s t) * M (w - s t) * signedBeta (s t) (w - s t) := by
    intro t
    have hR : s (w.im - t) = w - s t := mellinLine_reflect hw t
    simp only [F, hR, sub_sub_cancel, signedBeta, shapeBeta, eq_self, ite_true,
      if_neg (by norm_num : (-1 : ℝ) ≠ 1),
      show s t + (w - s t) = w by ring, show 1 / 2 + s t - w = 1 / 2 - (w - s t) by ring]
    ring
  change chiralProfileMellin ψ w = _ * ∫ t, M (s t) * M (w - s t) * signedBeta (s t) (w - s t)
  simp_rw [← he]
  have hboth : Integrable (fun t => F (-1) t + F (-1) (w.im - t)) :=
    hC.add (hC.comp_sub_left w.im)
  rw [integral_sub hboth hJ, integral_add hC (hC.comp_sub_left w.im),
    integral_sub_left_eq_self (F (-1)) volume w.im, horient, eC, eJ]
  ring

/-! ## Symmetry-free arithmetic Mellin inversions and double-Mellin residual contour -/

private lemma chiral_LSeries_inversion (ψ : CentralProfile) (a : ℕ → ℂ) (ha : a 0 = 0)
    {N : ℕ} (hN : 0 < N) (b σ : ℝ) (hs : LSeriesSummable a ((b + σ : ℝ) : ℂ)) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, LSeries a (((b + σ : ℝ) : ℂ) + t * I) *
        ((N : ℂ) ^ ((σ : ℂ) + t * I) * mellin (chiralCompanion ψ) ((σ : ℂ) + t * I))) =
      ∑' n : ℕ, (a n * (n : ℂ) ^ (-(b : ℂ))) * chiralCompanion ψ ((n : ℝ) / N) := by
  have hV := compactMellin_vertical_integrable _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) σ
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd := vertical_power_mul_integrable _ hV (N : ℝ) σ hN'
  simp only [Complex.ofReal_natCast] at hd
  rw [integral_LSeries_mul a hs hd, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha]
  have hp : 0 < (n : ℝ) / N := div_pos (Nat.cast_pos.mpr hn) hN'
  rw [chiralCompanion_inversion ψ σ _ hp]
  let B := a n * (n : ℂ) ^ (-(b : ℂ))
  have he : ∀ t : ℝ, LSeries.term a (((b + σ : ℝ) : ℂ) + t * I) n *
      ((N : ℂ) ^ ((σ : ℂ) + t * I) * mellin (chiralCompanion ψ) ((σ : ℂ) + t * I)) =
      B * ((((n : ℝ) / N : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
        mellin (chiralCompanion ψ) ((σ : ℂ) + t * I)) := by
    intro t
    have harg : -(((b + σ : ℝ) : ℂ) + t * I) = -(b : ℂ) + (-((σ : ℂ) + t * I)) := by
      simp only [Complex.ofReal_add]; ring
    rw [LSeries.term_def₀ ha, harg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne'),
      positive_quotient_cpow_neg _ _ (Nat.cast_pos.mpr hn) hN', Complex.ofReal_natCast]
    dsimp [B]
    ring
  simp only [he, integral_const_mul]
  ring

private lemma chiral_weight_sample_zero {N k : ℕ} (hN : 0 < N) (hk : N ≤ k)
    (ψ : CentralProfile) : ψ ((k : ℝ) / N) = 0 := by
  by_contra! hn
  have hb := (ψ.supported hn).2
  have h1 : 1 ≤ (k : ℝ) / N := (one_le_div (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hk)
  linarith only [hb, h1]

private lemma chiral_character_contour_shift {N : ℕ} (ψ : CentralProfile)
    {χ : DirichletCharacter ℂ (N + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    (∫ t : ℝ, chiralMellinMultiplier (N + 1) ψ ((a : ℂ) + t * I) *
        characterFeature χ ((a : ℂ) + t * I)) =
      ∫ t : ℝ, chiralMellinMultiplier (N + 1) ψ (1 + t * I) *
        characterFeature χ (1 + t * I) := by
  obtain ⟨A, hA, hbound⟩ := stage2_characterFeature_strip_bound
    stage2DirichletZeroFree_unconditional (n := N) ha
  obtain ⟨D, _hD, hdec⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (chiralCompanion_support ψ) (chiralCompanion_smooth ψ) a 1 3
  have hNr1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hNc_ne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have h1c : (1 : ℂ) = ((1 : ℝ) : ℂ) := Complex.ofReal_one.symm
  conv_rhs =>
    arg 2
    ext t
    rw [h1c]
  apply HTGeometry.integral_vertical_line_shift_of_decay
    (Φ := fun s : ℂ => chiralMellinMultiplier (N + 1) ψ s * characterFeature χ s)
    (c₁ := a) (c₂ := (1 : ℝ)) (C := ((N + 1 : ℕ) : ℝ) * A * D)
  · intro s hs
    rw [uIcc_of_le ha1] at hs
    unfold chiralMellinMultiplier
    exact (((differentiableAt_id.const_cpow (Or.inl hNc_ne)).mul
      (mellin_chiralCompanion_differentiable ψ s)).mul
      (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hχ
        (ha.trans_le hs.1)).differentiableAt)
  · intro s hs
    rw [uIcc_of_le ha1] at hs
    have hr : 1 ≤ 1 + |s.im| := by linarith only [abs_nonneg s.im]
    have hsq : 1 + s.im ^ 2 ≤ (1 + |s.im|) ^ 2 := by
      nlinarith only [sq_abs s.im, abs_nonneg s.im]
    have hgr : ‖characterFeature χ s‖ ≤ A * (1 + |s.im|) :=
      (hbound χ hχ s hs.1 hs.2).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)) hA.le)
    have hp : ‖((N + 1 : ℕ) : ℂ) ^ s‖ ≤ ((N + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N)]
      exact (Real.rpow_le_rpow_of_exponent_le hNr1 hs.2).trans_eq (Real.rpow_one _)
    have hm : (1 + |s.im|) ^ 3 * ‖mellin (chiralCompanion ψ) s‖ ≤ D := by
      simpa only [Complex.re_add_im] using hdec s.re hs s.im
    rw [le_div_iff₀ (by positivity), chiralMellinMultiplier, norm_mul, norm_mul]
    calc
      ‖((N + 1 : ℕ) : ℂ) ^ s‖ * ‖mellin (chiralCompanion ψ) s‖ *
          ‖characterFeature χ s‖ * (1 + s.im ^ 2)
        ≤ ((N + 1 : ℕ) : ℝ) * ‖mellin (chiralCompanion ψ) s‖ *
            (A * (1 + |s.im|)) * (1 + |s.im|) ^ 2 := by gcongr
      _ = ((N + 1 : ℕ) : ℝ) * A * ((1 + |s.im|) ^ 3 * ‖mellin (chiralCompanion ψ) s‖) := by ring
      _ ≤ ((N + 1 : ℕ) : ℝ) * A * D :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg (zero_le_one.trans hNr1) hA.le)

theorem chiral_character_polynomial_integral {n : ℕ} (ψ : CentralProfile)
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    unitCharacterSum n
        (fun u => (coefficient ψ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) =
      -(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, chiralMellinMultiplier (n + 1) ψ ((a : ℂ) + t * I) *
          characterFeature χ ((a : ℂ) + t * I) := by
  rw [chiral_character_contour_shift ψ hχ ha ha1]
  have hinv := chiral_LSeries_inversion ψ (twistedMangoldt χ) (by simp [twistedMangoldt])
    (Nat.succ_pos n) (1 / 2) 1 (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hinv
  have hsample : ∀ k : ℕ,
      (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) *
          chiralCompanion ψ ((k : ℝ) / (n + 1 : ℕ)) =
        (coefficient ψ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) /
          (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [twistedMangoldt, coefficient]
    have hkc : (k : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt k : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg k)]; push_cast; rfl
    have hcomp : (k : ℂ) ^ (-(1 / 2 : ℂ)) * chiralCompanion ψ ((k : ℝ) / (n + 1 : ℕ)) =
        (ψ ((k : ℝ) / (n + 1 : ℕ)) : ℂ) / (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, hkc, chiralCompanion, Vstar, Real.sqrt_div (Nat.cast_nonneg k),
        Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))).ne']
    rw [mul_assoc, hcomp]
    simp only [twistedMangoldt, coefficient, Complex.ofReal_mul]
    ring
  have htsum :
      (∑' k : ℕ, (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) *
          chiralCompanion ψ ((k : ℝ) / (n + 1 : ℕ))) =
        unitCharacterSum n
          (fun u => (coefficient ψ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
          (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) := by
    let f : ℕ → ℂ := fun k =>
      (coefficient ψ (n + 1) k : ℂ) * χ (k : ZMod (n + 1)) /
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)
    have hf_zero : ∀ k : ℕ, n + 1 ≤ k → f k = 0 := fun k hk => by
      simp only [f, coefficient, chiral_weight_sample_zero (Nat.succ_pos n) hk ψ, mul_zero,
        Complex.ofReal_zero, zero_mul, zero_div]
    have he : ∀ k : ℕ, f k = if k.Coprime (n + 1) then f k else 0 := fun k => by
      split_ifs with h
      · rfl
      · have hn : ¬ IsUnit (k : ZMod (n + 1)) :=
          fun hu => h ((ZMod.isUnit_iff_coprime k (n + 1)).mp hu)
        simp only [f, χ.map_nonunit hn, mul_zero, zero_div]
    calc
      (∑' k : ℕ, (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) *
          chiralCompanion ψ ((k : ℝ) / (n + 1 : ℕ)))
        = ∑' k : ℕ, f k := tsum_congr hsample
      _ = ∑' k : ℕ, if k.Coprime (n + 1) then f k else 0 := tsum_congr he
      _ = ∑ u : (ZMod (n + 1))ˣ, f (u : ZMod (n + 1)).val :=
          tsum_coprime_eq_sum_units (n + 1) f hf_zero
      _ = _ := by simp only [f, unitCharacterSum, Finset.sum_div, ZMod.natCast_zmod_val]
  rw [htsum] at hinv
  rw [← hinv, neg_mul, ← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have htw : LSeries (twistedMangoldt χ) (1 / 2 + (1 + (t : ℂ) * I)) =
      -characterFeature χ (1 + (t : ℂ) * I) := by
    have hs1 : (1 : ℝ) < (1 / 2 + (1 + (t : ℂ) * I)).re := by norm_num
    change LSeries (twistedMangoldt χ) _ = -(deriv χ.LFunction _ / χ.LFunction _)
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs1
  rw [show (1 / 2 : ℂ) + 1 + (t : ℂ) * I = 1 / 2 + (1 + (t : ℂ) * I) by ring, htw]
  unfold chiralMellinMultiplier
  ring

private lemma chiral_characterMoment_integral {n : ℕ} (ψ : CentralProfile)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.1) *
          conj (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.1) *
              conj (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.2))) *
            characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) =
        (oddMoment ψ n : ℂ) := by
  let g : DirichletCharacter ℂ (n + 1) → ℝ → ℂ := fun χ t =>
    chiralMellinMultiplier (n + 1) ψ (mellinLine a t) * characterFeature χ (mellinLine a t)
  have hi_single : ∀ {χ : DirichletCharacter ℂ (n + 1)}, χ ≠ 1 → Integrable (g χ) := by
    intro χ hχ
    obtain ⟨A, hA, hb⟩ := stage2_characterFeature_strip_bound
      stage2DirichletZeroFree_unconditional (n := n) ha
    have hl : Continuous (mellinLine a) := mellinLine_continuous a
    have hc : Continuous (fun t => characterFeature χ (mellinLine a t)) :=
      continuous_iff_continuousAt.mpr fun _ =>
        (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hχ
          (by simpa [mellinLine] using ha)).continuousAt.comp hl.continuousAt
    have hV := (chiralMellinMultiplier_continuous (n + 1) (Nat.succ_pos n) ψ).comp hl
    apply ((chiralMellinMultiplier_linear_integrable (n + 1) (Nat.succ_pos n) ψ a).const_mul A).mono'
      (hV.mul hc).aestronglyMeasurable
    filter_upwards with t
    have H := (hb χ hχ (mellinLine a t) (by simp [mellinLine]) (by simpa [mellinLine] using ha1)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le (x := 1 + |(mellinLine a t).im|)
          (by simp [mellinLine])
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hA.le)
    simp only [mellinLine_im] at H
    change ‖chiralMellinMultiplier (n + 1) ψ (mellinLine a t) *
      characterFeature χ (mellinLine a t)‖ ≤ _
    rw [norm_mul]
    calc
      ‖chiralMellinMultiplier (n + 1) ψ (mellinLine a t)‖ *
          ‖characterFeature χ (mellinLine a t)‖
        ≤ ‖chiralMellinMultiplier (n + 1) ψ (mellinLine a t)‖ * (A * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left H (norm_nonneg _)
      _ = A * ((1 + |t|) * ‖chiralMellinMultiplier (n + 1) ψ (mellinLine a t)‖) := by ring
  have hi : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      Integrable (fun p : ℝ × ℝ => g χ p.1 * conj (g χ p.2)) := by
    intro χ hχ
    have hF := hi_single (odd_ne_principal (mem_filter.mp hχ).2)
    have hconj : Integrable (fun t => conj (g χ t)) :=
      hF.norm.mono' (continuous_conj.comp_aestronglyMeasurable hF.1)
        (Eventually.of_forall fun _ => (RCLike.norm_conj _).le)
    exact hF.mul_prod hconj
  have hK : ∀ p : ℝ × ℝ,
      (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.1) *
          conj (chiralMellinMultiplier (n + 1) ψ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2) =
      (2 / ((n + 1).totient : ℂ)) *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          g χ p.1 * conj (g χ p.2) := by
    intro p
    dsimp only [g]
    unfold characterKernel
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun χ _ => ?_
    simp only [map_mul, Complex.star_def]
    ring
  simp_rw [hK]
  refine ⟨(integrable_finsetSum _ hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi]
  have hNr_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hsN : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) ^ 2 = ((n + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hNr_pos.le, Complex.ofReal_natCast]
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  have hval : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p : ℝ × ℝ, g χ p.1 * conj (g χ p.2)) =
        (‖unitCharacterSum n
          (fun u => (coefficient ψ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ‖ ^ 2 : ℝ) /
          ((n + 1 : ℕ) : ℂ) := by
    intro χ hχ
    have e := chiral_character_polynomial_integral ψ
      (odd_ne_principal (mem_filter.mp hχ).2) ha ha1
    have hG : (∫ p : ℝ × ℝ, g χ p.1 * conj (g χ p.2)) =
        (∫ t : ℝ, g χ t) * ∫ t : ℝ, conj (g χ t) :=
      integral_prod_mul (μ := volume) (ν := volume) (g χ) (fun t => conj (g χ t))
    rw [hG, integral_conj]
    dsimp only [g, mellinLine]
    calc
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ((∫ t : ℝ, chiralMellinMultiplier (n + 1) ψ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)) *
            conj (∫ t : ℝ, chiralMellinMultiplier (n + 1) ψ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)))
        = (-(1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, chiralMellinMultiplier (n + 1) ψ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)) *
          (-(1 / (2 * Real.pi) : ℂ) *
            conj (∫ t : ℝ, chiralMellinMultiplier (n + 1) ψ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I))) := by ring
      _ = (unitCharacterSum n
            (fun u => (coefficient ψ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
            (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) *
          conj (unitCharacterSum n
            (fun u => (coefficient ψ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ /
            (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) := by
          rw [e, map_mul, map_neg, hc]
      _ = _ := by
          rw [map_div₀, conj_ofReal, div_mul_div_comm, ← sq, hsN, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.sum_congr rfl hval]
  simp only [oddMoment, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, ← Finset.sum_div]
  ring

private lemma chiral_diagonal_integral (N : ℕ) [NeZero N] (ψ : CentralProfile)
    {a : ℝ} (ha0 : 0 < a) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N ψ (mellinLine a p.1) *
          conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (chiralMellinMultiplier N ψ (mellinLine a p.1) *
              conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) *
            diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) =
        (LiLiu.diagonal ψ N : ℂ) := by
  have hN_pos : 0 < N := NeZero.pos N
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  obtain ⟨D, _hD, hd⟩ := diagonalSeries_halfPlane_bound N (a := 2 * a) (by positivity)
  have hline : Continuous (mellinLine a) := mellinLine_continuous a
  have hw : Continuous (fun p : ℝ × ℝ => mellinLine a p.1 + conj (mellinLine a p.2)) :=
    (hline.comp continuous_fst).add (continuous_conj.comp (hline.comp continuous_snd))
  have hre : ∀ p : ℝ × ℝ, (mellinLine a p.1 + conj (mellinLine a p.2)).re = 2 * a :=
    fun p => by simp [mellinLine, two_mul]
  have hD' : Continuous (fun p : ℝ × ℝ =>
      diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (mellinLine a p.1 + conj (mellinLine a p.2)).re := by rw [hre]; positivity
    exact (diagonalSeries_differentiableAt N hp).continuousAt.comp
      (f := fun q : ℝ × ℝ => mellinLine a q.1 + conj (mellinLine a q.2)) hw.continuousAt
  have hv : Continuous (fun t => chiralMellinMultiplier N ψ (mellinLine a t)) :=
    (chiralMellinMultiplier_continuous N hN_pos ψ).comp hline
  have hV_int := chiralMellinMultiplier_integrable N hN_pos ψ a
  have hint : Integrable (fun p : ℝ × ℝ =>
      (chiralMellinMultiplier N ψ (mellinLine a p.1) *
        conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) *
      diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) := by
    apply ((hV_int.norm.mul_prod hV_int.norm).const_mul D).mono'
      (((hv.comp continuous_fst).mul (continuous_conj.comp (hv.comp continuous_snd))).mul
        hD').aestronglyMeasurable
    filter_upwards with p
    change ‖(chiralMellinMultiplier N ψ (mellinLine a p.1) *
        conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))‖ ≤
      D * (‖chiralMellinMultiplier N ψ (mellinLine a p.1)‖ *
        ‖chiralMellinMultiplier N ψ (mellinLine a p.2)‖)
    rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd _ (hre p).ge) (by positivity)
  refine ⟨hint, ?_⟩
  have hcomm : (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N ψ (mellinLine a p.1) *
          conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) =
      fun p : ℝ × ℝ =>
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2)) *
        (chiralMellinMultiplier N ψ (mellinLine a p.1) *
          conj (chiralMellinMultiplier N ψ (mellinLine a p.2))) := by
    ext p; ring
  rw [hcomm]
  simp only [diagonalSeries]
  rw [diagonal_line_integral _ (diagonalCoefficient_zero N) a
    (diagonalSeries_summable N (by simp; linarith only [ha0])) hv.measurable hV_int,
    ← tsum_mul_left]
  let f : ℕ → ℂ := fun k => (coefficient ψ N k : ℂ) ^ 2 / (N : ℂ)
  have hterm : ∀ k : ℕ,
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ((diagonalCoefficient N k / (k : ℂ)) *
          ((∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) *
              chiralMellinMultiplier N ψ (mellinLine a t)) *
            conj (∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) *
              chiralMellinMultiplier N ψ (mellinLine a t)))) =
      if k.Coprime N then f k else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [f, coefficient]
    let c : ℂ := 1 / (2 * Real.pi)
    let J := ∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) * chiralMellinMultiplier N ψ (mellinLine a t)
    have hi : chiralCompanion ψ ((k : ℝ) / N) = c * J := by
      rw [chiralCompanion_inversion ψ a _ (div_pos (Nat.cast_pos.mpr hk) hNr_pos)]
      simp only [J, c, mellinLine, chiralMellinMultiplier,
        positive_quotient_cpow_neg _ _ (Nat.cast_pos.mpr hk) hNr_pos,
        Complex.ofReal_natCast, mul_assoc]
    have hc : conj c = c := by
      simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    change c ^ 2 * ((diagonalCoefficient N k / (k : ℂ)) * (J * conj J)) = _
    have hJ : c ^ 2 * ((diagonalCoefficient N k / (k : ℂ)) * (J * conj J)) =
        (diagonalCoefficient N k / (k : ℂ)) *
          (chiralCompanion ψ ((k : ℝ) / N) * conj (chiralCompanion ψ ((k : ℝ) / N))) := by
      rw [hi, map_mul, hc]; ring
    rw [hJ]
    by_cases hu : k.Coprime N
    · have hs : (Real.sqrt ((k : ℝ) / N) : ℂ) ^ 2 = (k : ℂ) / (N : ℂ) := by
        rw [← Complex.ofReal_pow,
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)),
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      simp only [diagonalCoefficient, if_pos hu, chiralCompanion, Vstar, map_mul, conj_ofReal,
        f, coefficient, Complex.ofReal_mul]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      calc
        (Λ k : ℂ) ^ 2 / (k : ℂ) *
            (((Real.sqrt ((k : ℝ) / N) : ℂ) * (ψ ((k : ℝ) / N) : ℂ)) *
              ((Real.sqrt ((k : ℝ) / N) : ℂ) * (ψ ((k : ℝ) / N) : ℂ)))
          = (Λ k : ℂ) ^ 2 / (k : ℂ) *
              ((Real.sqrt ((k : ℝ) / N) : ℂ) ^ 2 * (ψ ((k : ℝ) / N) : ℂ) ^ 2) := by ring
        _ = ((Λ k : ℂ) * (ψ ((k : ℝ) / N) : ℂ)) ^ 2 / (N : ℂ) := by
            rw [hs]; field_simp [hk0, hN0]
    · simp [diagonalCoefficient, hu]
  rw [tsum_congr hterm,
    tsum_coprime_eq_sum_units N f
      (fun k hk => by simp [f, coefficient, chiral_weight_sample_zero hN_pos hk ψ])]
  simp only [LiLiu.diagonal, f, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast, Finset.sum_div]

private lemma chiral_singleModel_integral_eq_zero_of_nat_samples {N : ℕ} (hN : 1 ≤ N)
    (ψ : CentralProfile) (hnat : ∀ j : ℕ, 1 ≤ j → chiralSignedProfile ψ j = 0)
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ, continuedChiralDensity N ψ ((a : ℂ) + t * I)) = 0 := by
  have hshift :
      (∫ t : ℝ, continuedChiralDensity N ψ ((a : ℂ) + t * I)) =
        ∫ t : ℝ, continuedChiralDensity N ψ (((3 / 2 : ℝ) : ℂ) + t * I) := by
    obtain ⟨B, _hB, hbound⟩ := continuedChiralDensity_strip_bound N ψ ha
    apply HTGeometry.integral_vertical_line_shift_of_decay
      (Φ := continuedChiralDensity N ψ) (c₁ := a) (c₂ := 3 / 2) (C := B)
    · intro s hs
      rw [uIcc_of_le hb] at hs
      exact continuedChiralDensity_differentiableAt N ψ (ha.trans_le hs.1)
    · simpa only [uIcc_of_le hb] using hbound
  rw [hshift]
  let c : ℝ := 3 / 2
  let A : ℕ → ℂ := fun j => singularSeries (j * N)
  let w : ℝ → ℂ := fun t => (c : ℂ) + t * I
  have hc : 0 < c := by norm_num [c]
  have hw : ∀ t : ℝ, 1 < (w t).re := fun _ => by norm_num [w, c]
  have he : ∀ t : ℝ, continuedChiralDensity N ψ (w t) =
      LSeries A (w t) * chiralProfileMellin ψ (w t) := by
    intro t
    have hn : w t ≠ 1 := fun h => by simpa [h] using hw t
    rw [continuedChiralDensity_eq hn,
      show LSeries A (w t) = _ from (densitySeries_kernel (by omega : N ≠ 0) (hw t)).tsum_eq]
  change (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, continuedChiralDensity N ψ (w t)) = 0
  simp_rw [he]
  rw [integral_LSeries_mul A
    (densitySeries_kernel (by omega : N ≠ 0) (w := (c : ℂ)) (by norm_num [c])).summable
    (chiralProfileMellin_vertical_integrable ψ hc), ← tsum_mul_left]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hx_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hpinv : ((chiralSignedProfile ψ j : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (j : ℂ) ^ (-w t) * chiralProfileMellin ψ (w t) := by
    have hcont : Continuous (fun u => (chiralSignedProfile ψ u : ℂ)) :=
      continuous_ofReal.comp (chiralSignedProfile_smooth ψ).continuous
    have H := mellinInv_mellin_eq c _ hx_pos (chiralSignedProfile_mellinConvergent ψ hc)
      (chiralProfileMellin_vertical_integrable ψ hc) hcont.continuousAt
    simpa only [chiralProfileMellin, mellinInv, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, w] using H.symm
  have hterm_eq : ∀ t : ℝ, LSeries.term A (w t) j * chiralProfileMellin ψ (w t) =
      A j * ((j : ℂ) ^ (-w t) * chiralProfileMellin ψ (w t)) := by
    intro t
    rw [LSeries.term_of_ne_zero hj.ne', div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc]
  change (1 / (2 * Real.pi) : ℂ) *
    (∫ t : ℝ, LSeries.term A (w t) j * chiralProfileMellin ψ (w t)) = 0
  simp_rw [hterm_eq]
  rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi) : ℂ) (A j), mul_assoc,
    ← hpinv, hnat j hj, Complex.ofReal_zero, mul_zero]

private lemma chiral_doubleModel_integral_eq_zero_of_nat_samples {N : ℕ} (hN : 4 ≤ N)
    (ψ : CentralProfile) (hnat : ∀ j : ℕ, 1 ≤ j → chiralSignedProfile ψ j = 0)
    {σ : ℝ} (hσ : 0 < σ) (ht : σ < 1 / 2) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N ψ (mellinLine σ p.1) *
          conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
        betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (chiralMellinMultiplier N ψ (mellinLine σ p.1) *
              conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
            betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) = 0 := by
  have hNp : 0 < N := by omega
  have H_lin := chiralMellinMultiplier_linear_integrable N hNp ψ σ
  obtain ⟨B, _hB, hb⟩ := betaModel_strip_bound_lt_half hN hσ le_rfl ht
  have hc_line : Continuous (mellinLine σ) := mellinLine_continuous σ
  have hV_cont := (chiralMellinMultiplier_continuous N hNp ψ).comp hc_line
  have hcoords : Continuous (fun p : ℝ × ℝ => (mellinLine σ p.1, conj (mellinLine σ p.2))) :=
    (hc_line.comp continuous_fst).prodMk (continuous_conj.comp (hc_line.comp continuous_snd))
  have hm_cont : Continuous (fun p : ℝ × ℝ =>
      (chiralMellinMultiplier N ψ (mellinLine σ p.1) *
        conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
      betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) := by
    apply ((hV_cont.comp continuous_fst).mul
      (continuous_conj.comp (hV_cont.comp continuous_snd))).mul
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs_mem : σ ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hσ, by linarith only [ht]⟩
    exact (betaModel_differentiableAt hNp (p := (mellinLine σ p.1, conj (mellinLine σ p.2)))
      (by simpa [mellinLine] using hs_mem) (by simpa [mellinLine] using hs_mem)).continuousAt.comp
        (f := fun q : ℝ × ℝ => (mellinLine σ q.1, conj (mellinLine σ q.2))) hcoords.continuousAt
  have hint : Integrable (fun p : ℝ × ℝ =>
      (chiralMellinMultiplier N ψ (mellinLine σ p.1) *
        conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
      betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) := by
    apply ((H_lin.mul_prod H_lin).const_mul B).mono' hm_cont.aestronglyMeasurable
    filter_upwards with p
    have hk := hb (mellinLine σ p.1) (conj (mellinLine σ p.2))
      (by simp [mellinLine]) (by simp [mellinLine])
    simp only [Complex.conj_im, abs_neg] at hk
    change ‖(chiralMellinMultiplier N ψ (mellinLine σ p.1) *
        conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
        betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖ ≤ _
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc
      (‖chiralMellinMultiplier N ψ (mellinLine σ p.1)‖ *
          ‖chiralMellinMultiplier N ψ (mellinLine σ p.2)‖) *
          ‖betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖
        ≤ (‖chiralMellinMultiplier N ψ (mellinLine σ p.1)‖ *
            ‖chiralMellinMultiplier N ψ (mellinLine σ p.2)‖) *
            (B * (1 + |(mellinLine σ p.1).im|) * (1 + |(mellinLine σ p.2).im|)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = B * (((1 + |p.1|) * ‖chiralMellinMultiplier N ψ (mellinLine σ p.1)‖) *
            ((1 + |p.2|) * ‖chiralMellinMultiplier N ψ (mellinLine σ p.2)‖)) := by
          simp only [mellinLine_im]; ring
  refine ⟨hint, ?_⟩
  let g_ker : ℝ × ℝ → ℂ := fun p =>
    (chiralMellinMultiplier N ψ (mellinLine σ p.1) *
      conj (chiralMellinMultiplier N ψ (mellinLine σ p.2))) *
    betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))
  have hshear : (∫ p, g_ker p) = ∫ v : ℝ, ∫ x : ℝ, g_ker (x, x - v) := by
    have h := (integrable_prod_iff hm_cont.measurable.aestronglyMeasurable).mp hint
    have hg : Measurable (fun p : ℝ × ℝ => g_ker (p.1, p.1 - p.2)) :=
      hm_cont.measurable.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))
    have hnorm : ∀ x : ℝ, (∫ y : ℝ, ‖g_ker (x, x - y)‖) = ∫ y : ℝ, ‖g_ker (x, y)‖ :=
      fun x => integral_sub_left_eq_self (fun y : ℝ => ‖g_ker (x, y)‖) volume x
    have hG : Integrable (fun p : ℝ × ℝ => g_ker (p.1, p.1 - p.2)) :=
      (integrable_prod_iff hg.aestronglyMeasurable).mpr
        ⟨h.1.mono (fun x hx => hx.comp_sub_left x), by simpa only [hnorm] using h.2⟩
    calc
      (∫ p, g_ker p) = ∫ x : ℝ, ∫ y : ℝ, g_ker (x, y) := integral_prod _ hint
      _ = ∫ x : ℝ, ∫ v : ℝ, g_ker (x, x - v) :=
          integral_congr_ae (Eventually.of_forall
            fun x => (integral_sub_left_eq_self (fun y : ℝ => g_ker (x, y)) volume x).symm)
      _ = ∫ v : ℝ, ∫ x : ℝ, g_ker (x, x - v) := integral_integral_swap hG
  have hre : ∀ v : ℝ, (mellinLine (2 * σ) v).re = 2 * σ := fun _ => by simp [mellinLine]
  have he : ∀ x v : ℝ,
      g_ker (x, x - v) =
        ((singularSeries N : ℂ) * riemannZeta (mellinLine (2 * σ) v) *
          densityEuler N (mellinLine (2 * σ) v)) *
        (mellin (chiralCompanion ψ) (mellinLine σ x) *
          mellin (chiralCompanion ψ) (mellinLine (2 * σ) v - mellinLine σ x) *
          signedBeta (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)) := by
    intro x v
    have hZ : conj (mellinLine σ (x - v)) = mellinLine (2 * σ) v - mellinLine σ x := by
      apply Complex.ext <;> simp [mellinLine]
      all_goals ring
    have hsz : mellinLine σ x + (mellinLine (2 * σ) v - mellinLine σ x) =
        mellinLine (2 * σ) v := by ring
    have hr : (mellinLine σ x).re = σ := by simp [mellinLine]
    have hz : (mellinLine (2 * σ) v - mellinLine σ x).re = σ := by simp [mellinLine]; ring
    have hK := scaled_betaModel hNp (s := mellinLine σ x)
      (z := mellinLine (2 * σ) v - mellinLine σ x)
      (by simpa only [hr] using hσ) (by simpa only [hr] using ht)
      (by simpa only [hz] using hσ) (by simpa only [hz] using ht)
    dsimp only [g_ker]
    rw [← chiralMellinMultiplier_conj N hNp ψ, hZ]
    unfold chiralMellinMultiplier
    calc
      (((N : ℂ) ^ mellinLine σ x * mellin (chiralCompanion ψ) (mellinLine σ x)) *
          ((N : ℂ) ^ (mellinLine (2 * σ) v - mellinLine σ x) *
            mellin (chiralCompanion ψ) (mellinLine (2 * σ) v - mellinLine σ x))) *
          betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)
        = ((N : ℂ) ^ (mellinLine σ x + (mellinLine (2 * σ) v - mellinLine σ x)) *
            betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)) *
            (mellin (chiralCompanion ψ) (mellinLine σ x) *
              mellin (chiralCompanion ψ) (mellinLine (2 * σ) v - mellinLine σ x)) := by
          rw [cpow_add _ _ (Nat.cast_ne_zero.mpr hNp.ne')]; ring
      _ = _ := by rw [hK, hsz]; ring
  have hs : ∀ v : ℝ,
      (1 / (2 * Real.pi) : ℂ) * (∫ x : ℝ, g_ker (x, x - v)) =
        continuedChiralDensity N ψ (mellinLine (2 * σ) v) := by
    intro v
    have hne : mellinLine (2 * σ) v ≠ 1 := by
      intro e
      have hh := hre v
      rw [e, one_re] at hh
      linarith only [hh, ht]
    rw [continuedChiralDensity_eq hne, chiralSignedBeta_mellin_identity ψ hσ ht (hre v)]
    simp only [he, integral_const_mul]
    ring
  change (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, g_ker p) = 0
  rw [hshear, pow_two, mul_assoc, ← integral_const_mul]
  simp_rw [hs]
  exact chiral_singleModel_integral_eq_zero_of_nat_samples (by omega) ψ hnat
    (by positivity : 0 < 2 * σ) (by linarith only [ht])

/-- **Symmetry-free double-Mellin residual annihilation criterion:** if `correlation ψ (k + 2) = 0`
and `chiralSignedProfile ψ j = 0` for all `j ≥ 1`, then `chiralHardyVector ψ (k + 2)` is an exact
isotropic vector of `unconditionalHardyOperator`. -/
theorem unconditionalHardyOperator_chiral_isotropic_of_samples {k : ℕ} (hN : 4 ≤ k + 2)
    (ψ : CentralProfile) (hcorr : correlation ψ (k + 2) = 0)
    (hnat : ∀ j : ℕ, 1 ≤ j → chiralSignedProfile ψ j = 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ (k + 2) (by omega) hab)⟫_ℂ = 0 := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have ha1 : a ≤ 1 := by linarith only [hab, hb]
  have ht : a < 1 / 2 := hab.trans hb
  have hNp : 0 < k + 2 := by omega
  let hm : Measurable (fun t => conj (chiralQuadBoundaryTest ψ (k + 2) a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hNp a).measurable
  let hi := conjugateChiralQuadBoundaryTest_memLp ψ hNp a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ (k + 2) a t)))
  let K := stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab.le hb
  have hform : ⟪u, K.op u⟫_ℂ =
      ∫ x : ℝ, ∫ y : ℝ,
        (chiralMellinMultiplier (k + 2) ψ (mellinLine a x) *
          conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) := by
    rw [leftLift_inner_op hab K
      (f := fun t => conj (chiralQuadBoundaryTest ψ (k + 2) a t)) hm hi]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    have hedge : ∀ t : ℝ, (mellinLine a t).re ∈ Icc a b := fun t => by
      rw [mellinLine_re]; exact ⟨le_rfl, hab.le⟩
    change conj (conj (chiralQuadBoundaryTest ψ (k + 2) a x)) *
        quadExtendedKernel (k + 2) a b (mellinLine a x) (mellinLine a y) *
        conj (chiralQuadBoundaryTest ψ (k + 2) a y) = _
    rw [quadExtendedKernel, clippedPoint_eq (hedge x), clippedPoint_eq (hedge y)]
    have hx1 : 1 + mellinLine a x ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      simp only [add_re, one_re, mellinLine_re, zero_re] at h
      linarith only [ha0, h]
    have hy1 : 1 + conj (mellinLine a y) ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      simp only [add_re, one_re, conj_re, mellinLine_re, zero_re] at h
      linarith only [ha0, h]
    have hx_ne : (1 + mellinLine a x) ^ 2 ≠ 0 := pow_ne_zero 2 hx1
    have hy_ne : (1 + conj (mellinLine a y)) ^ 2 ≠ 0 := pow_ne_zero 2 hy1
    change conj (conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a x) *
          (1 + mellinLine a x) ^ 2)) *
        (residualKernel (k + 2) (mellinLine a x) (mellinLine a y) /
          ((1 + mellinLine a x) ^ 2 * (1 + conj (mellinLine a y)) ^ 2)) *
        conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a y) * (1 + mellinLine a y) ^ 2) = _
    rw [Complex.conj_conj, map_mul, map_pow, map_add, map_one]
    field_simp [hx_ne, hy_ne]
  obtain ⟨hC, hCE⟩ := chiral_characterMoment_integral (n := k + 1) ψ ha ha1
  obtain ⟨hD, hDE⟩ := chiral_diagonal_integral (k + 2) ψ ha0
  obtain ⟨hB, hBE⟩ := chiral_doubleModel_integral_eq_zero_of_nat_samples hN ψ hnat ha0 ht
  let Ck : ℝ × ℝ → ℂ := fun p =>
    (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.2))) *
    characterKernel (k + 2) (mellinLine a p.1) (mellinLine a p.2)
  let Dk : ℝ × ℝ → ℂ := fun p =>
    (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.2))) *
    diagonalSeries (k + 2) (mellinLine a p.1 + conj (mellinLine a p.2))
  let Bk : ℝ × ℝ → ℂ := fun p =>
    (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a p.2))) *
    betaModel (k + 2) (mellinLine a p.1) (conj (mellinLine a p.2))
  have hrs : ∀ x y : ℝ,
      (chiralMellinMultiplier (k + 2) ψ (mellinLine a x) *
          conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) =
      Ck (x, y) - Dk (x, y) - Bk (x, y) := by
    intro x y; dsimp [Ck, Dk, Bk, residualKernel]; ring
  have hCD : Integrable (fun p => Ck p - Dk p) := hC.sub hD
  have hCDB : Integrable (fun p => Ck p - Dk p - Bk p) := hCD.sub hB
  have hpair : (∫ p : ℝ × ℝ, Ck p - Dk p - Bk p) =
      ∫ x : ℝ, ∫ y : ℝ, Ck (x, y) - Dk (x, y) - Bk (x, y) :=
    integral_prod _ hCDB
  have hcontour : (1 / (2 * Real.pi) : ℂ) ^ 2 *
      (∫ x : ℝ, ∫ y : ℝ,
        (chiralMellinMultiplier (k + 2) ψ (mellinLine a x) *
          conj (chiralMellinMultiplier (k + 2) ψ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y)) = 0 := by
    simp_rw [hrs]
    rw [← hpair, integral_sub hCD hB, integral_sub hC hD,
      mul_sub, mul_sub, hCE, hDE, hBE, sub_zero]
    have hproj := correlation_eq_diagonal_sub_oddMoment ψ k
    rw [hcorr] at hproj
    have heq : oddMoment ψ (k + 1) = LiLiu.diagonal ψ (k + 2) := by linarith only [hproj]
    rw [heq, sub_self]
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  let c := (1 / (2 * Real.pi) : ℂ)
  let p := (hardySpace a b).orthogonalProjectionOnto u
  let T := stage2HardyOperator stage2DirichletZeroFree_unconditional hN ha hab.le hb
  change ⟪c • p, T (c • p)⟫_ℂ = 0
  rw [map_smul, inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq,
    ← stage2HardyOperator_form stage2DirichletZeroFree_unconditional hN ha hab.le hb u, hform]
  exact hcontour

/-! ## Bilateral chiral isotropic annihilation at full Goldbach scale `N = k + 2` -/

private lemma correlation_leftChiral_eq_zero {ψ : CentralProfile} (hleft : IsLeftChiral ψ)
    {N : ℕ} (hN : 1 ≤ N) : correlation ψ N = 0 := by
  unfold correlation
  have hsum : ∑ p ∈ antidiagonal N,
      (if p.1.Coprime N then coefficient ψ N p.1 * coefficient ψ N p.2 else 0) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    split_ifs
    · unfold coefficient
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hp_eq : (p.1 : ℝ) + p.2 = N := by exact_mod_cast mem_antidiagonal.mp hp
      have hadd : (p.1 : ℝ) / N + (p.2 : ℝ) / N = 1 := by
        rw [← add_div, hp_eq, div_self hNr.ne']
      by_cases h1 : ψ ((p.1 : ℝ) / N) = 0
      · simp [h1]
      · have h2 : ψ ((p.2 : ℝ) / N) = 0 := by
          by_contra h2
          have hs1 := (hleft h1).2
          have hs2 := (hleft h2).2
          linarith only [hadd, hs1, hs2]
        simp [h2]
    · rfl
  rw [hsum, zero_div]

private lemma chiralSignedProfile_leftChiral_nat {ψ : CentralProfile} (hleft : IsLeftChiral ψ)
    {j : ℕ} (hj : 1 ≤ j) : chiralSignedProfile ψ j = 0 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hC : chiralOrientedProfile ψ (-1) j = 0 :=
    chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, hj1]
  have hJ : chiralOrientedProfile ψ 1 j = 0 := by
    unfold chiralOrientedProfile
    apply integral_eq_zero_of_ae
    filter_upwards with r
    by_contra! h
    obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp h
    rw [one_mul] at hs
    have a := (hleft hr).2
    have b := (hleft hs).2
    linarith only [a, b, hj1]
  rw [chiralSignedProfile, hC, hJ, mul_zero, sub_zero]

/-- **Left-lobe isotropic annihilation at full Goldbach scale `N = k + 2`:** for every left-chiral
`ψ` supported in `(1 / 3, 1 / 2)`, `chiralHardyVector ψ (k + 2)` is an exact isotropic vector of
`unconditionalHardyOperator`. -/
theorem unconditionalHardyOperator_leftChiral_isotropic {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ : CentralProfile} (hleft : IsLeftChiral ψ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ (k + 2) (by omega) hab)⟫_ℂ = 0 :=
  unconditionalHardyOperator_chiral_isotropic_of_samples hN ψ
    (correlation_leftChiral_eq_zero hleft (by omega))
    (fun _ hj => chiralSignedProfile_leftChiral_nat hleft hj) ha hab hb

private lemma correlation_rightChiral_eq_zero {ψ : CentralProfile} (hright : IsRightChiral ψ)
    {N : ℕ} (hN : 1 ≤ N) : correlation ψ N = 0 := by
  unfold correlation
  have hsum : ∑ p ∈ antidiagonal N,
      (if p.1.Coprime N then coefficient ψ N p.1 * coefficient ψ N p.2 else 0) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    split_ifs
    · unfold coefficient
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hp_eq : (p.1 : ℝ) + p.2 = N := by exact_mod_cast mem_antidiagonal.mp hp
      have hadd : (p.1 : ℝ) / N + (p.2 : ℝ) / N = 1 := by
        rw [← add_div, hp_eq, div_self hNr.ne']
      by_cases h1 : ψ ((p.1 : ℝ) / N) = 0
      · simp [h1]
      · have h2 : ψ ((p.2 : ℝ) / N) = 0 := by
          by_contra h2
          have hs1 := (hright h1).1
          have hs2 := (hright h2).1
          linarith only [hadd, hs1, hs2]
        simp [h2]
    · rfl
  rw [hsum, zero_div]

private lemma chiralSignedProfile_rightChiral_nat {ψ : CentralProfile} (hright : IsRightChiral ψ)
    {j : ℕ} (hj : 1 ≤ j) : chiralSignedProfile ψ j = 0 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hC : chiralOrientedProfile ψ (-1) j = 0 :=
    chiralOrientedProfile_sub_zero ψ fun h => by linarith only [h.2, hj1]
  have hJ : chiralOrientedProfile ψ 1 j = 0 := by
    by_cases hj_eq : j = 1
    · subst hj_eq
      unfold chiralOrientedProfile
      apply integral_eq_zero_of_ae
      filter_upwards with r
      by_contra! h
      obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp h
      rw [one_mul, Nat.cast_one] at hs
      have a := (hright hr).1
      have b := (hright hs).1
      linarith only [a, b]
    · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      exact chiralOrientedProfile_add_zero ψ fun h => by linarith only [h.2, hj2]
  rw [chiralSignedProfile, hC, hJ, mul_zero, sub_zero]

/-- **Right-lobe isotropic annihilation at full Goldbach scale `N = k + 2`:** for every right-chiral
`ψ` supported in `(1 / 2, 2 / 3)`, `chiralHardyVector ψ (k + 2)` is an exact isotropic vector of
`unconditionalHardyOperator`. -/
theorem unconditionalHardyOperator_rightChiral_isotropic {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ : CentralProfile} (hright : IsRightChiral ψ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ (k + 2) (by omega) hab)⟫_ℂ = 0 :=
  unconditionalHardyOperator_chiral_isotropic_of_samples hN ψ
    (correlation_rightChiral_eq_zero hright (by omega))
    (fun _ hj => chiralSignedProfile_rightChiral_nat hright hj) ha hab hb

/-! ## Split-lobe Goldbach polarization and antisymmetric sign reversal -/

private lemma chiralHardyVector_testWeight_quadratic_form {k : ℕ} (hN : 4 ≤ k + 2)
    (φ : TestWeight) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector φ.toCentralProfile (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector φ.toCentralProfile (k + 2) (by omega) hab)⟫_ℂ =
      ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) := by
  have hNp : 0 < k + 2 := by omega
  let hm : Measurable (fun t => conj (quadBoundaryTest φ (k + 2) a t)) :=
    continuous_conj.measurable.comp (quadBoundaryTest_continuous φ hNp a).measurable
  let hi := conjugateQuadBoundaryTest_memLp φ hNp a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (quadBoundaryTest φ (k + 2) a t)))
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  let c := (1 / (2 * Real.pi) : ℂ)
  let p := (hardySpace a b).orthogonalProjectionOnto u
  let T := unconditionalHardyOperator hN ha hab.le hb
  change ⟪c • p, T (c • p)⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq]
  change c ^ 2 * ⟪p, stage2HardyOperator stage2DirichletZeroFree_unconditional
      hN ha hab.le hb p⟫_ℂ = _
  rw [← stage2HardyOperator_form stage2DirichletZeroFree_unconditional hN ha hab.le hb u,
    stage2_arithmetic_test_form stage2DirichletZeroFree_unconditional φ hN ha hab hb]
  exact unconditional_residual_contour_integral hN φ ha (hab.trans hb)

/-- **Exact chiral split-lobe Goldbach polarization:** decomposing `φ = splitTestWeight ψ` into its
left and right chiral Hardy vectors `v_-` and `v_+` cancels both diagonal terms identically,
leaving `φ.mass * singularSeries (k + 2) - correlation φ (k + 2) = 2 * Re ⟪v_-, T v_+⟫_ℂ`. -/
theorem chiral_goldbach_polarization {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
    let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
    let T := unconditionalHardyOperator hN ha hab.le hb
    φ.mass * singularSeries (k + 2) - correlation φ (k + 2) =
      2 * (⟪v_minus, T v_plus⟫_ℂ).re := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  have hquad := chiralHardyVector_testWeight_quadratic_form hN φ ha hab hb
  rw [chiralHardyVector_splitTestWeight_eq_add ψ hleft hnz (by omega) hab] at hquad
  change ⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ = _ at hquad
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    unconditionalHardyOperator_leftChiral_isotropic hN hleft ha hab hb,
    unconditionalHardyOperator_rightChiral_isotropic hN hleft.reflect ha hab hb,
    zero_add, add_zero] at hquad
  have hflip : ⟪v_plus, T v_minus⟫_ℂ = conj ⟪v_minus, T v_plus⟫_ℂ := by
    have hs : ⟪v_plus, T v_minus⟫_ℂ = ⟪T v_plus, v_minus⟫_ℂ := (hsym v_plus v_minus).symm
    rw [hs, ← inner_conj_symm (T v_plus) v_minus]
  rw [hflip] at hquad
  have hre := congrArg Complex.re hquad
  simp only [add_re, conj_re, ofReal_re] at hre
  linarith only [hre]

/-- **Antisymmetric split-lobe sign reversal:** the antisymmetric vector `v_- - v_+` reverses the
sign of the Goldbach error quadratic form identically:
`⟪v_- - v_+, T (v_- - v_+)⟫_ℂ = -((φ.mass * singularSeries (k + 2) - correlation φ (k + 2)) : ℂ)`. -/
theorem chiral_antisymmetric_quadratic_form {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
    let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
    let T := unconditionalHardyOperator hN ha hab.le hb
    ⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ =
      -(((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ)) := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hquad := chiralHardyVector_testWeight_quadratic_form hN φ ha hab hb
  rw [chiralHardyVector_splitTestWeight_eq_add ψ hleft hnz (by omega) hab] at hquad
  change ⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ = _ at hquad
  have h0_l := unconditionalHardyOperator_leftChiral_isotropic hN hleft ha hab hb
  have h0_r := unconditionalHardyOperator_rightChiral_isotropic hN hleft.reflect ha hab hb
  change ⟪v_minus, T v_minus⟫_ℂ = 0 at h0_l
  change ⟪v_plus, T v_plus⟫_ℂ = 0 at h0_r
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h0_l, h0_r,
    zero_add, add_zero] at hquad
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h0_l, h0_r,
    zero_sub, sub_zero, ← hquad]
  ring

/-- **Polarized bilinear norm bound** for split-lobe Goldbach test weights:
`|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤ 2 * ‖T‖ * ‖v_-‖ * ‖v_+‖`. -/
theorem chiral_goldbach_error_le_polarized_norm {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
    let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
    let T := unconditionalHardyOperator hN ha hab.le hb
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
      2 * ‖T‖ * ‖v_minus‖ * ‖v_plus‖ := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hpol := chiral_goldbach_polarization hN hleft hnz ha hab hb
  rw [abs_sub_comm, hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |(⟪v_minus, T v_plus⟫_ℂ).re|
      ≤ 2 * ‖⟪v_minus, T v_plus⟫_ℂ‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (‖v_minus‖ * ‖T v_plus‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm v_minus (T v_plus)) (by norm_num)
    _ ≤ 2 * (‖v_minus‖ * (‖T‖ * ‖v_plus‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (T.le_opNorm v_plus) (norm_nonneg _)) (by norm_num)
    _ = 2 * ‖T‖ * ‖v_minus‖ * ‖v_plus‖ := by ring

/-- **Non-kernel strict indefiniteness:** whenever `correlation φ (k + 2) ≠ φ.mass * singularSeries (k + 2)`
for a split-lobe `TestWeight`, `unconditionalHardyOperator` attains both strictly positive and
strictly negative quadratic-form values on `span(v_-, v_+)`. -/
theorem unconditionalHardyOperator_strictly_indefinite_of_chiral_error_ne_zero {k : ℕ}
    (hN : 4 ≤ k + 2) {ψ : CentralProfile} (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    (herr : correlation (splitTestWeight ψ hleft hnz) (k + 2) ≠
      (splitTestWeight ψ hleft hnz).mass * singularSeries (k + 2)) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    (∃ u : hardySpace a b, 0 < (⟪u, T u⟫_ℂ).re) ∧
      (∃ w : hardySpace a b, (⟪w, T w⟫_ℂ).re < 0) := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hsum_eq : ⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ =
      ((φ.mass * singularSeries (k + 2) - correlation φ (k + 2) : ℝ) : ℂ) := by
    rw [← chiralHardyVector_splitTestWeight_eq_add ψ hleft hnz (by omega) hab]
    exact chiralHardyVector_testWeight_quadratic_form hN φ ha hab hb
  have hdiff_eq := chiral_antisymmetric_quadratic_form hN hleft hnz ha hab hb
  have hne : φ.mass * singularSeries (k + 2) - correlation φ (k + 2) ≠ 0 :=
    sub_ne_zero.mpr herr.symm
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨⟨v_minus - v_plus, ?_⟩, ⟨v_minus + v_plus, ?_⟩⟩
    · rw [hdiff_eq, neg_re, ofReal_re]; linarith only [hneg]
    · rw [hsum_eq, ofReal_re]; exact hneg
  · refine ⟨⟨v_minus + v_plus, ?_⟩, ⟨v_minus - v_plus, ?_⟩⟩
    · rw [hsum_eq, ofReal_re]; exact hpos
    · rw [hdiff_eq, neg_re, ofReal_re]; linarith only [hpos]

/-! ## Opposite-sign eigenvalue forcing and doubled Hilbert–Schmidt budget -/

section OppositeSignSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dense_ker_sup_eigenVec {T : H →L[ℂ] H} [hcpt : Fact (IsCompactOperator T)]
    (hsym : T.IsSymmetric) :
    ((LinearMap.ker (T : H →ₗ[ℂ] H)) ⊔
      Submodule.span ℂ (Set.range (eigenVec T))).topologicalClosure = ⊤ := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec T))
  have hiSup_le : (⨆ μ : ℂ, Module.End.eigenspace (T : H →ₗ[ℂ] H) μ) ≤ K := by
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ
      intro x hx
      have hx0 : T x = 0 := by simpa [Module.End.mem_eigenspace_iff] using hx
      exact Submodule.mem_sup_left hx0
    · exact fun x hx => Submodule.mem_sup_right (mem_span_eigenVec ⟨μ, hμ⟩ x hx)
  have hK_orth_bot : Kᗮ = ⊥ := by
    rw [eq_bot_iff, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcpt.out hsym]
    exact Submodule.orthogonal_le hiSup_le
  have hcl_orth_bot : K.topologicalClosureᗮ = ⊥ :=
    eq_bot_iff.mpr ((Submodule.orthogonal_le K.le_topologicalClosure).trans hK_orth_bot.le)
  have hsup : K.topologicalClosure ⊔ K.topologicalClosureᗮ = ⊤ :=
    Submodule.sup_orthogonal_of_hasOrthogonalProjection
  rwa [hcl_orth_bot, sup_bot_eq] at hsup

private lemma ker_orthogonal_eigenVec {T : H →L[ℂ] H} [Fact (IsCompactOperator T)]
    (hsym : T.IsSymmetric) {x₀ : H} (hx₀ : T x₀ = 0) (i : EigenIndex T) :
    ⟪x₀, eigenVec T i⟫_ℂ = 0 := by
  have hsym_i : ⟪T x₀, eigenVec T i⟫_ℂ = ⟪x₀, T (eigenVec T i)⟫_ℂ := hsym x₀ (eigenVec T i)
  have h1 : ⟪x₀, T (eigenVec T i)⟫_ℂ = 0 := by
    rw [← hsym_i, hx₀, inner_zero_left]
  rw [apply_eigenVec T i, inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left i.1.2

private lemma span_eigenVec_finset_sum {T : H →L[ℂ] H} [Fact (IsCompactOperator T)]
    {y : H} (hy : y ∈ Submodule.span ℂ (Set.range (eigenVec T))) :
    ∃ (S : Finset (EigenIndex T)) (α : EigenIndex T → ℂ),
      y = ∑ i ∈ S, α i • eigenVec T i := by
  classical
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨{i}, fun _ => 1, by simp⟩
  | zero =>
      exact ⟨∅, fun _ => 0, by simp⟩
  | add y₁ y₂ _ _ hy₁ hy₂ =>
      obtain ⟨S₁, α₁, rfl⟩ := hy₁
      obtain ⟨S₂, α₂, rfl⟩ := hy₂
      refine ⟨S₁ ∪ S₂,
        fun i => (if i ∈ S₁ then α₁ i else 0) + (if i ∈ S₂ then α₂ i else 0), ?_⟩
      simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
      have h1 : (∑ i ∈ S₁ ∪ S₂, if i ∈ S₁ then α₁ i • eigenVec T i else 0) =
          ∑ i ∈ S₁, α₁ i • eigenVec T i := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have h2 : (∑ i ∈ S₁ ∪ S₂, if i ∈ S₂ then α₂ i • eigenVec T i else 0) =
          ∑ i ∈ S₂, α₂ i • eigenVec T i := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
      rw [h1, h2]
  | smul c z _ hz =>
      obtain ⟨S, α, rfl⟩ := hz
      refine ⟨S, fun i => c * α i, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]

omit [CompleteSpace H] in
private lemma re_inner_self_eq_norm_sq (w : H) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) w

private lemma ker_add_eigenVec_expansion {T : H →L[ℂ] H} [Fact (IsCompactOperator T)]
    (hsym : T.IsSymmetric) {x₀ : H} (hx₀ : T x₀ = 0)
    (S : Finset (EigenIndex T)) (α : EigenIndex T → ℂ) :
    let y := ∑ i ∈ S, α i • eigenVec T i
    ‖x₀ + y‖ ^ 2 = ‖x₀‖ ^ 2 + ∑ i ∈ S, ‖α i‖ ^ 2 ∧
      (⟪x₀ + y, T (x₀ + y)⟫_ℂ).re = ∑ i ∈ S, i.1.1.re * ‖α i‖ ^ 2 := by
  classical
  dsimp only
  have horth := orthonormal_eigenVec hsym
  let y := ∑ i ∈ S, α i • eigenVec T i
  have hx₀y : ⟪x₀, y⟫_ℂ = 0 := by
    dsimp only [y]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_smul_right, ker_orthogonal_eigenVec hsym hx₀ i, mul_zero]
  have hyx₀ : ⟪y, x₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm y x₀, hx₀y, _root_.map_zero]
  have hTy : T y = ∑ j ∈ S, (α j * j.1.1) • eigenVec T j := by
    dsimp only [y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, apply_eigenVec T j, smul_smul]
  have hx₀Ty : ⟪x₀, T y⟫_ℂ = 0 := by
    rw [hTy, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, ker_orthogonal_eigenVec hsym hx₀ j, mul_zero]
  have heig_self : ∀ i : EigenIndex T, ⟪eigenVec T i, eigenVec T i⟫_ℂ = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, horth.1 i]
    norm_num
  have hy_norm : (⟪y, y⟫_ℂ).re = ∑ i ∈ S, ‖α i‖ ^ 2 := by
    have hinner : ⟪y, y⟫_ℂ = ∑ i ∈ S, ((‖α i‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [y]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, heig_self i, mul_one,
          mul_comm (conj (α i)) (α i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, horth.2 (Ne.symm hji), mul_zero, mul_zero]
      · intro hi_not
        exact absurd hi hi_not
    rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hy_quad : (⟪y, T y⟫_ℂ).re = ∑ i ∈ S, i.1.1.re * ‖α i‖ ^ 2 := by
    have hinner : ⟪y, T y⟫_ℂ = ∑ i ∈ S, ((i.1.1.re * ‖α i‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [y]
      rw [hTy, sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · have hi_re : (i.1.1 : ℂ) = (i.1.1.re : ℂ) := (eigenValue_real hsym i).symm
        rw [inner_smul_left, inner_smul_right, heig_self i, mul_one, ← mul_assoc,
          mul_comm (conj (α i)) (α i), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          hi_re]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_re]
        ring
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, horth.2 (Ne.symm hji), mul_zero, mul_zero]
      · intro hi_not
        exact absurd hi hi_not
    rw [hinner, ← Complex.ofReal_sum, Complex.ofReal_re]
  constructor
  · rw [← re_inner_self_eq_norm_sq (x₀ + y), inner_add_left, inner_add_right, inner_add_right,
      hx₀y, hyx₀, add_zero, zero_add, Complex.add_re, re_inner_self_eq_norm_sq x₀, hy_norm]
  · rw [map_add, hx₀, zero_add, inner_add_left, hx₀Ty, zero_add, hy_quad]

private lemma re_inner_apply_le_of_forall_eigenvalue_le {T : H →L[ℂ] H}
    [Fact (IsCompactOperator T)] (hsym : T.IsSymmetric) {c : ℝ} (hc0 : 0 ≤ c)
    (hle : ∀ i : EigenIndex T, i.1.1.re ≤ c) (u : H) :
    (⟪u, T u⟫_ℂ).re ≤ c * ‖u‖ ^ 2 := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec T))
  have hK_bound : (K : Set H) ⊆ {x : H | (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2} := by
    intro x hx
    obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨S, α, rfl⟩ := span_eigenVec_finset_sum hy
    obtain ⟨hnorm, hquad⟩ := ker_add_eigenVec_expansion hsym hx₀ S α
    change (⟪x₀ + ∑ i ∈ S, α i • eigenVec T i,
      T (x₀ + ∑ i ∈ S, α i • eigenVec T i)⟫_ℂ).re ≤
      c * ‖x₀ + ∑ i ∈ S, α i • eigenVec T i‖ ^ 2
    rw [hquad, hnorm]
    calc
      ∑ i ∈ S, i.1.1.re * ‖α i‖ ^ 2
        ≤ ∑ i ∈ S, c * ‖α i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
      _ = c * ∑ i ∈ S, ‖α i‖ ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ c * (‖x₀‖ ^ 2 + ∑ i ∈ S, ‖α i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hc0
  have hclosed : IsClosed {x : H | (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2} :=
    isClosed_le (Complex.continuous_re.comp (continuous_id.inner T.continuous))
      (continuous_const.mul (continuous_norm.pow 2))
  have hmem_cl : u ∈ closure (K : Set H) := by
    rw [← Submodule.topologicalClosure_coe, dense_ker_sup_eigenVec hsym]
    trivial
  exact closure_minimal hK_bound hclosed hmem_cl

private lemma neg_mul_norm_sq_le_re_inner_of_forall_le_eigenvalue {T : H →L[ℂ] H}
    [Fact (IsCompactOperator T)] (hsym : T.IsSymmetric) {c : ℝ} (hc0 : 0 ≤ c)
    (hge : ∀ i : EigenIndex T, -c ≤ i.1.1.re) (u : H) :
    -c * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec T))
  have hK_bound : (K : Set H) ⊆ {x : H | -c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re} := by
    intro x hx
    obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨S, α, rfl⟩ := span_eigenVec_finset_sum hy
    obtain ⟨hnorm, hquad⟩ := ker_add_eigenVec_expansion hsym hx₀ S α
    change -c * ‖x₀ + ∑ i ∈ S, α i • eigenVec T i‖ ^ 2 ≤
      (⟪x₀ + ∑ i ∈ S, α i • eigenVec T i,
        T (x₀ + ∑ i ∈ S, α i • eigenVec T i)⟫_ℂ).re
    rw [hquad, hnorm]
    calc
      -c * (‖x₀‖ ^ 2 + ∑ i ∈ S, ‖α i‖ ^ 2)
        ≤ -c * ∑ i ∈ S, ‖α i‖ ^ 2 := by
          have hx0_sq : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg _
          nlinarith only [hc0, hx0_sq]
      _ = ∑ i ∈ S, (-c) * ‖α i‖ ^ 2 := Finset.mul_sum ..
      _ ≤ ∑ i ∈ S, i.1.1.re * ‖α i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hge i) (sq_nonneg _)
  have hclosed : IsClosed {x : H | -c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (Complex.continuous_re.comp (continuous_id.inner T.continuous))
  have hmem_cl : u ∈ closure (K : Set H) := by
    rw [← Submodule.topologicalClosure_coe, dense_ker_sup_eigenVec hsym]
    trivial
  exact closure_minimal hK_bound hclosed hmem_cl

private lemma exists_positive_eigenvalue_ge_rayleigh {T : H →L[ℂ] H}
    [Fact (IsCompactOperator T)] (hsym : T.IsSymmetric)
    (hT : ContinuousLinearMap.IsHilbertSchmidt T) {u : H}
    (hpos : 0 < (⟪u, T u⟫_ℂ).re) :
    ∃ i : EigenIndex T, (⟪u, T u⟫_ℂ).re / ‖u‖ ^ 2 ≤ i.1.1.re := by
  classical
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hpos
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  set ρ : ℝ := (⟪u, T u⟫_ℂ).re / ‖u‖ ^ 2
  have hρ : 0 < ρ := div_pos hpos hu_sq
  have hρ_eq : ρ * ‖u‖ ^ 2 = (⟪u, T u⟫_ℂ).re := div_mul_cancel₀ _ hu_sq.ne'
  by_contra! hlt
  have hcof := (summable_eigenvalue_sq hsym hT).tendsto_cofinite_zero
  have hfin_sq : {i : EigenIndex T | ¬ i.1.1.re ^ 2 < (ρ / 2) ^ 2}.Finite :=
    hcof.eventually (Iio_mem_nhds (sq_pos_of_pos (half_pos hρ)))
  have hF : {i : EigenIndex T | ρ / 2 ≤ i.1.1.re}.Finite :=
    hfin_sq.subset fun i hi => not_lt.mpr (pow_le_pow_left₀ (half_pos hρ).le hi 2)
  let c : ℝ :=
    if hne : hF.toFinset.Nonempty then
      max (ρ / 2) (hF.toFinset.sup' hne fun i => i.1.1.re)
    else ρ / 2
  have hc_ge : ρ / 2 ≤ c := by
    dsimp only [c]
    split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hc_lt : c < ρ := by
    dsimp only [c]
    split_ifs with hne
    · exact max_lt (half_lt_self hρ) ((Finset.sup'_lt_iff hne).mpr fun i _ => hlt i)
    · exact half_lt_self hρ
  have hle_c : ∀ i : EigenIndex T, i.1.1.re ≤ c := by
    intro i
    by_cases hi : ρ / 2 ≤ i.1.1.re
    · have himem : i ∈ hF.toFinset := hF.mem_toFinset.mpr hi
      have hne : hF.toFinset.Nonempty := ⟨i, himem⟩
      dsimp only [c]
      rw [dif_pos hne]
      exact (Finset.le_sup' (f := fun j : EigenIndex T => j.1.1.re) himem).trans (le_max_right _ _)
    · exact (le_of_not_ge hi).trans hc_ge
  have hub := re_inner_apply_le_of_forall_eigenvalue_le hsym ((half_pos hρ).le.trans hc_ge) hle_c u
  nlinarith only [hρ_eq, hub, hc_lt, hu_sq]

private lemma exists_negative_eigenvalue_le_rayleigh {T : H →L[ℂ] H}
    [Fact (IsCompactOperator T)] (hsym : T.IsSymmetric)
    (hT : ContinuousLinearMap.IsHilbertSchmidt T) {w : H}
    (hneg : (⟪w, T w⟫_ℂ).re < 0) :
    ∃ j : EigenIndex T, j.1.1.re ≤ (⟪w, T w⟫_ℂ).re / ‖w‖ ^ 2 := by
  classical
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hneg
  have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  set ρ : ℝ := -(⟪w, T w⟫_ℂ).re / ‖w‖ ^ 2
  have hρ : 0 < ρ := div_pos (neg_pos.mpr hneg) hw_sq
  have hρ_eq : -ρ * ‖w‖ ^ 2 = (⟪w, T w⟫_ℂ).re := by
    dsimp only [ρ]
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hw_sq.ne']
  by_contra! hgt
  have hgt' : ∀ j : EigenIndex T, -ρ < j.1.1.re := fun j => by
    have h1 := hgt j
    have h2 : (⟪w, T w⟫_ℂ).re / ‖w‖ ^ 2 = -ρ := by dsimp only [ρ]; ring
    linarith only [h1, h2]
  have hcof := (summable_eigenvalue_sq hsym hT).tendsto_cofinite_zero
  have hfin_sq : {j : EigenIndex T | ¬ j.1.1.re ^ 2 < (ρ / 2) ^ 2}.Finite :=
    hcof.eventually (Iio_mem_nhds (sq_pos_of_pos (half_pos hρ)))
  have hF : {j : EigenIndex T | j.1.1.re ≤ -(ρ / 2)}.Finite :=
    hfin_sq.subset fun j hj => not_lt.mpr (by
      simp only [Set.mem_setOf_eq] at hj
      have hneg_ge : ρ / 2 ≤ -j.1.1.re := by linarith only [hj]
      have hp := pow_le_pow_left₀ (half_pos hρ).le hneg_ge 2
      simpa only [neg_sq] using hp)
  let c : ℝ :=
    if hne : hF.toFinset.Nonempty then
      max (ρ / 2) (hF.toFinset.sup' hne fun j => -j.1.1.re)
    else ρ / 2
  have hc_ge : ρ / 2 ≤ c := by
    dsimp only [c]
    split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hc_lt : c < ρ := by
    dsimp only [c]
    split_ifs with hne
    · refine max_lt (half_lt_self hρ) ((Finset.sup'_lt_iff hne).mpr fun j _ => ?_)
      have hj := hgt' j
      linarith only [hj]
    · exact half_lt_self hρ
  have hge_c : ∀ j : EigenIndex T, -c ≤ j.1.1.re := by
    intro j
    by_cases hj : j.1.1.re ≤ -(ρ / 2)
    · have hjmem : j ∈ hF.toFinset := hF.mem_toFinset.mpr hj
      have hne : hF.toFinset.Nonempty := ⟨j, hjmem⟩
      have hsup : -j.1.1.re ≤ c := by
        dsimp only [c]
        rw [dif_pos hne]
        exact (Finset.le_sup' (f := fun k : EigenIndex T => -k.1.1.re) hjmem).trans
          (le_max_right _ _)
      linarith only [hsup]
    · have hlt_j : -(ρ / 2) < j.1.1.re := lt_of_not_ge hj
      linarith only [hlt_j, hc_ge]
  have hlb := neg_mul_norm_sq_le_re_inner_of_forall_le_eigenvalue hsym
    ((half_pos hρ).le.trans hc_ge) hge_c w
  nlinarith only [hρ_eq, hlb, hc_lt, hw_sq]

/-- **Opposite-sign eigenvalue forcing and two-eigenvalue Hilbert–Schmidt bound:** any compact
symmetric Hilbert–Schmidt operator `T` attaining both a positive quadratic-form value at `u` and a
negative quadratic-form value at `w` possesses distinct positive and negative eigenvalues bounded
by the respective Rayleigh quotients, whose squares sum to at most `hsNormSq T`. -/
theorem exists_opposite_sign_eigenvalues {T : H →L[ℂ] H} [Fact (IsCompactOperator T)]
    (hsym : T.IsSymmetric) (hT : ContinuousLinearMap.IsHilbertSchmidt T)
    {u w : H} (hpos : 0 < (⟪u, T u⟫_ℂ).re) (hneg : (⟪w, T w⟫_ℂ).re < 0) :
    ∃ i_plus i_minus : EigenIndex T,
      i_plus ≠ i_minus ∧
      0 < i_plus.1.1.re ∧
      (⟪u, T u⟫_ℂ).re / ‖u‖ ^ 2 ≤ i_plus.1.1.re ∧
      i_minus.1.1.re < 0 ∧
      i_minus.1.1.re ≤ (⟪w, T w⟫_ℂ).re / ‖w‖ ^ 2 ∧
      i_plus.1.1.re ^ 2 + i_minus.1.1.re ^ 2 ≤ ContinuousLinearMap.hsNormSq T := by
  classical
  have hu0 : u ≠ 0 := by rintro rfl; simp at hpos
  have hw0 : w ≠ 0 := by rintro rfl; simp at hneg
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
  obtain ⟨i_plus, hi_plus⟩ := exists_positive_eigenvalue_ge_rayleigh hsym hT hpos
  obtain ⟨i_minus, hi_minus⟩ := exists_negative_eigenvalue_le_rayleigh hsym hT hneg
  have hpos_eig : 0 < i_plus.1.1.re := lt_of_lt_of_le (div_pos hpos hu_sq) hi_plus
  have hneg_eig : i_minus.1.1.re < 0 :=
    lt_of_le_of_lt hi_minus (div_neg_of_neg_of_pos hneg hw_sq)
  have hne : i_plus ≠ i_minus := fun he => by
    subst he
    linarith only [hpos_eig, hneg_eig]
  have horth := orthonormal_eigenVec hsym
  have heig_norm : ∀ j : EigenIndex T, ‖T (eigenVec T j)‖ ^ 2 = j.1.1.re ^ 2 := fun j => by
    rw [apply_eigenVec, norm_smul, horth.1 j, mul_one]
    calc
      ‖j.1.1‖ ^ 2 = ‖(j.1.1.re : ℂ)‖ ^ 2 :=
        congrArg (fun z : ℂ => ‖z‖ ^ 2) (eigenValue_real hsym j).symm
      _ = j.1.1.re ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let S : Finset (EigenIndex T) := {i_plus, i_minus}
  have hsum_le := _root_.RHTower.sum_norm_sq_apply_le_hsNormSq hT
    (horth.comp (fun j : S => (j : EigenIndex T)) Subtype.val_injective)
  have hpair : i_plus.1.1.re ^ 2 + i_minus.1.1.re ^ 2 ≤ ContinuousLinearMap.hsNormSq T := by
    calc
      i_plus.1.1.re ^ 2 + i_minus.1.1.re ^ 2
        = ∑ j ∈ S, j.1.1.re ^ 2 :=
            (Finset.sum_pair (f := fun j : EigenIndex T => j.1.1.re ^ 2) hne).symm
      _ = ∑ j : S, (j : EigenIndex T).1.1.re ^ 2 :=
          (Finset.sum_coe_sort S (fun j : EigenIndex T => j.1.1.re ^ 2)).symm
      _ ≤ ContinuousLinearMap.hsNormSq T := by
          simpa only [Function.comp_apply, heig_norm] using hsum_le
  exact ⟨i_plus, i_minus, hne, hpos_eig, hi_plus, hneg_eig, hi_minus, hpair⟩

private lemma norm_sq_add_norm_sq_sub (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [← re_inner_self_eq_norm_sq (x + y), ← re_inner_self_eq_norm_sq (x - y),
    ← re_inner_self_eq_norm_sq x, ← re_inner_self_eq_norm_sq y,
    inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re]
  ring

end OppositeSignSpectrum

/-- **Doubled Hilbert–Schmidt budget for split-lobe Goldbach test weights:** bilateral chiral
isotropic annihilation forces opposite-sign Rayleigh quotients on `v_- ± v_+`, doubling the
Hilbert–Schmidt lower bound to
`2 * |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤ (‖v_-‖ ^ 2 + ‖v_+‖ ^ 2) ^ 2 * hsNormSq T`. -/
theorem chiral_goldbach_error_sq_le_half_hsNormSq {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
    let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
    let T := unconditionalHardyOperator hN ha hab.le hb
    2 * |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤
      (‖v_minus‖ ^ 2 + ‖v_plus‖ ^ 2) ^ 2 * ContinuousLinearMap.hsNormSq T := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  have hHS := unconditionalHardyOperator_hilbertSchmidt hN ha hab.le hb
  set Δ : ℝ := φ.mass * singularSeries (k + 2) - correlation φ (k + 2)
  have habs_sq : |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 = Δ ^ 2 := by
    rw [abs_sub_comm, sq_abs]
  rw [habs_sq]
  by_cases hΔ : Δ = 0
  · rw [hΔ]
    have hHS_nn : 0 ≤ ContinuousLinearMap.hsNormSq T := ContinuousLinearMap.hsNormSq_nonneg T
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) hHS_nn
  have hsum_eq : (⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ).re = Δ := by
    have h1 : ⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ = (Δ : ℂ) := by
      rw [← chiralHardyVector_splitTestWeight_eq_add ψ hleft hnz (by omega) hab]
      exact chiralHardyVector_testWeight_quadratic_form hN φ ha hab hb
    simpa using congrArg Complex.re h1
  have hdiff_eq : (⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ).re = -Δ := by
    have h1 := chiral_antisymmetric_quadratic_form hN hleft hnz ha hab hb
    simpa [Δ] using congrArg Complex.re h1
  set A : ℝ := ‖v_minus + v_plus‖ ^ 2
  set B : ℝ := ‖v_minus - v_plus‖ ^ 2
  set S : ℝ := ‖v_minus‖ ^ 2 + ‖v_plus‖ ^ 2
  have hpar : A + B = 2 * S := norm_sq_add_norm_sq_sub v_minus v_plus
  have hA_pos : 0 < A := by
    have hne : v_minus + v_plus ≠ 0 := by
      intro hz
      rw [hz] at hsum_eq
      simp at hsum_eq
      exact hΔ hsum_eq.symm
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hB_pos : 0 < B := by
    have hne : v_minus - v_plus ≠ 0 := by
      intro hz
      rw [hz] at hdiff_eq
      simp at hdiff_eq
      exact hΔ (by linarith only [hdiff_eq])
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hrayleigh_sum : (Δ / A) ^ 2 + (Δ / B) ^ 2 ≤ ContinuousLinearMap.hsNormSq T := by
    rcases lt_or_gt_of_ne hΔ with hlt | hgt
    · have hpos : 0 < (⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ).re := by linarith only [hdiff_eq, hlt]
      have hneg : (⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ).re < 0 := by linarith only [hsum_eq, hlt]
      obtain ⟨i_p, i_m, _, _hp0, hip, _hm0, him, hhs⟩ :=
        exists_opposite_sign_eigenvalues hsym hHS hpos hneg
      change (⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ).re / B ≤ i_p.1.1.re at hip
      change i_m.1.1.re ≤ (⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ).re / A at him
      have h1 : (-Δ / B) ^ 2 ≤ i_p.1.1.re ^ 2 := by
        rw [← hdiff_eq]
        exact pow_le_pow_left₀ (div_pos hpos hB_pos).le hip 2
      have h2 : (Δ / A) ^ 2 ≤ i_m.1.1.re ^ 2 := by
        have hle_neg : -(Δ / A) ≤ -i_m.1.1.re := by
          rw [hsum_eq] at him
          linarith only [him]
        have hnn_neg : 0 ≤ -(Δ / A) :=
          neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hlt.le hA_pos.le)
        have hp := pow_le_pow_left₀ hnn_neg hle_neg 2
        simpa only [neg_sq] using hp
      rw [neg_div, neg_sq] at h1
      linarith only [h1, h2, hhs]
    · have hpos : 0 < (⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ).re := by linarith only [hsum_eq, hgt]
      have hneg : (⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ).re < 0 := by linarith only [hdiff_eq, hgt]
      obtain ⟨i_p, i_m, _, _hp0, hip, _hm0, him, hhs⟩ :=
        exists_opposite_sign_eigenvalues hsym hHS hpos hneg
      change (⟪v_minus + v_plus, T (v_minus + v_plus)⟫_ℂ).re / A ≤ i_p.1.1.re at hip
      change i_m.1.1.re ≤ (⟪v_minus - v_plus, T (v_minus - v_plus)⟫_ℂ).re / B at him
      have h1 : (Δ / A) ^ 2 ≤ i_p.1.1.re ^ 2 := by
        rw [← hsum_eq]
        exact pow_le_pow_left₀ (div_pos hpos hA_pos).le hip 2
      have h2 : (Δ / B) ^ 2 ≤ i_m.1.1.re ^ 2 := by
        have hle_neg : Δ / B ≤ -i_m.1.1.re := by
          rw [hdiff_eq, neg_div] at him
          linarith only [him]
        have hp := pow_le_pow_left₀ (div_pos hgt hB_pos).le hle_neg 2
        simpa only [neg_sq] using hp
      linarith only [h1, h2, hhs]
  have halg : 2 * Δ ^ 2 ≤ S ^ 2 * ((Δ / A) ^ 2 + (Δ / B) ^ 2) := by
    have hAB2 : 0 < A ^ 2 * B ^ 2 := by positivity
    rw [div_pow, div_pow, div_add_div _ _ (sq_pos_of_pos hA_pos).ne' (sq_pos_of_pos hB_pos).ne',
      mul_div_assoc', le_div_iff₀ hAB2]
    have hS : S = (A + B) / 2 := by linarith only [hpar]
    rw [hS]
    have hdiff : ((A + B) / 2) ^ 2 * (Δ ^ 2 * B ^ 2 + A ^ 2 * Δ ^ 2) -
        2 * Δ ^ 2 * (A ^ 2 * B ^ 2) =
        Δ ^ 2 / 4 * ((A - B) ^ 2 * ((A + B) ^ 2 + 2 * A * B)) := by ring
    have hnn : 0 ≤ Δ ^ 2 / 4 * ((A - B) ^ 2 * ((A + B) ^ 2 + 2 * A * B)) := by positivity
    linarith only [hdiff, hnn]
  exact halg.trans (mul_le_mul_of_nonneg_left hrayleigh_sum (sq_nonneg S))

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.splitCentralBump
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.integral_chiralSignedProfile_Ioi
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralSignedBeta_mellin_identity
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_leftChiral_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_rightChiral_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_goldbach_polarization
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_antisymmetric_quadratic_form
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_opposite_sign_eigenvalues
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_goldbach_error_sq_le_half_hsNormSq
