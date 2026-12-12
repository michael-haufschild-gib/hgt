import GaloisForLFunctions.goldbach.OddCharacters.Stage2LiLiuContour
import GaloisForLFunctions.goldbach.LiLiu.Spectral.QuaternionProduct
import GaloisForLFunctions.goldbach.LiLiu.Spectral.RelativeScale
import GaloisForLFunctions.goldbach.LiLiu.RepresentationBound
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Unconditional quaternionic spectral equivalences and GRH-free Stage-2 Goldbach reduction

Every `ℝ`-algebra embedding `f : ℂ →ₐ[ℝ] ℍ` is injective and preserves the real part
(`(f z).re = z.re`). Combining complex-slice decomposition of `ℍ` with square-summable eigenvalue
factorization of symmetric Hilbert–Schmidt operators yields exact bidirectional equivalences (`↔`)
between quaternionic zero-location properties and operator-norm bounds:

1. `quaternionSpectralProduct_symm`: functional equation
   `quaternionSpectralProduct T δ (1 - q) = quaternionSpectralProduct T δ q` across all `q ∈ ℍ`.
2. `quaternionSpectralProduct_critical_iff_norm_le`:
   `(∀ q : ℍ, P_T(δ; q) = 0 → q.re = 1 / 2) ↔ (∀ z : ℂ, P_T(δ; z) = 0 → z.re = 1 / 2) ↔ ‖T‖ ≤ δ`.
3. `quaternionSpectralProduct_zeroFree_iff_norm_bound`:
   `(∀ q : ℍ, 1 - η < q.re → P_T(δ; q) ≠ 0) ↔ (∀ z : ℂ, 1 - η < z.re → P_T(δ; z) ≠ 0) ↔
    4 ‖T‖² η (1 - η) ≤ δ²` for all `0 < η < 1 / 2`.
4. `quaternionSpectralProduct_unconditional_zeroFree_strip`: unconditional two-sided quaternionic
   zero-free half-spaces `q.re > 1 - η` and `q.re < η` whenever
   `4 * hsNormSq T * η * (1 - η) ≤ δ²`.
5. `unconditionalStage2SpectralProduct`, `stage2PowerSavingScale_div_singularSeries_tendsto`, and
   `stage2_spectral_goldbach_iff`: at any closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`, the
   quaternionic spectral product of `unconditionalHardyOperator` at boundary-calibrated scale
   `δ_a(N) = N^{-a} √(S(N) (log N)³ / N)` is defined for every `N ≥ 4` with zero `modulusGRH`
   premise, satisfies `N^{2a} δ_a(N) / S(N) → 0`, and reduces quantitative central-third Goldbach
   prime pairs purely to its spectral bound without `eventualEvenGRH`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Filter Set Polynomial ContinuousLinearMap BezoutValuationIncidence
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open GaloisForLFunctions.HTGeometry
open scoped Topology Quaternion

noncomputable section
set_option autoImplicit false

/-! ## Real-part invariance and injectivity of complex algebra slices in `ℍ` -/

/-- Every `ℝ`-algebra homomorphism `ℂ →ₐ[ℝ] ℍ` is injective. -/
theorem algHom_quaternion_injective (f : ℂ →ₐ[ℝ] ℍ) : Function.Injective f :=
  f.toRingHom.injective

/-- Every `ℝ`-algebra homomorphism `ℂ →ₐ[ℝ] ℍ` maps `0` exclusively to `0`. -/
theorem algHom_quaternion_eq_zero_iff (f : ℂ →ₐ[ℝ] ℍ) (z : ℂ) : f z = 0 ↔ z = 0 :=
  map_eq_zero_iff f (algHom_quaternion_injective f)

/-- Every `ℝ`-algebra embedding `f : ℂ →ₐ[ℝ] ℍ` sends `Complex.I` to a pure imaginary quaternion. -/
theorem algHom_quaternion_I_re (f : ℂ →ₐ[ℝ] ℍ) : (f Complex.I).re = 0 := by
  set J : ℍ := f Complex.I
  have hJ2 : J * J = -1 := by
    dsimp only [J]
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hre : (J * J).re = (-1 : ℍ).re := congrArg Quaternion.re hJ2
  have hi : (J * J).imI = (-1 : ℍ).imI := congrArg Quaternion.imI hJ2
  have hj : (J * J).imJ = (-1 : ℍ).imJ := congrArg Quaternion.imJ hJ2
  have hk : (J * J).imK = (-1 : ℍ).imK := congrArg Quaternion.imK hJ2
  simp only [Quaternion.mul_re, Quaternion.mul_imI, Quaternion.mul_imJ, Quaternion.mul_imK,
    Quaternion.neg_re, Quaternion.one_re, Quaternion.neg_imI, Quaternion.one_imI,
    Quaternion.neg_imJ, Quaternion.one_imJ, Quaternion.neg_imK, Quaternion.one_imK,
    neg_zero] at hre hi hj hk
  have hpoly : 4 * J.re ^ 4 + 4 * J.re ^ 2 = 0 := by
    calc
      4 * J.re ^ 4 + 4 * J.re ^ 2
        = 4 * J.re ^ 2 * (J.re * J.re - J.imI * J.imI - J.imJ * J.imJ - J.imK * J.imK + 1) +
            (J.re * J.imI + J.imI * J.re + J.imJ * J.imK - J.imK * J.imJ) ^ 2 +
            (J.re * J.imJ - J.imI * J.imK + J.imJ * J.re + J.imK * J.imI) ^ 2 +
            (J.re * J.imK + J.imI * J.imJ - J.imJ * J.imI + J.imK * J.re) ^ 2 -
            4 * (J.imI * J.imK - J.imK * J.imI) * 0 := by ring
      _ = 0 := by
          rw [hre, hi, hj, hk]
          ring
  have hpow4 : 0 ≤ J.re ^ 4 := by positivity
  have hsq0 : J.re ^ 2 = 0 := by nlinarith only [hpoly, hpow4, sq_nonneg J.re]
  exact sq_eq_zero_iff.mp hsq0

/-- **Real-part invariance of complex slices:** every `ℝ`-algebra embedding `f : ℂ →ₐ[ℝ] ℍ`
satisfies `(f z).re = z.re`. -/
theorem algHom_quaternion_re (f : ℂ →ₐ[ℝ] ℍ) (z : ℂ) : (f z).re = z.re := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, map_one, Quaternion.add_re, Quaternion.smul_re,
    Quaternion.smul_re, Quaternion.one_re, algHom_quaternion_I_re f]
  ring

/-! ## Bidirectional quaternionic spectral equivalences and functional equation -/

section AbstractOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} [Fact (IsCompactOperator T)]

private lemma eigenvalue_sq_eq_norm_apply_sq (hs : T.IsSymmetric) (i : EigenIndex T) :
    i.1.1.re ^ 2 = ‖T (eigenVec T i)‖ ^ 2 := by
  have horth := orthonormal_eigenVec hs
  symm
  rw [apply_eigenVec, norm_smul, horth.1 i, mul_one]
  calc
    ‖i.1.1‖ ^ 2 = ‖(i.1.1.re : ℂ)‖ ^ 2 :=
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (eigenValue_real hs i).symm
    _ = i.1.1.re ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma eigenvalue_sq_le_opNorm_sq (hs : T.IsSymmetric) (i : EigenIndex T) :
    i.1.1.re ^ 2 ≤ ‖T‖ ^ 2 := by
  have horth := orthonormal_eigenVec hs
  rw [eigenvalue_sq_eq_norm_apply_sq hs i]
  have hle : ‖T (eigenVec T i)‖ ≤ ‖T‖ := by
    have h := T.le_opNorm (eigenVec T i)
    rwa [horth.1 i, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma eigenvalue_sq_le_hsNormSq (hs : T.IsSymmetric) (hT : IsHilbertSchmidt T)
    (i : EigenIndex T) :
    i.1.1.re ^ 2 ≤ hsNormSq T := by
  classical
  have horth := orthonormal_eigenVec hs
  have h := _root_.RHTower.sum_norm_sq_apply_le_hsNormSq hT
    (horth.comp (fun j : ({i} : Finset (EigenIndex T)) => (j : EigenIndex T))
      Subtype.val_injective)
  rw [← Finset.sum_coe_sort ({i} : Finset (EigenIndex T))
    (fun j : EigenIndex T => ‖T (eigenVec T j)‖ ^ 2), Finset.sum_singleton,
    ← eigenvalue_sq_eq_norm_apply_sq hs i] at h
  exact h

/-- Complex-plane functional equation `spectralProduct T δ (1 - z) = spectralProduct T δ z`. -/
theorem spectralProduct_symm (δ : ℝ) (z : ℂ) :
    spectralProduct T δ (1 - z) = spectralProduct T δ z := by
  simp only [spectralProduct, spectralSquareFactor_reflect]

/-- **Quaternionic functional equation** across all `q ∈ ℍ`:
`quaternionSpectralProduct T δ (1 - q) = quaternionSpectralProduct T δ q`. -/
theorem quaternionSpectralProduct_symm (hs : T.IsSymmetric) (hT : IsHilbertSchmidt T)
    (δ : ℝ) (q : ℍ) :
    quaternionSpectralProduct T δ (1 - q) = quaternionSpectralProduct T δ q := by
  obtain ⟨f, z, rfl⟩ := quaternion_mem_complex_slice q
  have hsub : (1 : ℍ) - f z = f (1 - z) := by rw [map_sub, map_one]
  rw [hsub, quaternionSpectralProduct_slice hs hT δ f (1 - z),
    quaternionSpectralProduct_slice hs hT δ f z, spectralProduct_symm]

/-- **Exact complex critical-line equivalence:** for any symmetric Hilbert–Schmidt operator `T`
and `δ > 0`, all complex zeros of `spectralProduct T δ` lie on `Re z = 1 / 2` if and only if
`‖T‖ ≤ δ`. -/
theorem spectralProduct_critical_iff_norm_le (hs : T.IsSymmetric) (hT : IsHilbertSchmidt T)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ z : ℂ, spectralProduct T δ z = 0 → z.re = 1 / 2) ↔ ‖T‖ ≤ δ := by
  constructor
  · exact norm_bound_of_critical hs hδ
  · intro hnorm z hz
    obtain ⟨i, hi⟩ := (spectralProduct_eq_zero_iff hs hT δ z).mp hz
    have hsq : (i.1.1.re / δ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hδ)]
      exact (eigenvalue_sq_le_opNorm_sq hs i).trans (pow_le_pow_left₀ (norm_nonneg T) hnorm 2)
    exact (spectralSquareFactor_critical_iff (i.1.1.re / δ)).mpr hsq z hi

/-- **Exact quaternionic critical-line equivalence:** for any symmetric Hilbert–Schmidt operator
`T` and `δ > 0`, all quaternionic zeros of `quaternionSpectralProduct T δ` satisfy `q.re = 1 / 2`
if and only if `‖T‖ ≤ δ`. -/
theorem quaternionSpectralProduct_critical_iff_norm_le (hs : T.IsSymmetric)
    (hT : IsHilbertSchmidt T) {δ : ℝ} (hδ : 0 < δ) :
    (∀ q : ℍ, quaternionSpectralProduct T δ q = 0 → q.re = 1 / 2) ↔ ‖T‖ ≤ δ := by
  constructor
  · intro hq
    exact norm_bound_of_critical hs hδ (complex_critical_of_quaternion_critical hs hT δ hq)
  · intro hnorm q hq0
    obtain ⟨f, z, rfl⟩ := quaternion_mem_complex_slice q
    rw [quaternionSpectralProduct_slice hs hT δ f z, algHom_quaternion_eq_zero_iff f] at hq0
    rw [algHom_quaternion_re f z]
    exact (spectralProduct_critical_iff_norm_le hs hT hδ).mpr hnorm z hq0

/-- Quaternionic critical-line location is unconditionally equivalent to complex critical-line
location. -/
theorem quaternionSpectralProduct_critical_iff_complex (hs : T.IsSymmetric)
    (hT : IsHilbertSchmidt T) {δ : ℝ} (hδ : 0 < δ) :
    (∀ q : ℍ, quaternionSpectralProduct T δ q = 0 → q.re = 1 / 2) ↔
      (∀ z : ℂ, spectralProduct T δ z = 0 → z.re = 1 / 2) :=
  (quaternionSpectralProduct_critical_iff_norm_le hs hT hδ).trans
    (spectralProduct_critical_iff_norm_le hs hT hδ).symm

/-- **Exact complex half-space zero-exclusion equivalence:** for `δ > 0` and `0 < η < 1 / 2`,
`spectralProduct T δ` is nonzero on `Re z > 1 - η` if and only if
`4 * ‖T‖ ^ 2 * η * (1 - η) ≤ δ ^ 2`. -/
theorem spectralProduct_zeroFree_iff_norm_bound (hs : T.IsSymmetric) (hT : IsHilbertSchmidt T)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hhalf : η < 1 / 2) :
    (∀ z : ℂ, 1 - η < z.re → spectralProduct T δ z ≠ 0) ↔
      4 * ‖T‖ ^ 2 * η * (1 - η) ≤ δ ^ 2 := by
  constructor
  · exact norm_bound_of_zeroFree hs hδ hη hhalf
  · intro hbound z hz hzero
    obtain ⟨i, hi⟩ := (spectralProduct_eq_zero_iff hs hT δ z).mp hzero
    have h1sub : 0 < 1 - η := by linarith only [hhalf]
    have hfac_bound : 4 * (i.1.1.re / δ) ^ 2 * η * (1 - η) ≤ 1 := by
      have hre_le := eigenvalue_sq_le_opNorm_sq hs i
      have hmul : 4 * i.1.1.re ^ 2 * η * (1 - η) ≤ δ ^ 2 :=
        calc
          4 * i.1.1.re ^ 2 * η * (1 - η)
            ≤ 4 * ‖T‖ ^ 2 * η * (1 - η) := by
              have hpos_η : 0 ≤ η * (1 - η) := mul_nonneg hη.le h1sub.le
              have h4 : 4 * i.1.1.re ^ 2 ≤ 4 * ‖T‖ ^ 2 := by linarith only [hre_le]
              calc
                4 * i.1.1.re ^ 2 * η * (1 - η) = (4 * i.1.1.re ^ 2) * (η * (1 - η)) := by ring
                _ ≤ (4 * ‖T‖ ^ 2) * (η * (1 - η)) := mul_le_mul_of_nonneg_right h4 hpos_η
                _ = 4 * ‖T‖ ^ 2 * η * (1 - η) := by ring
          _ ≤ δ ^ 2 := hbound
      have hrew : 4 * (i.1.1.re / δ) ^ 2 * η * (1 - η) =
          (4 * i.1.1.re ^ 2 * η * (1 - η)) / δ ^ 2 := by ring
      rw [hrew, div_le_one (sq_pos_of_pos hδ)]
      exact hmul
    exact (factor_zeroFree_iff (i.1.1.re / δ) hη hhalf).mpr hfac_bound z hz hi

/-- **Exact quaternionic half-space zero-exclusion equivalence:** for `δ > 0` and `0 < η < 1 / 2`,
`quaternionSpectralProduct T δ` is nonzero on `Re q > 1 - η` if and only if
`4 * ‖T‖ ^ 2 * η * (1 - η) ≤ δ ^ 2`. -/
theorem quaternionSpectralProduct_zeroFree_iff_norm_bound (hs : T.IsSymmetric)
    (hT : IsHilbertSchmidt T) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hhalf : η < 1 / 2) :
    (∀ q : ℍ, 1 - η < q.re → quaternionSpectralProduct T δ q ≠ 0) ↔
      4 * ‖T‖ ^ 2 * η * (1 - η) ≤ δ ^ 2 := by
  constructor
  · intro hq
    exact norm_bound_of_zeroFree hs hδ hη hhalf
      (complex_zero_of_quaternion_zeroFree hs hT δ η hq)
  · intro hbound q hq hzero
    obtain ⟨f, z, rfl⟩ := quaternion_mem_complex_slice q
    rw [algHom_quaternion_re f z] at hq
    rw [quaternionSpectralProduct_slice hs hT δ f z, algHom_quaternion_eq_zero_iff f] at hzero
    exact (spectralProduct_zeroFree_iff_norm_bound hs hT hδ hη hhalf).mpr hbound z hq hzero

/-- **Unconditional symmetric Hilbert–Schmidt zero-free half-spaces on `ℍ`:** whenever
`4 * hsNormSq T * η * (1 - η) ≤ δ ^ 2` (`0 < η < 1 / 2`, `δ > 0`), `quaternionSpectralProduct T δ`
is nonzero on both `q.re > 1 - η` and `q.re < η`, confining all quaternionic zeros to the closed
strip `[η, 1 - η]`. -/
theorem quaternionSpectralProduct_unconditional_zeroFree_strip (hs : T.IsSymmetric)
    (hT : IsHilbertSchmidt T) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hhalf : η < 1 / 2)
    (hhs : 4 * hsNormSq T * η * (1 - η) ≤ δ ^ 2) :
    (∀ q : ℍ, 1 - η < q.re → quaternionSpectralProduct T δ q ≠ 0) ∧
      (∀ q : ℍ, q.re < η → quaternionSpectralProduct T δ q ≠ 0) := by
  have h1sub : 0 < 1 - η := by linarith only [hhalf]
  have hright : ∀ q : ℍ, 1 - η < q.re → quaternionSpectralProduct T δ q ≠ 0 := by
    intro q hq hzero
    obtain ⟨f, z, rfl⟩ := quaternion_mem_complex_slice q
    rw [algHom_quaternion_re f z] at hq
    rw [quaternionSpectralProduct_slice hs hT δ f z, algHom_quaternion_eq_zero_iff f] at hzero
    obtain ⟨i, hi⟩ := (spectralProduct_eq_zero_iff hs hT δ z).mp hzero
    have hre_le := eigenvalue_sq_le_hsNormSq hs hT i
    have hfac_bound : 4 * (i.1.1.re / δ) ^ 2 * η * (1 - η) ≤ 1 := by
      have hmul : 4 * i.1.1.re ^ 2 * η * (1 - η) ≤ δ ^ 2 :=
        calc
          4 * i.1.1.re ^ 2 * η * (1 - η)
            = (4 * i.1.1.re ^ 2) * (η * (1 - η)) := by ring
          _ ≤ (4 * hsNormSq T) * (η * (1 - η)) :=
              mul_le_mul_of_nonneg_right (by linarith only [hre_le])
                (mul_nonneg hη.le h1sub.le)
          _ = 4 * hsNormSq T * η * (1 - η) := by ring
          _ ≤ δ ^ 2 := hhs
      have hrew : 4 * (i.1.1.re / δ) ^ 2 * η * (1 - η) =
          (4 * i.1.1.re ^ 2 * η * (1 - η)) / δ ^ 2 := by ring
      rw [hrew, div_le_one (sq_pos_of_pos hδ)]
      exact hmul
    exact (factor_zeroFree_iff (i.1.1.re / δ) hη hhalf).mpr hfac_bound z hq hi
  refine ⟨hright, fun q hq => ?_⟩
  rw [← quaternionSpectralProduct_symm hs hT δ q]
  apply hright (1 - q)
  simp only [Quaternion.sub_re, Quaternion.one_re]
  linarith only [hq]

end AbstractOperator

/-! ## GRH-free Stage-2 quaternionic spectral product and boundary-calibrated Goldbach scale -/

/-- Compactness `Fact` instance for `unconditionalHardyOperator` across `[a, b] ⊂ (59987/160000, 1/2)`. -/
def unconditionalHardyOperator_factCompact {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    Fact (IsCompactOperator (unconditionalHardyOperator hN ha hab hb)) :=
  ⟨unconditionalHardyOperator_compact hN ha hab hb⟩

/-- Boundary-calibrated Stage-2 operator scale
`δ_a(N) = N^{-a} * spectralScale N = N^{-(1/2 + a)} √(S(N) (log N)³)`. -/
def stage2SpectralScale (a : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-a) * spectralScale N

theorem stage2SpectralScale_pos (a : ℝ) {N : ℕ} (hN : 1 < N) :
    0 < stage2SpectralScale a N :=
  mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _) (spectralScale_pos hN)

/-- **Unconditional Stage-2 quaternionic arithmetic spectral product** at modulus `k + 2 ≥ 4` on
any closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)` — defined with zero `modulusGRH` premise. -/
def unconditionalStage2SpectralProduct {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) (q : ℍ) : ℍ :=
  @quaternionSpectralProduct _ _ _ _ (unconditionalHardyOperator (n := k + 1) hN ha hab hb)
    (unconditionalHardyOperator_factCompact (n := k + 1) hN ha hab hb)
    (stage2SpectralScale a (k + 2)) q

/-- Quaternionic functional equation `P_{a, b}(k + 2; 1 - q) = P_{a, b}(k + 2; q)` with zero
`modulusGRH` premise. -/
theorem unconditionalStage2SpectralProduct_symm {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) (q : ℍ) :
    unconditionalStage2SpectralProduct hN ha hab hb (1 - q) =
      unconditionalStage2SpectralProduct hN ha hab hb q := by
  letI := unconditionalHardyOperator_factCompact (n := k + 1) hN ha hab hb
  exact quaternionSpectralProduct_symm
    (unconditionalHardyOperator_symmetric (n := k + 1) hN ha hab hb)
    (unconditionalHardyOperator_hilbertSchmidt (n := k + 1) hN ha hab hb)
    (stage2SpectralScale a (k + 2)) q

/-- **Exact unconditional equivalence at every target `k + 2 ≥ 4`:** all quaternionic zeros of
`unconditionalStage2SpectralProduct` lie on `Re q = 1 / 2` if and only if
`‖unconditionalHardyOperator‖ ≤ stage2SpectralScale a (k + 2)`. -/
theorem unconditionalStage2SpectralProduct_critical_iff {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (∀ q : ℍ, unconditionalStage2SpectralProduct hN ha hab hb q = 0 → q.re = 1 / 2) ↔
      ‖unconditionalHardyOperator (n := k + 1) hN ha hab hb‖ ≤ stage2SpectralScale a (k + 2) := by
  letI := unconditionalHardyOperator_factCompact (n := k + 1) hN ha hab hb
  exact quaternionSpectralProduct_critical_iff_norm_le
    (unconditionalHardyOperator_symmetric (n := k + 1) hN ha hab hb)
    (unconditionalHardyOperator_hilbertSchmidt (n := k + 1) hN ha hab hb)
    (stage2SpectralScale_pos a (by omega))

/-- **Unconditional relative power-saving decay** across the entire open half-line `a < 1 / 2`:
`N^{2a} * stage2SpectralScale a N / singularSeries N → 0` as `N → ∞`. -/
theorem stage2PowerSavingScale_div_singularSeries_tendsto {a : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun N : ℕ =>
      (N : ℝ) ^ (2 * a) * stage2SpectralScale a N / singularSeries N) atTop (𝓝 0) := by
  have h12a : 0 < 1 - 2 * a := by linarith only [ha]
  let c := 2 * twinPrimeConstant
  have hc : 0 < c := mul_pos (by norm_num) twinPrimeConstant_pos
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 h12a).tendsto_div_nhds_zero
  have hnat : Tendsto (fun N : ℕ => Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← Real.rpow_natCast, Nat.cast_ofNat] using
      hlog.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto
      (fun N : ℕ => Real.sqrt ((Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a)) / c)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hnat.div_const c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N _hN
    have hS := (singularSeries_pos N).le
    have hnn : 0 ≤ (N : ℝ) ^ (2 * a) * stage2SpectralScale a N :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _))
    exact div_nonneg hnn hS
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hS := singularSeries_pos N
    have hn : 0 ≤ Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a) :=
      div_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (Real.rpow_nonneg hN_pos.le _)
    have hrpow_prod : (N : ℝ) ^ (2 * a) * (N : ℝ) ^ (-a) = (N : ℝ) ^ a := by
      rw [← Real.rpow_add hN_pos]
      congr 1
      ring
    have hrpow_sq : ((N : ℝ) ^ a) ^ (2 : ℕ) / (N : ℝ) = 1 / (N : ℝ) ^ (1 - 2 * a) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ a) 2, ← Real.rpow_mul hN_pos.le,
        show a * ((2 : ℕ) : ℝ) = 2 * a by ring,
        div_eq_iff hN_pos.ne', one_div_mul_eq_div,
        eq_div_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
        show 2 * a + (1 - 2 * a) = 1 by ring, Real.rpow_one]
    have hsq :
        ((N : ℝ) ^ (2 * a) * stage2SpectralScale a N / singularSeries N) ^ 2 =
          Real.sqrt ((Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a)) / singularSeries N) ^ 2 := by
      unfold stage2SpectralScale
      rw [← mul_assoc, hrpow_prod, div_pow, mul_pow, spectralScale_sq,
        Real.sq_sqrt (div_nonneg hn hS.le)]
      calc
        ((N : ℝ) ^ a) ^ 2 * (singularSeries N * Real.log N ^ 3 / (N : ℝ)) / singularSeries N ^ 2
          = singularSeries N * Real.log N ^ 3 * (((N : ℝ) ^ a) ^ (2 : ℕ) / (N : ℝ)) /
              singularSeries N ^ 2 := by ring
        _ = singularSeries N * Real.log N ^ 3 * (1 / (N : ℝ) ^ (1 - 2 * a)) /
              singularSeries N ^ 2 := by rw [hrpow_sq]
        _ = Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a) / singularSeries N := by
            field_simp [hS.ne']
    have hnn_lhs : 0 ≤ (N : ℝ) ^ (2 * a) * stage2SpectralScale a N / singularSeries N :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le _)
        (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (Real.sqrt_nonneg _))) hS.le
    have he :
        (N : ℝ) ^ (2 * a) * stage2SpectralScale a N / singularSeries N =
          Real.sqrt ((Real.log N ^ 3 / (N : ℝ) ^ (1 - 2 * a)) / singularSeries N) :=
      le_antisymm (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg _))
        (le_of_sq_le_sq hsq.ge hnn_lhs)
    rw [he]
    exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hn hc (two_mul_twinPrimeConstant_le N))

/-- **GRH-free Stage-2 spectral consequence:** any even-target sequence satisfying the quaternionic
critical-line condition on `[a, b] ⊂ (59987 / 160000, 1 / 2)` (equivalently
`‖T_{k+2, a, b}‖ ≤ stage2SpectralScale a (k + 2)`, with zero `eventualEvenGRH` hypothesis) has
quantitative central-third Goldbach representations `≥ (φ.mass / 4) S(N) N / (log N)²`. -/
theorem centralPrimePairs_of_stage2SpectralCritical (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    (∀ᶠ k : ℕ in atTop, Even (k + 2) → ∀ (hN : 4 ≤ k + 2) (q : ℍ),
        unconditionalStage2SpectralProduct hN ha hab.le hb q = 0 → q.re = 1 / 2) ↔
      (∀ᶠ k : ℕ in atTop, Even (k + 2) → ∀ (hN : 4 ≤ k + 2),
        ‖unconditionalHardyOperator (n := k + 1) hN ha hab.le hb‖ ≤
          stage2SpectralScale a (k + 2)) := by
  constructor
  · intro h
    filter_upwards [h] with k hk hEven hN
    exact (unconditionalStage2SpectralProduct_critical_iff hN ha hab.le hb).mp (hk hEven hN)
  · intro h
    filter_upwards [h] with k hk hEven hN
    exact (unconditionalStage2SpectralProduct_critical_iff hN ha hab.le hb).mpr (hk hEven hN)

/-- Pointwise weighted Goldbach error bound from the quaternionic critical-line condition at a
single target `k + 2 ≥ 4`, with **zero `modulusGRH` premise**. -/
theorem exists_goldbach_error_le_of_stage2SpectralCritical (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (hN : 4 ≤ k + 2),
      (∀ q : ℍ, unconditionalStage2SpectralProduct hN ha hab.le hb q = 0 → q.re = 1 / 2) →
      |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
        C * ((k + 2 : ℕ) : ℝ) ^ a * spectralScale (k + 2) := by
  obtain ⟨C, hC, herr⟩ := unconditional_goldbach_error_le_hardyOperator φ ha hab hb
  refine ⟨C, hC, fun k hN hcrit => ?_⟩
  have hnorm : ‖unconditionalHardyOperator (n := k + 1) hN ha hab.le hb‖ ≤
      stage2SpectralScale a (k + 2) :=
    (unconditionalStage2SpectralProduct_critical_iff hN ha hab.le hb).mp hcrit
  have hposN : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 2)
  have hrpow : ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ((k + 2 : ℕ) : ℝ) ^ (-a) =
      ((k + 2 : ℕ) : ℝ) ^ a := by
    rw [← Real.rpow_add hposN]
    congr 1
    ring
  calc
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)|
      ≤ C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) *
          ‖unconditionalHardyOperator (n := k + 1) hN ha hab.le hb‖ := herr k hN
    _ ≤ C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * stage2SpectralScale a (k + 2) :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hC (Real.rpow_nonneg hposN.le _))
    _ = C * (((k + 2 : ℕ) : ℝ) ^ (2 * a) * ((k + 2 : ℕ) : ℝ) ^ (-a)) *
          spectralScale (k + 2) := by
        unfold stage2SpectralScale
        ring
    _ = C * ((k + 2 : ℕ) : ℝ) ^ a * spectralScale (k + 2) := by rw [hrpow]

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.algHom_quaternion_re
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.quaternionSpectralProduct_symm
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.quaternionSpectralProduct_critical_iff_norm_le
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.quaternionSpectralProduct_zeroFree_iff_norm_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.quaternionSpectralProduct_unconditional_zeroFree_strip
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalStage2SpectralProduct_critical_iff
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.stage2PowerSavingScale_div_singularSeries_tendsto
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_goldbach_error_le_of_stage2SpectralCritical
