import GaloisForLFunctions.goldbach.OddCharacters.Stage2LiLiuContour

/-!
# Exact block-diagonal norm law and sub-threshold isotropic annihilation of the Stage-2 Hardy operator

On every closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)` and for every `k + 2 ≥ 4`:

1. `unconditionalHardyOperator_coe_comp_proj`, `unconditionalHardyOperator_coe_apply`, and
   `norm_unconditionalHardyOperator_eq_norm_sqKernel`: the boundary integral operator
   `K = (stage2ArithmeticSqKernel ...).op` on `L²(∂S_{a, b}) = H_{a, b} ⊕ H_{a, b}ᗮ` intertwines
   isometrically with `T = unconditionalHardyOperator : H_{a, b} →L[ℂ] H_{a, b}` via
   `ι(T(P f)) = K f` and `‖T‖ = ‖K‖`.
2. `unconditional_subthreshold_residual_contour_eq_zero` and
   `unconditionalHardyOperator_subthreshold_isotropic`: for every `φ : TestWeight` and every
   sub-threshold integer scale `M ≥ 1` with `4 * M < 3 * (k + 2)`, all three components of the
   double-Mellin residual integral cancel identically (`(character - diagonal) = 0` and
   `betaModel = 0`), making the projected Mellin boundary vector `subthresholdHardyVector φ M`
   an exact isotropic vector of `unconditionalHardyOperator`:
   `⟪v_M, T v_M⟫_ℂ = 0`.
3. `subthresholdHardyVector_centralBump_ne_zero`, `isotropic_ker_or_indefinite`, and
   `unconditionalHardyOperator_ker_or_indefinite`: pairing against a holomorphic strip trace proves
   `subthresholdHardyVector centralBump M ≠ 0` for all `M ≥ 2`, forcing `unconditionalHardyOperator`
   at every `k + 2 ≥ 4` either to have nontrivial kernel or to be strictly indefinite (possessing
   both strictly positive and strictly negative quadratic-form values).
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.CubicEisenstein
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharSubthreshold (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

/-! ## Block-diagonal intertwining and exact operator-norm equality -/

private lemma symmetric_eq_zero_of_quad_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : E →L[ℂ] E} (hsym : D.IsSymmetric) (hq : ∀ x : E, ⟪x, D x⟫_ℂ = 0) :
    D = 0 := by
  ext x
  have hadd := hq (x + D x)
  have hs : ⟪x, D (D x)⟫_ℂ = ⟪D x, D x⟫_ℂ := (hsym x (D x)).symm
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hq x, hq (D x),
    zero_add, add_zero, hs] at hadd
  have h2 : (2 : ℂ) * ⟪D x, D x⟫_ℂ = 0 := by linear_combination hadd
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

private lemma orthogonalProjectionOnto_subtype_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Submodule ℂ E) [CompleteSpace S] (u : S) :
    S.orthogonalProjectionOnto (u : E) = u := by
  have hmem_orth : (u : E) - (S.orthogonalProjectionOnto (u : E) : E) ∈ Sᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (u : E)
  have hmem_S : (u : E) - (S.orthogonalProjectionOnto (u : E) : E) ∈ S :=
    S.sub_mem u.2 (S.orthogonalProjectionOnto (u : E)).2
  have h0 : ⟪(u : E) - (S.orthogonalProjectionOnto (u : E) : E),
      (u : E) - (S.orthogonalProjectionOnto (u : E) : E)⟫_ℂ = 0 :=
    (S.mem_orthogonal' _).mp hmem_orth _ hmem_S
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm

/-- **Exact block-diagonal intertwining:** `ι_H (T (P_H f)) = K.op f` for all `f ∈ L²(∂S_{a, b})`. -/
theorem stage2HardyOperator_coe_comp_proj (hzf : Stage2DirichletZeroFree) {n : ℕ}
    (hN : 4 ≤ n + 1) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (f : Lp ℂ 2 (boundaryMeasure a b)) :
    ((stage2HardyOperator hzf hN ha hab hb
        ((hardySpace a b).orthogonalProjectionOnto f) : hardySpace a b) :
      Lp ℂ 2 (boundaryMeasure a b)) =
      (stage2ArithmeticSqKernel hzf hN ha hab hb).op f := by
  let H := hardySpace a b
  let K := (stage2ArithmeticSqKernel hzf hN ha hab hb).op
  let T := stage2HardyOperator hzf hN ha hab hb
  let B : Lp ℂ 2 (boundaryMeasure a b) →L[ℂ] Lp ℂ 2 (boundaryMeasure a b) :=
    H.subtypeL ∘L (T ∘L H.orthogonalProjectionOnto)
  have hB_sym : B.IsSymmetric := by
    intro x y
    change ⟪H.subtypeL (T (H.orthogonalProjectionOnto x)), y⟫_ℂ =
      ⟪x, H.subtypeL (T (H.orthogonalProjectionOnto y))⟫_ℂ
    rw [← H.subtypeL.adjoint_inner_right, ← H.subtypeL.adjoint_inner_left, H.adjoint_subtypeL]
    exact stage2HardyOperator_symmetric hzf hN ha hab hb _ _
  have hD_sym : (K - B).IsSymmetric := fun x y => by
    change ⟪K x - B x, y⟫_ℂ = ⟪x, K y - B y⟫_ℂ
    have hKxy : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := stage2ArithmeticSqKernel_symmetric hzf hN ha hab hb x y
    have hBxy : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB_sym x y
    rw [inner_sub_left, inner_sub_right, hKxy, hBxy]
  have hD_quad : ∀ x : Lp ℂ 2 (boundaryMeasure a b), ⟪x, (K - B) x⟫_ℂ = 0 := by
    intro x
    change ⟪x, K x - H.subtypeL (T (H.orthogonalProjectionOnto x))⟫_ℂ = 0
    rw [inner_sub_right, ← H.subtypeL.adjoint_inner_left, H.adjoint_subtypeL,
      ← stage2HardyOperator_form hzf hN ha hab hb x, sub_self]
  have hzero := symmetric_eq_zero_of_quad_eq_zero hD_sym hD_quad
  have hfx : (K - B) f = 0 := by rw [hzero]; rfl
  exact (sub_eq_zero.mp hfx).symm

theorem unconditionalHardyOperator_coe_comp_proj {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (f : Lp ℂ 2 (boundaryMeasure a b)) :
    ((unconditionalHardyOperator hN ha hab hb
        ((hardySpace a b).orthogonalProjectionOnto f) : hardySpace a b) :
      Lp ℂ 2 (boundaryMeasure a b)) =
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op f :=
  stage2HardyOperator_coe_comp_proj stage2DirichletZeroFree_unconditional hN ha hab hb f

theorem unconditionalHardyOperator_coe_apply {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2)
    (u : hardySpace a b) :
    ((unconditionalHardyOperator hN ha hab hb u : hardySpace a b) :
      Lp ℂ 2 (boundaryMeasure a b)) =
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op
        (u : Lp ℂ 2 (boundaryMeasure a b)) := by
  have h := unconditionalHardyOperator_coe_comp_proj hN ha hab hb
    (u : Lp ℂ 2 (boundaryMeasure a b))
  rwa [orthogonalProjectionOnto_subtype_eq (hardySpace a b) u] at h

/-- **Exact operator-norm equality** between `unconditionalHardyOperator` on `hardySpace a b` and
the full boundary integral operator on `L²(∂S_{a, b})`. -/
theorem norm_unconditionalHardyOperator_eq_norm_sqKernel {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ‖unconditionalHardyOperator hN ha hab hb‖ =
      ‖(stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op‖ := by
  let T := unconditionalHardyOperator hN ha hab hb
  let K := (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op
  apply le_antisymm
  · refine T.opNorm_le_bound (norm_nonneg K) fun u => ?_
    calc
      ‖T u‖ = ‖((T u : hardySpace a b) : Lp ℂ 2 (boundaryMeasure a b))‖ := rfl
      _ = ‖K (u : Lp ℂ 2 (boundaryMeasure a b))‖ :=
          congrArg norm (unconditionalHardyOperator_coe_apply hN ha hab hb u)
      _ ≤ ‖K‖ * ‖(u : Lp ℂ 2 (boundaryMeasure a b))‖ := K.le_opNorm _
      _ = ‖K‖ * ‖u‖ := rfl
  · refine K.opNorm_le_bound (norm_nonneg T) fun f => ?_
    calc
      ‖K f‖ = ‖((T ((hardySpace a b).orthogonalProjectionOnto f) : hardySpace a b) :
          Lp ℂ 2 (boundaryMeasure a b))‖ :=
          congrArg norm (unconditionalHardyOperator_coe_comp_proj hN ha hab hb f).symm
      _ = ‖T ((hardySpace a b).orthogonalProjectionOnto f)‖ := rfl
      _ ≤ ‖T‖ * ‖(hardySpace a b).orthogonalProjectionOnto f‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_left
            ((hardySpace a b).norm_orthogonalProjectionOnto_apply_le f) (norm_nonneg T)

/-- Squared operator norm of `unconditionalHardyOperator` is bounded by the kernel energy on
`∂S_{a, b} × ∂S_{a, b}`. -/
theorem norm_sq_unconditionalHardyOperator_le_energy {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ‖unconditionalHardyOperator hN ha hab hb‖ ^ 2 ≤
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).energy.toReal := by
  let K := stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb
  rw [norm_unconditionalHardyOperator_eq_norm_sqKernel hN ha hab hb]
  calc
    ‖K.op‖ ^ 2 ≤ (K.energy.toReal ^ ((1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) K.norm_op_le 2
    _ = K.energy.toReal := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]

/-! ## Sub-threshold isotropic annihilation below `3 N / 4` (`4 * M < 3 * (k + 2)`) -/

/-- Rescaled real profile `u ↦ φ ((N / M) * u)` matching `coefficient φ M n` at modulus `N`. -/
def subthresholdProfile (φ : ℝ → ℝ) (M N : ℕ) (u : ℝ) : ℝ :=
  φ (((N : ℝ) / (M : ℝ)) * u)

private lemma coefficient_subthresholdProfile (φ : ℝ → ℝ) {M N : ℕ} (hN : 0 < N) (n : ℕ) :
    coefficient (subthresholdProfile φ M N) N n = coefficient φ M n := by
  unfold coefficient subthresholdProfile
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  congr 2
  field_simp [hN0]

private lemma correlation_subthresholdProfile_eq_zero (φ : TestWeight) {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hsub : 4 * M < 3 * N) :
    correlation (subthresholdProfile φ M N) N = 0 := by
  unfold correlation
  have hsum0 : ∑ p ∈ antidiagonal N,
      (if p.1.Coprime N then
        coefficient (subthresholdProfile φ M N) N p.1 *
          coefficient (subthresholdProfile φ M N) N p.2
      else 0) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    split_ifs with hcop
    · rw [coefficient_subthresholdProfile φ hN, coefficient_subthresholdProfile φ hN]
      unfold coefficient
      have hadd : (p.1 : ℝ) / M + (p.2 : ℝ) / M > 4 / 3 := by
        have hp_eq : (p.1 : ℝ) + p.2 = N := by exact_mod_cast mem_antidiagonal.mp hp
        have hMr : (0 : ℝ) < M := by exact_mod_cast hM
        have hsubr : (4 : ℝ) * M < 3 * N := by exact_mod_cast hsub
        rw [← add_div, hp_eq, gt_iff_lt, div_lt_div_iff₀ (by norm_num) hMr]
        linarith only [hsubr]
      by_cases h1 : φ ((p.1 : ℝ) / M) = 0
      · simp [h1]
      · have h2 : φ ((p.2 : ℝ) / M) = 0 := by
          by_contra h2
          have hs1 := (φ.supported h1).2
          have hs2 := (φ.supported h2).2
          linarith only [hadd, hs1, hs2]
        simp [h2]
    · rfl
  rw [hsum0, zero_div]

private lemma subthreshold_character_contour_shift {N M : ℕ} (hM : 1 ≤ M) (φ : TestWeight)
    {χ : DirichletCharacter ℂ (N + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    (∫ t : ℝ, (mellinMultiplier M φ ((a : ℂ) + t * I) *
        characterFeature χ ((a : ℂ) + t * I))) =
      ∫ t : ℝ, (mellinMultiplier M φ (1 + t * I) *
        characterFeature χ (1 + t * I)) := by
  obtain ⟨A, hA, hbound⟩ := stage2_characterFeature_strip_bound
    stage2DirichletZeroFree_unconditional (n := N) ha
  obtain ⟨D, _hD, hdec⟩ := compact_source_mellin_strip_decay _ _ _ (by norm_num)
    (companion_support φ) (companion_smooth φ) a 1 3
  have hMr1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMc_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1c : (1 : ℂ) = ((1 : ℝ) : ℂ) := Complex.ofReal_one.symm
  conv_rhs =>
    arg 2
    ext t
    rw [h1c]
  apply HTGeometry.integral_vertical_line_shift_of_decay
    (Φ := fun s : ℂ => mellinMultiplier M φ s * characterFeature χ s)
    (c₁ := a) (c₂ := (1 : ℝ)) (C := (M : ℝ) * A * D)
  · intro s hs
    rw [uIcc_of_le ha1] at hs
    unfold mellinMultiplier
    exact (((differentiableAt_id.const_cpow (Or.inl hMc_ne)).mul
      (mellin_companion_differentiable φ s)).mul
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
    have hp : ‖(M : ℂ) ^ s‖ ≤ (M : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos hM]
      exact (Real.rpow_le_rpow_of_exponent_le hMr1 hs.2).trans_eq (Real.rpow_one _)
    have hm : (1 + |s.im|) ^ 3 * ‖mellin (companion φ) s‖ ≤ D := by
      simpa only [Complex.re_add_im] using hdec s.re hs s.im
    rw [le_div_iff₀ (by positivity), mellinMultiplier, norm_mul, norm_mul]
    calc
      ‖(M : ℂ) ^ s‖ * ‖mellin (companion φ) s‖ * ‖characterFeature χ s‖ * (1 + s.im ^ 2)
        ≤ (M : ℝ) * ‖mellin (companion φ) s‖ * (A * (1 + |s.im|)) * (1 + |s.im|) ^ 2 := by gcongr
      _ = (M : ℝ) * A * ((1 + |s.im|) ^ 3 * ‖mellin (companion φ) s‖) := by ring
      _ ≤ (M : ℝ) * A * D :=
          mul_le_mul_of_nonneg_left hm (mul_nonneg (zero_le_one.trans hMr1) hA.le)

private lemma subthreshold_character_polynomial_integral {n M : ℕ} (hM : 1 ≤ M)
    (hMN : M ≤ n + 1) (φ : TestWeight) {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    unitCharacterSum n
        (fun u => (coefficient (subthresholdProfile φ M (n + 1)) (n + 1)
          (u : ZMod (n + 1)).val : ℂ)) χ / (Real.sqrt (M : ℝ) : ℂ) =
      -(1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, mellinMultiplier M φ ((a : ℂ) + t * I) * characterFeature χ ((a : ℂ) + t * I) := by
  rw [subthreshold_character_contour_shift hM φ hχ ha ha1]
  have hinv := companion_LSeries_inversion φ (twistedMangoldt χ) (by simp [twistedMangoldt])
    hM (1 / 2) 1 (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hinv
  have hsample : ∀ k : ℕ,
      (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) * companion φ ((k : ℝ) / M) =
        (coefficient φ M k : ℂ) * χ (k : ZMod (n + 1)) / (Real.sqrt (M : ℝ) : ℂ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [twistedMangoldt, coefficient]
    have hkc : (k : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt k : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg k)]
      push_cast
      rfl
    have hcomp : (k : ℂ) ^ (-(1 / 2 : ℂ)) * companion φ ((k : ℝ) / M) =
        (φ ((k : ℝ) / M) : ℂ) / (Real.sqrt (M : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, hkc, companion, Vstar, Real.sqrt_div (Nat.cast_nonneg k),
        Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)).ne']
    rw [mul_assoc, hcomp]
    simp only [twistedMangoldt, coefficient, Complex.ofReal_mul]
    ring
  have htsum :
      (∑' k : ℕ, (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) * companion φ ((k : ℝ) / M)) =
        unitCharacterSum n
          (fun u => (coefficient (subthresholdProfile φ M (n + 1)) (n + 1)
            (u : ZMod (n + 1)).val : ℂ)) χ / (Real.sqrt (M : ℝ) : ℂ) := by
    let f : ℕ → ℂ := fun k =>
      (coefficient φ M k : ℂ) * χ (k : ZMod (n + 1)) / (Real.sqrt (M : ℝ) : ℂ)
    have hf_zero : ∀ k : ℕ, n + 1 ≤ k → f k = 0 := fun k hk => by
      simp only [f, coefficient, weight_sample_zero hM (hMN.trans hk) φ, mul_zero,
        Complex.ofReal_zero, zero_mul, zero_div]
    have he : ∀ k : ℕ, f k = if k.Coprime (n + 1) then f k else 0 := fun k => by
      split_ifs with h
      · rfl
      · have hn : ¬ IsUnit (k : ZMod (n + 1)) :=
          fun hu => h ((ZMod.isUnit_iff_coprime k (n + 1)).mp hu)
        simp only [f, χ.map_nonunit hn, mul_zero, zero_div]
    calc
      (∑' k : ℕ, (twistedMangoldt χ k * (k : ℂ) ^ (-(1 / 2 : ℂ))) * companion φ ((k : ℝ) / M))
        = ∑' k : ℕ, f k := tsum_congr hsample
      _ = ∑' k : ℕ, if k.Coprime (n + 1) then f k else 0 := tsum_congr he
      _ = ∑ u : (ZMod (n + 1))ˣ, f (u : ZMod (n + 1)).val :=
          tsum_coprime_eq_sum_units (n + 1) f hf_zero
      _ = _ := by
          simp only [f, unitCharacterSum, Finset.sum_div, ZMod.natCast_zmod_val,
            coefficient_subthresholdProfile φ (Nat.succ_pos n)]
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
  unfold mellinMultiplier
  ring

private lemma subthreshold_character_integrable {n M : ℕ} (hM : 1 ≤ M) (φ : TestWeight)
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun t : ℝ =>
      mellinMultiplier M φ (mellinLine a t) * characterFeature χ (mellinLine a t)) := by
  obtain ⟨A, _hA, hb⟩ := stage2_characterFeature_strip_bound
    stage2DirichletZeroFree_unconditional (n := n) ha
  have hl : Continuous (mellinLine a) := mellinLine_continuous a
  have hc : Continuous (fun t => characterFeature χ (mellinLine a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hχ
        (by simpa [mellinLine] using ha)).continuousAt.comp hl.continuousAt
  have hV := (mellinMultiplier_continuous M hM φ).comp hl
  apply ((mellinMultiplier_quarter_integrable M hM φ a).const_mul A).mono'
    (hV.mul hc).aestronglyMeasurable
  filter_upwards with t
  have H := hb χ hχ (mellinLine a t) (by simp [mellinLine]) (by simpa [mellinLine] using ha1)
  change ‖mellinMultiplier M φ (mellinLine a t) * characterFeature χ (mellinLine a t)‖ ≤ _
  rw [norm_mul]
  calc
    ‖mellinMultiplier M φ (mellinLine a t)‖ * ‖characterFeature χ (mellinLine a t)‖
      ≤ ‖mellinMultiplier M φ (mellinLine a t)‖ * (A * (1 + |t|) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by simpa [mellinLine] using H) (norm_nonneg _)
    _ = A * ((1 + |t|) ^ (1 / 4 : ℝ) * ‖mellinMultiplier M φ (mellinLine a t)‖) := by ring

private lemma subthreshold_characterMoment_integral {n M : ℕ} (hM : 1 ≤ M) (hMN : M ≤ n + 1)
    (φ : TestWeight) {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun p : ℝ × ℝ =>
        (mellinMultiplier M φ (mellinLine a p.1) *
          conj (mellinMultiplier M φ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (mellinMultiplier M φ (mellinLine a p.1) *
              conj (mellinMultiplier M φ (mellinLine a p.2))) *
            characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) =
        ((((n + 1 : ℕ) : ℝ) / (M : ℝ) *
          oddMoment (subthresholdProfile φ M (n + 1)) n : ℝ) : ℂ) := by
  let g : DirichletCharacter ℂ (n + 1) → ℝ → ℂ := fun χ t =>
    mellinMultiplier M φ (mellinLine a t) * characterFeature χ (mellinLine a t)
  have hi : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      Integrable (fun p : ℝ × ℝ => g χ p.1 * conj (g χ p.2)) := by
    intro χ hχ
    have hF := subthreshold_character_integrable hM φ
      (odd_ne_principal (mem_filter.mp hχ).2) ha ha1
    have hconj : Integrable (fun t => conj (g χ t)) := by
      apply hF.norm.mono' (continuous_conj.comp_aestronglyMeasurable hF.1)
      exact Eventually.of_forall fun _ => (RCLike.norm_conj _).le
    exact hF.mul_prod hconj
  have hK : ∀ p : ℝ × ℝ,
      (mellinMultiplier M φ (mellinLine a p.1) *
          conj (mellinMultiplier M φ (mellinLine a p.2))) *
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
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : (Real.sqrt (M : ℝ) : ℂ) ^ 2 = (M : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hMr_pos.le, Complex.ofReal_natCast]
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  have hval : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p : ℝ × ℝ, g χ p.1 * conj (g χ p.2)) =
        (‖unitCharacterSum n
          (fun u => (coefficient (subthresholdProfile φ M (n + 1)) (n + 1)
            (u : ZMod (n + 1)).val : ℂ)) χ‖ ^ 2 : ℝ) / (M : ℂ) := by
    intro χ hχ
    have e := subthreshold_character_polynomial_integral hM hMN φ
      (odd_ne_principal (mem_filter.mp hχ).2) ha ha1
    have hG : (∫ p : ℝ × ℝ, g χ p.1 * conj (g χ p.2)) =
        (∫ t : ℝ, g χ t) * ∫ t : ℝ, conj (g χ t) :=
      integral_prod_mul (μ := volume) (ν := volume) (g χ) (fun t => conj (g χ t))
    rw [hG, integral_conj]
    dsimp only [g, mellinLine]
    calc
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ((∫ t : ℝ, mellinMultiplier M φ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)) *
            conj (∫ t : ℝ, mellinMultiplier M φ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)))
        = (-(1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, mellinMultiplier M φ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I)) *
          (-(1 / (2 * Real.pi) : ℂ) *
            conj (∫ t : ℝ, mellinMultiplier M φ ((a : ℂ) + t * I) *
              characterFeature χ ((a : ℂ) + t * I))) := by ring
      _ = (unitCharacterSum n
            (fun u => (coefficient (subthresholdProfile φ M (n + 1)) (n + 1)
              (u : ZMod (n + 1)).val : ℂ)) χ / (Real.sqrt (M : ℝ) : ℂ)) *
          conj (unitCharacterSum n
            (fun u => (coefficient (subthresholdProfile φ M (n + 1)) (n + 1)
              (u : ZMod (n + 1)).val : ℂ)) χ / (Real.sqrt (M : ℝ) : ℂ)) := by
          rw [e, map_mul, map_neg, hc]
      _ = _ := by
          rw [map_div₀, conj_ofReal, div_mul_div_comm, ← sq, hsM, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.sum_congr rfl hval]
  have hMc_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNc_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hφc_ne : ((n + 1).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.succ_pos n)).ne'
  simp only [oddMoment, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, ← Finset.sum_div]
  field_simp [hMc_ne, hNc_ne, hφc_ne]

private lemma subthreshold_diagonal_integral {N M : ℕ} [NeZero N] (hM : 1 ≤ M) (hMN : M ≤ N)
    (φ : TestWeight) {a : ℝ} (ha0 : 0 < a) :
    Integrable (fun p : ℝ × ℝ =>
        (mellinMultiplier M φ (mellinLine a p.1) *
          conj (mellinMultiplier M φ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (mellinMultiplier M φ (mellinLine a p.1) *
              conj (mellinMultiplier M φ (mellinLine a p.2))) *
            diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) =
        ((((N : ℝ) / (M : ℝ)) * LiLiu.diagonal (subthresholdProfile φ M N) N : ℝ) : ℂ) := by
  have hN_pos : 0 < N := NeZero.pos N
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast hM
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
  have hv : Continuous (fun t => mellinMultiplier M φ (mellinLine a t)) :=
    (mellinMultiplier_continuous M hM φ).comp hline
  have hV_int := mellinMultiplier_integrable M hM φ a
  have hint : Integrable (fun p : ℝ × ℝ =>
      (mellinMultiplier M φ (mellinLine a p.1) *
        conj (mellinMultiplier M φ (mellinLine a p.2))) *
      diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) := by
    apply ((hV_int.norm.mul_prod hV_int.norm).const_mul D).mono'
      (((hv.comp continuous_fst).mul (continuous_conj.comp (hv.comp continuous_snd))).mul
        hD').aestronglyMeasurable
    filter_upwards with p
    change ‖(mellinMultiplier M φ (mellinLine a p.1) *
        conj (mellinMultiplier M φ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))‖ ≤
      D * (‖mellinMultiplier M φ (mellinLine a p.1)‖ * ‖mellinMultiplier M φ (mellinLine a p.2)‖)
    rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd _ (hre p).ge) (by positivity)
  refine ⟨hint, ?_⟩
  have hcomm : (fun p : ℝ × ℝ =>
        (mellinMultiplier M φ (mellinLine a p.1) *
          conj (mellinMultiplier M φ (mellinLine a p.2))) *
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2))) =
      fun p : ℝ × ℝ =>
        diagonalSeries N (mellinLine a p.1 + conj (mellinLine a p.2)) *
        (mellinMultiplier M φ (mellinLine a p.1) *
          conj (mellinMultiplier M φ (mellinLine a p.2))) := by
    ext p; ring
  rw [hcomm]
  simp only [diagonalSeries]
  rw [diagonal_line_integral _ (diagonalCoefficient_zero N) a
    (diagonalSeries_summable N (by simp; linarith only [ha0])) hv.measurable hV_int,
    ← tsum_mul_left]
  let f : ℕ → ℂ := fun k => (coefficient φ M k : ℂ) ^ 2 / (M : ℂ)
  have hterm : ∀ k : ℕ,
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ((diagonalCoefficient N k / (k : ℂ)) *
          ((∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) * mellinMultiplier M φ (mellinLine a t)) *
            conj (∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) *
              mellinMultiplier M φ (mellinLine a t)))) =
      if k.Coprime N then f k else 0 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [f, coefficient]
    let c : ℂ := 1 / (2 * Real.pi)
    let J := ∫ t : ℝ, (k : ℂ) ^ (-mellinLine a t) * mellinMultiplier M φ (mellinLine a t)
    have hi : companion φ ((k : ℝ) / M) = c * J := by
      rw [companion_inversion φ a _ (div_pos (Nat.cast_pos.mpr hk) hMr_pos)]
      simp only [J, c, mellinLine, mellinMultiplier,
        positive_quotient_cpow_neg _ _ (Nat.cast_pos.mpr hk) hMr_pos,
        Complex.ofReal_natCast, mul_assoc]
    have hc : conj c = c := by
      simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    change c ^ 2 * ((diagonalCoefficient N k / (k : ℂ)) * (J * conj J)) = _
    have hJ : c ^ 2 * ((diagonalCoefficient N k / (k : ℂ)) * (J * conj J)) =
        (diagonalCoefficient N k / (k : ℂ)) *
          (companion φ ((k : ℝ) / M) * conj (companion φ ((k : ℝ) / M))) := by
      rw [hi, map_mul, hc]
      ring
    rw [hJ]
    by_cases hu : k.Coprime N
    · have hs : (Real.sqrt ((k : ℝ) / M) : ℂ) ^ 2 = (k : ℂ) / (M : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M)),
          Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      simp only [diagonalCoefficient, if_pos hu, companion, Vstar, map_mul, conj_ofReal,
        f, coefficient, Complex.ofReal_mul]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        (Λ k : ℂ) ^ 2 / (k : ℂ) *
            (((Real.sqrt ((k : ℝ) / M) : ℂ) * (φ ((k : ℝ) / M) : ℂ)) *
              ((Real.sqrt ((k : ℝ) / M) : ℂ) * (φ ((k : ℝ) / M) : ℂ)))
          = (Λ k : ℂ) ^ 2 / (k : ℂ) *
              ((Real.sqrt ((k : ℝ) / M) : ℂ) ^ 2 * (φ ((k : ℝ) / M) : ℂ) ^ 2) := by ring
        _ = ((Λ k : ℂ) * (φ ((k : ℝ) / M) : ℂ)) ^ 2 / (M : ℂ) := by
            rw [hs]; field_simp [hk0, hM0]
    · simp [diagonalCoefficient, hu]
  have hM_pos : 0 < M := by omega
  rw [tsum_congr hterm,
    tsum_coprime_eq_sum_units N f
      (fun k hk => by simp [f, coefficient, weight_sample_zero hM_pos (hMN.trans hk) φ])]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  unfold LiLiu.diagonal
  simp_rw [coefficient_subthresholdProfile φ hN_pos]
  dsimp only [f]
  push_cast
  rw [← Finset.sum_div]
  field_simp [hM0, hN0]

private lemma signedProfile_zero_of_four_thirds_lt (φ : TestWeight) {x : ℝ} (hx : 4 / 3 < x) :
    signedProfile φ x = 0 := by
  rw [signedProfile,
    sumProfile_zero φ (fun h => by linarith only [h.1, hx]),
    sumProfile_zero φ (fun h => by linarith only [h.2, hx]),
    mul_zero, sub_zero]

private lemma subthreshold_singleModel_integral_eq_zero {N M : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hsub : 4 * M < 3 * N) (φ : TestWeight)
    {a : ℝ} (ha : 0 < a) (hb : a ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ, (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ ((a : ℂ) + t * I) *
          continuedProfileDensity N φ ((a : ℂ) + t * I)) = 0 := by
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsubr : (4 : ℝ) * M < 3 * N := by exact_mod_cast hsub
  have hratio_pos : 0 < (M : ℝ) / N := div_pos hMr_pos hNr_pos
  have hratio_le1 : (M : ℝ) / N ≤ 1 := (div_le_one hNr_pos).mpr (by linarith only [hsubr, hMr_pos])
  have hshift :
      (∫ t : ℝ, (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ ((a : ℂ) + t * I) *
          continuedProfileDensity N φ ((a : ℂ) + t * I)) =
        ∫ t : ℝ, (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + t * I) *
          continuedProfileDensity N φ (((3 / 2 : ℝ) : ℂ) + t * I) := by
    obtain ⟨B, _hB, hbound⟩ := continuedProfileDensity_strip_bound N φ ha
    apply HTGeometry.integral_vertical_line_shift_of_decay
      (Φ := fun s : ℂ => (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ s * continuedProfileDensity N φ s)
      (c₁ := a) (c₂ := 3 / 2) (C := B)
    · intro s hs
      rw [uIcc_of_le hb] at hs
      exact (differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hratio_pos.ne'))).mul
        (continuedProfileDensity_differentiableAt N φ (ha.trans_le hs.1))
    · intro s hs
      rw [uIcc_of_le hb] at hs
      have hpow_le : ‖(((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ s‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hratio_pos]
        exact Real.rpow_le_one hratio_pos.le hratio_le1 (ha.le.trans hs.1)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hpow_le).trans (hbound s hs)
  rw [hshift]
  let c : ℝ := 3 / 2
  let A : ℕ → ℂ := fun j => singularSeries (j * N)
  let w : ℝ → ℂ := fun t => (c : ℂ) + t * I
  have hc : 0 < c := by norm_num [c]
  have hw : ∀ t : ℝ, 1 < (w t).re := fun t => by norm_num [w, c]
  have he : ∀ t : ℝ,
      (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * continuedProfileDensity N φ (w t) =
        LSeries A (w t) * ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t)) := by
    intro t
    have hn : w t ≠ 1 := fun h => by simpa [h] using hw t
    rw [continuedProfileDensity_eq hn,
      show LSeries A (w t) = _ from (densitySeries_kernel (by omega : N ≠ 0) (hw t)).tsum_eq]
    ring
  change (1 / (2 * Real.pi) : ℂ) *
    (∫ t : ℝ, (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * continuedProfileDensity N φ (w t)) = 0
  simp_rw [he]
  have hprof_int : Integrable (fun t : ℝ =>
      (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t)) := by
    have h0 := profileMellin_vertical_integrable φ hc
    have hw_cont : Continuous w := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hcont_pow : Continuous (fun t : ℝ => (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hratio_pos.ne'))).continuousAt).comp
        hw_cont.continuousAt
    apply h0.norm.mono' (hcont_pow.aestronglyMeasurable.mul h0.1)
    filter_upwards with t
    change ‖(((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t)‖ ≤
      ‖profileMellin φ ((c : ℂ) + (t : ℂ) * I)‖
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hratio_pos]
    have hle1 : ((M : ℝ) / N) ^ (w t).re ≤ 1 :=
      Real.rpow_le_one hratio_pos.le hratio_le1 (by dsimp [w, c]; norm_num)
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  rw [integral_LSeries_mul A
    (densitySeries_kernel (by omega : N ≠ 0) (w := (c : ℂ)) (by norm_num [c])).summable
    hprof_int, ← tsum_mul_left]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hx_gt : 4 / 3 < ((j * N : ℕ) : ℝ) / M := by
    rw [div_lt_div_iff₀ (by norm_num) hMr_pos]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjN : (N : ℝ) ≤ ((j * N : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hj1, hNr_pos]
    linarith only [hsubr, hjN]
  have hx_pos : 0 < ((j * N : ℕ) : ℝ) / M := by positivity
  have hpinv : ((signedProfile φ (((j * N : ℕ) : ℝ) / M) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, ((((j * N : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-w t) * profileMellin φ (w t) := by
    have hsc := (sumProfile_smooth φ).continuous
    have hcont : Continuous (fun u => (signedProfile φ u : ℂ)) :=
      continuous_ofReal.comp
        ((continuous_const.mul (hsc.comp (continuous_const.sub continuous_id))).sub hsc)
    have H := mellinInv_mellin_eq c _ hx_pos (signedProfile_mellinConvergent φ hc)
      (profileMellin_vertical_integrable φ hc) hcont.continuousAt
    simpa only [profileMellin, mellinInv, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, w] using H.symm
  have hterm_eq : ∀ t : ℝ,
      LSeries.term A (w t) j * ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t)) =
        A j * (((((j * N : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-w t) * profileMellin φ (w t)) := by
    intro t
    rw [LSeries.term_of_ne_zero hj.ne', div_eq_mul_inv, ← Complex.cpow_neg]
    have hpow_combine :
        (j : ℂ) ^ (-w t) * (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t =
          ((((j * N : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-w t) := by
      have hq1 := positive_quotient_cpow_neg ((j * N : ℕ) : ℝ) (M : ℝ)
        (by positivity) hMr_pos (w t)
      rw [show (((j * N : ℕ) : ℝ) : ℂ) = (j : ℂ) * (N : ℂ) by push_cast; rfl,
        Complex.ofReal_natCast] at hq1
      have hmul := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg j) hNr_pos.le (-w t)
      simp only [Complex.ofReal_natCast] at hmul
      have hratio_mul := Complex.mul_cpow_ofReal_nonneg (div_nonneg hMr_pos.le hNr_pos.le)
        hNr_pos.le (w t)
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hNr_pos.ne',
        Complex.ofReal_natCast, Complex.ofReal_natCast] at hratio_mul
      have hN_ne : (N : ℂ) ^ (w t) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [norm_zero, Complex.norm_natCast_cpow_of_pos (by omega)] at this
        exact (Real.rpow_pos_of_pos hNr_pos _).ne' this
      have hNN : (N : ℂ) ^ (-w t) * (N : ℂ) ^ w t = 1 := by
        rw [Complex.cpow_neg, inv_mul_cancel₀ hN_ne]
      calc
        (j : ℂ) ^ (-w t) * (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t
          = (j : ℂ) ^ (-w t) * ((N : ℂ) ^ (-w t) * (N : ℂ) ^ w t) *
              (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t := by rw [hNN, mul_one]
        _ = ((j : ℂ) ^ (-w t) * (N : ℂ) ^ (-w t)) *
              ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * (N : ℂ) ^ w t) := by ring
        _ = ((j : ℂ) * (N : ℂ)) ^ (-w t) * (M : ℂ) ^ w t := by rw [← hmul, ← hratio_mul]
        _ = ((((j * N : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-w t) := hq1.symm
    calc
      A j * (j : ℂ) ^ (-w t) * ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t))
        = A j * (((j : ℂ) ^ (-w t) * (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t) *
            profileMellin φ (w t)) := by ring
      _ = A j * (((((j * N : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-w t) * profileMellin φ (w t)) := by
          rw [hpow_combine]
  change (1 / (2 * Real.pi) : ℂ) *
    (∫ t : ℝ, LSeries.term A (w t) j *
      ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w t * profileMellin φ (w t))) = 0
  simp_rw [hterm_eq]
  rw [integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi) : ℂ) (A j), mul_assoc,
    ← hpinv, signedProfile_zero_of_four_thirds_lt φ hx_gt, Complex.ofReal_zero, mul_zero]

private lemma subthreshold_doubleModel_integral_eq_zero {N M : ℕ} (hN : 4 ≤ N) (hM : 1 ≤ M)
    (hsub : 4 * M < 3 * N) (φ : TestWeight) {σ : ℝ} (hσ : 0 < σ) (ht : σ < 1 / 2) :
    Integrable (fun p : ℝ × ℝ =>
        (mellinMultiplier M φ (mellinLine σ p.1) *
          conj (mellinMultiplier M φ (mellinLine σ p.2))) *
        betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          (∫ p : ℝ × ℝ,
            (mellinMultiplier M φ (mellinLine σ p.1) *
              conj (mellinMultiplier M φ (mellinLine σ p.2))) *
            betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) = 0 := by
  have hNp : 0 < N := by omega
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
  have hratio_pos : 0 < (M : ℝ) / N := div_pos hMr_pos hNr_pos
  have H_lin := mellinMultiplier_linear_integrable M hM φ σ
  obtain ⟨B, _hB, hb⟩ := betaModel_strip_bound_lt_half hN hσ le_rfl ht
  have hc_line : Continuous (mellinLine σ) := mellinLine_continuous σ
  have hV_cont := (mellinMultiplier_continuous M hM φ).comp hc_line
  have hcoords : Continuous (fun p : ℝ × ℝ => (mellinLine σ p.1, conj (mellinLine σ p.2))) :=
    (hc_line.comp continuous_fst).prodMk (continuous_conj.comp (hc_line.comp continuous_snd))
  have hm_cont : Continuous (fun p : ℝ × ℝ =>
      (mellinMultiplier M φ (mellinLine σ p.1) *
        conj (mellinMultiplier M φ (mellinLine σ p.2))) *
      betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) := by
    apply ((hV_cont.comp continuous_fst).mul (continuous_conj.comp (hV_cont.comp continuous_snd))).mul
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs_mem : σ ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hσ, by linarith only [ht]⟩
    exact (betaModel_differentiableAt hNp (p := (mellinLine σ p.1, conj (mellinLine σ p.2)))
      (by simpa [mellinLine] using hs_mem) (by simpa [mellinLine] using hs_mem)).continuousAt.comp
        (f := fun q : ℝ × ℝ => (mellinLine σ q.1, conj (mellinLine σ q.2))) hcoords.continuousAt
  have hint : Integrable (fun p : ℝ × ℝ =>
      (mellinMultiplier M φ (mellinLine σ p.1) *
        conj (mellinMultiplier M φ (mellinLine σ p.2))) *
      betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))) := by
    apply ((H_lin.mul_prod H_lin).const_mul B).mono' hm_cont.aestronglyMeasurable
    filter_upwards with p
    have hk := hb (mellinLine σ p.1) (conj (mellinLine σ p.2))
      (by simp [mellinLine]) (by simp [mellinLine])
    simp only [Complex.conj_im, abs_neg] at hk
    change ‖(mellinMultiplier M φ (mellinLine σ p.1) *
        conj (mellinMultiplier M φ (mellinLine σ p.2))) *
        betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖ ≤ _
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc
      (‖mellinMultiplier M φ (mellinLine σ p.1)‖ * ‖mellinMultiplier M φ (mellinLine σ p.2)‖) *
          ‖betaModel N (mellinLine σ p.1) (conj (mellinLine σ p.2))‖
        ≤ (‖mellinMultiplier M φ (mellinLine σ p.1)‖ *
            ‖mellinMultiplier M φ (mellinLine σ p.2)‖) *
            (B * (1 + |(mellinLine σ p.1).im|) * (1 + |(mellinLine σ p.2).im|)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = B * (((1 + |p.1|) * ‖mellinMultiplier M φ (mellinLine σ p.1)‖) *
            ((1 + |p.2|) * ‖mellinMultiplier M φ (mellinLine σ p.2)‖)) := by
          simp only [mellinLine_im]
          ring
  refine ⟨hint, ?_⟩
  let g_ker : ℝ × ℝ → ℂ := fun p =>
    (mellinMultiplier M φ (mellinLine σ p.1) *
      conj (mellinMultiplier M φ (mellinLine σ p.2))) *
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
  have hre : ∀ v : ℝ, (mellinLine (2 * σ) v).re = 2 * σ := fun v => by simp [mellinLine]
  have hscale_M : ∀ w : ℂ, (M : ℂ) ^ w = (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ w * (N : ℂ) ^ w := by
    intro w
    have h := Complex.mul_cpow_ofReal_nonneg hratio_pos.le hNr_pos.le w
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hNr_pos.ne', Complex.ofReal_natCast,
      Complex.ofReal_natCast] at h
    exact h
  have he : ∀ x v : ℝ,
      g_ker (x, x - v) =
        ((((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ mellinLine (2 * σ) v *
          ((singularSeries N : ℂ) * riemannZeta (mellinLine (2 * σ) v) *
            densityEuler N (mellinLine (2 * σ) v))) *
        (mellin (companion φ) (mellinLine σ x) *
          mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x) *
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
    rw [← mellinMultiplier_conj M hM φ, hZ]
    unfold mellinMultiplier
    calc
      (((M : ℂ) ^ mellinLine σ x * mellin (companion φ) (mellinLine σ x)) *
          ((M : ℂ) ^ (mellinLine (2 * σ) v - mellinLine σ x) *
            mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x))) *
          betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)
        = (M : ℂ) ^ mellinLine (2 * σ) v *
            betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x) *
            (mellin (companion φ) (mellinLine σ x) *
              mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x)) := by
          rw [← hsz, cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega : M ≠ 0))]
          ring
      _ = (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ mellinLine (2 * σ) v *
            ((N : ℂ) ^ (mellinLine σ x + (mellinLine (2 * σ) v - mellinLine σ x)) *
              betaModel N (mellinLine σ x) (mellinLine (2 * σ) v - mellinLine σ x)) *
            (mellin (companion φ) (mellinLine σ x) *
              mellin (companion φ) (mellinLine (2 * σ) v - mellinLine σ x)) := by
          rw [hscale_M, hsz]
          ring
      _ = _ := by rw [hK]; ring
  have hs : ∀ v : ℝ,
      (1 / (2 * Real.pi) : ℂ) * (∫ x : ℝ, g_ker (x, x - v)) =
        (((M : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ mellinLine (2 * σ) v *
          continuedProfileDensity N φ (mellinLine (2 * σ) v) := by
    intro v
    have hne : mellinLine (2 * σ) v ≠ 1 := by
      intro e
      have hh := hre v
      rw [e, one_re] at hh
      linarith only [hh, ht]
    rw [continuedProfileDensity_eq hne, signedBeta_mellin_identity φ hσ ht (hre v)]
    simp only [he, integral_const_mul]
    ring
  change (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p, g_ker p) = 0
  rw [hshear, pow_two, mul_assoc, ← integral_const_mul]
  simp_rw [hs]
  exact subthreshold_singleModel_integral_eq_zero hM (by omega) hsub φ
    (by positivity : 0 < 2 * σ) (by linarith only [ht])

/-- **Unconditional sub-threshold double-Mellin residual annihilation:** for every `k + 2 ≥ 4`,
`φ : TestWeight`, `a ∈ (59987 / 160000, 1 / 2)`, and integer scale `M ≥ 1` with `4 * M < 3 * (k + 2)`,
the product Mellin contour integral of `residualKernel (k + 2)` at test scale `M` vanishes identically. -/
theorem unconditional_subthreshold_residual_contour_eq_zero {k M : ℕ} (hN : 4 ≤ k + 2)
    (hM : 1 ≤ M) (hsub : 4 * M < 3 * (k + 2)) (φ : TestWeight)
    {a : ℝ} (ha : stage2StripEdge < a) (ht : a < 1 / 2) :
    (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ x : ℝ, ∫ y : ℝ,
          (mellinMultiplier M φ (mellinLine a x) *
            conj (mellinMultiplier M φ (mellinLine a y))) *
          residualKernel (k + 2) (mellinLine a x) (mellinLine a y)) = 0 := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have ha1 : a ≤ 1 := by linarith only [ht]
  have hMN : M ≤ k + 2 := by omega
  obtain ⟨hC, hCE⟩ := subthreshold_characterMoment_integral (n := k + 1) hM hMN φ ha ha1
  obtain ⟨hD, hDE⟩ := subthreshold_diagonal_integral (N := k + 2) hM hMN φ ha0
  obtain ⟨hB, hBE⟩ := subthreshold_doubleModel_integral_eq_zero hN hM hsub φ ha0 ht
  let Ck : ℝ × ℝ → ℂ := fun p =>
    (mellinMultiplier M φ (mellinLine a p.1) * conj (mellinMultiplier M φ (mellinLine a p.2))) *
      characterKernel (k + 2) (mellinLine a p.1) (mellinLine a p.2)
  let Dk : ℝ × ℝ → ℂ := fun p =>
    (mellinMultiplier M φ (mellinLine a p.1) * conj (mellinMultiplier M φ (mellinLine a p.2))) *
      diagonalSeries (k + 2) (mellinLine a p.1 + conj (mellinLine a p.2))
  let Bk : ℝ × ℝ → ℂ := fun p =>
    (mellinMultiplier M φ (mellinLine a p.1) * conj (mellinMultiplier M φ (mellinLine a p.2))) *
      betaModel (k + 2) (mellinLine a p.1) (conj (mellinLine a p.2))
  have hrs : ∀ x y : ℝ,
      (mellinMultiplier M φ (mellinLine a x) *
          conj (mellinMultiplier M φ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) =
      Ck (x, y) - Dk (x, y) - Bk (x, y) := by
    intro x y
    dsimp [Ck, Dk, Bk, residualKernel]
    ring
  have hCD : Integrable (fun p => Ck p - Dk p) := hC.sub hD
  have hCDB : Integrable (fun p => Ck p - Dk p - Bk p) := hCD.sub hB
  have hpair : (∫ p : ℝ × ℝ, Ck p - Dk p - Bk p) =
      ∫ x : ℝ, ∫ y : ℝ, Ck (x, y) - Dk (x, y) - Bk (x, y) :=
    integral_prod _ hCDB
  simp_rw [hrs]
  rw [← hpair, integral_sub hCD hB, integral_sub hC hD, mul_sub, mul_sub, hCE, hDE, hBE, sub_zero]
  have hcorr0 := correlation_subthresholdProfile_eq_zero φ hM (by omega : 1 ≤ k + 2) hsub
  have hproj := correlation_eq_diagonal_sub_oddMoment (subthresholdProfile φ M (k + 2)) k
  rw [hcorr0] at hproj
  have heq : oddMoment (subthresholdProfile φ M (k + 2)) (k + 1) =
      LiLiu.diagonal (subthresholdProfile φ M (k + 2)) (k + 2) := by linarith only [hproj]
  rw [heq, sub_self]

/-- Projected Hardy boundary vector associated with `quadBoundaryTest φ M a` at arbitrary integer
dilation scale `M ≥ 1`. -/
def subthresholdHardyVector (φ : TestWeight) (M : ℕ) (hM : 0 < M)
    {a b : ℝ} (hab : a < b) : hardySpace a b :=
  let hm : Measurable (fun t => conj (quadBoundaryTest φ M a t)) :=
    continuous_conj.measurable.comp (quadBoundaryTest_continuous φ hM a).measurable
  let hi := conjugateQuadBoundaryTest_memLp φ hM a
  (1 / (2 * Real.pi) : ℂ) •
    (hardySpace a b).orthogonalProjectionOnto
      ((leftLift_memLp hab hm hi).toLp
        (leftLift a (fun t => conj (quadBoundaryTest φ M a t))))

private lemma cancel_quad_factors_sub (u v k r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0) :
    (u * r) * (k / (r * s)) * (v * s) = (u * v) * k := by
  field_simp [hr, hs]

private lemma integral_supported_left_edge {a b : ℝ} (hab : a < b) {F : ℂ → ℂ}
    (hm : Measurable F) (hs : ∀ z : ℂ, z.re ≠ a → F z = 0) :
    (∫ z, F z ∂boundaryMeasure a b) = ∫ t : ℝ, F (mellinLine a t) := by
  have hz : ∀ t : ℝ, F (mellinLine b t) = 0 := fun t => hs _ (by simpa using hab.ne')
  by_cases hi : Integrable (fun t => F (mellinLine a t))
  · have hr : Integrable (fun t => F (mellinLine b t)) :=
      hi.norm.mono' (hm.comp (mellinLine_continuous b).measurable).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          change ‖F (mellinLine b t)‖ ≤ ‖F (mellinLine a t)‖
          rw [hz, norm_zero]
          exact norm_nonneg _)
    rw [integral_boundaryMeasure hm ((integrable_boundaryMeasure_iff hm a b).mpr ⟨hi, hr⟩)]
    simp only [hz, integral_zero, add_zero]
  · rw [integral_undef hi,
      integral_undef (fun h => hi ((integrable_boundaryMeasure_iff hm a b).mp h).1)]

/-- **Sub-threshold isotropic annihilation:** for every `k + 2 ≥ 4`, `φ : TestWeight`,
`[a, b] ⊂ (59987 / 160000, 1 / 2)`, and `1 ≤ M` with `4 * M < 3 * (k + 2)`,
`subthresholdHardyVector φ M` is an exact isotropic vector of `unconditionalHardyOperator`. -/
theorem unconditionalHardyOperator_subthreshold_isotropic {k M : ℕ} (hN : 4 ≤ k + 2)
    (hM : 1 ≤ M) (hsub : 4 * M < 3 * (k + 2)) (φ : TestWeight)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪subthresholdHardyVector φ M hM hab,
      unconditionalHardyOperator hN ha hab.le hb
        (subthresholdHardyVector φ M hM hab)⟫_ℂ = 0 := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  let hm : Measurable (fun t => conj (quadBoundaryTest φ M a t)) :=
    continuous_conj.measurable.comp (quadBoundaryTest_continuous φ hM a).measurable
  let hi := conjugateQuadBoundaryTest_memLp φ hM a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (quadBoundaryTest φ M a t)))
  let K := stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab.le hb
  have hform : ⟪u, K.op u⟫_ℂ =
      ∫ x : ℝ, ∫ y : ℝ,
        (mellinMultiplier M φ (mellinLine a x) *
          conj (mellinMultiplier M φ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) := by
    rw [leftLift_inner_op hab K
      (f := fun t => conj (quadBoundaryTest φ M a t)) hm hi]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    have hedge : ∀ t : ℝ, (mellinLine a t).re ∈ Icc a b := fun t => by
      rw [mellinLine_re]; exact ⟨le_rfl, hab.le⟩
    change conj (conj (quadBoundaryTest φ M a x)) *
        quadExtendedKernel (k + 2) a b (mellinLine a x) (mellinLine a y) *
        conj (quadBoundaryTest φ M a y) = _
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
    change conj (conj (mellinMultiplier M φ (mellinLine a x) * (1 + mellinLine a x) ^ 2)) *
        (residualKernel (k + 2) (mellinLine a x) (mellinLine a y) /
          ((1 + mellinLine a x) ^ 2 * (1 + conj (mellinLine a y)) ^ 2)) *
        conj (mellinMultiplier M φ (mellinLine a y) * (1 + mellinLine a y) ^ 2) = _
    rw [Complex.conj_conj, map_mul, map_pow, map_add, map_one]
    exact cancel_quad_factors_sub _ _ _ _ _ hx_ne hy_ne
  have hc : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  let c := (1 / (2 * Real.pi) : ℂ)
  let p := (hardySpace a b).orthogonalProjectionOnto u
  let T := stage2HardyOperator stage2DirichletZeroFree_unconditional hN ha hab.le hb
  change ⟪c • p, T (c • p)⟫_ℂ = 0
  rw [map_smul, inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq,
    ← stage2HardyOperator_form stage2DirichletZeroFree_unconditional hN ha hab.le hb u, hform]
  exact unconditional_subthreshold_residual_contour_eq_zero hN hM hsub φ ha (hab.trans hb)

/-! ## Strict nonvanishing of sub-threshold Hardy vectors and kernel-or-indefiniteness dichotomy -/

/-- Holomorphic probe function `s ↦ ((M / 2) : ℂ)^(-clipped s) / (1 + clipped s)^2` whose
boundary trace lies in `hardySpace a b` for every `M ≥ 2` and `0 < a ≤ b`. -/
private theorem exists_midpoint_hardy_probe {M : ℕ} (hM2 : 2 ≤ M) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) :
    ∃ w : hardySpace a b,
      ((w : hardySpace a b) : ℂ → ℂ) =ᵐ[boundaryMeasure a b]
        fun s => (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-clippedPoint a b s) /
          (1 + clippedPoint a b s) ^ 2 := by
  have hMr2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hlam_ge1 : (1 : ℝ) ≤ (M : ℝ) / 2 := by linarith only [hMr2]
  have hlam_pos : (0 : ℝ) < (M : ℝ) / 2 := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hlamc_ne : (((M : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  let F : ℂ → ℂ := fun s =>
    (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-clippedPoint a b s) / (1 + clippedPoint a b s) ^ 2
  have hc_clip := clippedPoint_continuous a b
  have h1_ne : ∀ s : ℂ, 1 + clippedPoint a b s ≠ 0 := fun s => by
    intro he
    have h := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at h
    have hre := (clippedPoint_re hab s).1
    linarith only [ha0, hre, h]
  have hF_cont : Continuous F := by
    apply Continuous.div
    · exact continuous_iff_continuousAt.mpr fun s =>
        ((differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).continuousAt).comp hc_clip.continuousAt
    · exact (continuous_const.add hc_clip).pow 2
    · exact fun s => pow_ne_zero 2 (h1_ne s)
  have hF_holo : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b} := by
    intro s hs
    have ho : IsOpen {u : ℂ | u.re ∈ Ioo a b} := isOpen_Ioo.preimage continuous_re
    have he : F =ᶠ[𝓝 s] fun u : ℂ => (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-u) / (1 + u) ^ 2 := by
      filter_upwards [ho.mem_nhds hs] with u hu
      dsimp only [F]
      rw [clippedPoint_eq (z := u) ⟨hu.1.le, hu.2.le⟩]
    have h1s : 1 + s ≠ 0 := by
      intro h0
      have h := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at h
      linarith only [ha0, hs.1, h]
    have hD : DifferentiableAt ℂ
        (fun u : ℂ => (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-u) / (1 + u) ^ 2) s :=
      (differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).div
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id |>.pow 2)
        (pow_ne_zero 2 h1s)
    exact (hD.congr_of_eventuallyEq he).differentiableWithinAt
  have hmaj : ∀ x t : ℝ, ‖F (mellinLine x t)‖ ≤ 4 * quadEdgeDecay t := by
    intro x t
    dsimp only [F]
    rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos, Complex.neg_re]
    have hre_pos : 0 ≤ (clippedPoint a b (mellinLine x t)).re :=
      ha0.le.trans (clippedPoint_re hab _).1
    have hpow_le1 : ((M : ℝ) / 2) ^ (-(clippedPoint a b (mellinLine x t)).re) ≤ 1 := by
      rw [Real.rpow_neg hlam_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam_ge1 hre_pos)
    have hden : 1 + |t| ≤ 2 * ‖1 + clippedPoint a b (mellinLine x t)‖ := by
      have hr := Complex.re_le_norm (1 + clippedPoint a b (mellinLine x t))
      have hi := Complex.abs_im_le_norm (1 + clippedPoint a b (mellinLine x t))
      simp only [add_re, one_re, add_im, one_im, zero_add, clippedPoint_im, mellinLine_im] at hr hi
      linarith only [hr, hi, hre_pos]
    have hv : 0 < 1 + |t| := by positivity
    have hnorm_pos : 0 < ‖1 + clippedPoint a b (mellinLine x t)‖ := by linarith only [hden, hv]
    have hsq_den : 1 + |t| ≤ 4 * ‖1 + clippedPoint a b (mellinLine x t)‖ ^ 2 := by
      have h1 : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith only [abs_nonneg t]
      have h2 := pow_le_pow_left₀ hv.le hden 2
      linarith only [h1, h2]
    rw [quadEdgeDecay, Real.rpow_neg_one,
      show 4 * (1 + |t|)⁻¹ = 4 / (1 + |t|) from (div_eq_mul_inv 4 _).symm,
      div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hv]
    nlinarith only [hpow_le1, hv, hsq_den]
  have hint_g : Integrable (fun t : ℝ => (4 * quadEdgeDecay t) ^ 2) := by
    have hi := quadEdgeDecay_sq_line_integrable.const_mul (16 : ℝ)
    have hfun : (fun t => (16 : ℝ) * quadEdgeDecay t ^ 2) = fun t => (4 * quadEdgeDecay t) ^ 2 := by
      ext t; ring
    rwa [hfun] at hi
  obtain ⟨w, hw_mem, hw_ae⟩ := exists_trace_of_majorant (a := a) (b := b)
    (F := F) (g := fun t => 4 * quadEdgeDecay t) hF_cont hF_holo hint_g hmaj
  exact ⟨⟨w, hw_mem⟩, hw_ae⟩

/-- **Strict nonvanishing of sub-threshold Hardy vectors** at `centralBump` for every `M ≥ 2`. -/
theorem subthresholdHardyVector_centralBump_ne_zero {M : ℕ} (hM2 : 2 ≤ M)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    subthresholdHardyVector centralBump M (by omega) hab ≠ 0 := by
  have hM : 0 < M := by omega
  obtain ⟨w, hw_ae⟩ := exists_midpoint_hardy_probe hM2 ha0 hab.le
  intro hzero
  have hinner0 : ⟪subthresholdHardyVector centralBump M hM hab, w⟫_ℂ = 0 := by
    rw [hzero, inner_zero_left]
  let hm : Measurable (fun t => conj (quadBoundaryTest centralBump M a t)) :=
    continuous_conj.measurable.comp (quadBoundaryTest_continuous centralBump hM a).measurable
  let hi := conjugateQuadBoundaryTest_memLp centralBump hM a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (quadBoundaryTest centralBump M a t)))
  have hproj_inner :
      ⟪subthresholdHardyVector centralBump M hM hab, w⟫_ℂ =
        (1 / (2 * Real.pi) : ℂ) * ⟪u, (w : Lp ℂ 2 (boundaryMeasure a b))⟫_ℂ := by
    let c : ℂ := 1 / (2 * Real.pi)
    change ⟪c • (hardySpace a b).orthogonalProjectionOnto u, w⟫_ℂ =
      c * ⟪u, (w : Lp ℂ 2 (boundaryMeasure a b))⟫_ℂ
    have hc : conj c = c := by
      simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    rw [inner_smul_left, hc, ← (hardySpace a b).adjoint_subtypeL,
      (hardySpace a b).subtypeL.adjoint_inner_left]
    rfl
  have hu_ae := (leftLift_memLp hab hm hi).coeFn_toLp
  have hL2 : ⟪u, (w : Lp ℂ 2 (boundaryMeasure a b))⟫_ℂ =
      ∫ t : ℝ, (((1 / 2 : ℝ) : ℂ) ^ (-mellinLine a t) *
        mellin (companion centralBump) (mellinLine a t)) := by
    rw [MeasureTheory.L2.inner_def]
    have hae_eq : (fun z : ℂ => ⟪(u : ℂ → ℂ) z, ((w : hardySpace a b) : ℂ → ℂ) z⟫_ℂ) =ᵐ[boundaryMeasure a b]
        fun z : ℂ => conj (leftLift a (fun t => conj (quadBoundaryTest centralBump M a t)) z) *
          ((((M : ℝ) / 2 : ℝ) : ℂ) ^ (-clippedPoint a b z) / (1 + clippedPoint a b z) ^ 2) := by
      filter_upwards [hu_ae, hw_ae] with z hz1 hz2
      rw [RCLike.inner_apply, hz1, hz2, mul_comm]
    rw [integral_congr_ae hae_eq]
    have hmeas_int : Measurable (fun z : ℂ =>
        conj (leftLift a (fun t => conj (quadBoundaryTest centralBump M a t)) z) *
          ((((M : ℝ) / 2 : ℝ) : ℂ) ^ (-clippedPoint a b z) / (1 + clippedPoint a b z) ^ 2)) := by
      have hMr2 : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      have hlamc_ne : (((M : ℝ) / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith only [hMr2])
      have hc_clip := clippedPoint_continuous a b
      have h1_ne : ∀ z : ℂ, 1 + clippedPoint a b z ≠ 0 := fun z => by
        intro he
        have h := congrArg Complex.re he
        simp only [add_re, one_re, zero_re] at h
        linarith only [ha0, (clippedPoint_re hab.le z).1, h]
      have hcont_rhs : Continuous (fun z : ℂ =>
          (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-clippedPoint a b z) / (1 + clippedPoint a b z) ^ 2) :=
        (continuous_iff_continuousAt.mpr fun s =>
          ((differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).continuousAt).comp
            hc_clip.continuousAt).div ((continuous_const.add hc_clip).pow 2)
          (fun s => pow_ne_zero 2 (h1_ne s))
      exact (continuous_conj.measurable.comp (leftLift_measurable hm a)).mul hcont_rhs.measurable
    rw [integral_supported_left_edge hab hmeas_int (fun z hz => by simp [leftLift, hz])]
    apply integral_congr_ae
    filter_upwards with t
    have hedge : (mellinLine a t).re ∈ Icc a b := by rw [mellinLine_re]; exact ⟨le_rfl, hab.le⟩
    have hleft : leftLift a (fun x => conj (quadBoundaryTest centralBump M a x))
        (mellinLine a t) = conj (quadBoundaryTest centralBump M a t) := by
      simp [leftLift, mellinLine]
    rw [hleft, Complex.conj_conj, clippedPoint_eq hedge]
    have h1_ne : (1 + mellinLine a t) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun he => ?_
      have h := congrArg Complex.re he
      simp only [add_re, one_re, mellinLine_re, zero_re] at h
      linarith only [ha0, h]
    unfold quadBoundaryTest mellinMultiplier
    have hMr_pos : (0 : ℝ) < M := by exact_mod_cast hM
    have hpow_cancel : (M : ℂ) ^ mellinLine a t * (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-mellinLine a t) =
        ((1 / 2 : ℝ) : ℂ) ^ (-mellinLine a t) := by
      have h1 := positive_quotient_cpow_neg ((M : ℝ) / 2) (M : ℝ)
        (div_pos hMr_pos two_pos) hMr_pos (mellinLine a t)
      rw [Complex.ofReal_natCast, show ((M : ℝ) / 2) / (M : ℝ) = 1 / 2 by
        field_simp [hMr_pos.ne']] at h1
      rw [h1]
      ring
    calc
      (M : ℂ) ^ mellinLine a t * mellin (companion centralBump) (mellinLine a t) *
          (1 + mellinLine a t) ^ 2 *
          ((((M : ℝ) / 2 : ℝ) : ℂ) ^ (-mellinLine a t) / (1 + mellinLine a t) ^ 2)
        = ((M : ℂ) ^ mellinLine a t * (((M : ℝ) / 2 : ℝ) : ℂ) ^ (-mellinLine a t)) *
            mellin (companion centralBump) (mellinLine a t) *
            ((1 + mellinLine a t) ^ 2 / (1 + mellinLine a t) ^ 2) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) ^ (-mellinLine a t) *
            mellin (companion centralBump) (mellinLine a t) := by
          rw [hpow_cancel, div_self h1_ne, mul_one]
  rw [hL2] at hproj_inner
  have hinv := companion_inversion centralBump a (1 / 2 : ℝ) (by norm_num)
  simp only [mellinLine] at hproj_inner
  rw [← hinv] at hproj_inner
  rw [hproj_inner] at hinner0
  have hcb_re : 0 < (companion centralBump (1 / 2 : ℝ)).re := by
    unfold companion Vstar centralBump
    dsimp only
    let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 12, 1 / 6, by norm_num, by norm_num⟩
    change 0 < ((Real.sqrt (1 / 2) : ℂ) * (b (1 / 2) : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos))
  rw [hinner0, Complex.zero_re] at hcb_re
  exact lt_irrefl 0 hcb_re

/-- **Hilbert-space spectral dichotomy at an isotropic vector:** for any symmetric operator `T`
and vector `v` satisfying `⟪v, T v⟫_ℂ = 0`, either `T v = 0` (`v ∈ ker T`) or `T` is strictly
indefinite (taking both strictly positive and strictly negative quadratic-form values). -/
theorem isotropic_ker_or_indefinite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (hsym : T.IsSymmetric) {v : E} (hiso : ⟪v, T v⟫_ℂ = 0) :
    T v = 0 ∨ ((∃ u : E, 0 < (⟪u, T u⟫_ℂ).re) ∧ (∃ u : E, (⟪u, T u⟫_ℂ).re < 0)) := by
  by_cases hTv : T v = 0
  · exact Or.inl hTv
  · right
    let α : ℝ := ‖T v‖ ^ 2
    have hα_pos : 0 < α := sq_pos_of_pos (norm_pos_iff.mpr hTv)
    let β : ℝ := (⟪T v, T (T v)⟫_ℂ).re
    have hpoly : ∀ t : ℝ, (⟪v + (t : ℂ) • T v, T (v + (t : ℂ) • T v)⟫_ℂ).re =
        2 * t * α + t ^ 2 * β := by
      intro t
      have hsym_Tv : ⟪v, T (T v)⟫_ℂ = ⟪T v, T v⟫_ℂ := (hsym v (T v)).symm
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hiso, zero_add, Complex.conj_ofReal, hsym_Tv]
      have hTv_re : (⟪T v, T v⟫_ℂ).re = α := by
        dsimp only [α]
        rw [sq, ← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]
        rfl
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hTv_re]
      dsimp only [β]
      ring
    let δ : ℝ := α / (|β| + 1)
    have hden_pos : 0 < |β| + 1 := by positivity
    have hδ_pos : 0 < δ := div_pos hα_pos hden_pos
    have hδβ_abs : |δ * β| < α := by
      rw [abs_mul, abs_of_pos hδ_pos]
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      nlinarith only [hα_pos, abs_nonneg β]
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hδβ_abs
    refine ⟨⟨v + (δ : ℂ) • T v, ?_⟩, ⟨v + ((-δ : ℝ) : ℂ) • T v, ?_⟩⟩
    · rw [hpoly δ]
      have : 2 * δ * α + δ ^ 2 * β = δ * (2 * α + δ * β) := by ring
      rw [this]
      exact mul_pos hδ_pos (by linarith only [hα_pos, hlo])
    · rw [hpoly (-δ)]
      have : 2 * (-δ) * α + (-δ) ^ 2 * β = -(δ * (2 * α - δ * β)) := by ring
      rw [this, neg_lt_zero]
      exact mul_pos hδ_pos (by linarith only [hα_pos, hhi])

/-- **Unconditional Stage-2 spectral dichotomy:** at every modulus `k + 2 ≥ 4` and closed substrip
`[a, b] ⊂ (59987 / 160000, 1 / 2)`, the nonzero sub-threshold vector
`subthresholdHardyVector centralBump 2` (`4 * 2 = 8 < 12 ≤ 3 * (k + 2)`) either lies in the kernel
of `unconditionalHardyOperator` or forces `unconditionalHardyOperator` to be strictly indefinite. -/
theorem unconditionalHardyOperator_ker_or_indefinite {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    (subthresholdHardyVector centralBump 2 two_pos hab ≠ 0 ∧
      unconditionalHardyOperator hN ha hab.le hb
        (subthresholdHardyVector centralBump 2 two_pos hab) = 0) ∨
    ((∃ u : hardySpace a b, 0 < (⟪u, unconditionalHardyOperator hN ha hab.le hb u⟫_ℂ).re) ∧
      (∃ u : hardySpace a b, (⟪u, unconditionalHardyOperator hN ha hab.le hb u⟫_ℂ).re < 0)) := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have hne := subthresholdHardyVector_centralBump_ne_zero (M := 2) le_rfl ha0 hab
  have hiso := unconditionalHardyOperator_subthreshold_isotropic hN (M := 2) (by norm_num)
    (by omega) centralBump ha hab hb
  rcases isotropic_ker_or_indefinite
      (unconditionalHardyOperator_symmetric hN ha hab.le hb) hiso with hker | hindef
  · exact Or.inl ⟨hne, hker⟩
  · exact Or.inr hindef

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_coe_comp_proj
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_unconditionalHardyOperator_eq_norm_sqKernel
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_sq_unconditionalHardyOperator_le_energy
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_subthreshold_residual_contour_eq_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_subthreshold_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.subthresholdHardyVector_centralBump_ne_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.isotropic_ker_or_indefinite
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_ker_or_indefinite
