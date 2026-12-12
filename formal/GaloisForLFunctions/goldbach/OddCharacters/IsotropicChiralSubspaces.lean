import GaloisForLFunctions.goldbach.OddCharacters.ChiralPolarization
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Infinite-dimensional totally isotropic chiral Hardy subspaces, exact four-edge Hilbert–Schmidt identity, and doubled isotropic Bessel bounds

Across every closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)` and every modulus `k + 2 ≥ 4`,
let `T := unconditionalHardyOperator` on `hardySpace a b`:

1. `hsNormSq_unconditionalHardyOperator_eq_sqKernel`,
   `hsNormSq_unconditionalHardyOperator_eq_energy`, and
   `hsNormSq_unconditionalHardyOperator_eq_four_edge_integral`: because the full boundary integral
   operator `K` maps into `hardySpace a b` and vanishes on `(hardySpace a b)ᗮ`, mutual contraction
   factorizations `T = P ∘L K ∘L ι` and `K = ι ∘L T ∘L P` equate `hsNormSq T` with `hsNormSq K`,
   with `k.energy.toReal`, and explicitly with the sum of the four vertical-line double integrals
   of `‖quadBoundaryKernel (n + 1) (σ₁ + i t₁) (σ₂ + i t₂)‖²` over `σ₁, σ₂ ∈ {a, b}`.
2. `exists_point_hardy_probe`, `chiralHardyVector_inner_probe`, `chiral_cross_hardy_symm`,
   `unconditionalHardyOperator_leftChiral_cross_eq_zero`,
   `unconditionalHardyOperator_rightChiral_cross_eq_zero`, `leftChiralSubspace_isotropic`,
   `rightChiralSubspace_isotropic`, `not_finiteDimensional_leftChiralSubspace`, and
   `not_finiteDimensional_rightChiralSubspace`: testing against holomorphic Hardy probes
   `(u₀ N)^{-s} / (1 + s)²` recovers `√u₀ · ψ(u₀)` at every `u₀ ∈ (1 / 3, 2 / 3)`, while
   cross-profile symmetry and convex averaging annihilate `⟪v_N(ψ₁), T v_N(ψ₂)⟫_ℂ` for all pairs
   of left-chiral profiles (and all pairs of right-chiral profiles), overlapping or disjoint. The
   closed complex spans `leftChiralSubspace` and `rightChiralSubspace` are therefore infinite-dimensional
   closed totally isotropic subspaces of `unconditionalHardyOperator` at full Goldbach scale `M = k + 2`.
3. `hsNormSq_eq_two_mul_sum_add_compl_of_isotropic`,
   `two_mul_sum_norm_sq_apply_le_hsNormSq_of_isotropic`,
   `two_mul_sum_cross_inner_sq_le_hsNormSq_of_isotropic`, and
   `chiral_goldbach_error_sq_le_two_mul_norm_sq_hsNormSq`: any finite orthonormal family spanning a
   totally isotropic subspace of a symmetric Hilbert–Schmidt operator satisfies an exact
   off-diagonal block-Pythagoras identity doubling Bessel's inequality to
   `2 * ∑ i, ‖S (e i)‖ ^ 2 ≤ hsNormSq S` and `2 * ∑ i, ∑ j, ‖⟪e i, S (f j)⟫_ℂ‖ ^ 2 ≤ hsNormSq S`,
   sharpening the split-lobe Goldbach error bound to
   `|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤ 2 * ‖v_-‖ ^ 2 * ‖v_+‖ ^ 2 * hsNormSq T`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.CubicEisenstein
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators ENNReal ContDiff

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharIsoSub (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

local instance factTwoNeTopIsoSub : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceIsoSub (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

private lemma hardy_inner_smul_left {a b : ℝ} (c : ℂ) (x y : hardySpace a b) :
    ⟪c • x, y⟫_ℂ = conj c * ⟪x, y⟫_ℂ :=
  inner_smul_left (x : Lp ℂ 2 (boundaryMeasure a b)) (y : Lp ℂ 2 (boundaryMeasure a b)) c

private lemma hardy_inner_smul_right {a b : ℝ} (x : hardySpace a b) (c : ℂ) (y : hardySpace a b) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right (x : Lp ℂ 2 (boundaryMeasure a b)) (y : Lp ℂ 2 (boundaryMeasure a b)) c

/-! ## Exact block-diagonal Hilbert–Schmidt identity and four-edge boundary double integral -/

section BlockDiagonalHS

private lemma symmetric_eq_zero_of_quad_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : E →L[ℂ] E} (hsym : D.IsSymmetric) (hquad : ∀ x : E, ⟪x, D x⟫_ℂ = 0) :
    D = 0 := by
  ext x
  have hpol : ∀ u v : E, ⟪u, D v⟫_ℂ + ⟪v, D u⟫_ℂ = 0 := by
    intro u v
    have h1 := hquad (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad u, hquad v,
      zero_add, add_zero] at h1
    linear_combination h1
  have hreal := hpol x (D x)
  have himag := hpol x (I • D x)
  rw [map_smul, inner_smul_right, inner_smul_left, Complex.conj_I] at himag
  have hsym_x : ⟪D x, D x⟫_ℂ = ⟪x, D (D x)⟫_ℂ := hsym x (D x)
  rw [hsym_x] at hreal himag
  have h2 : (2 : ℂ) * ⟪x, D (D x)⟫_ℂ = 0 := by
    linear_combination hreal - I * himag
  have h0 : ⟪D x, D x⟫_ℂ = 0 := by
    rw [hsym_x]
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact inner_self_eq_zero.mp h0

private lemma orthogonalProjection_subtype_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (u : S) :
    S.orthogonalProjectionOnto (u : E) = u := by
  have hmem_orth : (u : E) - (S.orthogonalProjectionOnto (u : E) : E) ∈ Sᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (u : E)
  have hmem_S : (u : E) - (S.orthogonalProjectionOnto (u : E) : E) ∈ S :=
    S.sub_mem u.2 (S.orthogonalProjectionOnto (u : E)).2
  have h0 : ⟪(u : E) - (S.orthogonalProjectionOnto (u : E) : E),
      (u : E) - (S.orthogonalProjectionOnto (u : E) : E)⟫_ℂ = 0 :=
    (S.mem_orthogonal' _).mp hmem_orth _ hmem_S
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm

private lemma sqKernel_eq_subtype_comp_hardy_comp_proj {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op =
      (hardySpace a b).subtypeL ∘L
        (unconditionalHardyOperator hN ha hab hb ∘L (hardySpace a b).orthogonalProjectionOnto) := by
  let H := hardySpace a b
  let K := (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op
  let T := unconditionalHardyOperator hN ha hab hb
  let B : Lp ℂ 2 (boundaryMeasure a b) →L[ℂ] Lp ℂ 2 (boundaryMeasure a b) :=
    H.subtypeL ∘L (T ∘L H.orthogonalProjectionOnto)
  have hB_sym : B.IsSymmetric := by
    intro x y
    change ⟪H.subtypeL (T (H.orthogonalProjectionOnto x)), y⟫_ℂ =
      ⟪x, H.subtypeL (T (H.orthogonalProjectionOnto y))⟫_ℂ
    rw [← H.subtypeL.adjoint_inner_right, ← H.subtypeL.adjoint_inner_left, H.adjoint_subtypeL]
    exact unconditionalHardyOperator_symmetric hN ha hab hb _ _
  have hD_sym : (K - B).IsSymmetric := fun x y => by
    change ⟪K x - B x, y⟫_ℂ = ⟪x, K y - B y⟫_ℂ
    have hKxy : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ :=
      stage2ArithmeticSqKernel_symmetric stage2DirichletZeroFree_unconditional hN ha hab hb x y
    have hBxy : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB_sym x y
    rw [inner_sub_left, inner_sub_right, hKxy, hBxy]
  have hD_quad : ∀ x : Lp ℂ 2 (boundaryMeasure a b), ⟪x, (K - B) x⟫_ℂ = 0 := by
    intro x
    change ⟪x, K x - H.subtypeL (T (H.orthogonalProjectionOnto x))⟫_ℂ = 0
    rw [inner_sub_right, ← H.subtypeL.adjoint_inner_left, H.adjoint_subtypeL]
    dsimp only [K, T, unconditionalHardyOperator]
    rw [← stage2HardyOperator_form stage2DirichletZeroFree_unconditional hN ha hab hb x, sub_self]
  exact sub_eq_zero.mp (symmetric_eq_zero_of_quad_zero hD_sym hD_quad)

/-- Left composition multiplies squared Hilbert–Schmidt norm by at most `‖A‖ ^ 2`. -/
theorem hsNormSq_comp_left_le
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : E →L[ℂ] F} (hT : T.IsHilbertSchmidt) (A : F →L[ℂ] G) :
    ContinuousLinearMap.hsNormSq (A ∘L T) ≤ ‖A‖ ^ 2 * ContinuousLinearMap.hsNormSq T := by
  let b := ContinuousLinearMap.hsBasis ℂ E
  have hsum : Summable (fun i => ‖A‖ ^ 2 * ‖T (b i)‖ ^ 2) := hT.mul_left (‖A‖ ^ 2)
  calc
    ContinuousLinearMap.hsNormSq (A ∘L T)
      = ∑' i, ‖(A ∘L T) (b i)‖ ^ 2 := rfl
    _ ≤ ∑' i, ‖A‖ ^ 2 * ‖T (b i)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun i => ?_) (hT.comp_left A) hsum
        calc
          ‖(A ∘L T) (b i)‖ ^ 2 = ‖A (T (b i))‖ ^ 2 := rfl
          _ ≤ (‖A‖ * ‖T (b i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          _ = ‖A‖ ^ 2 * ‖T (b i)‖ ^ 2 := by ring
    _ = ‖A‖ ^ 2 * ContinuousLinearMap.hsNormSq T := tsum_mul_left

/-- Right composition multiplies squared Hilbert–Schmidt norm by at most `‖B‖ ^ 2`. -/
theorem hsNormSq_comp_right_le
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : F →L[ℂ] G} (hT : T.IsHilbertSchmidt) (B : E →L[ℂ] F) :
    ContinuousLinearMap.hsNormSq (T ∘L B) ≤ ‖B‖ ^ 2 * ContinuousLinearMap.hsNormSq T := by
  have h1 := hsNormSq_comp_left_le hT.adjoint (ContinuousLinearMap.adjoint B)
  rw [← ContinuousLinearMap.adjoint_comp, (hT.comp_right B).hsNormSq_adjoint,
    hT.hsNormSq_adjoint, LinearIsometryEquiv.norm_map] at h1
  exact h1

/-- **Exact block-diagonal Hilbert–Schmidt norm equality** between `unconditionalHardyOperator` on
`hardySpace a b` and the full boundary integral operator on `L²(∂S_{a, b})`. -/
theorem hsNormSq_unconditionalHardyOperator_eq_sqKernel {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb) =
      ContinuousLinearMap.hsNormSq
        (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).op := by
  let H := hardySpace a b
  let k := stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb
  let T := unconditionalHardyOperator hN ha hab hb
  have hι : ‖H.subtypeL‖ ≤ 1 :=
    H.subtypeL.opNorm_le_bound zero_le_one fun u => by simp
  have hP : ‖H.orthogonalProjectionOnto‖ ≤ 1 :=
    H.orthogonalProjectionOnto.opNorm_le_bound zero_le_one fun f => by
      simpa only [one_mul] using H.norm_orthogonalProjectionOnto_apply_le f
  have hι2 : ‖H.subtypeL‖ ^ 2 ≤ 1 := by
    nlinarith only [hι, norm_nonneg H.subtypeL]
  have hP2 : ‖H.orthogonalProjectionOnto‖ ^ 2 ≤ 1 := by
    nlinarith only [hP, norm_nonneg H.orthogonalProjectionOnto]
  apply le_antisymm
  · have hTK : T = H.orthogonalProjectionOnto ∘L (k.op ∘L H.subtypeL) := rfl
    calc
      ContinuousLinearMap.hsNormSq T
        = ContinuousLinearMap.hsNormSq (H.orthogonalProjectionOnto ∘L (k.op ∘L H.subtypeL)) := by
            rw [hTK]
      _ ≤ ‖H.orthogonalProjectionOnto‖ ^ 2 *
            ContinuousLinearMap.hsNormSq (k.op ∘L H.subtypeL) :=
            hsNormSq_comp_left_le (k.isHilbertSchmidt_op.comp_right H.subtypeL) _
      _ ≤ 1 * (‖H.subtypeL‖ ^ 2 * ContinuousLinearMap.hsNormSq k.op) :=
            mul_le_mul hP2 (hsNormSq_comp_right_le k.isHilbertSchmidt_op H.subtypeL)
              (ContinuousLinearMap.hsNormSq_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ContinuousLinearMap.hsNormSq k.op) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hι2 (ContinuousLinearMap.hsNormSq_nonneg _))
              zero_le_one
      _ = ContinuousLinearMap.hsNormSq k.op := by ring
  · have hKT := sqKernel_eq_subtype_comp_hardy_comp_proj hN ha hab hb
    have hTHS := unconditionalHardyOperator_hilbertSchmidt hN ha hab hb
    calc
      ContinuousLinearMap.hsNormSq k.op
        = ContinuousLinearMap.hsNormSq
            (H.subtypeL ∘L (T ∘L H.orthogonalProjectionOnto)) := by rw [hKT]
      _ ≤ ‖H.subtypeL‖ ^ 2 *
            ContinuousLinearMap.hsNormSq (T ∘L H.orthogonalProjectionOnto) :=
            hsNormSq_comp_left_le (hTHS.comp_right H.orthogonalProjectionOnto) _
      _ ≤ 1 * (‖H.orthogonalProjectionOnto‖ ^ 2 * ContinuousLinearMap.hsNormSq T) :=
            mul_le_mul hι2 (hsNormSq_comp_right_le hTHS H.orthogonalProjectionOnto)
              (ContinuousLinearMap.hsNormSq_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ContinuousLinearMap.hsNormSq T) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hP2 (ContinuousLinearMap.hsNormSq_nonneg _))
              zero_le_one
      _ = ContinuousLinearMap.hsNormSq T := by ring

/-- **Exact kernel-energy identity** for `hsNormSq (unconditionalHardyOperator)`. -/
theorem hsNormSq_unconditionalHardyOperator_eq_energy {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb) =
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).energy.toReal := by
  rw [hsNormSq_unconditionalHardyOperator_eq_sqKernel hN ha hab hb,
    (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).hsNormSq_op]

private lemma integral_prod_boundaryMeasure_eq_four_edges {a b B : ℝ}
    (F : ℂ → ℂ → ℝ) (hM : Measurable (Function.uncurry F))
    (hInt : Integrable (fun p : ℂ × ℂ => F p.1 p.2)
      ((boundaryMeasure a b).prod (boundaryMeasure a b)))
    (hnn : ∀ s z : ℂ, 0 ≤ F s z)
    (hbd : ∀ s z : ℂ, F s z ≤ (B * quadEdgeDecay s.im) ^ 2 * quadEdgeDecay z.im ^ 2) :
    (∫ p : ℂ × ℂ, F p.1 p.2 ∂((boundaryMeasure a b).prod (boundaryMeasure a b))) =
      (∫ t₁ : ℝ, ∫ t₂ : ℝ, F (mellinLine a t₁) (mellinLine a t₂)) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ, F (mellinLine a t₁) (mellinLine b t₂)) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ, F (mellinLine b t₁) (mellinLine a t₂)) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ, F (mellinLine b t₁) (mellinLine b t₂)) := by
  rw [integral_prod _ hInt]
  have hFs_meas : ∀ s : ℂ, Measurable (F s) :=
    fun s => hM.comp (measurable_const.prodMk measurable_id)
  have hFs_int : ∀ s : ℂ, Integrable (F s) (boundaryMeasure a b) := by
    intro s
    apply ((quadEdgeDecay_sq_integrable a b).const_mul ((B * quadEdgeDecay s.im) ^ 2)).mono'
      (hFs_meas s).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (hnn s z)]
    exact hbd s z
  have hrow_eq : ∀ s : ℂ, (∫ z, F s z ∂(boundaryMeasure a b)) =
      (∫ t₂ : ℝ, F s (mellinLine a t₂)) + ∫ t₂ : ℝ, F s (mellinLine b t₂) :=
    fun s => integral_boundaryMeasure (hFs_meas s) (hFs_int s)
  have hG_meas : Measurable (fun s : ℂ => ∫ z, F s z ∂(boundaryMeasure a b)) :=
    (hM.stronglyMeasurable.integral_prod_right (ν := boundaryMeasure a b)).measurable
  rw [integral_boundaryMeasure hG_meas hInt.integral_prod_left]
  simp_rw [hrow_eq]
  have hedge_int : ∀ σ₁ σ₂ : ℝ,
      Integrable (fun t₁ : ℝ => ∫ t₂ : ℝ, F (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)) := by
    intro σ₁ σ₂
    have hprod_meas : Measurable (fun p : ℝ × ℝ =>
        F (mellinLine σ₁ p.1) (mellinLine σ₂ p.2)) :=
      hM.comp
        (((mellinLine_continuous σ₁).measurable.comp measurable_fst).prodMk
          ((mellinLine_continuous σ₂).measurable.comp measurable_snd))
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        F (mellinLine σ₁ p.1) (mellinLine σ₂ p.2)) := by
      have hw := quadEdgeDecay_sq_line_integrable
      apply ((hw.mul_prod hw).const_mul (B ^ 2)).mono' hprod_meas.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_of_nonneg (hnn _ _)]
      refine (hbd (mellinLine σ₁ p.1) (mellinLine σ₂ p.2)).trans_eq ?_
      simp only [mellinLine_im]
      ring
    exact hprod_int.integral_prod_left
  rw [integral_add (hedge_int a a) (hedge_int a b),
    integral_add (hedge_int b a) (hedge_int b b)]
  ring

/-- **Exact four-edge boundary double-integral formula** for `hsNormSq (unconditionalHardyOperator)`:
because `(hardySpace a b)ᗮ ⊆ ker K`, the orthogonal projection onto `hardySpace a b` loses zero
Hilbert–Schmidt energy, equating `hsNormSq T` with the sum of the four vertical-line integrals of
`‖quadBoundaryKernel (n + 1) (σ₁ + i t₁) (σ₂ + i t₂)‖²` across `σ₁, σ₂ ∈ {a, b}`. -/
theorem hsNormSq_unconditionalHardyOperator_eq_four_edge_integral {n : ℕ} (hN : 4 ≤ n + 1)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb) =
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine a t₁) (mellinLine a t₂)‖ ^ 2) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine a t₁) (mellinLine b t₂)‖ ^ 2) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine b t₁) (mellinLine a t₂)‖ ^ 2) +
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine b t₁) (mellinLine b t₂)‖ ^ 2) := by
  rw [hsNormSq_unconditionalHardyOperator_eq_energy hN ha hab hb]
  have hM : Measurable (Function.uncurry (quadExtendedKernel (n + 1) a b)) :=
    (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).measurable
  have hInt := quadExtendedKernel_sq_integrable
    stage2DirichletZeroFree_unconditional hN ha hab hb
  have hBochner :
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).energy.toReal =
        ∫ p : ℂ × ℂ, ‖quadExtendedKernel (n + 1) a b p.1 p.2‖ ^ 2
          ∂((boundaryMeasure a b).prod (boundaryMeasure a b)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hInt.1]
    congr 1
    have hMe : AEMeasurable
        (fun p : ℂ × ℂ => ‖quadExtendedKernel (n + 1) a b p.1 p.2‖ₑ ^ 2)
        ((boundaryMeasure a b).prod (boundaryMeasure a b)) :=
      (hM.enorm.pow_const 2).aemeasurable
    calc
      (stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab hb).energy
        = ∫⁻ y : ℂ, ∫⁻ x : ℂ, ‖quadExtendedKernel (n + 1) a b y x‖ₑ ^ 2
            ∂(boundaryMeasure a b) ∂(boundaryMeasure a b) := rfl
      _ = ∫⁻ p : ℂ × ℂ, ‖quadExtendedKernel (n + 1) a b p.1 p.2‖ₑ ^ 2
            ∂((boundaryMeasure a b).prod (boundaryMeasure a b)) :=
            (lintegral_prod _ hMe).symm
      _ = ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖quadExtendedKernel (n + 1) a b p.1 p.2‖ ^ 2)
            ∂((boundaryMeasure a b).prod (boundaryMeasure a b)) := by
            refine lintegral_congr fun p => ?_
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hBochner]
  obtain ⟨B, _hB, hdecay⟩ := stage2_quadBoundaryKernel_strip_decay
    stage2DirichletZeroFree_unconditional hN ha hab hb
  have hbd : ∀ s z : ℂ,
      ‖quadExtendedKernel (n + 1) a b s z‖ ^ 2 ≤
        (B * quadEdgeDecay s.im) ^ 2 * quadEdgeDecay z.im ^ 2 := by
    intro s z
    have he := hdecay (clippedPoint a b s) (clippedPoint a b z)
      (clippedPoint_re hab s) (clippedPoint_re hab z)
    simp only [clippedPoint_im] at he
    simpa only [quadExtendedKernel, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [integral_prod_boundaryMeasure_eq_four_edges
    (fun s z => ‖quadExtendedKernel (n + 1) a b s z‖ ^ 2)
    (hM.norm.pow_const 2) hInt (fun _ _ => sq_nonneg _) hbd]
  have ha_mem : ∀ t : ℝ, (mellinLine a t).re ∈ Icc a b := fun t => by
    rw [mellinLine_re]; exact ⟨le_rfl, hab⟩
  have hb_mem : ∀ t : ℝ, (mellinLine b t).re ∈ Icc a b := fun t => by
    rw [mellinLine_re]; exact ⟨hab, le_rfl⟩
  simp only [quadExtendedKernel, clippedPoint_eq (ha_mem _), clippedPoint_eq (hb_mem _)]

end BlockDiagonalHS

/-! ## Pointwise Hardy probes, cross-profile symmetry, and infinite-dimensional totally isotropic chiral subspaces -/

/-- Convex average `x ↦ (ψ₁ x + ψ₂ x) / 2` of two `CentralProfile` weights. -/
def CentralProfile.avg (ψ₁ ψ₂ : CentralProfile) : CentralProfile where
  toFun x := (ψ₁ x + ψ₂ x) / 2
  smooth := (ψ₁.smooth.add ψ₂.smooth).div_const 2
  values x := ⟨by linarith only [(ψ₁.values x).1, (ψ₂.values x).1],
    by linarith only [(ψ₁.values x).2, (ψ₂.values x).2]⟩
  supported := by
    intro x hx
    by_cases h1 : ψ₁ x ≠ 0
    · exact ψ₁.supported h1
    · have h1' : ψ₁ x = 0 := not_ne_iff.mp h1
      have h2 : ψ₂ x ≠ 0 := fun h0 => hx (by simp [h1', h0])
      exact ψ₂.supported h2

@[simp]
theorem CentralProfile.avg_apply (ψ₁ ψ₂ : CentralProfile) (x : ℝ) :
    (ψ₁.avg ψ₂) x = (ψ₁ x + ψ₂ x) / 2 := rfl

theorem IsLeftChiral.avg {ψ₁ ψ₂ : CentralProfile}
    (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂) :
    IsLeftChiral (ψ₁.avg ψ₂) := by
  intro x hx
  by_cases h : ψ₁ x ≠ 0
  · exact h₁ h
  · have h0_1 : ψ₁ x = 0 := not_ne_iff.mp h
    have h' : ψ₂ x ≠ 0 := fun h0 => hx (by simp [CentralProfile.avg_apply, h0_1, h0])
    exact h₂ h'

theorem IsRightChiral.avg {ψ₁ ψ₂ : CentralProfile}
    (h₁ : IsRightChiral ψ₁) (h₂ : IsRightChiral ψ₂) :
    IsRightChiral (ψ₁.avg ψ₂) := by
  intro x hx
  by_cases h : ψ₁ x ≠ 0
  · exact h₁ h
  · have h0_1 : ψ₁ x = 0 := not_ne_iff.mp h
    have h' : ψ₂ x ≠ 0 := fun h0 => hx (by simp [CentralProfile.avg_apply, h0_1, h0])
    exact h₂ h'

theorem chiralHardyVector_avg (ψ₁ ψ₂ : CentralProfile) {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) :
    chiralHardyVector (ψ₁.avg ψ₂) N hN hab =
      (1 / 2 : ℂ) • (chiralHardyVector ψ₁ N hN hab + chiralHardyVector ψ₂ N hN hab) := by
  let ψa := ψ₁.avg ψ₂
  have hcomp : chiralCompanion ψa =
      fun u => (1 / 2 : ℂ) * (chiralCompanion ψ₁ u + chiralCompanion ψ₂ u) := by
    ext u
    simp only [chiralCompanion, Vstar, ψa, CentralProfile.avg_apply, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_ofNat]
    ring
  have hmellin : ∀ s : ℂ, mellin (chiralCompanion ψa) s =
      (1 / 2 : ℂ) * (mellin (chiralCompanion ψ₁) s + mellin (chiralCompanion ψ₂) s) := by
    intro s
    have hpt : (fun x : ℝ => (x : ℂ) ^ (s - 1) • chiralCompanion ψa x) =
        fun x : ℝ => (1 / 2 : ℂ) *
          ((x : ℂ) ^ (s - 1) • chiralCompanion ψ₁ x +
            (x : ℂ) ^ (s - 1) • chiralCompanion ψ₂ x) := by
      ext x
      simp only [hcomp, smul_eq_mul]
      ring
    simp only [mellin, hpt]
    rw [integral_const_mul,
      integral_add (mellin_chiralCompanion_integrable ψ₁ s)
        (mellin_chiralCompanion_integrable ψ₂ s)]
  have htest : ∀ t : ℝ, conj (chiralQuadBoundaryTest ψa N a t) =
      (1 / 2 : ℂ) * (conj (chiralQuadBoundaryTest ψ₁ N a t) +
        conj (chiralQuadBoundaryTest ψ₂ N a t)) := by
    intro t
    simp only [chiralQuadBoundaryTest, chiralMellinMultiplier, hmellin, map_mul, map_add,
      map_div₀, map_one, map_ofNat]
    ring
  have hlift : leftLift a (fun t => conj (chiralQuadBoundaryTest ψa N a t)) =
      (1 / 2 : ℂ) • (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₁ N a t)) +
        leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₂ N a t))) := by
    ext z
    by_cases hz : z.re = a <;> simp [leftLift, hz, htest]
  let hma : Measurable (fun t => conj (chiralQuadBoundaryTest ψa N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψa hN a).measurable
  let hm1 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ₁ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ₁ hN a).measurable
  let hm2 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ₂ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ₂ hN a).measurable
  let hia := leftLift_memLp hab hma (conjugateChiralQuadBoundaryTest_memLp ψa hN a)
  let hi1 := leftLift_memLp hab hm1 (conjugateChiralQuadBoundaryTest_memLp ψ₁ hN a)
  let hi2 := leftLift_memLp hab hm2 (conjugateChiralQuadBoundaryTest_memLp ψ₂ hN a)
  have htoLp : hia.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest ψa N a t))) =
      (1 / 2 : ℂ) • (hi1.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₁ N a t))) +
        hi2.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₂ N a t)))) := by
    rw [← MemLp.toLp_add hi1 hi2, ← MemLp.toLp_const_smul (1 / 2 : ℂ) (hi1.add hi2)]
    exact MemLp.toLp_congr hia ((hi1.add hi2).const_smul (1 / 2 : ℂ))
      (Eventually.of_forall (congrFun hlift))
  unfold chiralHardyVector
  change (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hia.toLp _) =
    (1 / 2 : ℂ) •
      ((1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hi1.toLp _) +
        (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hi2.toLp _))
  rw [htoLp, map_smul, map_add, smul_comm, smul_add]

private lemma integral_supported_left_line {a b : ℝ} (hab : a < b) {F : ℂ → ℂ}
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

private lemma leftLift_inner_op_pair {a b : ℝ} (hab : a < b)
    (K : SqIntKernel (boundaryMeasure a b) (boundaryMeasure a b)) {f g : ℝ → ℂ}
    (hmf : Measurable f) (hif : MemLp f 2 volume)
    (hmg : Measurable g) (hig : MemLp g 2 volume) :
    let uf := (leftLift_memLp hab hmf hif).toLp (leftLift a f)
    let ug := (leftLift_memLp hab hmg hig).toLp (leftLift a g)
    ⟪uf, K.op ug⟫_ℂ = ∫ x : ℝ, ∫ y : ℝ,
      conj (f x) * K.toFun (mellinLine a x) (mellinLine a y) * g y := by
  let Lf := leftLift a f
  let Lg := leftLift a g
  let uf := (leftLift_memLp hab hmf hif).toLp Lf
  let ug := (leftLift_memLp hab hmg hig).toLp Lg
  let μ := boundaryMeasure a b
  have huf : (uf : ℂ → ℂ) =ᵐ[μ] Lf := (leftLift_memLp hab hmf hif).coeFn_toLp
  have hug : (ug : ℂ → ℂ) =ᵐ[μ] Lg := (leftLift_memLp hab hmg hig).coeFn_toLp
  have hLf : Measurable Lf := leftLift_measurable hmf a
  have hLg : Measurable Lg := leftLift_measurable hmg a
  have hleft_f : ∀ t : ℝ, Lf (mellinLine a t) = f t := fun t => by simp [Lf, leftLift]
  have hleft_g : ∀ t : ℝ, Lg (mellinLine a t) = g t := fun t => by simp [Lg, leftLift]
  let G : ℂ → ℂ → ℂ := fun s z => K.toFun s z * Lg z
  have hG : Measurable (Function.uncurry G) := K.measurable.mul (hLg.comp measurable_snd)
  have hrow : ∀ s : ℂ, K.apply ug s = ∫ z, G s z ∂μ := fun s => by
    apply integral_congr_ae
    filter_upwards [hug] with z hz
    simp only [G, hz]
  have hG' : ∀ s : ℂ, (∫ z, G s z ∂μ) = ∫ y : ℝ, K.toFun s (mellinLine a y) * g y := fun s => by
    have hmrow : Measurable (G s) :=
      hG.comp (measurable_const.prodMk measurable_id)
    calc
      (∫ z, G s z ∂μ) = ∫ y : ℝ, G s (mellinLine a y) :=
        integral_supported_left_line hab hmrow (fun z hz => by simp [G, Lg, leftLift, hz])
      _ = _ := by simp only [G, hleft_g]
  change ⟪uf, K.op ug⟫_ℂ = _
  rw [K.inner_op]
  calc
    (∫ s, conj (uf s) * K.apply ug s ∂μ)
      = ∫ s, conj (Lf s) * (∫ z, G s z ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [huf] with s hs
        rw [hs, hrow]
    _ = ∫ x : ℝ, conj (Lf (mellinLine a x)) * (∫ z, G (mellinLine a x) z ∂μ) :=
        integral_supported_left_line hab ((continuous_conj.measurable.comp hLf).mul
          (hG.stronglyMeasurable.integral_prod_right (ν := μ)).measurable)
          (fun z hz => by simp [Lf, leftLift, hz])
    _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hG', hleft_f, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring

private lemma chiralHardyVector_cross_contour {k : ℕ} (hN : 4 ≤ k + 2)
    (ψ₁ ψ₂ : CentralProfile) {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ₂ (k + 2) (by omega) hab)⟫_ℂ =
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        ∫ x : ℝ, ∫ y : ℝ,
          (chiralMellinMultiplier (k + 2) ψ₁ (mellinLine a x) *
            conj (chiralMellinMultiplier (k + 2) ψ₂ (mellinLine a y))) *
          residualKernel (k + 2) (mellinLine a x) (mellinLine a y) := by
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have hNp : 0 < k + 2 := by omega
  let H := hardySpace a b
  let ksq := stage2ArithmeticSqKernel stage2DirichletZeroFree_unconditional hN ha hab.le hb
  let T := unconditionalHardyOperator hN ha hab.le hb
  let hm1 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ₁ (k + 2) a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ₁ hNp a).measurable
  let hm2 : Measurable (fun t => conj (chiralQuadBoundaryTest ψ₂ (k + 2) a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ₂ hNp a).measurable
  let hi1 := conjugateChiralQuadBoundaryTest_memLp ψ₁ hNp a
  let hi2 := conjugateChiralQuadBoundaryTest_memLp ψ₂ hNp a
  let u1 := (leftLift_memLp hab hm1 hi1).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₁ (k + 2) a t)))
  let u2 := (leftLift_memLp hab hm2 hi2).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ₂ (k + 2) a t)))
  let c := (1 / (2 * Real.pi) : ℂ)
  have hc : conj c = c := by
    simp only [c, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
  have hpair_form : ⟪H.orthogonalProjectionOnto u1, T (H.orthogonalProjectionOnto u2)⟫_ℂ =
      ⟪u1, ksq.op u2⟫_ℂ := by
    have hKeq := sqKernel_eq_subtype_comp_hardy_comp_proj hN ha hab.le hb
    calc
      ⟪H.orthogonalProjectionOnto u1, T (H.orthogonalProjectionOnto u2)⟫_ℂ
        = ⟪u1, H.subtypeL (T (H.orthogonalProjectionOnto u2))⟫_ℂ := by
            rw [← H.subtypeL.adjoint_inner_left, H.adjoint_subtypeL]
      _ = ⟪u1, (H.subtypeL ∘L (T ∘L H.orthogonalProjectionOnto)) u2⟫_ℂ := rfl
      _ = ⟪u1, ksq.op u2⟫_ℂ := by rw [← hKeq]
  change ⟪c • H.orthogonalProjectionOnto u1, T (c • H.orthogonalProjectionOnto u2)⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right, hc, ← mul_assoc, ← sq, hpair_form,
    leftLift_inner_op_pair hab ksq hm1 hi1 hm2 hi2]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have hedge : ∀ t : ℝ, (mellinLine a t).re ∈ Icc a b := fun t => by
    rw [mellinLine_re]; exact ⟨le_rfl, hab.le⟩
  change conj (conj (chiralQuadBoundaryTest ψ₁ (k + 2) a x)) *
      quadExtendedKernel (k + 2) a b (mellinLine a x) (mellinLine a y) *
      conj (chiralQuadBoundaryTest ψ₂ (k + 2) a y) = _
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
  change conj (conj (chiralMellinMultiplier (k + 2) ψ₁ (mellinLine a x) *
        (1 + mellinLine a x) ^ 2)) *
      (residualKernel (k + 2) (mellinLine a x) (mellinLine a y) /
        ((1 + mellinLine a x) ^ 2 * (1 + conj (mellinLine a y)) ^ 2)) *
      conj (chiralMellinMultiplier (k + 2) ψ₂ (mellinLine a y) * (1 + mellinLine a y) ^ 2) = _
  rw [Complex.conj_conj, map_mul, map_pow, map_add, map_one]
  field_simp [hx_ne, hy_ne]

private lemma mellinLine_conj (a y : ℝ) :
    conj (mellinLine a y) = mellinLine a (-y) := by
  apply Complex.ext <;> simp [mellinLine]

private lemma mellinLine_conj_neg (a y : ℝ) :
    conj (mellinLine a (-y)) = mellinLine a y := by
  rw [mellinLine_conj, neg_neg]

private lemma betaModel_comm (N : ℕ) (s z : ℂ) :
    betaModel N s z = betaModel N z s := by
  unfold betaModel
  rw [add_comm s z]
  ring

private def chiralCharLineIntegrand (n : ℕ) (φ : CentralProfile)
    (χ : DirichletCharacter ℂ (n + 1)) (a t : ℝ) : ℂ :=
  chiralMellinMultiplier (n + 1) φ (mellinLine a t) * characterFeature χ (mellinLine a t)

private lemma chiralCharLineIntegrand_integrable {n : ℕ} (φ : CentralProfile)
    {χ : DirichletCharacter ℂ (n + 1)} (hχ : χ ≠ 1)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (chiralCharLineIntegrand n φ χ a) := by
  obtain ⟨A, hA, hb⟩ := stage2_characterFeature_strip_bound
    stage2DirichletZeroFree_unconditional (n := n) ha
  have hv := (chiralMellinMultiplier_linear_integrable (n + 1) (Nat.succ_pos n) φ a).const_mul A
  have hline : Continuous (mellinLine a) := mellinLine_continuous a
  have hfc : Continuous (fun t => characterFeature χ (mellinLine a t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (stage2_characterFeature_analyticAt stage2DirichletZeroFree_unconditional hχ
        (by simpa [mellinLine] using ha)).continuousAt.comp hline.continuousAt
  have hgc : Continuous (chiralCharLineIntegrand n φ χ a) :=
    ((chiralMellinMultiplier_continuous (n + 1) (Nat.succ_pos n) φ).comp hline).mul hfc
  apply hv.mono' hgc.aestronglyMeasurable
  filter_upwards with t
  have h1 : (1 : ℝ) ≤ 1 + |(mellinLine a t).im| := by
    rw [mellinLine_im]; linarith only [abs_nonneg t]
  have hgr : ‖characterFeature χ (mellinLine a t)‖ ≤ A * (1 + |t|) :=
    (hb χ hχ _ (by simp [mellinLine]) (by simpa [mellinLine] using ha1)).trans
      (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
          (by simp [mellinLine, Real.rpow_one])) hA.le)
  change ‖chiralMellinMultiplier (n + 1) φ (mellinLine a t) *
      characterFeature χ (mellinLine a t)‖ ≤
    A * ((1 + |t|) * ‖chiralMellinMultiplier (n + 1) φ (mellinLine a t)‖)
  rw [norm_mul]
  calc
    ‖chiralMellinMultiplier (n + 1) φ (mellinLine a t)‖ *
        ‖characterFeature χ (mellinLine a t)‖
      ≤ ‖chiralMellinMultiplier (n + 1) φ (mellinLine a t)‖ * (A * (1 + |t|)) :=
        mul_le_mul_of_nonneg_left hgr (norm_nonneg _)
    _ = _ := by ring

private lemma chiral_cross_character_eval {n : ℕ} (φ₁ φ₂ : CentralProfile)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier (n + 1) φ₁ (mellinLine a p.1) *
          conj (chiralMellinMultiplier (n + 1) φ₂ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier (n + 1) φ₁ (mellinLine a p.1) *
            conj (chiralMellinMultiplier (n + 1) φ₂ (mellinLine a p.2))) *
          characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) =
      (((∑ u : (ZMod (n + 1))ˣ,
            (coefficient φ₁ (n + 1) (u : ZMod (n + 1)).val : ℂ) *
              (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ)) -
          ∑ u : (ZMod (n + 1))ˣ,
            (coefficient φ₁ (n + 1) ((-u : (ZMod (n + 1))ˣ) : ZMod (n + 1)).val : ℂ) *
              (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ)) /
        ((n + 1 : ℕ) : ℂ)) := by
  have hpair_int : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      Integrable (fun p : ℝ × ℝ =>
        chiralCharLineIntegrand n φ₁ χ a p.1 *
          conj (chiralCharLineIntegrand n φ₂ χ a p.2)) := by
    intro χ hχ
    have hne := odd_ne_principal (mem_filter.mp hχ).2
    have hF1 := chiralCharLineIntegrand_integrable φ₁ hne ha ha1
    have hF2 := chiralCharLineIntegrand_integrable φ₂ hne ha ha1
    have hF2c : Integrable (fun t => conj (chiralCharLineIntegrand n φ₂ χ a t)) :=
      hF2.norm.mono' (continuous_conj.comp_aestronglyMeasurable hF2.1)
        (Eventually.of_forall fun _ => (RCLike.norm_conj _).le)
    exact hF1.mul_prod hF2c
  have hCk_eq : ∀ p : ℝ × ℝ,
      (chiralMellinMultiplier (n + 1) φ₁ (mellinLine a p.1) *
          conj (chiralMellinMultiplier (n + 1) φ₂ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2) =
      (2 / ((n + 1).totient : ℂ)) *
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
          chiralCharLineIntegrand n φ₁ χ a p.1 *
            conj (chiralCharLineIntegrand n φ₂ χ a p.2) := by
    intro p
    simp only [characterKernel, chiralCharLineIntegrand, mul_sum, map_mul, Complex.star_def]
    refine Finset.sum_congr rfl fun χ _ => by ring
  refine ⟨by simp_rw [hCk_eq]; exact (integrable_finsetSum _ hpair_int).const_mul _, ?_⟩
  simp_rw [hCk_eq]
  rw [integral_const_mul, integral_finsetSum _ hpair_int]
  have hterm : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ p : ℝ × ℝ,
          chiralCharLineIntegrand n φ₁ χ a p.1 *
            conj (chiralCharLineIntegrand n φ₂ χ a p.2)) =
      (unitCharacterSum n
          (fun u => (coefficient φ₁ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ *
        star (unitCharacterSum n
          (fun u => (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ)) /
        ((n + 1 : ℕ) : ℂ) := by
    intro χ hχ
    have hne := odd_ne_principal (mem_filter.mp hχ).2
    have hpm :
        (∫ p : ℝ × ℝ,
          chiralCharLineIntegrand n φ₁ χ a p.1 *
            conj (chiralCharLineIntegrand n φ₂ χ a p.2)) =
        (∫ x : ℝ, chiralCharLineIntegrand n φ₁ χ a x) *
          (∫ y : ℝ, conj (chiralCharLineIntegrand n φ₂ χ a y)) :=
      integral_prod_mul (μ := volume) (ν := volume)
        (chiralCharLineIntegrand n φ₁ χ a)
        (fun y => conj (chiralCharLineIntegrand n φ₂ χ a y))
    rw [hpm, integral_conj]
    have h1 := chiral_character_polynomial_integral φ₁ hne ha ha1
    have h2 := chiral_character_polynomial_integral φ₂ hne ha ha1
    unfold chiralCharLineIntegrand mellinLine
    have hsq_sqrt : (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) *
        star (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg (n + 1)), Complex.ofReal_natCast]
    have hc_real : conj (1 / (2 * Real.pi) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by
      simp only [map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
    have hprod := congrArg₂ (· * ·) h1 (congrArg conj h2)
    simp only [map_div₀, map_mul, map_neg, hc_real, ← Complex.star_def] at hprod
    rw [div_mul_div_comm, hsq_sqrt] at hprod
    calc
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ((∫ x : ℝ, chiralMellinMultiplier (n + 1) φ₁ ((a : ℂ) + x * I) *
              characterFeature χ ((a : ℂ) + x * I)) *
            conj (∫ y : ℝ, chiralMellinMultiplier (n + 1) φ₂ ((a : ℂ) + y * I) *
              characterFeature χ ((a : ℂ) + y * I)))
        = (-(1 / (2 * Real.pi) : ℂ) *
            ∫ x : ℝ, chiralMellinMultiplier (n + 1) φ₁ ((a : ℂ) + x * I) *
              characterFeature χ ((a : ℂ) + x * I)) *
          (-(1 / (2 * Real.pi) : ℂ) *
            conj (∫ y : ℝ, chiralMellinMultiplier (n + 1) φ₂ ((a : ℂ) + y * I) *
              characterFeature χ ((a : ℂ) + y * I))) := by ring
      _ = _ := hprod.symm
  have hsum_pull :
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
          ((2 / ((n + 1).totient : ℂ)) *
            ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
              ∫ p : ℝ × ℝ,
                chiralCharLineIntegrand n φ₁ χ a p.1 *
                  conj (chiralCharLineIntegrand n φ₂ χ a p.2)) =
        (2 / ((n + 1).totient : ℂ)) *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            (1 / (2 * Real.pi) : ℂ) ^ 2 *
              (∫ p : ℝ × ℝ,
                chiralCharLineIntegrand n φ₁ χ a p.1 *
                  conj (chiralCharLineIntegrand n φ₂ χ a p.2)) := by
    rw [← mul_assoc, mul_comm ((1 / (2 * Real.pi) : ℂ) ^ 2) (2 / ((n + 1).totient : ℂ)),
      mul_assoc, Finset.mul_sum]
  rw [hsum_pull, Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have ht_ne : ((n + 1).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.succ_pos n)).ne'
  have horth := twice_sum_odd_unitCharacterSum_mul_star n
    (fun u => (coefficient φ₁ (n + 1) (u : ZMod (n + 1)).val : ℂ))
    (fun u => (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ))
  have hstar_w : ∀ u : (ZMod (n + 1))ˣ,
      star (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ) =
        (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ) := fun u => by
    simp
  simp_rw [hstar_w] at horth
  calc
    (2 / ((n + 1).totient : ℂ)) *
        ((∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            unitCharacterSum n
              (fun u => (coefficient φ₁ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ *
            star (unitCharacterSum n
              (fun u => (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ)) /
          ((n + 1 : ℕ) : ℂ))
      = (2 * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
            unitCharacterSum n
              (fun u => (coefficient φ₁ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ *
            star (unitCharacterSum n
              (fun u => (coefficient φ₂ (n + 1) (u : ZMod (n + 1)).val : ℂ)) χ)) /
          (((n + 1).totient : ℂ) * ((n + 1 : ℕ) : ℂ)) := by ring
    _ = _ := by rw [horth, mul_div_mul_left _ _ ht_ne]

private lemma chiral_cross_character_symm {n : ℕ} (ψ₁ ψ₂ : CentralProfile)
    {a : ℝ} (ha : stage2StripEdge < a) (ha1 : a ≤ 1) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier (n + 1) ψ₁ (mellinLine a p.1) *
          conj (chiralMellinMultiplier (n + 1) ψ₂ (mellinLine a p.2))) *
        characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) ∧
      (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier (n + 1) ψ₁ (mellinLine a p.1) *
            conj (chiralMellinMultiplier (n + 1) ψ₂ (mellinLine a p.2))) *
          characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) =
        (1 / (2 * Real.pi) : ℂ) ^ 2 *
        (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier (n + 1) ψ₂ (mellinLine a p.1) *
            conj (chiralMellinMultiplier (n + 1) ψ₁ (mellinLine a p.2))) *
          characterKernel (n + 1) (mellinLine a p.1) (mellinLine a p.2)) := by
  obtain ⟨h12, he12⟩ := chiral_cross_character_eval (n := n) ψ₁ ψ₂ ha ha1
  obtain ⟨_, he21⟩ := chiral_cross_character_eval (n := n) ψ₂ ψ₁ ha ha1
  refine ⟨h12, ?_⟩
  rw [he12, he21]
  congr 2
  · refine Finset.sum_congr rfl fun u _ => mul_comm _ _
  · refine Fintype.sum_equiv (Equiv.neg (ZMod (n + 1))ˣ) _ _ fun u => ?_
    simp only [Equiv.neg_apply, neg_neg]
    exact mul_comm _ _

private lemma symmetric_holm_pair_integral_comm {N : ℕ} (hN : 0 < N)
    (ψ₁ ψ₂ : CentralProfile) (a : ℝ) (Φ : ℂ → ℂ → ℂ)
    (hcomm : ∀ s z : ℂ, Φ s z = Φ z s)
    (hcont : Continuous (fun p : ℝ × ℝ => Φ (mellinLine a p.1) (mellinLine a p.2)))
    {B : ℝ} (_hB : 0 ≤ B)
    (hbound : ∀ x y : ℝ, ‖Φ (mellinLine a x) (mellinLine a y)‖ ≤ B * (1 + |x|) * (1 + |y|)) :
    Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N ψ₁ (mellinLine a p.1) *
          conj (chiralMellinMultiplier N ψ₂ (mellinLine a p.2))) *
        Φ (mellinLine a p.1) (conj (mellinLine a p.2))) ∧
      (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier N ψ₁ (mellinLine a p.1) *
            conj (chiralMellinMultiplier N ψ₂ (mellinLine a p.2))) *
          Φ (mellinLine a p.1) (conj (mellinLine a p.2))) =
        ∫ p : ℝ × ℝ,
          (chiralMellinMultiplier N ψ₂ (mellinLine a p.1) *
            conj (chiralMellinMultiplier N ψ₁ (mellinLine a p.2))) *
          Φ (mellinLine a p.1) (conj (mellinLine a p.2)) := by
  have hline : Continuous (mellinLine a) := mellinLine_continuous a
  have hlin : ∀ φ : CentralProfile,
      Integrable (fun t : ℝ => (1 + |t|) * ‖chiralMellinMultiplier N φ (mellinLine a t)‖) :=
    fun φ => chiralMellinMultiplier_linear_integrable N hN φ a
  have hint_holo : ∀ φ₁ φ₂ : CentralProfile,
      Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
          chiralMellinMultiplier N φ₂ (mellinLine a p.2)) *
        Φ (mellinLine a p.1) (mellinLine a p.2)) := by
    intro φ₁ φ₂
    have hc1 := (chiralMellinMultiplier_continuous N hN φ₁).comp hline
    have hc2 := (chiralMellinMultiplier_continuous N hN φ₂).comp hline
    apply (((hlin φ₁).mul_prod (hlin φ₂)).const_mul B).mono'
      (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul hcont).aestronglyMeasurable
    filter_upwards with p
    change ‖(chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
        chiralMellinMultiplier N φ₂ (mellinLine a p.2)) *
        Φ (mellinLine a p.1) (mellinLine a p.2)‖ ≤
      B * (((1 + |p.1|) * ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖) *
        ((1 + |p.2|) * ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖))
    rw [norm_mul, norm_mul]
    calc
      ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖ *
          ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖ *
          ‖Φ (mellinLine a p.1) (mellinLine a p.2)‖
        ≤ ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖ *
            ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖ *
            (B * (1 + |p.1|) * (1 + |p.2|)) :=
          mul_le_mul_of_nonneg_left (hbound p.1 p.2) (by positivity)
      _ = _ := by ring
  have hint_conj : ∀ φ₁ φ₂ : CentralProfile,
      Integrable (fun p : ℝ × ℝ =>
        (chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
          conj (chiralMellinMultiplier N φ₂ (mellinLine a p.2))) *
        Φ (mellinLine a p.1) (conj (mellinLine a p.2))) := by
    intro φ₁ φ₂
    have hc1 := (chiralMellinMultiplier_continuous N hN φ₁).comp hline
    have hc2 := continuous_conj.comp ((chiralMellinMultiplier_continuous N hN φ₂).comp hline)
    have hcont_neg : Continuous (fun p : ℝ × ℝ =>
        Φ (mellinLine a p.1) (conj (mellinLine a p.2))) := by
      have heq : (fun p : ℝ × ℝ => Φ (mellinLine a p.1) (conj (mellinLine a p.2))) =
          (fun p : ℝ × ℝ => Φ (mellinLine a p.1) (mellinLine a p.2)) ∘
            (fun p : ℝ × ℝ => (p.1, -p.2)) := by
        ext p
        simp only [Function.comp_apply, mellinLine_conj]
      rw [heq]
      exact hcont.comp (continuous_fst.prodMk continuous_snd.neg)
    apply (((hlin φ₁).mul_prod (hlin φ₂)).const_mul B).mono'
      (((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul hcont_neg).aestronglyMeasurable
    filter_upwards with p
    have hcy : conj (mellinLine a p.2) = mellinLine a (-p.2) := mellinLine_conj a p.2
    change ‖(chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
        conj (chiralMellinMultiplier N φ₂ (mellinLine a p.2))) *
        Φ (mellinLine a p.1) (conj (mellinLine a p.2))‖ ≤
      B * (((1 + |p.1|) * ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖) *
        ((1 + |p.2|) * ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖))
    rw [norm_mul, norm_mul, RCLike.norm_conj, hcy]
    have hb' := hbound p.1 (-p.2)
    rw [abs_neg] at hb'
    calc
      ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖ *
          ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖ *
          ‖Φ (mellinLine a p.1) (mellinLine a (-p.2))‖
        ≤ ‖chiralMellinMultiplier N φ₁ (mellinLine a p.1)‖ *
            ‖chiralMellinMultiplier N φ₂ (mellinLine a p.2)‖ *
            (B * (1 + |p.1|) * (1 + |p.2|)) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = _ := by ring
  refine ⟨hint_conj ψ₁ ψ₂, ?_⟩
  have hflip : ∀ φ₁ φ₂ : CentralProfile,
      (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
            conj (chiralMellinMultiplier N φ₂ (mellinLine a p.2))) *
          Φ (mellinLine a p.1) (conj (mellinLine a p.2))) =
        ∫ x : ℝ, ∫ y : ℝ,
          (chiralMellinMultiplier N φ₁ (mellinLine a x) *
            chiralMellinMultiplier N φ₂ (mellinLine a y)) *
          Φ (mellinLine a x) (mellinLine a y) := by
    intro φ₁ φ₂
    have hprod_eq :
        (∫ p : ℝ × ℝ,
          (chiralMellinMultiplier N φ₁ (mellinLine a p.1) *
            conj (chiralMellinMultiplier N φ₂ (mellinLine a p.2))) *
          Φ (mellinLine a p.1) (conj (mellinLine a p.2))) =
        ∫ x : ℝ, ∫ y : ℝ,
          (chiralMellinMultiplier N φ₁ (mellinLine a x) *
            conj (chiralMellinMultiplier N φ₂ (mellinLine a y))) *
          Φ (mellinLine a x) (conj (mellinLine a y)) :=
      integral_prod _ (hint_conj φ₁ φ₂)
    rw [hprod_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← chiralMellinMultiplier_conj N hN φ₂, mellinLine_conj_neg]
  rw [hflip ψ₁ ψ₂, hflip ψ₂ ψ₁, integral_integral_swap (hint_holo ψ₁ ψ₂)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_comm (chiralMellinMultiplier N ψ₁ _) (chiralMellinMultiplier N ψ₂ _), hcomm]

/-- **Cross-profile symmetry and reality:** for every `k + 2 ≥ 4`, `[a, b] ⊂ (59987 / 160000, 1 / 2)`,
and any two `ψ₁ ψ₂ : CentralProfile`, `⟪v_N(ψ₁), T v_N(ψ₂)⟫_ℂ = ⟪v_N(ψ₂), T v_N(ψ₁)⟫_ℂ`. -/
theorem chiral_cross_hardy_symm {k : ℕ} (hN : 4 ≤ k + 2) (ψ₁ ψ₂ : CentralProfile)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
      T (chiralHardyVector ψ₂ (k + 2) (by omega) hab)⟫_ℂ =
    ⟪chiralHardyVector ψ₂ (k + 2) (by omega) hab,
      T (chiralHardyVector ψ₁ (k + 2) (by omega) hab)⟫_ℂ := by
  dsimp only
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have ha1 : a ≤ 1 := by linarith only [hab, hb]
  have ht : a < 1 / 2 := hab.trans hb
  have hNp : 0 < k + 2 := by omega
  rw [chiralHardyVector_cross_contour hN ψ₁ ψ₂ ha hab hb,
    chiralHardyVector_cross_contour hN ψ₂ ψ₁ ha hab hb]
  obtain ⟨hC12, hCE⟩ := chiral_cross_character_symm (n := k + 1) ψ₁ ψ₂ ha ha1
  obtain ⟨hC21, _⟩ := chiral_cross_character_symm (n := k + 1) ψ₂ ψ₁ ha ha1
  obtain ⟨D, hD0, hd⟩ := diagonalSeries_halfPlane_bound (k + 2) (a := 2 * a) (by positivity)
  have hline : Continuous (mellinLine a) := mellinLine_continuous a
  have hdiag_cont : Continuous (fun p : ℝ × ℝ =>
      diagonalSeries (k + 2) (mellinLine a p.1 + mellinLine a p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : 0 < (mellinLine a p.1 + mellinLine a p.2).re := by
      simp [mellinLine]; positivity
    exact (diagonalSeries_differentiableAt (k + 2) hp).continuousAt.comp
      (f := fun q : ℝ × ℝ => mellinLine a q.1 + mellinLine a q.2) (x := p)
      ((hline.comp continuous_fst).add (hline.comp continuous_snd)).continuousAt
  have hdiag_bound : ∀ x y : ℝ,
      ‖diagonalSeries (k + 2) (mellinLine a x + mellinLine a y)‖ ≤
        D * (1 + |x|) * (1 + |y|) := by
    intro x y
    have h1 := hd (mellinLine a x + mellinLine a y) (by simp [mellinLine]; linarith only)
    exact h1.trans ((le_mul_of_one_le_right hD0 (by linarith only [abs_nonneg x])).trans
      (le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg y])))
  obtain ⟨hD12, hDE⟩ := symmetric_holm_pair_integral_comm hNp ψ₁ ψ₂ a
    (fun s z => diagonalSeries (k + 2) (s + z))
    (fun s z => by rw [add_comm s z]) hdiag_cont hD0 hdiag_bound
  obtain ⟨hD21, _⟩ := symmetric_holm_pair_integral_comm hNp ψ₂ ψ₁ a
    (fun s z => diagonalSeries (k + 2) (s + z))
    (fun s z => by rw [add_comm s z]) hdiag_cont hD0 hdiag_bound
  obtain ⟨K, hK0, hk⟩ := betaModel_strip_bound_lt_half hN ha0 le_rfl ht
  have hbeta_cont : Continuous (fun p : ℝ × ℝ =>
      betaModel (k + 2) (mellinLine a p.1) (mellinLine a p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hmem : a ∈ Ioo (0 : ℝ) (3 / 2) := ⟨ha0, by linarith only [ht]⟩
    exact (betaModel_differentiableAt hNp
      (p := (mellinLine a p.1, mellinLine a p.2))
      (by simpa [mellinLine] using hmem)
      (by simpa [mellinLine] using hmem)).continuousAt.comp
      (f := fun q : ℝ × ℝ => (mellinLine a q.1, mellinLine a q.2)) (x := p)
      ((hline.comp continuous_fst).prodMk (hline.comp continuous_snd)).continuousAt
  have hbeta_bound : ∀ x y : ℝ,
      ‖betaModel (k + 2) (mellinLine a x) (mellinLine a y)‖ ≤
        K * (1 + |x|) * (1 + |y|) := fun x y => by
    simpa [mellinLine] using hk (mellinLine a x) (mellinLine a y)
      (by simp [mellinLine]) (by simp [mellinLine])
  obtain ⟨hB12, hBE⟩ := symmetric_holm_pair_integral_comm hNp ψ₁ ψ₂ a
    (betaModel (k + 2)) (betaModel_comm (k + 2)) hbeta_cont hK0 hbeta_bound
  obtain ⟨hB21, _⟩ := symmetric_holm_pair_integral_comm hNp ψ₂ ψ₁ a
    (betaModel (k + 2)) (betaModel_comm (k + 2)) hbeta_cont hK0 hbeta_bound
  let Ck : CentralProfile → CentralProfile → ℝ × ℝ → ℂ := fun φ₁ φ₂ p =>
    (chiralMellinMultiplier (k + 2) φ₁ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) φ₂ (mellinLine a p.2))) *
    characterKernel (k + 2) (mellinLine a p.1) (mellinLine a p.2)
  let Dk : CentralProfile → CentralProfile → ℝ × ℝ → ℂ := fun φ₁ φ₂ p =>
    (chiralMellinMultiplier (k + 2) φ₁ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) φ₂ (mellinLine a p.2))) *
    diagonalSeries (k + 2) (mellinLine a p.1 + conj (mellinLine a p.2))
  let Bk : CentralProfile → CentralProfile → ℝ × ℝ → ℂ := fun φ₁ φ₂ p =>
    (chiralMellinMultiplier (k + 2) φ₁ (mellinLine a p.1) *
      conj (chiralMellinMultiplier (k + 2) φ₂ (mellinLine a p.2))) *
    betaModel (k + 2) (mellinLine a p.1) (conj (mellinLine a p.2))
  have hrs : ∀ (φ₁ φ₂ : CentralProfile) (x y : ℝ),
      (chiralMellinMultiplier (k + 2) φ₁ (mellinLine a x) *
          conj (chiralMellinMultiplier (k + 2) φ₂ (mellinLine a y))) *
        residualKernel (k + 2) (mellinLine a x) (mellinLine a y) =
      Ck φ₁ φ₂ (x, y) - Dk φ₁ φ₂ (x, y) - Bk φ₁ φ₂ (x, y) := by
    intro φ₁ φ₂ x y; dsimp [Ck, Dk, Bk, residualKernel]; ring
  change Integrable (Ck ψ₁ ψ₂) at hC12
  change Integrable (Ck ψ₂ ψ₁) at hC21
  change (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p : ℝ × ℝ, Ck ψ₁ ψ₂ p) =
    (1 / (2 * Real.pi) : ℂ) ^ 2 * (∫ p : ℝ × ℝ, Ck ψ₂ ψ₁ p) at hCE
  have hpair12 : (∫ p : ℝ × ℝ, Ck ψ₁ ψ₂ p - Dk ψ₁ ψ₂ p - Bk ψ₁ ψ₂ p) =
      ∫ x : ℝ, ∫ y : ℝ, Ck ψ₁ ψ₂ (x, y) - Dk ψ₁ ψ₂ (x, y) - Bk ψ₁ ψ₂ (x, y) :=
    integral_prod _ ((hC12.sub hD12).sub hB12)
  have hpair21 : (∫ p : ℝ × ℝ, Ck ψ₂ ψ₁ p - Dk ψ₂ ψ₁ p - Bk ψ₂ ψ₁ p) =
      ∫ x : ℝ, ∫ y : ℝ, Ck ψ₂ ψ₁ (x, y) - Dk ψ₂ ψ₁ (x, y) - Bk ψ₂ ψ₁ (x, y) :=
    integral_prod _ ((hC21.sub hD21).sub hB21)
  have hint_sub12 : (∫ p : ℝ × ℝ, Ck ψ₁ ψ₂ p - Dk ψ₁ ψ₂ p - Bk ψ₁ ψ₂ p) =
      ((∫ p, Ck ψ₁ ψ₂ p) - ∫ p, Dk ψ₁ ψ₂ p) - ∫ p, Bk ψ₁ ψ₂ p :=
    (integral_sub (hC12.sub hD12) hB12).trans (congrArg (· - _) (integral_sub hC12 hD12))
  have hint_sub21 : (∫ p : ℝ × ℝ, Ck ψ₂ ψ₁ p - Dk ψ₂ ψ₁ p - Bk ψ₂ ψ₁ p) =
      ((∫ p, Ck ψ₂ ψ₁ p) - ∫ p, Dk ψ₂ ψ₁ p) - ∫ p, Bk ψ₂ ψ₁ p :=
    (integral_sub (hC21.sub hD21) hB21).trans (congrArg (· - _) (integral_sub hC21 hD21))
  simp_rw [hrs ψ₁ ψ₂, hrs ψ₂ ψ₁]
  rw [← hpair12, ← hpair21, hint_sub12, hint_sub21,
    mul_sub, mul_sub, mul_sub, mul_sub, hCE]
  dsimp only [Dk, Bk]
  rw [hDE, hBE]

/-- **Sesquilinear left-chiral annihilation:** any two left-chiral profiles `ψ₁ ψ₂` supported in
`(1 / 3, 1 / 2)` (overlapping or disjoint) satisfy `⟪v_N(ψ₁), T v_N(ψ₂)⟫_ℂ = 0` at full scale `N = k + 2`. -/
theorem unconditionalHardyOperator_leftChiral_cross_eq_zero {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ₂ (k + 2) (by omega) hab)⟫_ℂ = 0 := by
  let v₁ := chiralHardyVector ψ₁ (k + 2) (by omega) hab
  let v₂ := chiralHardyVector ψ₂ (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have havg : ⟪chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab,
      T (chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab)⟫_ℂ = 0 :=
    unconditionalHardyOperator_leftChiral_isotropic hN (h₁.avg h₂) ha hab hb
  have h0₁ : ⟪v₁, T v₁⟫_ℂ = 0 :=
    unconditionalHardyOperator_leftChiral_isotropic hN h₁ ha hab hb
  have h0₂ : ⟪v₂, T v₂⟫_ℂ = 0 :=
    unconditionalHardyOperator_leftChiral_isotropic hN h₂ ha hab hb
  have hcv : chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab = (1 / 2 : ℂ) • (v₁ + v₂) :=
    chiralHardyVector_avg ψ₁ ψ₂ (by omega) hab
  rw [hcv, map_smul, hardy_inner_smul_left, hardy_inner_smul_right] at havg
  have hc_half : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [hc_half, map_add, inner_add_left, inner_add_right, inner_add_right,
    h0₁, h0₂, zero_add, add_zero] at havg
  have hsym := chiral_cross_hardy_symm hN ψ₁ ψ₂ ha hab hb
  change ⟪v₁, T v₂⟫_ℂ = ⟪v₂, T v₁⟫_ℂ at hsym
  rw [← hsym] at havg
  have hhalf : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (⟪v₁, T v₂⟫_ℂ + ⟪v₁, T v₂⟫_ℂ)) =
      (1 / 2 : ℂ) * ⟪v₁, T v₂⟫_ℂ := by ring
  rw [hhalf] at havg
  exact (mul_eq_zero.mp havg).resolve_left (by norm_num)

/-- **Sesquilinear right-chiral annihilation:** any two right-chiral profiles `ψ₁ ψ₂` supported in
`(1 / 2, 2 / 3)` (overlapping or disjoint) satisfy `⟪v_N(ψ₁), T v_N(ψ₂)⟫_ℂ = 0` at full scale `N = k + 2`. -/
theorem unconditionalHardyOperator_rightChiral_cross_eq_zero {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsRightChiral ψ₁) (h₂ : IsRightChiral ψ₂)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ₂ (k + 2) (by omega) hab)⟫_ℂ = 0 := by
  let v₁ := chiralHardyVector ψ₁ (k + 2) (by omega) hab
  let v₂ := chiralHardyVector ψ₂ (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have havg : ⟪chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab,
      T (chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab)⟫_ℂ = 0 :=
    unconditionalHardyOperator_rightChiral_isotropic hN (h₁.avg h₂) ha hab hb
  have h0₁ : ⟪v₁, T v₁⟫_ℂ = 0 :=
    unconditionalHardyOperator_rightChiral_isotropic hN h₁ ha hab hb
  have h0₂ : ⟪v₂, T v₂⟫_ℂ = 0 :=
    unconditionalHardyOperator_rightChiral_isotropic hN h₂ ha hab hb
  have hcv : chiralHardyVector (ψ₁.avg ψ₂) (k + 2) (by omega) hab = (1 / 2 : ℂ) • (v₁ + v₂) :=
    chiralHardyVector_avg ψ₁ ψ₂ (by omega) hab
  rw [hcv, map_smul, hardy_inner_smul_left, hardy_inner_smul_right] at havg
  have hc_half : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [hc_half, map_add, inner_add_left, inner_add_right, inner_add_right,
    h0₁, h0₂, zero_add, add_zero] at havg
  have hsym := chiral_cross_hardy_symm hN ψ₁ ψ₂ ha hab hb
  change ⟪v₁, T v₂⟫_ℂ = ⟪v₂, T v₁⟫_ℂ at hsym
  rw [← hsym] at havg
  have hhalf : (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (⟪v₁, T v₂⟫_ℂ + ⟪v₁, T v₂⟫_ℂ)) =
      (1 / 2 : ℂ) * ⟪v₁, T v₂⟫_ℂ := by ring
  rw [hhalf] at havg
  exact (mul_eq_zero.mp havg).resolve_left (by norm_num)

/-- Closed complex left-chiral Hardy subspace generated by `{v_N(ψ) : supp(ψ) ⊂ (1 / 3, 1 / 2)}`. -/
def leftChiralSubspace (N : ℕ) (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    Submodule ℂ (hardySpace a b) :=
  (Submodule.span ℂ {v : hardySpace a b |
    ∃ ψ : CentralProfile, IsLeftChiral ψ ∧ v = chiralHardyVector ψ N hN hab}).topologicalClosure

/-- Closed complex right-chiral Hardy subspace generated by `{v_N(ψ) : supp(ψ) ⊂ (1 / 2, 2 / 3)}`. -/
def rightChiralSubspace (N : ℕ) (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    Submodule ℂ (hardySpace a b) :=
  (Submodule.span ℂ {v : hardySpace a b |
    ∃ ψ : CentralProfile, IsRightChiral ψ ∧ v = chiralHardyVector ψ N hN hab}).topologicalClosure

private lemma topologicalClosure_span_isotropic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {S : Set H} (hcross : ∀ u ∈ S, ∀ w ∈ S, ⟪u, T w⟫_ℂ = 0) :
    ∀ u ∈ (Submodule.span ℂ S).topologicalClosure,
      ∀ w ∈ (Submodule.span ℂ S).topologicalClosure, ⟪u, T w⟫_ℂ = 0 := by
  have hleft : ∀ w ∈ S, ∀ u ∈ Submodule.span ℂ S, ⟪u, T w⟫_ℂ = 0 := by
    intro w hw u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact hcross x hx w hw
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hspan : ∀ u ∈ Submodule.span ℂ S, ∀ w ∈ Submodule.span ℂ S, ⟪u, T w⟫_ℂ = 0 := by
    intro u hu w hw
    induction hw using Submodule.span_induction with
    | mem y hy => exact hleft y hy u hu
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add, inner_add_right, hy₁, hy₂, add_zero]
    | smul c y _ hy => rw [map_smul, inner_smul_right, hy, mul_zero]
  have hcl_left : ∀ w ∈ Submodule.span ℂ S,
      ∀ u ∈ (Submodule.span ℂ S).topologicalClosure, ⟪u, T w⟫_ℂ = 0 := by
    intro w hw
    have hclosed : IsClosed {u : H | ⟪u, T w⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (Submodule.span ℂ S : Set H) ⊆ {u : H | ⟪u, T w⟫_ℂ = 0} :=
      fun u hu => hspan u hu w hw
    intro u hu
    have hu' : u ∈ ((Submodule.span ℂ S).topologicalClosure : Set H) := hu
    rw [Submodule.topologicalClosure_coe] at hu'
    exact closure_minimal hsub hclosed hu'
  intro u hu
  have hclosed : IsClosed {w : H | ⟪u, T w⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner T.continuous) continuous_const
  have hsub : (Submodule.span ℂ S : Set H) ⊆ {w : H | ⟪u, T w⟫_ℂ = 0} :=
    fun w hw => hcl_left w hw u hu
  intro w hw
  have hw' : w ∈ ((Submodule.span ℂ S).topologicalClosure : Set H) := hw
  rw [Submodule.topologicalClosure_coe] at hw'
  exact closure_minimal hsub hclosed hw'

/-- **`leftChiralSubspace` is a closed complex totally isotropic subspace** of
`unconditionalHardyOperator` at full Goldbach scale `N = k + 2`. -/
theorem leftChiralSubspace_isotropic {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    {u w : hardySpace a b}
    (hu : u ∈ leftChiralSubspace (k + 2) (by omega) hab)
    (hw : w ∈ leftChiralSubspace (k + 2) (by omega) hab) :
    ⟪u, unconditionalHardyOperator hN ha hab.le hb w⟫_ℂ = 0 := by
  refine topologicalClosure_span_isotropic (unconditionalHardyOperator hN ha hab.le hb) ?_ u hu w hw
  rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩
  exact unconditionalHardyOperator_leftChiral_cross_eq_zero hN h₁ h₂ ha hab hb

/-- **`rightChiralSubspace` is a closed complex totally isotropic subspace** of
`unconditionalHardyOperator` at full Goldbach scale `N = k + 2`. -/
theorem rightChiralSubspace_isotropic {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    {u w : hardySpace a b}
    (hu : u ∈ rightChiralSubspace (k + 2) (by omega) hab)
    (hw : w ∈ rightChiralSubspace (k + 2) (by omega) hab) :
    ⟪u, unconditionalHardyOperator hN ha hab.le hb w⟫_ℂ = 0 := by
  refine topologicalClosure_span_isotropic (unconditionalHardyOperator hN ha hab.le hb) ?_ u hu w hw
  rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩
  exact unconditionalHardyOperator_rightChiral_cross_eq_zero hN h₁ h₂ ha hab hb

/-- Holomorphic Hardy evaluation probe `s ↦ ((u₀ * N) : ℂ)^(-clipped s) / (1 + clipped s)^2`
belonging to `hardySpace a b` for every `N ≥ 4`, `0 < a ≤ b`, and `u₀ ∈ (1 / 3, 2 / 3)`. -/
theorem exists_point_hardy_probe {N : ℕ} (hN : 4 ≤ N) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3)) {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) :
    ∃ w : hardySpace a b,
      ((w : hardySpace a b) : ℂ → ℂ) =ᵐ[boundaryMeasure a b]
        fun s => ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b s) /
          (1 + clippedPoint a b s) ^ 2 := by
  have hNr4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hlam_ge1 : (1 : ℝ) ≤ u₀ * (N : ℝ) := by nlinarith only [hu₀.1, hNr4]
  have hlam_pos : (0 : ℝ) < u₀ * (N : ℝ) := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hlamc_ne : ((u₀ * (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  let F : ℂ → ℂ := fun s =>
    ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b s) / (1 + clippedPoint a b s) ^ 2
  have hc_clip := clippedPoint_continuous a b
  have h1_ne : ∀ s : ℂ, 1 + clippedPoint a b s ≠ 0 := fun s he => by
    have h := congrArg Complex.re he
    simp only [add_re, one_re, zero_re] at h
    linarith only [ha0, (clippedPoint_re hab s).1, h]
  have hF_cont : Continuous F := by
    apply Continuous.div
    · exact continuous_iff_continuousAt.mpr fun s =>
        ((differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).continuousAt).comp
          hc_clip.continuousAt
    · exact (continuous_const.add hc_clip).pow 2
    · exact fun s => pow_ne_zero 2 (h1_ne s)
  have hF_holo : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b} := by
    intro s hs
    have ho : IsOpen {u : ℂ | u.re ∈ Ioo a b} := isOpen_Ioo.preimage continuous_re
    have he : F =ᶠ[𝓝 s] fun u : ℂ => ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-u) / (1 + u) ^ 2 := by
      filter_upwards [ho.mem_nhds hs] with u hu
      dsimp only [F]
      rw [clippedPoint_eq (z := u) ⟨hu.1.le, hu.2.le⟩]
    have h1s : 1 + s ≠ 0 := fun h0 => by
      have h := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at h
      linarith only [ha0, hs.1, h]
    have hD : DifferentiableAt ℂ
        (fun u : ℂ => ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-u) / (1 + u) ^ 2) s :=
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
    have hpow_le1 : (u₀ * (N : ℝ)) ^ (-(clippedPoint a b (mellinLine x t)).re) ≤ 1 := by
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

/-- **Exact pointwise Hardy evaluation:** pairing `chiralHardyVector ψ N` against the point probe
at `u₀ ∈ (1 / 3, 2 / 3)` recovers `√u₀ · ψ(u₀)` with zero projection loss. -/
theorem chiralHardyVector_inner_probe {N : ℕ} (hN : 4 ≤ N) (ψ : CentralProfile)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    {w : hardySpace a b}
    (hw_ae : ((w : hardySpace a b) : ℂ → ℂ) =ᵐ[boundaryMeasure a b]
      fun s => ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b s) /
        (1 + clippedPoint a b s) ^ 2) :
    ⟪w, chiralHardyVector ψ N (by omega) hab⟫_ℂ = ((Real.sqrt u₀ * ψ u₀ : ℝ) : ℂ) := by
  have hNp : 0 < N := by omega
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num) hu₀.1
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNp
  have hlamc_ne : ((u₀ * (N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hu₀_pos hNr_pos).ne'
  let hm : Measurable (fun t => conj (chiralQuadBoundaryTest ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hNp a).measurable
  let hi := conjugateChiralQuadBoundaryTest_memLp ψ hNp a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)))
  have hproj_inner :
      ⟪chiralHardyVector ψ N hNp hab, w⟫_ℂ =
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
      ∫ t : ℝ, ((u₀ : ℂ) ^ (-mellinLine a t) *
        mellin (chiralCompanion ψ) (mellinLine a t)) := by
    rw [MeasureTheory.L2.inner_def]
    have hae_eq :
        (fun z : ℂ => ⟪(u : ℂ → ℂ) z, ((w : hardySpace a b) : ℂ → ℂ) z⟫_ℂ) =ᵐ[boundaryMeasure a b]
          fun z : ℂ => conj (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)) z) *
            (((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b z) /
              (1 + clippedPoint a b z) ^ 2) := by
      filter_upwards [hu_ae, hw_ae] with z hz1 hz2
      rw [RCLike.inner_apply, hz1, hz2, mul_comm]
    rw [integral_congr_ae hae_eq]
    have hmeas_int : Measurable (fun z : ℂ =>
        conj (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)) z) *
          (((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b z) /
            (1 + clippedPoint a b z) ^ 2)) := by
      have hc_clip := clippedPoint_continuous a b
      have h1_ne : ∀ z : ℂ, 1 + clippedPoint a b z ≠ 0 := fun z he => by
        have h := congrArg Complex.re he
        simp only [add_re, one_re, zero_re] at h
        linarith only [ha0, (clippedPoint_re hab.le z).1, h]
      have hcont_rhs : Continuous (fun z : ℂ =>
          ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b z) /
            (1 + clippedPoint a b z) ^ 2) :=
        (continuous_iff_continuousAt.mpr fun s =>
          ((differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).continuousAt).comp
            hc_clip.continuousAt).div ((continuous_const.add hc_clip).pow 2)
          (fun s => pow_ne_zero 2 (h1_ne s))
      exact (continuous_conj.measurable.comp (leftLift_measurable hm a)).mul hcont_rhs.measurable
    rw [integral_supported_left_line hab hmeas_int (fun z hz => by simp [leftLift, hz])]
    apply integral_congr_ae
    filter_upwards with t
    have hedge : (mellinLine a t).re ∈ Icc a b := by rw [mellinLine_re]; exact ⟨le_rfl, hab.le⟩
    have hleft : leftLift a (fun x => conj (chiralQuadBoundaryTest ψ N a x))
        (mellinLine a t) = conj (chiralQuadBoundaryTest ψ N a t) := by
      simp [leftLift, mellinLine]
    rw [hleft, Complex.conj_conj, clippedPoint_eq hedge]
    have h1_ne : (1 + mellinLine a t) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun he => ?_
      have h := congrArg Complex.re he
      simp only [add_re, one_re, mellinLine_re, zero_re] at h
      linarith only [ha0, h]
    unfold chiralQuadBoundaryTest chiralMellinMultiplier
    have hpow_cancel :
        (N : ℂ) ^ mellinLine a t * ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-mellinLine a t) =
          (u₀ : ℂ) ^ (-mellinLine a t) := by
      have h1 := positive_quotient_cpow_neg (u₀ * (N : ℝ)) (N : ℝ)
        (mul_pos hu₀_pos hNr_pos) hNr_pos (mellinLine a t)
      rw [Complex.ofReal_natCast, mul_div_cancel_right₀ u₀ hNr_pos.ne'] at h1
      rw [h1]
      ring
    calc
      (N : ℂ) ^ mellinLine a t * mellin (chiralCompanion ψ) (mellinLine a t) *
          (1 + mellinLine a t) ^ 2 *
          (((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-mellinLine a t) / (1 + mellinLine a t) ^ 2)
        = ((N : ℂ) ^ mellinLine a t * ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-mellinLine a t)) *
            mellin (chiralCompanion ψ) (mellinLine a t) *
            ((1 + mellinLine a t) ^ 2 / (1 + mellinLine a t) ^ 2) := by ring
      _ = (u₀ : ℂ) ^ (-mellinLine a t) *
            mellin (chiralCompanion ψ) (mellinLine a t) := by
          rw [hpow_cancel, div_self h1_ne, mul_one]
  rw [hL2] at hproj_inner
  have hinv := chiralCompanion_inversion ψ a u₀ hu₀_pos
  simp only [mellinLine] at hproj_inner
  rw [← hinv] at hproj_inner
  have hcomp_val : chiralCompanion ψ u₀ = ((Real.sqrt u₀ * ψ u₀ : ℝ) : ℂ) := by
    simp [chiralCompanion, Vstar, Complex.ofReal_mul]
  rw [hcomp_val] at hproj_inner
  rw [← inner_conj_symm w (chiralHardyVector ψ N hNp hab), hproj_inner, Complex.conj_ofReal]

/-- Center `1 / 3 + (2 r + 1) / (12 (K + 1))` of the `r`-th sub-packet in `(1 / 3, 1 / 2)`. -/
def leftChiralPacketCenter (K : ℕ) (r : Fin (K + 1)) : ℝ :=
  1 / 3 + (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ))

theorem leftChiralPacketCenter_mem_Ioo (K : ℕ) (r : Fin (K + 1)) :
    leftChiralPacketCenter K r ∈ Ioo (1 / 3 : ℝ) (1 / 2) := by
  unfold leftChiralPacketCenter
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hr0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
  have hr_lt : (r.1 : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast r.2
  constructor
  · have hpos : (0 : ℝ) < (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) := by positivity
    linarith only [hpos]
  · have hdiv : (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) < 1 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hr_lt]
    linarith only [hdiv]

/-- Smooth left-chiral bump packet `ψ_{-, K, r}` supported inside the `r`-th disjoint subinterval of
`(1 / 3, 1 / 2)`. -/
def leftChiralPacket (K : ℕ) (r : Fin (K + 1)) : CentralProfile := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hr0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
  have hr_lt : (r.1 : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast r.2
  let c := leftChiralPacketCenter K r
  let rIn : ℝ := 1 / (36 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := 1 / (18 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  refine ⟨b, b.contDiff, fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
  rw [b.support_eq]
  intro u hu
  change dist u c < rOut at hu
  rw [Real.dist_eq, abs_lt] at hu
  dsimp only [c, leftChiralPacketCenter, rOut] at hu
  have hlo : 1 / 3 < u := by
    have h1 : (0 : ℝ) < (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) -
        1 / (18 * ((K + 1 : ℕ) : ℝ)) := by
      have hrewrite :
          (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) -
            1 / (18 * ((K + 1 : ℕ) : ℝ)) =
          (6 * (r.1 : ℝ) + 1) / (36 * ((K + 1 : ℕ) : ℝ)) := by
        field_simp [hm.ne']
        ring
      rw [hrewrite]
      positivity
    linarith only [hu.1, h1]
  have hhi : u < 1 / 2 := by
    have h2 : (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) +
        1 / (18 * ((K + 1 : ℕ) : ℝ)) < 1 / 6 := by
      have hrewrite :
          (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) +
            1 / (18 * ((K + 1 : ℕ) : ℝ)) =
          (6 * (r.1 : ℝ) + 5) / (36 * ((K + 1 : ℕ) : ℝ)) := by
        field_simp [hm.ne']
        ring
      rw [hrewrite, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hr_lt]
    linarith only [hu.2, h2]
  exact ⟨hlo.le, hhi.le.trans (by norm_num)⟩

theorem isLeftChiral_leftChiralPacket (K : ℕ) (r : Fin (K + 1)) :
    IsLeftChiral (leftChiralPacket K r) := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hr0 : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
  have hr_lt : (r.1 : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast r.2
  let c := leftChiralPacketCenter K r
  let rIn : ℝ := 1 / (36 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := 1 / (18 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  change Function.support b ⊆ Ioo (1 / 3 : ℝ) (1 / 2)
  rw [b.support_eq]
  intro u hu
  change dist u c < rOut at hu
  rw [Real.dist_eq, abs_lt] at hu
  dsimp only [c, leftChiralPacketCenter, rOut] at hu
  have hlo : 1 / 3 < u := by
    have hrewrite :
        (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) -
          1 / (18 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 1) / (36 * ((K + 1 : ℕ) : ℝ)) := by
      field_simp [hm.ne']
      ring
    have h1 : (0 : ℝ) < (6 * (r.1 : ℝ) + 1) / (36 * ((K + 1 : ℕ) : ℝ)) := by positivity
    linarith only [hu.1, hrewrite, h1]
  have hhi : u < 1 / 2 := by
    have hrewrite :
        (2 * (r.1 : ℝ) + 1) / (12 * ((K + 1 : ℕ) : ℝ)) +
          1 / (18 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 5) / (36 * ((K + 1 : ℕ) : ℝ)) := by
      field_simp [hm.ne']
      ring
    have h2 : (6 * (r.1 : ℝ) + 5) / (36 * ((K + 1 : ℕ) : ℝ)) < 1 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hr_lt]
    linarith only [hu.2, hrewrite, h2]
  exact ⟨hlo, hhi⟩

private lemma leftChiralPacket_eval_self_pos (K : ℕ) (r : Fin (K + 1)) :
    0 < leftChiralPacket K r (leftChiralPacketCenter K r) := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  let c := leftChiralPacketCenter K r
  let rIn : ℝ := 1 / (36 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := 1 / (18 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  exact b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)

private lemma leftChiralPacket_eval_ne_eq_zero (K : ℕ) {r s : Fin (K + 1)} (hne : r ≠ s) :
    leftChiralPacket K r (leftChiralPacketCenter K s) = 0 := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  let cr := leftChiralPacketCenter K r
  let cs := leftChiralPacketCenter K s
  let rIn : ℝ := 1 / (36 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := 1 / (18 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  let b : ContDiffBump cr := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  change b cs = 0
  apply Function.notMem_support.mp
  rw [b.support_eq]
  intro hmem
  change dist cs cr < rOut at hmem
  rw [Real.dist_eq] at hmem
  have hdiff_eq : cs - cr = ((s.1 : ℝ) - (r.1 : ℝ)) / (6 * ((K + 1 : ℕ) : ℝ)) := by
    dsimp only [cs, cr, leftChiralPacketCenter]
    field_simp [hm.ne']
    ring
  have habs_ge1 : (1 : ℝ) ≤ |(s.1 : ℝ) - (r.1 : ℝ)| := by
    have hval_ne : r.1 ≠ s.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith only [hle])]
      linarith only [hle]
    · have hle : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith only [hle])]
      linarith only [hle]
  have hdist_ge : 1 / (6 * ((K + 1 : ℕ) : ℝ)) ≤ |cs - cr| := by
    have hden_pos : (0 : ℝ) < 6 * ((K + 1 : ℕ) : ℝ) := by positivity
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right habs_ge1 hden_pos.le
  have hrOut_lt : rOut < 1 / (6 * ((K + 1 : ℕ) : ℝ)) := by
    dsimp only [rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  linarith only [hmem, hdist_ge, hrOut_lt]

/-- **Simultaneous `ℂ`-linear independence of `2(K + 1)` bilateral chiral packet Hardy vectors**
at every fixed Goldbach modulus `N ≥ 4`. -/
theorem bilateralChiralPackets_linearIndependent {N : ℕ} (hN : 4 ≤ N) (K : ℕ)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    LinearIndependent ℂ
      (Sum.elim
        (fun r : Fin (K + 1) => chiralHardyVector (leftChiralPacket K r) N (by omega) hab)
        (fun r : Fin (K + 1) =>
          chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rcases i with s | s
  · have hcs := leftChiralPacketCenter_mem_Ioo K s
    have hcs_Ioo : leftChiralPacketCenter K s ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
      ⟨hcs.1, hcs.2.trans (by norm_num)⟩
    obtain ⟨w, hw_ae⟩ := exists_point_hardy_probe hN hcs_Ioo ha0 hab.le
    have h0 : ⟪w, ∑ j : Fin (K + 1) ⊕ Fin (K + 1),
        g j • Sum.elim
          (fun r : Fin (K + 1) => chiralHardyVector (leftChiralPacket K r) N (by omega) hab)
          (fun r : Fin (K + 1) =>
            chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab) j⟫_ℂ = 0 := by
      rw [hg, inner_zero_right]
    rw [Fintype.sum_sum_type, inner_add_right, inner_sum, inner_sum] at h0
    simp only [Sum.elim_inl, Sum.elim_inr] at h0
    have hright_zero : ∀ r : Fin (K + 1),
        ⟪w, g (Sum.inr r) •
          chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab⟫_ℂ = 0 := by
      intro r
      rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K r).reflect hcs_Ioo ha0 hab hw_ae]
      have hrefl0 : (leftChiralPacket K r).reflect (leftChiralPacketCenter K s) = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        have hgt := ((isLeftChiral_leftChiralPacket K r).reflect hmem).1
        linarith only [hcs.2, hgt]
      rw [hrefl0]
      simp
    rw [Finset.sum_eq_zero (fun r _ => hright_zero r), add_zero,
      Finset.sum_eq_single s] at h0
    · rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K s) hcs_Ioo ha0 hab hw_ae] at h0
      have hpos : 0 < Real.sqrt (leftChiralPacketCenter K s) *
          leftChiralPacket K s (leftChiralPacketCenter K s) :=
        mul_pos (Real.sqrt_pos.mpr (lt_trans (by norm_num) hcs.1))
          (leftChiralPacket_eval_self_pos K s)
      exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hpos.ne')
    · intro r _ hrs
      rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K r) hcs_Ioo ha0 hab hw_ae,
        leftChiralPacket_eval_ne_eq_zero K hrs]
      simp
    · intro hs_not
      exact absurd (Finset.mem_univ s) hs_not
  · have hcs := leftChiralPacketCenter_mem_Ioo K s
    let us : ℝ := 1 - leftChiralPacketCenter K s
    have hus : us ∈ Ioo (1 / 2 : ℝ) (2 / 3) :=
      ⟨by dsimp [us]; linarith only [hcs.2], by dsimp [us]; linarith only [hcs.1]⟩
    have hus_Ioo : us ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
      ⟨lt_trans (by norm_num) hus.1, hus.2⟩
    obtain ⟨w, hw_ae⟩ := exists_point_hardy_probe hN hus_Ioo ha0 hab.le
    have h0 : ⟪w, ∑ j : Fin (K + 1) ⊕ Fin (K + 1),
        g j • Sum.elim
          (fun r : Fin (K + 1) => chiralHardyVector (leftChiralPacket K r) N (by omega) hab)
          (fun r : Fin (K + 1) =>
            chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab) j⟫_ℂ = 0 := by
      rw [hg, inner_zero_right]
    rw [Fintype.sum_sum_type, inner_add_right, inner_sum, inner_sum] at h0
    simp only [Sum.elim_inl, Sum.elim_inr] at h0
    have hleft_zero : ∀ r : Fin (K + 1),
        ⟪w, g (Sum.inl r) •
          chiralHardyVector (leftChiralPacket K r) N (by omega) hab⟫_ℂ = 0 := by
      intro r
      rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K r) hus_Ioo ha0 hab hw_ae]
      have hl0 : leftChiralPacket K r us = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        have hlt := (isLeftChiral_leftChiralPacket K r hmem).2
        linarith only [hus.1, hlt]
      simp [hl0]
    rw [Finset.sum_eq_zero (fun r _ => hleft_zero r), zero_add,
      Finset.sum_eq_single s] at h0
    · rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K s).reflect hus_Ioo ha0 hab hw_ae] at h0
      have hrefl_self : (leftChiralPacket K s).reflect us =
          leftChiralPacket K s (leftChiralPacketCenter K s) := by
        simp [us]
      rw [hrefl_self] at h0
      have hpos : 0 < Real.sqrt us * leftChiralPacket K s (leftChiralPacketCenter K s) :=
        mul_pos (Real.sqrt_pos.mpr (lt_trans (by norm_num) hus.1))
          (leftChiralPacket_eval_self_pos K s)
      exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hpos.ne')
    · intro r _ hrs
      rw [hardy_inner_smul_right,
        chiralHardyVector_inner_probe hN (leftChiralPacket K r).reflect hus_Ioo ha0 hab hw_ae]
      have hrefl_ne : (leftChiralPacket K r).reflect us = 0 := by
        simp only [CentralProfile.reflect_apply, us, sub_sub_cancel]
        exact leftChiralPacket_eval_ne_eq_zero K hrs
      rw [hrefl_ne]
      simp
    · intro hs_not
      exact absurd (Finset.mem_univ s) hs_not

/-- **Infinite-dimensionality of `leftChiralSubspace`** at every Goldbach modulus `N ≥ 4`. -/
theorem not_finiteDimensional_leftChiralSubspace {N : ℕ} (hN : 4 ≤ N)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ¬ FiniteDimensional ℂ (leftChiralSubspace N (by omega) hab) := by
  intro hfin
  letI : FiniteDimensional ℂ (leftChiralSubspace N (by omega) hab) := hfin
  let K := Module.finrank ℂ (leftChiralSubspace N (by omega) hab)
  have hmem : ∀ r : Fin (K + 1),
      chiralHardyVector (leftChiralPacket K r) N (by omega) hab ∈
        leftChiralSubspace N (by omega) hab := fun r =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨leftChiralPacket K r, isLeftChiral_leftChiralPacket K r, rfl⟩)
  let fam : Fin (K + 1) → leftChiralSubspace N (by omega) hab :=
    fun r => ⟨chiralHardyVector (leftChiralPacket K r) N (by omega) hab, hmem r⟩
  have hli_ambient : LinearIndependent ℂ
      (fun r : Fin (K + 1) => chiralHardyVector (leftChiralPacket K r) N (by omega) hab) :=
    (bilateralChiralPackets_linearIndependent hN K ha0 hab).comp
      Sum.inl Sum.inl_injective
  have hli_sub : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff] at hli_ambient ⊢
    intro g hg
    have hg' : ∑ r : Fin (K + 1),
        g r • chiralHardyVector (leftChiralPacket K r) N (by omega) hab = 0 := by
      have hcoe := congrArg (Subtype.val : leftChiralSubspace N (by omega) hab → hardySpace a b) hg
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
        using hcoe
    exact hli_ambient g hg'
  have hle := hli_sub.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- **Infinite-dimensionality of `rightChiralSubspace`** at every Goldbach modulus `N ≥ 4`. -/
theorem not_finiteDimensional_rightChiralSubspace {N : ℕ} (hN : 4 ≤ N)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ¬ FiniteDimensional ℂ (rightChiralSubspace N (by omega) hab) := by
  intro hfin
  letI : FiniteDimensional ℂ (rightChiralSubspace N (by omega) hab) := hfin
  let K := Module.finrank ℂ (rightChiralSubspace N (by omega) hab)
  have hmem : ∀ r : Fin (K + 1),
      chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab ∈
        rightChiralSubspace N (by omega) hab := fun r =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span
        ⟨(leftChiralPacket K r).reflect, (isLeftChiral_leftChiralPacket K r).reflect, rfl⟩)
  let fam : Fin (K + 1) → rightChiralSubspace N (by omega) hab :=
    fun r => ⟨chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab, hmem r⟩
  have hli_ambient : LinearIndependent ℂ
      (fun r : Fin (K + 1) =>
        chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab) :=
    (bilateralChiralPackets_linearIndependent hN K ha0 hab).comp
      Sum.inr Sum.inr_injective
  have hli_sub : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff] at hli_ambient ⊢
    intro g hg
    have hg' : ∑ r : Fin (K + 1),
        g r • chiralHardyVector (leftChiralPacket K r).reflect N (by omega) hab = 0 := by
      have hcoe := congrArg (Subtype.val : rightChiralSubspace N (by omega) hab → hardySpace a b) hg
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
        using hcoe
    exact hli_ambient g hg'
  have hle := hli_sub.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-! ## Isotropic block-Pythagoras identity and doubled multi-mode Bessel inequality -/

section IsotropicBlockPythagoras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Finite-rank orthogonal projection `x ↦ ∑ i, ⟪e i, x⟫_ℂ • e i` onto the span of a finite family. -/
def finiteOrthoProj {ι : Type*} [Fintype ι] (e : ι → H) : H →L[ℂ] H :=
  ∑ i : ι, (innerSL ℂ (e i)).smulRight (e i)

@[simp]
theorem finiteOrthoProj_apply {ι : Type*} [Fintype ι] (e : ι → H) (x : H) :
    finiteOrthoProj e x = ∑ i : ι, ⟪e i, x⟫_ℂ • e i := by
  simp [finiteOrthoProj]

private lemma finiteOrthoProj_symmetric {ι : Type*} [Fintype ι] (e : ι → H) :
    (finiteOrthoProj e).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, finiteOrthoProj_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => by
    rw [inner_conj_symm x (e i), mul_comm]

private lemma finiteOrthoProj_comp_self {ι : Type*} [Fintype ι] {e : ι → H}
    (he : Orthonormal ℂ e) :
    finiteOrthoProj e ∘L finiteOrthoProj e = finiteOrthoProj e := by
  classical
  ext x
  have hself : ∀ i : ι, ⟪e i, e i⟫_ℂ = 1 := fun i => by
    rw [inner_self_eq_norm_sq_to_K, he.1 i]; norm_num
  simp only [ContinuousLinearMap.comp_apply, finiteOrthoProj_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hself i, mul_one]
  · intro j _ hji
    rw [he.2 (Ne.symm hji), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma norm_finiteOrthoProj_sq {ι : Type*} [Fintype ι] {e : ι → H}
    (he : Orthonormal ℂ e) (y : H) :
    ‖finiteOrthoProj e y‖ ^ 2 = ∑ i : ι, ‖⟪e i, y⟫_ℂ‖ ^ 2 := by
  have hre : (⟪finiteOrthoProj e y, finiteOrthoProj e y⟫_ℂ).re = ‖finiteOrthoProj e y‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (finiteOrthoProj e y)
  have hidem : finiteOrthoProj e (finiteOrthoProj e y) = finiteOrthoProj e y :=
    congrFun (congrArg DFunLike.coe (finiteOrthoProj_comp_self he)) y
  have hinner : ⟪finiteOrthoProj e y, finiteOrthoProj e y⟫_ℂ =
      ∑ i : ι, ((‖⟪e i, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ⟪finiteOrthoProj e y, finiteOrthoProj e y⟫_ℂ
        = ⟪finiteOrthoProj e (finiteOrthoProj e y), y⟫_ℂ :=
            (finiteOrthoProj_symmetric e _ y).symm
      _ = ⟪finiteOrthoProj e y, y⟫_ℂ := by rw [hidem]
      _ = ∑ i : ι, conj ⟪e i, y⟫_ℂ * ⟪e i, y⟫_ℂ := by
            simp only [finiteOrthoProj_apply, sum_inner, inner_smul_left]
      _ = ∑ i : ι, ((‖⟪e i, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hre, hinner, ← Complex.ofReal_sum, Complex.ofReal_re]

variable [CompleteSpace H]

private lemma finiteOrthoProj_adjoint {ι : Type*} [Fintype ι] (e : ι → H) :
    ContinuousLinearMap.adjoint (finiteOrthoProj e) = finiteOrthoProj e :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (finiteOrthoProj_symmetric e)

/-- **Exact isotropic off-diagonal block-Pythagoras identity:** for any symmetric Hilbert–Schmidt
operator `S` and finite orthonormal family `e : ι → H` with `⟪e i, S (e j)⟫_ℂ = 0` for all `i, j`,
let `Q = 1 - finiteOrthoProj e`; then
`hsNormSq S = 2 * (∑ i : ι, ‖S (e i)‖ ^ 2) + hsNormSq (Q ∘L S ∘L Q)`. -/
theorem hsNormSq_eq_two_mul_sum_add_compl_of_isotropic
    {S : H →L[ℂ] H} (hsym : S.IsSymmetric) (hS : S.IsHilbertSchmidt)
    {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e)
    (hiso : ∀ i j : ι, ⟪e i, S (e j)⟫_ℂ = 0) :
    let Q := ContinuousLinearMap.id ℂ H - finiteOrthoProj e
    ContinuousLinearMap.hsNormSq S =
      2 * (∑ i : ι, ‖S (e i)‖ ^ 2) + ContinuousLinearMap.hsNormSq (Q ∘L S ∘L Q) := by
  dsimp only
  let P := finiteOrthoProj e
  let Q := ContinuousLinearMap.id ℂ H - P
  have hS_adj : ContinuousLinearMap.adjoint S = S :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym
  have hP_adj : ContinuousLinearMap.adjoint P = P := finiteOrthoProj_adjoint e
  have hQ_adj : ContinuousLinearMap.adjoint Q = Q := by
    simp only [Q, map_sub, ContinuousLinearMap.adjoint_id, hP_adj]
  have hPQ : P ∘L Q = 0 := by
    dsimp only [Q]
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      finiteOrthoProj_comp_self he, sub_self]
  have hQP : Q ∘L P = 0 := by
    dsimp only [Q]
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      finiteOrthoProj_comp_self he, sub_self]
  have hPSP : P ∘L (S ∘L P) = 0 := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply, P,
      finiteOrthoProj_apply, map_sum, map_smul, hiso, zero_smul, smul_zero,
      Finset.sum_const_zero]
  have hPS_eq_PSQ : P ∘L S = P ∘L (S ∘L Q) := by
    have h1 : S = S ∘L P + S ∘L Q := by
      ext x; simp [Q, sub_eq_add_neg]
    have h2 : P ∘L (S ∘L P + S ∘L Q) = P ∘L (S ∘L P) + P ∘L (S ∘L Q) :=
      ContinuousLinearMap.comp_add P _ _
    exact (congrArg (P ∘L ·) h1).trans (h2.trans (by rw [hPSP, zero_add]))
  have hS_split : S = P ∘L S + Q ∘L S := by
    ext x; simp [Q]
  have hQS_split : Q ∘L S = (Q ∘L (S ∘L P)) + (Q ∘L (S ∘L Q)) := by
    ext x; simp [Q]
  have horth1 : ContinuousLinearMap.hsInner (P ∘L S) (Q ∘L S) = 0 := by
    rw [ContinuousLinearMap.hsInner]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    let x := S (ContinuousLinearMap.hsBasis ℂ H m)
    change ⟪P x, Q x⟫_ℂ = 0
    have hPx : ⟪P x, Q x⟫_ℂ = ⟪x, P (Q x)⟫_ℂ := finiteOrthoProj_symmetric e x (Q x)
    rw [hPx, ← ContinuousLinearMap.comp_apply P Q x,
      hPQ, _root_.zero_apply, inner_zero_right]
  have horth2 : ContinuousLinearMap.hsInner (Q ∘L (S ∘L P)) (Q ∘L (S ∘L Q)) = 0 := by
    have hadj1 : ContinuousLinearMap.adjoint (Q ∘L (S ∘L P)) = P ∘L (S ∘L Q) := by
      simp only [ContinuousLinearMap.adjoint_comp, hP_adj, hQ_adj, hS_adj]
      rfl
    have hadj2 : ContinuousLinearMap.adjoint (Q ∘L (S ∘L Q)) = Q ∘L (S ∘L Q) := by
      simp only [ContinuousLinearMap.adjoint_comp, hQ_adj, hS_adj]
      rfl
    rw [← ContinuousLinearMap.hsInner_adjoint_adjoint
      ((hS.comp_right Q).comp_left Q) ((hS.comp_right P).comp_left Q),
      hadj1, hadj2, ContinuousLinearMap.hsInner]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    let y := S (Q (ContinuousLinearMap.hsBasis ℂ H m))
    change ⟪Q y, P y⟫_ℂ = 0
    have hQy : ⟪Q y, P y⟫_ℂ = ⟪y, Q (P y)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left Q (P y) y, hQ_adj]
    rw [hQy, ← ContinuousLinearMap.comp_apply Q P y, hQP,
      _root_.zero_apply, inner_zero_right]
  have hQSP_norm : ContinuousLinearMap.hsNormSq (Q ∘L (S ∘L P)) =
      ContinuousLinearMap.hsNormSq (P ∘L S) := by
    rw [← ((hS.comp_right P).comp_left Q).hsNormSq_adjoint]
    have hadj1 : ContinuousLinearMap.adjoint (Q ∘L (S ∘L P)) = P ∘L (S ∘L Q) := by
      simp only [ContinuousLinearMap.adjoint_comp, hP_adj, hQ_adj, hS_adj]
      rfl
    rw [hadj1, ← hPS_eq_PSQ]
  have hPS_eval : ContinuousLinearMap.hsNormSq (P ∘L S) = ∑ i : ι, ‖S (e i)‖ ^ 2 := by
    let b := ContinuousLinearMap.hsBasis ℂ H
    change (∑' m, ‖(P ∘L S) (b m)‖ ^ 2) = _
    have hterm : ∀ m, ‖(P ∘L S) (b m)‖ ^ 2 = ∑ i : ι, ‖⟪b m, S (e i)⟫_ℂ‖ ^ 2 := by
      intro m
      change ‖P (S (b m))‖ ^ 2 = _
      rw [norm_finiteOrthoProj_sq he (S (b m))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs_m : ⟪e i, S (b m)⟫_ℂ = ⟪S (e i), b m⟫_ℂ := (hsym (e i) (b m)).symm
      rw [hs_m, norm_inner_symm]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum fun i _ => b.summable_norm_inner_sq (S (e i))]
    refine Finset.sum_congr rfl fun i _ => b.tsum_norm_inner_sq (S (e i))
  calc
    ContinuousLinearMap.hsNormSq S
      = ContinuousLinearMap.hsNormSq (P ∘L S + Q ∘L S) := by rw [← hS_split]
    _ = ContinuousLinearMap.hsNormSq (P ∘L S) + ContinuousLinearMap.hsNormSq (Q ∘L S) :=
        ContinuousLinearMap.hsNormSq_add_eq_of_hsInner_eq_zero
          (hS.comp_left P) (hS.comp_left Q) horth1
    _ = ContinuousLinearMap.hsNormSq (P ∘L S) +
          (ContinuousLinearMap.hsNormSq (Q ∘L (S ∘L P)) +
            ContinuousLinearMap.hsNormSq (Q ∘L (S ∘L Q))) := by
        rw [hQS_split, ContinuousLinearMap.hsNormSq_add_eq_of_hsInner_eq_zero
          ((hS.comp_right P).comp_left Q) ((hS.comp_right Q).comp_left Q) horth2]
    _ = 2 * (∑ i : ι, ‖S (e i)‖ ^ 2) + ContinuousLinearMap.hsNormSq (Q ∘L (S ∘L Q)) := by
        rw [hQSP_norm, hPS_eval]
        ring

/-- **Doubled isotropic Bessel inequality:** on any finite orthonormal family spanning a totally
isotropic subspace of a symmetric Hilbert–Schmidt operator `S`, `2 * ∑ i, ‖S (e i)‖ ^ 2 ≤ hsNormSq S`. -/
theorem two_mul_sum_norm_sq_apply_le_hsNormSq_of_isotropic
    {S : H →L[ℂ] H} (hsym : S.IsSymmetric) (hS : S.IsHilbertSchmidt)
    {ι : Type*} [Fintype ι] {e : ι → H} (he : Orthonormal ℂ e)
    (hiso : ∀ i j : ι, ⟪e i, S (e j)⟫_ℂ = 0) :
    2 * (∑ i : ι, ‖S (e i)‖ ^ 2) ≤ ContinuousLinearMap.hsNormSq S := by
  have hid := hsNormSq_eq_two_mul_sum_add_compl_of_isotropic hsym hS he hiso
  have hnn := ContinuousLinearMap.hsNormSq_nonneg
    ((ContinuousLinearMap.id ℂ H - finiteOrthoProj e) ∘L S ∘L
      (ContinuousLinearMap.id ℂ H - finiteOrthoProj e))
  linarith only [hid, hnn]

/-- **Doubled multi-mode cross-pairing Hilbert–Schmidt inequality:** for any finite orthonormal
totally isotropic family `e : ι → H` and any second finite orthonormal family `f : κ → H` (with no
orthogonality required between `e` and `f`), `2 * ∑ i, ∑ j, ‖⟪e i, S (f j)⟫_ℂ‖ ^ 2 ≤ hsNormSq S`. -/
theorem two_mul_sum_cross_inner_sq_le_hsNormSq_of_isotropic
    {S : H →L[ℂ] H} (hsym : S.IsSymmetric) (hS : S.IsHilbertSchmidt)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → H} {f : κ → H}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (hiso : ∀ i j : ι, ⟪e i, S (e j)⟫_ℂ = 0) :
    2 * (∑ i : ι, ∑ j : κ, ‖⟪e i, S (f j)⟫_ℂ‖ ^ 2) ≤ ContinuousLinearMap.hsNormSq S := by
  refine (mul_le_mul_of_nonneg_left ?_ zero_le_two).trans
    (two_mul_sum_norm_sq_apply_le_hsNormSq_of_isotropic hsym hS he hiso)
  refine Finset.sum_le_sum fun i _ => ?_
  have hflip : ∀ j : κ, ‖⟪e i, S (f j)⟫_ℂ‖ ^ 2 = ‖⟪f j, S (e i)⟫_ℂ‖ ^ 2 := fun j => by
    have hs : ⟪e i, S (f j)⟫_ℂ = ⟪S (e i), f j⟫_ℂ := (hsym (e i) (f j)).symm
    rw [hs, norm_inner_symm]
  simp_rw [hflip]
  exact hf.sum_inner_products_le (S (e i))

/-- Single isotropic vector bound `2 * ‖S v‖ ^ 2 ≤ ‖v‖ ^ 2 * hsNormSq S`. -/
theorem two_mul_norm_apply_sq_le_norm_sq_mul_hsNormSq_of_isotropic
    {S : H →L[ℂ] H} (hsym : S.IsSymmetric) (hS : S.IsHilbertSchmidt)
    {v : H} (hiso : ⟪v, S v⟫_ℂ = 0) :
    2 * ‖S v‖ ^ 2 ≤ ‖v‖ ^ 2 * ContinuousLinearMap.hsNormSq S := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : Unit → H := fun _ => ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have he : Orthonormal ℂ e := by
    refine ⟨fun _ => ?_, fun i j hne => absurd (Subsingleton.elim i j) hne⟩
    dsimp only [e]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have he_iso : ∀ i j : Unit, ⟪e i, S (e j)⟫_ℂ = 0 := fun _ _ => by
    dsimp only [e]
    rw [map_smul, inner_smul_left, inner_smul_right, hiso, mul_zero, mul_zero]
  have hb := two_mul_sum_norm_sq_apply_le_hsNormSq_of_isotropic hsym hS he he_iso
  simp only [Fintype.univ_punit, Finset.sum_singleton, e, map_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos), mul_pow,
    inv_pow] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)
  calc
    2 * ‖S v‖ ^ 2
      = ‖v‖ ^ 2 * (2 * ((‖v‖ ^ 2)⁻¹ * ‖S v‖ ^ 2)) := by
          field_simp [hnorm_pos.ne']
    _ ≤ ‖v‖ ^ 2 * ContinuousLinearMap.hsNormSq S := hmul

end IsotropicBlockPythagoras

/-- **Sharpened multiplicative Hilbert–Schmidt bound for split-lobe Goldbach test weights:**
combining chiral polarization `φ.mass * 𝔖(N) - correlation φ N = 2 Re ⟪v_-, T v_+⟫_ℂ` with the
doubled isotropic vector inequality `2 ‖T v_-‖² ≤ ‖v_-‖² · hsNormSq T` sharpens `(‖v_-‖² + ‖v_+‖²)² / 2`
to `2 ‖v_-‖² ‖v_+‖²`:
`|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤ 2 * ‖v_-‖ ^ 2 * ‖v_+‖ ^ 2 * hsNormSq T`. -/
theorem chiral_goldbach_error_sq_le_two_mul_norm_sq_hsNormSq {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ : CentralProfile} (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
    let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
    let T := unconditionalHardyOperator hN ha hab.le hb
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤
      2 * ‖v_minus‖ ^ 2 * ‖v_plus‖ ^ 2 * ContinuousLinearMap.hsNormSq T := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  let v_minus := chiralHardyVector ψ (k + 2) (by omega) hab
  let v_plus := chiralHardyVector ψ.reflect (k + 2) (by omega) hab
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  have hHS := unconditionalHardyOperator_hilbertSchmidt hN ha hab.le hb
  have hiso := unconditionalHardyOperator_leftChiral_isotropic hN hleft ha hab hb
  have h2 := two_mul_norm_apply_sq_le_norm_sq_mul_hsNormSq_of_isotropic hsym hHS hiso
  have hpol := chiral_goldbach_polarization hN hleft hnz ha hab hb
  have hcs : |(⟪v_minus, T v_plus⟫_ℂ).re| ≤ ‖T v_minus‖ * ‖v_plus‖ := by
    have hs : ⟪v_minus, T v_plus⟫_ℂ = ⟪T v_minus, v_plus⟫_ℂ := (hsym v_minus v_plus).symm
    calc
      |(⟪v_minus, T v_plus⟫_ℂ).re|
        ≤ ‖⟪v_minus, T v_plus⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖⟪T v_minus, v_plus⟫_ℂ‖ := congrArg norm hs
      _ ≤ ‖T v_minus‖ * ‖v_plus‖ := by
          simpa using norm_inner_le_norm (𝕜 := ℂ) (T v_minus) v_plus
  have hcs_sq : ((⟪v_minus, T v_plus⟫_ℂ).re) ^ 2 ≤ ‖T v_minus‖ ^ 2 * ‖v_plus‖ ^ 2 := by
    rw [← sq_abs ((⟪v_minus, T v_plus⟫_ℂ).re)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (by ring)
  rw [abs_sub_comm, sq_abs, hpol]
  calc
    (2 * (⟪v_minus, T v_plus⟫_ℂ).re) ^ 2
      = 4 * ((⟪v_minus, T v_plus⟫_ℂ).re) ^ 2 := by ring
    _ ≤ 4 * (‖T v_minus‖ ^ 2 * ‖v_plus‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_sq (by norm_num)
    _ = 2 * ‖v_plus‖ ^ 2 * (2 * ‖T v_minus‖ ^ 2) := by ring
    _ ≤ 2 * ‖v_plus‖ ^ 2 * (‖v_minus‖ ^ 2 * ContinuousLinearMap.hsNormSq T) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * ‖v_minus‖ ^ 2 * ‖v_plus‖ ^ 2 * ContinuousLinearMap.hsNormSq T := by ring

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.hsNormSq_unconditionalHardyOperator_eq_four_edge_integral
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_cross_hardy_symm
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_leftChiral_cross_eq_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.leftChiralSubspace_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.rightChiralSubspace_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralHardyVector_inner_probe
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.bilateralChiralPackets_linearIndependent
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.not_finiteDimensional_leftChiralSubspace
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.not_finiteDimensional_rightChiralSubspace
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.hsNormSq_eq_two_mul_sum_add_compl_of_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.two_mul_sum_cross_inner_sq_le_hsNormSq_of_isotropic
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_goldbach_error_sq_le_two_mul_norm_sq_hsNormSq
