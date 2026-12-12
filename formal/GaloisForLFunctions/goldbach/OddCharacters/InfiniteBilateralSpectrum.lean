import GaloisForLFunctions.goldbach.OddCharacters.PolylogEnergyAndIsotropicInertia

/-!
# Infinite Bilateral Spectrum, Infinite Chiral Rank, and Exact `N^(2a)` Hardy-Vector Scaling

Building on the four-edge Hilbert–Schmidt polylogarithmic bound and Witt–inertia kernel dimension
inequality (`PolylogEnergyAndIsotropicInertia`) and the pointwise Hardy evaluation probe
(`IsotropicChiralSubspaces`), this module proves two complementary unconditional structural laws
for `unconditionalHardyOperator` `T_{N, a, b}` on `hardySpace a b` (`N = k + 2 ≥ 4`,
`[a, b] ⊂ (59987 / 160000, 1 / 2)`):

1. **Exact two-sided `N^(2a)` Hardy-vector scaling and right-edge invariance**
   (`chiralHardyVector_norm_sq_ge`, `chiralHardyVector_norm_sq_le`,
   `chiral_cauchy_schwarz_majorant_ge_pow`):
   for every `ψ : CentralProfile`, `0 < a < b`, `N ≥ 4`, and `u₀ ∈ (1 / 3, 2 / 3)`,
   `u₀^(1 + 2a) ψ(u₀)² / (32 ∫ quadEdgeDecay²) * N^(2a) ≤ ‖v_N(ψ)‖² ≤ C_+(ψ, a) * N^(2a)`
   with both constants independent of `N` and of the right edge `b`. Consequently, on any fixed
   left abscissa `a > 0`, the chiral Cauchy–Schwarz product `2 ‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖` scales
   at least as `c * N^(2a)` (`c > 0`), showing that norm-only Cauchy–Schwarz bounds cannot reach
   `o(𝔖(N))` without either moving `a → 0⁺` or exploiting signed spectral cancellation.

2. **Unconditional resolution of the spectral dichotomy — infinite positive spectrum, infinite
   negative spectrum, and infinite chiral image rank**
   (`unconditionalHardyOperator_infinite_pos_spectrum`,
   `unconditionalHardyOperator_infinite_neg_spectrum`,
   `not_finiteDimensional_map_leftChiralSubspace`,
   `not_finiteDimensional_map_rightChiralSubspace`):
   subdividing the nonempty integer-free sub-lobe `(1 / 3, min(1 / 2, (⌊N / 3⌋ + 1) / N))` into
   `K + 1` disjoint bumps eliminates the discrete prime-pair correlation identically while retaining
   a strictly positive diagonal symmetric cross-pairing `2 𝔖(N) ∫ ψ_r² > 0` between
   `leftChiralSubspace N` and `rightChiralSubspace N`. This constructs `(K + 1)`-dimensional
   totally isotropic subspaces `U_K ≤ leftChiralSubspace N` with `U_K ⊓ ker T_{N, a, b} = ⊥` for
   every `K ∈ ℕ`, proving unconditionally that `T_{N, a, b}` possesses infinitely many strictly
   positive eigenvalues, infinitely many strictly negative eigenvalues, and infinite-dimensional
   image on both chiral subspaces at every `N ≥ 4`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopInfBilat : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceInfBilat (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

private lemma hardy_inner_smul_left_infBilat {a b : ℝ} (c : ℂ) (x y : hardySpace a b) :
    ⟪c • x, y⟫_ℂ = conj c * ⟪x, y⟫_ℂ :=
  inner_smul_left (x : Lp ℂ 2 (boundaryMeasure a b)) (y : Lp ℂ 2 (boundaryMeasure a b)) c

private lemma hardy_inner_smul_right_infBilat {a b : ℝ} (x : hardySpace a b) (c : ℂ)
    (y : hardySpace a b) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right (x : Lp ℂ 2 (boundaryMeasure a b)) (y : Lp ℂ 2 (boundaryMeasure a b)) c

/-! ## §1. Exact Two-Sided `N^(2a)` Scaling of `chiralHardyVector` and Fixed-Abscissa Barrier -/

private lemma integral_quadEdgeDecay_sq_pos :
    0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := by
  have hint : Integrable (fun t : ℝ => quadEdgeDecay t ^ 2) := quadEdgeDecay_sq_line_integrable
  have hsub_le :
      (∫ t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) ≤
        ∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc fun t ht => ?_
    have ht_abs : |t| = t := abs_of_nonneg ht.1
    have h1t : 1 + |t| ≤ 2 := by linarith only [ht.2, ht_abs]
    have h1t_pos : 0 < 1 + |t| := by positivity
    have hqd : (1 / 2 : ℝ) ≤ quadEdgeDecay t := by
      rw [quadEdgeDecay, Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h1t
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ quadEdgeDecay t ^ 2 := pow_le_pow_left₀ (by norm_num) hqd 2
  have hset_le :
      (∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2) ≤ ∫ t : ℝ, quadEdgeDecay t ^ 2 :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have hconst_eval : (∫ _t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by
    simp [Real.volume_Icc]
  linarith only [hsub_le, hset_le, hconst_eval]

private lemma norm_sq_hardy_eq_boundary_integral {a b : ℝ} (w : hardySpace a b) :
    ‖w‖ ^ 2 = ∫ z : ℂ, ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 ∂(boundaryMeasure a b) := by
  have hre : (⟪(w : Lp ℂ 2 (boundaryMeasure a b)),
      (w : Lp ℂ 2 (boundaryMeasure a b))⟫_ℂ).re = ‖w‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (w : Lp ℂ 2 (boundaryMeasure a b))
  rw [← hre, MeasureTheory.L2.inner_def]
  have hpt : ∀ z : ℂ,
      ⟪((w : hardySpace a b) : ℂ → ℂ) z, ((w : hardySpace a b) : ℂ → ℂ) z⟫_ℂ =
        ((‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [RCLike.inner_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt]
  rw [integral_ofReal, Complex.ofReal_re]

private lemma point_hardy_probe_norm_sq_le {N : ℕ} (hN : 4 ≤ N)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    {w : hardySpace a b}
    (hw_ae : ((w : hardySpace a b) : ℂ → ℂ) =ᵐ[boundaryMeasure a b]
      fun s => ((u₀ * (N : ℝ) : ℝ) : ℂ) ^ (-clippedPoint a b s) /
        (1 + clippedPoint a b s) ^ 2) :
    ‖w‖ ^ 2 ≤
      32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a) := by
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
  have hF_cont : Continuous F :=
    (continuous_iff_continuousAt.mpr fun s =>
      ((differentiableAt_id.neg.const_cpow (Or.inl hlamc_ne)).continuousAt).comp
        hc_clip.continuousAt).div ((continuous_const.add hc_clip).pow 2)
      (fun s => pow_ne_zero 2 (h1_ne s))
  have hmaj_scaled : ∀ s : ℂ,
      ‖F s‖ ≤ 4 * (u₀ * (N : ℝ)) ^ (-a) * quadEdgeDecay s.im := by
    intro s
    dsimp only [F]
    rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hlam_pos, Complex.neg_re]
    have ha_le_re : a ≤ (clippedPoint a b s).re := (clippedPoint_re hab s).1
    have hre_pos : 0 ≤ (clippedPoint a b s).re := ha0.le.trans ha_le_re
    have hpow_le : (u₀ * (N : ℝ)) ^ (-(clippedPoint a b s).re) ≤ (u₀ * (N : ℝ)) ^ (-a) :=
      Real.rpow_le_rpow_of_exponent_le hlam_ge1 (neg_le_neg ha_le_re)
    have hden : 1 + |s.im| ≤ 2 * ‖1 + clippedPoint a b s‖ := by
      have hr := Complex.re_le_norm (1 + clippedPoint a b s)
      have hi := Complex.abs_im_le_norm (1 + clippedPoint a b s)
      simp only [add_re, one_re, add_im, one_im, zero_add, clippedPoint_im] at hr hi
      linarith only [hr, hi, hre_pos]
    have hv : 0 < 1 + |s.im| := by positivity
    have hnorm_pos : 0 < ‖1 + clippedPoint a b s‖ := by linarith only [hden, hv]
    have hsq_den : 1 + |s.im| ≤ 4 * ‖1 + clippedPoint a b s‖ ^ 2 := by
      have h1 : 1 + |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith only [abs_nonneg s.im]
      have h2 := pow_le_pow_left₀ hv.le hden 2
      linarith only [h1, h2]
    rw [quadEdgeDecay, Real.rpow_neg_one,
      show 4 * (u₀ * (N : ℝ)) ^ (-a) * (1 + |s.im|)⁻¹ =
        (4 * (u₀ * (N : ℝ)) ^ (-a)) / (1 + |s.im|) from (div_eq_mul_inv _ _).symm,
      div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hv]
    have hmul1 : (u₀ * (N : ℝ)) ^ (-(clippedPoint a b s).re) * (1 + |s.im|) ≤
        (u₀ * (N : ℝ)) ^ (-a) * (1 + |s.im|) :=
      mul_le_mul_of_nonneg_right hpow_le hv.le
    have hmul2 : (u₀ * (N : ℝ)) ^ (-a) * (1 + |s.im|) ≤
        (u₀ * (N : ℝ)) ^ (-a) * (4 * ‖1 + clippedPoint a b s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_den (Real.rpow_nonneg hlam_pos.le _)
    linarith only [hmul1, hmul2]
  have hF_sq_meas : Measurable (fun s : ℂ => ‖F s‖ ^ 2) := hF_cont.norm.pow_const 2 |>.measurable
  have hline_int : ∀ x : ℝ, Integrable (fun t : ℝ => ‖F (mellinLine x t)‖ ^ 2) := by
    intro x
    apply (quadEdgeDecay_sq_line_integrable.const_mul
      (16 * (u₀ * (N : ℝ)) ^ (-2 * a))).mono'
      (hF_cont.comp (mellinLine_continuous x)).norm.pow_const 2 |>.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hm := pow_le_pow_left₀ (norm_nonneg _) (hmaj_scaled (mellinLine x t)) 2
    simp only [mellinLine_im] at hm
    refine hm.trans_eq ?_
    calc
      (4 * (u₀ * (N : ℝ)) ^ (-a) * quadEdgeDecay t) ^ 2
        = 16 * ((u₀ * (N : ℝ)) ^ (-a)) ^ 2 * quadEdgeDecay t ^ 2 := by ring
      _ = 16 * (u₀ * (N : ℝ)) ^ (-2 * a) * quadEdgeDecay t ^ 2 := by
          rw [← Real.rpow_natCast ((u₀ * (N : ℝ)) ^ (-a)) 2, ← Real.rpow_mul hlam_pos.le]
          ring_nf
  have hline_bound : ∀ x : ℝ,
      (∫ t : ℝ, ‖F (mellinLine x t)‖ ^ 2) ≤
        16 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a) := by
    intro x
    calc
      (∫ t : ℝ, ‖F (mellinLine x t)‖ ^ 2)
        ≤ ∫ t : ℝ, (16 * (u₀ * (N : ℝ)) ^ (-2 * a)) * quadEdgeDecay t ^ 2 := by
          refine integral_mono (hline_int x)
            (quadEdgeDecay_sq_line_integrable.const_mul _) fun t => ?_
          have hm := pow_le_pow_left₀ (norm_nonneg _) (hmaj_scaled (mellinLine x t)) 2
          simp only [mellinLine_im] at hm
          refine hm.trans_eq ?_
          calc
            (4 * (u₀ * (N : ℝ)) ^ (-a) * quadEdgeDecay t) ^ 2
              = 16 * ((u₀ * (N : ℝ)) ^ (-a)) ^ 2 * quadEdgeDecay t ^ 2 := by ring
            _ = (16 * (u₀ * (N : ℝ)) ^ (-2 * a)) * quadEdgeDecay t ^ 2 := by
                rw [← Real.rpow_natCast ((u₀ * (N : ℝ)) ^ (-a)) 2, ← Real.rpow_mul hlam_pos.le]
                ring_nf
      _ = 16 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a) := by
          rw [integral_const_mul]
          ring
  rw [norm_sq_hardy_eq_boundary_integral]
  have hae_sq :
      (fun z : ℂ => ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2) =ᵐ[boundaryMeasure a b]
        fun z : ℂ => ‖F z‖ ^ 2 := by
    filter_upwards [hw_ae] with z hz
    rw [hz]
  rw [integral_congr_ae hae_sq,
    integral_boundaryMeasure hF_sq_meas
      ((integrable_boundaryMeasure_iff hF_sq_meas a b).mpr ⟨hline_int a, hline_int b⟩)]
  linarith only [hline_bound a, hline_bound b]

/-- **Unconditional `N^(2a)` lower bound on `‖chiralHardyVector ψ N‖²`** (uniform in `N ≥ 4` and
independent of the right edge `b > a`): pairing against the holomorphic point evaluation probe at
`u₀ ∈ (1 / 3, 2 / 3)` shows that orthogonal projection onto `hardySpace a b` preserves at least a
strictly positive constant fraction of the `N^(2a)` left-edge norm whenever `ψ u₀ ≠ 0`. -/
theorem chiralHardyVector_norm_sq_ge {N : ℕ} (hN : 4 ≤ N) (ψ : CentralProfile)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    (u₀ ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (N : ℝ) ^ (2 * a) ≤
      ‖chiralHardyVector ψ N (by omega) hab‖ ^ 2 := by
  obtain ⟨w, hw_ae⟩ := exists_point_hardy_probe hN hu₀ ha0 hab.le
  have hw_norm := point_hardy_probe_norm_sq_le hN hu₀ ha0 hab.le hw_ae
  have hprobe := chiralHardyVector_inner_probe hN ψ hu₀ ha0 hab hw_ae
  let v := chiralHardyVector ψ N (by omega) hab
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num) hu₀.1
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < u₀ * (N : ℝ) := mul_pos hu₀_pos hNr_pos
  have hI_pos : 0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := integral_quadEdgeDecay_sq_pos
  have hcs : u₀ * ψ u₀ ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖⟪w, v⟫_ℂ‖ ≤ ‖w‖ * ‖v‖ := by
      simpa using norm_inner_le_norm (𝕜 := ℂ) w v
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hprobe, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hu₀_pos.le] at h2
    exact h2.trans_eq (by ring)
  have hcs2 : u₀ * ψ u₀ ^ 2 ≤
      (32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a)) * ‖v‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hw_norm (sq_nonneg _))
  have hden_pos : 0 < 32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a) := by
    positivity
  have hdiv := (div_le_iff₀ hden_pos).mpr hcs2
  refine le_trans ?_ hdiv
  apply le_of_eq
  have hrpow_inv : ((u₀ * (N : ℝ)) ^ (-2 * a))⁻¹ = u₀ ^ (2 * a) * (N : ℝ) ^ (2 * a) := by
    rw [show -2 * a = -(2 * a) by ring, Real.rpow_neg hlam_pos.le, inv_inv,
      Real.mul_rpow hu₀_pos.le hNr_pos.le]
  have hu₀_pow : u₀ ^ (1 + 2 * a) = u₀ * u₀ ^ (2 * a) := by
    rw [Real.rpow_add hu₀_pos, Real.rpow_one]
  rw [div_eq_mul_inv (u₀ * ψ u₀ ^ 2), mul_inv, hrpow_inv, hu₀_pow]
  field_simp [hI_pos.ne']

/-- **Matching `N^(2a)` upper bound on `‖chiralHardyVector ψ N‖²`** (uniform in `N ≥ 1` and
independent of the right edge `b > a`). -/
theorem chiralHardyVector_norm_sq_le {N : ℕ} (hN : 0 < N) (ψ : CentralProfile)
    {a b : ℝ} (hab : a < b) :
    ‖chiralHardyVector ψ N hN hab‖ ^ 2 ≤
      ((1 / (2 * Real.pi)) ^ 2 *
        ∫ t : ℝ, ‖mellin (chiralCompanion ψ) (mellinLine a t) * (1 + mellinLine a t) ^ 2‖ ^ 2) *
        (N : ℝ) ^ (2 * a) := by
  let hm : Measurable (fun t => conj (chiralQuadBoundaryTest ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hN a).measurable
  let hi := conjugateChiralQuadBoundaryTest_memLp ψ hN a
  let u := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)))
  let p := (hardySpace a b).orthogonalProjectionOnto u
  have hp_le : ‖p‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg p) ((hardySpace a b).norm_orthogonalProjectionOnto_apply_le u) 2
  have hu_eq : ‖u‖ ^ 2 =
      (N : ℝ) ^ (2 * a) *
        ∫ t : ℝ, ‖mellin (chiralCompanion ψ) (mellinLine a t) * (1 + mellinLine a t) ^ 2‖ ^ 2 := by
    rw [show ‖u‖ ^ 2 = ‖hi.toLp (fun t => conj (chiralQuadBoundaryTest ψ N a t))‖ ^ 2 from
        leftLift_norm_sq hab hm hi,
      HTGeometry.norm_sq_toLp_eq_integral hi]
    have hpt : ∀ t : ℝ,
        ‖conj (chiralQuadBoundaryTest ψ N a t)‖ ^ 2 =
          (N : ℝ) ^ (2 * a) *
            ‖mellin (chiralCompanion ψ) (mellinLine a t) * (1 + mellinLine a t) ^ 2‖ ^ 2 := by
      intro t
      rw [RCLike.norm_conj]
      unfold chiralQuadBoundaryTest chiralMellinMultiplier
      rw [mul_assoc, norm_mul, Complex.norm_natCast_cpow_of_pos hN, mellinLine_re, mul_pow,
        ← Real.rpow_natCast ((N : ℝ) ^ a) 2,
        ← Real.rpow_mul (Nat.cast_nonneg N),
        show a * ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring]
    simp_rw [hpt]
    rw [integral_const_mul]
  have hv_eq : ‖chiralHardyVector ψ N hN hab‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖p‖ ^ 2 := by
    change ‖(1 / (2 * Real.pi) : ℂ) • p‖ ^ 2 = _
    rw [norm_smul, mul_pow]
    have hc_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hpos : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hc_norm]
  rw [hv_eq]
  calc
    (1 / (2 * Real.pi)) ^ 2 * ‖p‖ ^ 2
      ≤ (1 / (2 * Real.pi)) ^ 2 * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hp_le (sq_nonneg _)
    _ = ((1 / (2 * Real.pi)) ^ 2 *
          ∫ t : ℝ, ‖mellin (chiralCompanion ψ) (mellinLine a t) * (1 + mellinLine a t) ^ 2‖ ^ 2) *
          (N : ℝ) ^ (2 * a) := by
        rw [hu_eq]
        ring

/-- **Fixed-abscissa chiral Cauchy–Schwarz barrier:** for any left-chiral `ψ` with `ψ u₀ ≠ 0` at
`u₀ ∈ (1 / 3, 1 / 2)`, the chiral Cauchy–Schwarz factor `2 ‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖` grows at
least as `C(ψ, u₀, a) * N^(2a)` with `C(ψ, u₀, a) > 0` independent of `N` and of `b > a`. -/
theorem chiral_cauchy_schwarz_majorant_ge_pow {N : ℕ} (hN : 4 ≤ N) (ψ : CentralProfile)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (1 / 2))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ψ u₀ ^ 2 /
        (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (N : ℝ) ^ (2 * a) ≤
      2 * ‖chiralHardyVector ψ N (by omega) hab‖ *
        ‖chiralHardyVector ψ.reflect N (by omega) hab‖ := by
  have hu₀_wide : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
    ⟨hu₀.1, hu₀.2.trans (by norm_num)⟩
  have h1u₀_wide : 1 - u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
    ⟨by linarith only [hu₀.2], by linarith only [hu₀.1]⟩
  have h1 := chiralHardyVector_norm_sq_ge hN ψ hu₀_wide ha0 hab
  have h2 := chiralHardyVector_norm_sq_ge hN ψ.reflect h1u₀_wide ha0 hab
  have hrefl_eval : ψ.reflect (1 - u₀) = ψ u₀ := by simp
  rw [hrefl_eval] at h2
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num) hu₀.1
  have h1u₀_pos : 0 < 1 - u₀ := by linarith only [hu₀.2]
  have hI_pos : 0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := integral_quadEdgeDecay_sq_pos
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let L := ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ψ u₀ ^ 2 /
      (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) * (N : ℝ) ^ (2 * a)
  let R := 2 * ‖chiralHardyVector ψ N (by omega) hab‖ *
      ‖chiralHardyVector ψ.reflect N (by omega) hab‖
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hprod : L ^ 2 ≤ R ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
    calc
      L ^ 2
        = (4 * ((u₀ ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
              (N : ℝ) ^ (2 * a)) *
            (((1 - u₀) ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
              (N : ℝ) ^ (2 * a))) := by
            dsimp only [L]
            have hpow_sq :
                ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2)) ^ 2 =
                  u₀ ^ (1 + 2 * a) * (1 - u₀) ^ (1 + 2 * a) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_pos hu₀_pos h1u₀_pos).le,
                show (1 + 2 * a) / 2 * ((2 : ℕ) : ℝ) = 1 + 2 * a by push_cast; ring,
                Real.mul_rpow hu₀_pos.le h1u₀_pos.le]
            field_simp [hI_pos.ne']
            rw [mul_pow, mul_pow, hpow_sq]
            ring
      _ ≤ 4 * ‖chiralHardyVector ψ N (by omega) hab‖ ^ 2 *
            ‖chiralHardyVector ψ.reflect N (by omega) hab‖ ^ 2 := by
            nlinarith only [hmul]
      _ = R ^ 2 := by dsimp only [R]; ring
  nlinarith only [hprod, hL_nn, hR_nn]

/-! ## §2. Integer-Free Sub-Lobe Hyperbolic Packets and Diagonal Symmetric Cross-Pairing -/

/-- Right endpoint `min(1 / 2, (⌊N / 3⌋ + 1) / N)` of the canonical integer-free open sub-lobe
inside `(1 / 3, 1 / 2)`. -/
def integerFreeTop (N : ℕ) : ℝ :=
  min (1 / 2) ((((N / 3 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))

/-- Width `integerFreeTop N - 1 / 3 > 0` of the canonical integer-free open sub-lobe. -/
def integerFreeWidth (N : ℕ) : ℝ :=
  integerFreeTop N - 1 / 3

private lemma one_third_lt_integerFreeTop {N : ℕ} (hN : 1 ≤ N) :
    (1 / 3 : ℝ) < integerFreeTop N := by
  unfold integerFreeTop
  refine lt_min (by norm_num) ?_
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_lt_div_iff₀ (by norm_num) hNr]
  have hnat : N < (N / 3 + 1) * 3 := by omega
  have hreal : (N : ℝ) < (((N / 3 + 1) * 3 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal ⊢
  linarith only [hreal]

private lemma integerFreeWidth_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < integerFreeWidth N :=
  sub_pos.mpr (one_third_lt_integerFreeTop hN)

private lemma not_eq_nat_div_of_mem_integerFreeLobe {N : ℕ} (hN : 1 ≤ N)
    {u : ℝ} (hu : u ∈ Ioo (1 / 3 : ℝ) (integerFreeTop N)) (m : ℕ) :
    u ≠ (m : ℝ) / (N : ℝ) ∧ 1 - u ≠ (m : ℝ) / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnot_direct : ∀ {v : ℝ}, v ∈ Ioo (1 / 3 : ℝ) (integerFreeTop N) →
      ∀ k : ℕ, v ≠ (k : ℝ) / (N : ℝ) := by
    intro v hv k heq
    have hlo : (1 / 3 : ℝ) < (k : ℝ) / (N : ℝ) := heq ▸ hv.1
    have hhi : (k : ℝ) / (N : ℝ) < ((((N / 3 : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      (heq ▸ hv.2).trans_le (min_le_right _ _)
    rw [div_lt_div_iff₀ (by norm_num) hNr] at hlo
    rw [div_lt_div_iff_of_pos_right hNr] at hhi
    have hlo_nat : N < 3 * k := by
      have : ((N : ℕ) : ℝ) < ((3 * k : ℕ) : ℝ) := by push_cast; linarith only [hlo]
      exact Nat.cast_lt.mp this
    have hhi_nat : k < N / 3 + 1 := Nat.cast_lt.mp hhi
    omega
  refine ⟨hnot_direct hu m, ?_⟩
  intro heq
  have hu_lt_half : u < 1 / 2 := hu.2.trans_le (min_le_left _ _)
  have hm_lt_N : m ≤ N := by
    have h1 : (m : ℝ) / (N : ℝ) < 1 := by linarith only [hu.1, heq]
    have h2 : (m : ℝ) < (N : ℝ) := (div_lt_one hNr).mp h1
    exact (Nat.cast_lt.mp h2).le
  have hu_sub : u = ((N - m : ℕ) : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hm_lt_N, sub_div, div_self hNr.ne']
    linarith only [heq]
  exact hnot_direct hu (N - m) hu_sub

private lemma correlation_splitTestWeight_eq_zero_of_integerFreeLobe {N : ℕ} (hN : 1 ≤ N)
    {ψ : CentralProfile}
    (hsub : Function.support ψ ⊆ Ioo (1 / 3 : ℝ) (integerFreeTop N))
    (hnz : ∃ x, ψ x ≠ 0) :
    let hleft : IsLeftChiral ψ := fun _ hx =>
      ⟨(hsub hx).1, (hsub hx).2.trans_le (min_le_left _ _)⟩
    correlation (splitTestWeight ψ hleft hnz) N = 0 := by
  intro hleft
  unfold correlation
  have hsum : ∑ p ∈ antidiagonal N,
      (if p.1.Coprime N then
        coefficient (splitTestWeight ψ hleft hnz) N p.1 *
          coefficient (splitTestWeight ψ hleft hnz) N p.2
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs
    · unfold coefficient
      have h1 : ψ ((p.1 : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne
        exact (not_eq_nat_div_of_mem_integerFreeLobe hN (hsub hne) p.1).1 rfl
      have h2 : ψ (1 - (p.1 : ℝ) / (N : ℝ)) = 0 := by
        by_contra hne
        exact (not_eq_nat_div_of_mem_integerFreeLobe hN (hsub hne) p.1).2 (by ring)
      simp [splitTestWeight_apply, h1, h2]
    · rfl
  rw [hsum, zero_div]

/-- Center `1 / 3 + ((2 r + 1) / (2 (K + 1))) * integerFreeWidth N` of the `r`-th disjoint packet
inside the integer-free sub-lobe `(1 / 3, integerFreeTop N)`. -/
def integerFreePacketCenter (N K : ℕ) (r : Fin (K + 1)) : ℝ :=
  1 / 3 + (2 * (r.1 : ℝ) + 1) / (2 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N

/-- Smooth bump profile `ψ_{N, K, r}` supported inside the `r`-th disjoint subinterval of
`(1 / 3, integerFreeTop N) ⊂ (1 / 3, 1 / 2)`. -/
def integerFreePacket (N K : ℕ) (hN : 1 ≤ N) (r : Fin (K + 1)) : CentralProfile := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hr_lt : (r.1 : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast r.2
  have hΔ : 0 < integerFreeWidth N := integerFreeWidth_pos hN
  let c := integerFreePacketCenter N K r
  let rIn : ℝ := integerFreeWidth N / (6 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm, hΔ]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  refine ⟨b, b.contDiff, fun _ => ⟨b.nonneg, b.le_one⟩, ?_⟩
  rw [b.support_eq]
  intro u hu
  change dist u c < rOut at hu
  rw [Real.dist_eq, abs_lt] at hu
  dsimp only [c, integerFreePacketCenter, rOut] at hu
  have hlo : 1 / 3 < u := by
    have hrew :
        (2 * (r.1 : ℝ) + 1) / (2 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N -
          integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 1) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      field_simp [hm.ne']
      ring
    have hpos : 0 < (6 * (r.1 : ℝ) + 1) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      have : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
      positivity
    linarith only [hu.1, hrew, hpos]
  have hhi : u < integerFreeTop N := by
    have hrew :
        (2 * (r.1 : ℝ) + 1) / (2 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N +
          integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 5) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      field_simp [hm.ne']
      ring
    have hfrac : (6 * (r.1 : ℝ) + 5) / (6 * ((K + 1 : ℕ) : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [hr_lt])
    have hmul := mul_lt_of_lt_one_left hΔ hfrac
    unfold integerFreeWidth at hrew hmul
    linarith only [hu.2, hrew, hmul]
  exact ⟨hlo.le, (hhi.trans_le (min_le_left _ _)).trans (by norm_num)⟩

private lemma integerFreePacket_support {N K : ℕ} (hN : 1 ≤ N) (r : Fin (K + 1)) :
    Function.support (integerFreePacket N K hN r) ⊆ Ioo (1 / 3 : ℝ) (integerFreeTop N) := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hr_lt : (r.1 : ℝ) + 1 ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast r.2
  have hΔ : 0 < integerFreeWidth N := integerFreeWidth_pos hN
  let c := integerFreePacketCenter N K r
  let rIn : ℝ := integerFreeWidth N / (6 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm, hΔ]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  change Function.support b ⊆ Ioo (1 / 3 : ℝ) (integerFreeTop N)
  rw [b.support_eq]
  intro u hu
  change dist u c < rOut at hu
  rw [Real.dist_eq, abs_lt] at hu
  dsimp only [c, integerFreePacketCenter, rOut] at hu
  have hlo : 1 / 3 < u := by
    have hrew :
        (2 * (r.1 : ℝ) + 1) / (2 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N -
          integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 1) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      field_simp [hm.ne']
      ring
    have hpos : 0 < (6 * (r.1 : ℝ) + 1) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      have : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg r.1
      positivity
    linarith only [hu.1, hrew, hpos]
  have hhi : u < integerFreeTop N := by
    have hrew :
        (2 * (r.1 : ℝ) + 1) / (2 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N +
          integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ)) =
        (6 * (r.1 : ℝ) + 5) / (6 * ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
      field_simp [hm.ne']
      ring
    have hfrac : (6 * (r.1 : ℝ) + 5) / (6 * ((K + 1 : ℕ) : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith only [hr_lt])
    have hmul := mul_lt_of_lt_one_left hΔ hfrac
    unfold integerFreeWidth at hrew hmul
    linarith only [hu.2, hrew, hmul]
  exact ⟨hlo, hhi⟩

private lemma isLeftChiral_integerFreePacket {N K : ℕ} (hN : 1 ≤ N) (r : Fin (K + 1)) :
    IsLeftChiral (integerFreePacket N K hN r) :=
  fun _ hx =>
    ⟨(integerFreePacket_support hN r hx).1,
     (integerFreePacket_support hN r hx).2.trans_le (min_le_left _ _)⟩

private lemma integerFreePacket_nonzero {N K : ℕ} (hN : 1 ≤ N) (r : Fin (K + 1)) :
    ∃ x : ℝ, integerFreePacket N K hN r x ≠ 0 := by
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hΔ : 0 < integerFreeWidth N := integerFreeWidth_pos hN
  let c := integerFreePacketCenter N K r
  let rIn : ℝ := integerFreeWidth N / (6 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm, hΔ]
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  exact ⟨c, (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne'⟩

private lemma integerFreePacket_mul_eq_zero_of_ne {N K : ℕ} (hN : 1 ≤ N)
    {r s : Fin (K + 1)} (hne : r ≠ s) (u : ℝ) :
    integerFreePacket N K hN r u * integerFreePacket N K hN s u = 0 := by
  by_contra hmul_ne
  obtain ⟨hr_ne, hs_ne⟩ := mul_ne_zero_iff.mp hmul_ne
  have hm : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
  have hΔ : 0 < integerFreeWidth N := integerFreeWidth_pos hN
  let cr := integerFreePacketCenter N K r
  let cs := integerFreePacketCenter N K s
  let rIn : ℝ := integerFreeWidth N / (6 * ((K + 1 : ℕ) : ℝ))
  let rOut : ℝ := integerFreeWidth N / (3 * ((K + 1 : ℕ) : ℝ))
  have hrIn_pos : 0 < rIn := by positivity
  have hrIn_lt : rIn < rOut := by
    dsimp only [rIn, rOut]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm, hΔ]
  let br : ContDiffBump cr := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let bs : ContDiffBump cs := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  have hur : u ∈ Function.support br := hr_ne
  have hus : u ∈ Function.support bs := hs_ne
  rw [br.support_eq, Metric.mem_ball, Real.dist_eq] at hur
  rw [bs.support_eq, Metric.mem_ball, Real.dist_eq] at hus
  have htri : |cs - cr| ≤ |cs - u| + |u - cr| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (cs - u) (u - cr)
  rw [abs_sub_comm cs u] at htri
  have hdiff_lt : |cs - cr| < 2 * rOut := by linarith only [htri, hur, hus]
  have hdiff_eq : cs - cr =
      (((s.1 : ℝ) - (r.1 : ℝ)) / ((K + 1 : ℕ) : ℝ)) * integerFreeWidth N := by
    dsimp only [cs, cr, integerFreePacketCenter]
    field_simp [hm.ne']
    ring
  have habs_ge1 : (1 : ℝ) ≤ |(s.1 : ℝ) - (r.1 : ℝ)| := by
    have hval_ne : r.1 ≠ s.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith only [hle])]; linarith only [hle]
    · have hle : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith only [hle])]; linarith only [hle]
  have hdiff_ge : integerFreeWidth N / ((K + 1 : ℕ) : ℝ) ≤ |cs - cr| := by
    rw [hdiff_eq, abs_mul, abs_div, abs_of_pos hm, abs_of_pos hΔ, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hm).mpr
      (le_mul_of_one_le_left hΔ.le habs_ge1)
  have h2rOut_lt : 2 * rOut < integerFreeWidth N / ((K + 1 : ℕ) : ℝ) := by
    dsimp only [rOut]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hm]
    nlinarith only [hm, hΔ]
  linarith only [hdiff_lt, hdiff_ge, h2rOut_lt]

private lemma chiral_cross_hardy_real {k : ℕ} (hN : 4 ≤ k + 2) (φ₁ φ₂ : CentralProfile)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ⟪chiralHardyVector φ₁ (k + 2) (by omega) hab,
      T (chiralHardyVector φ₂ (k + 2) (by omega) hab)⟫_ℂ =
    (((⟪chiralHardyVector φ₁ (k + 2) (by omega) hab,
      T (chiralHardyVector φ₂ (k + 2) (by omega) hab)⟫_ℂ).re : ℝ) : ℂ) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let v₁ := chiralHardyVector φ₁ (k + 2) (by omega) hab
  let v₂ := chiralHardyVector φ₂ (k + 2) (by omega) hab
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  have hcross := chiral_cross_hardy_symm hN φ₁ φ₂ ha hab hb
  change ⟪v₁, T v₂⟫_ℂ = ⟪v₂, T v₁⟫_ℂ at hcross
  have hconj : conj ⟪v₁, T v₂⟫_ℂ = ⟪v₁, T v₂⟫_ℂ := by
    calc
      conj ⟪v₁, T v₂⟫_ℂ = ⟪T v₂, v₁⟫_ℂ := inner_conj_symm (T v₂) v₁
      _ = ⟪v₂, T v₁⟫_ℂ := hsym v₂ v₁
      _ = ⟪v₁, T v₂⟫_ℂ := hcross.symm
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma avg_reflect_eq_reflect_avg (ψ₁ ψ₂ : CentralProfile) :
    (ψ₁.avg ψ₂).reflect = ψ₁.reflect.avg ψ₂.reflect := by
  ext x
  rfl

/-- **Exact diagonal symmetric cross-pairing of integer-free sub-lobe packets:** for any `k + 2 ≥ 4`,
`[a, b] ⊂ (59987 / 160000, 1 / 2)`, and `K ∈ ℕ`, let `v_{-, r} = v_N(ψ_{N, K, r})` and
`v_{+, r} = v_N(ψ_{N, K, r}.reflect)`. Then `A_{r, s} = Re ⟪v_{-, r}, T v_{+, s}⟫_ℂ` satisfies
`A_{r, s} + A_{s, r} = 0` for `r ≠ s` and `A_{r, r} + A_{r, r} = φ_r.mass * 𝔖(N) > 0`. -/
theorem integerFreePacket_symm_cross_pairing {k : ℕ} (hN : 4 ≤ k + 2) (K : ℕ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    (r s : Fin (K + 1)) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    let ψ_r := integerFreePacket (k + 2) K (by omega) r
    let ψ_s := integerFreePacket (k + 2) K (by omega) s
    let v_mr := chiralHardyVector ψ_r (k + 2) (by omega) hab
    let v_ms := chiralHardyVector ψ_s (k + 2) (by omega) hab
    let v_pr := chiralHardyVector ψ_r.reflect (k + 2) (by omega) hab
    let v_ps := chiralHardyVector ψ_s.reflect (k + 2) (by omega) hab
    (⟪v_mr, T v_ps⟫_ℂ).re + (⟪v_ms, T v_pr⟫_ℂ).re =
      if r = s then
        (splitTestWeight ψ_r (isLeftChiral_integerFreePacket (by omega) r)
          (integerFreePacket_nonzero (by omega) r)).mass * singularSeries (k + 2)
      else 0 := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let ψ_r := integerFreePacket (k + 2) K (by omega) r
  let ψ_s := integerFreePacket (k + 2) K (by omega) s
  have hlr := isLeftChiral_integerFreePacket (N := k + 2) (K := K) (by omega) r
  have hls := isLeftChiral_integerFreePacket (N := k + 2) (K := K) (by omega) s
  have hnz_r := integerFreePacket_nonzero (N := k + 2) (K := K) (by omega) r
  have hnz_s := integerFreePacket_nonzero (N := k + 2) (K := K) (by omega) s
  let φ_r := splitTestWeight ψ_r hlr hnz_r
  let φ_s := splitTestWeight ψ_s hls hnz_s
  let v_mr := chiralHardyVector ψ_r (k + 2) (by omega) hab
  let v_ms := chiralHardyVector ψ_s (k + 2) (by omega) hab
  let v_pr := chiralHardyVector ψ_r.reflect (k + 2) (by omega) hab
  let v_ps := chiralHardyVector ψ_s.reflect (k + 2) (by omega) hab
  have hcorr_r : correlation φ_r (k + 2) = 0 :=
    correlation_splitTestWeight_eq_zero_of_integerFreeLobe (by omega)
      (integerFreePacket_support (by omega) r) hnz_r
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl]
    have hpol := chiral_goldbach_polarization hN hlr hnz_r ha hab hb
    change φ_r.mass * singularSeries (k + 2) - correlation φ_r (k + 2) =
      2 * (⟪v_mr, T v_pr⟫_ℂ).re at hpol
    rw [hcorr_r, sub_zero] at hpol
    linarith only [hpol]
  · rw [if_neg hrs]
    have hpol1 := chiral_goldbach_polarization hN hlr hnz_r ha hab hb
    have hpol2 := chiral_goldbach_polarization hN hls hnz_s ha hab hb
    have hcorr_s : correlation φ_s (k + 2) = 0 :=
      correlation_splitTestWeight_eq_zero_of_integerFreeLobe (by omega)
        (integerFreePacket_support (by omega) s) hnz_s
    change φ_r.mass * singularSeries (k + 2) - correlation φ_r (k + 2) =
      2 * (⟪v_mr, T v_pr⟫_ℂ).re at hpol1
    change φ_s.mass * singularSeries (k + 2) - correlation φ_s (k + 2) =
      2 * (⟪v_ms, T v_ps⟫_ℂ).re at hpol2
    rw [hcorr_r, sub_zero] at hpol1
    rw [hcorr_s, sub_zero] at hpol2
    let ψ_avg := ψ_r.avg ψ_s
    have hsub_avg : Function.support ψ_avg ⊆ Ioo (1 / 3 : ℝ) (integerFreeTop (k + 2)) := by
      intro u hu
      by_cases hur : ψ_r u ≠ 0
      · exact integerFreePacket_support (by omega) r hur
      · have hur0 : ψ_r u = 0 := not_ne_iff.mp hur
        have hus : ψ_s u ≠ 0 := by
          intro hus0
          apply hu
          change (ψ_r u + ψ_s u) / 2 = 0
          rw [hur0, hus0]; norm_num
        exact integerFreePacket_support (by omega) s hus
    have hl_avg : IsLeftChiral ψ_avg := hlr.avg hls
    have hnz_avg : ∃ x, ψ_avg x ≠ 0 := by
      obtain ⟨x, hx⟩ := hnz_r
      refine ⟨x, ?_⟩
      have hpos : 0 < ψ_r x := lt_of_le_of_ne (ψ_r.values x).1 (Ne.symm hx)
      have hnn : 0 ≤ ψ_s x := (ψ_s.values x).1
      change (ψ_r x + ψ_s x) / 2 ≠ 0
      linarith only [hpos, hnn]
    let φ_avg := splitTestWeight ψ_avg hl_avg hnz_avg
    have hcorr_avg : correlation φ_avg (k + 2) = 0 :=
      correlation_splitTestWeight_eq_zero_of_integerFreeLobe (by omega) hsub_avg hnz_avg
    have hpol_avg := chiral_goldbach_polarization hN hl_avg hnz_avg ha hab hb
    change φ_avg.mass * singularSeries (k + 2) - correlation φ_avg (k + 2) =
      2 * (⟪chiralHardyVector ψ_avg (k + 2) (by omega) hab,
        T (chiralHardyVector ψ_avg.reflect (k + 2) (by omega) hab)⟫_ℂ).re at hpol_avg
    rw [hcorr_avg, sub_zero] at hpol_avg
    have hmass_avg : φ_avg.mass = (φ_r.mass + φ_s.mass) / 4 := by
      dsimp only [φ_avg, φ_r, φ_s]
      rw [splitTestWeight_mass, splitTestWeight_mass, splitTestWeight_mass]
      have hint_sq : ∀ ψ : CentralProfile, Integrable (fun u : ℝ => ψ u ^ 2) := fun ψ => by
        have hc : HasCompactSupport (fun u : ℝ => ψ u ^ 2) :=
          HasCompactSupport.intro isCompact_Icc fun u hx => by
            have h0 : ψ u = 0 := Function.notMem_support.mp fun hu => hx (ψ.supported hu)
            simp [h0]
        exact (ψ.smooth.continuous.pow 2).integrable_of_hasCompactSupport hc
      have hpt : ∀ u : ℝ, ψ_avg u ^ 2 = (1 / 4 : ℝ) * (ψ_r u ^ 2 + ψ_s u ^ 2) := by
        intro u
        have hdisj := integerFreePacket_mul_eq_zero_of_ne (N := k + 2) (K := K) (by omega) hrs u
        change ((ψ_r u + ψ_s u) / 2) ^ 2 = _
        nlinarith only [hdisj]
      simp_rw [hpt]
      rw [integral_const_mul, integral_add (hint_sq ψ_r) (hint_sq ψ_s)]
      ring
    have hv_avg_m : chiralHardyVector ψ_avg (k + 2) (by omega) hab =
        (1 / 2 : ℂ) • (v_mr + v_ms) :=
      chiralHardyVector_avg ψ_r ψ_s (by omega) hab
    have hv_avg_p : chiralHardyVector ψ_avg.reflect (k + 2) (by omega) hab =
        (1 / 2 : ℂ) • (v_pr + v_ps) := by
      rw [avg_reflect_eq_reflect_avg]
      exact chiralHardyVector_avg ψ_r.reflect ψ_s.reflect (by omega) hab
    rw [hv_avg_m, hv_avg_p, map_smul, hardy_inner_smul_left_infBilat,
      hardy_inner_smul_right_infBilat] at hpol_avg
    have hc_half : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [hc_half, map_add, inner_add_left, inner_add_right, inner_add_right] at hpol_avg
    simp only [← mul_assoc, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re] at hpol_avg
    rw [hmass_avg] at hpol_avg
    linarith only [hpol1, hpol2, hpol_avg]

/-! ## §3. Kernel-Disjoint Isotropic Subspaces, Infinite Bilateral Spectrum, and Infinite Chiral Rank -/

private lemma integerFreePacket_sum_apply_eq_zero_imp {k : ℕ} (hN : 4 ≤ k + 2) (K : ℕ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    {α : Fin (K + 1) → ℂ}
    (hT0 : unconditionalHardyOperator hN ha hab.le hb
      (∑ r : Fin (K + 1),
        α r • chiralHardyVector (integerFreePacket (k + 2) K (by omega) r)
          (k + 2) (by omega) hab) = 0) :
    ∀ r : Fin (K + 1), α r = 0 := by
  let T := unconditionalHardyOperator hN ha hab.le hb
  let ψ : Fin (K + 1) → CentralProfile := fun r => integerFreePacket (k + 2) K (by omega) r
  let v_m : Fin (K + 1) → hardySpace a b :=
    fun r => chiralHardyVector (ψ r) (k + 2) (by omega) hab
  let v_p : Fin (K + 1) → hardySpace a b :=
    fun r => chiralHardyVector (ψ r).reflect (k + 2) (by omega) hab
  let A : Fin (K + 1) → Fin (K + 1) → ℝ := fun r s => (⟪v_m r, T (v_p s)⟫_ℂ).re
  have hrow_zero : ∀ s : Fin (K + 1), ∑ r : Fin (K + 1), α r * (A r s : ℂ) = 0 := by
    intro s
    have h0 : ⟪v_p s, T (∑ r : Fin (K + 1), α r • v_m r)⟫_ℂ = 0 := by
      change ⟪v_p s, unconditionalHardyOperator hN ha hab.le hb _⟫_ℂ = 0
      rw [hT0, inner_zero_right]
    rw [map_sum, inner_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, hardy_inner_smul_right_infBilat]
    congr 1
    have hflip := chiral_cross_hardy_symm hN (ψ s).reflect (ψ r) ha hab hb
    change ⟪v_p s, T (v_m r)⟫_ℂ = ⟪v_m r, T (v_p s)⟫_ℂ at hflip
    rw [hflip]
    exact (chiral_cross_hardy_real hN (ψ r) (ψ s).reflect ha hab hb).symm
  have hquad_zero :
      ∑ r : Fin (K + 1), ‖α r‖ ^ 2 * (A r r + A r r) = 0 := by
    have h1 : (∑ s : Fin (K + 1), conj (α s) * ∑ r : Fin (K + 1), α r * (A r s : ℂ)) = 0 := by
      simp_rw [hrow_zero, mul_zero, Finset.sum_const_zero]
    have h2 : conj (∑ s : Fin (K + 1), conj (α s) * ∑ r : Fin (K + 1), α r * (A r s : ℂ)) = 0 := by
      rw [h1, map_zero]
    have hsum12 := congrArg Complex.re (congrArg₂ (· + ·) h1 h2)
    simp only [add_zero, Complex.zero_re] at hsum12
    have hlhs :
        ((∑ s : Fin (K + 1), conj (α s) * ∑ r : Fin (K + 1), α r * (A r s : ℂ)) +
          conj (∑ s : Fin (K + 1), conj (α s) * ∑ r : Fin (K + 1), α r * (A r s : ℂ))) =
        ∑ r : Fin (K + 1), ((‖α r‖ ^ 2 * (A r r + A r r) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum, map_sum, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal]
      have hswap :
          (∑ s : Fin (K + 1), ∑ r : Fin (K + 1), α s * (conj (α r) * (A r s : ℂ))) =
            ∑ s : Fin (K + 1), ∑ r : Fin (K + 1), conj (α s) * (α r * (A s r : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun r _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · have hnorm_mul : conj (α r) * α r = ((‖α r‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          conj (α r) * (α r * (A r r : ℂ)) + conj (α r) * (α r * (A r r : ℂ))
            = (conj (α r) * α r) * (((A r r + A r r : ℝ) : ℂ)) := by push_cast; ring
          _ = ((‖α r‖ ^ 2 * (A r r + A r r) : ℝ) : ℂ) := by
              rw [hnorm_mul]; push_cast; rfl
      · intro s _ hsr
        have hAsym := integerFreePacket_symm_cross_pairing hN K ha hab hb r s
        rw [if_neg (Ne.symm hsr)] at hAsym
        change A r s + A s r = 0 at hAsym
        have hAsym_c : (A r s : ℂ) + (A s r : ℂ) = 0 := by
          exact_mod_cast hAsym
        calc
          conj (α s) * (α r * (A r s : ℂ)) + conj (α s) * (α r * (A s r : ℂ))
            = conj (α s) * α r * ((A r s : ℂ) + (A s r : ℂ)) := by ring
          _ = 0 := by rw [hAsym_c, mul_zero]
      · intro hr_not
        exact absurd (Finset.mem_univ r) hr_not
    rw [hlhs, ← Complex.ofReal_sum, Complex.ofReal_re] at hsum12
    exact hsum12
  have hdiag_pos : ∀ r : Fin (K + 1), 0 < A r r + A r r := by
    intro r
    have hAr := integerFreePacket_symm_cross_pairing hN K ha hab hb r r
    rw [if_pos rfl] at hAr
    change A r r + A r r = _ at hAr
    rw [hAr]
    exact mul_pos
      (splitTestWeight (ψ r) (isLeftChiral_integerFreePacket (by omega) r)
        (integerFreePacket_nonzero (by omega) r)).mass_pos
      (singularSeries_pos (k + 2))
  intro r
  have hterm_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sq_nonneg ‖α i‖) (hdiag_pos i).le).mp hquad_zero r (Finset.mem_univ r)
  have hnorm0 : ‖α r‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hterm_zero).resolve_right (hdiag_pos r).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma integerFreePacket_right_sum_apply_eq_zero_imp {k : ℕ} (hN : 4 ≤ k + 2) (K : ℕ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    {α : Fin (K + 1) → ℂ}
    (hT0 : unconditionalHardyOperator hN ha hab.le hb
      (∑ r : Fin (K + 1),
        α r • chiralHardyVector (integerFreePacket (k + 2) K (by omega) r).reflect
          (k + 2) (by omega) hab) = 0) :
    ∀ r : Fin (K + 1), α r = 0 := by
  let T := unconditionalHardyOperator hN ha hab.le hb
  let ψ : Fin (K + 1) → CentralProfile := fun r => integerFreePacket (k + 2) K (by omega) r
  let v_m : Fin (K + 1) → hardySpace a b :=
    fun r => chiralHardyVector (ψ r) (k + 2) (by omega) hab
  let v_p : Fin (K + 1) → hardySpace a b :=
    fun r => chiralHardyVector (ψ r).reflect (k + 2) (by omega) hab
  let A : Fin (K + 1) → Fin (K + 1) → ℝ := fun r s => (⟪v_m r, T (v_p s)⟫_ℂ).re
  have hrow_zero : ∀ r : Fin (K + 1), ∑ s : Fin (K + 1), α s * (A r s : ℂ) = 0 := by
    intro r
    have h0 : ⟪v_m r, T (∑ s : Fin (K + 1), α s • v_p s)⟫_ℂ = 0 := by
      change ⟪v_m r, unconditionalHardyOperator hN ha hab.le hb _⟫_ℂ = 0
      rw [hT0, inner_zero_right]
    rw [map_sum, inner_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, hardy_inner_smul_right_infBilat]
    congr 1
    exact (chiral_cross_hardy_real hN (ψ r) (ψ s).reflect ha hab hb).symm
  have hquad_zero :
      ∑ s : Fin (K + 1), ‖α s‖ ^ 2 * (A s s + A s s) = 0 := by
    have h1 : (∑ r : Fin (K + 1), conj (α r) * ∑ s : Fin (K + 1), α s * (A r s : ℂ)) = 0 := by
      simp_rw [hrow_zero, mul_zero, Finset.sum_const_zero]
    have h2 : conj (∑ r : Fin (K + 1), conj (α r) * ∑ s : Fin (K + 1), α s * (A r s : ℂ)) = 0 := by
      rw [h1, map_zero]
    have hsum12 := congrArg Complex.re (congrArg₂ (· + ·) h1 h2)
    simp only [add_zero, Complex.zero_re] at hsum12
    have hlhs :
        ((∑ r : Fin (K + 1), conj (α r) * ∑ s : Fin (K + 1), α s * (A r s : ℂ)) +
          conj (∑ r : Fin (K + 1), conj (α r) * ∑ s : Fin (K + 1), α s * (A r s : ℂ))) =
        ∑ s : Fin (K + 1), ((‖α s‖ ^ 2 * (A s s + A s s) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum, map_sum, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_ofReal]
      have hswap :
          (∑ r : Fin (K + 1), ∑ s : Fin (K + 1), α r * (conj (α s) * (A r s : ℂ))) =
            ∑ r : Fin (K + 1), ∑ s : Fin (K + 1), conj (α r) * (α s * (A s r : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => by ring
      rw [hswap, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · have hnorm_mul : conj (α s) * α s = ((‖α s‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          conj (α s) * (α s * (A s s : ℂ)) + conj (α s) * (α s * (A s s : ℂ))
            = (conj (α s) * α s) * (((A s s + A s s : ℝ) : ℂ)) := by push_cast; ring
          _ = ((‖α s‖ ^ 2 * (A s s + A s s) : ℝ) : ℂ) := by
              rw [hnorm_mul]; push_cast; rfl
      · intro r _ hrs
        have hAsym := integerFreePacket_symm_cross_pairing hN K ha hab hb r s
        rw [if_neg hrs] at hAsym
        change A r s + A s r = 0 at hAsym
        have hAsym_c : (A r s : ℂ) + (A s r : ℂ) = 0 := by
          exact_mod_cast hAsym
        calc
          conj (α r) * (α s * (A r s : ℂ)) + conj (α r) * (α s * (A s r : ℂ))
            = conj (α r) * α s * ((A r s : ℂ) + (A s r : ℂ)) := by ring
          _ = 0 := by rw [hAsym_c, mul_zero]
      · intro hs_not
        exact absurd (Finset.mem_univ s) hs_not
    rw [hlhs, ← Complex.ofReal_sum, Complex.ofReal_re] at hsum12
    exact hsum12
  have hdiag_pos : ∀ s : Fin (K + 1), 0 < A s s + A s s := by
    intro s
    have hAs := integerFreePacket_symm_cross_pairing hN K ha hab hb s s
    rw [if_pos rfl] at hAs
    change A s s + A s s = _ at hAs
    rw [hAs]
    exact mul_pos
      (splitTestWeight (ψ s) (isLeftChiral_integerFreePacket (by omega) s)
        (integerFreePacket_nonzero (by omega) s)).mass_pos
      (singularSeries_pos (k + 2))
  intro s
  have hterm_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sq_nonneg ‖α i‖) (hdiag_pos i).le).mp hquad_zero s (Finset.mem_univ s)
  have hnorm0 : ‖α s‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hterm_zero).resolve_right (hdiag_pos s).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

private lemma exists_isotropic_subspace_disjoint_ker {k : ℕ} (hN : 4 ≤ k + 2) (K : ℕ)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ∃ U : Submodule ℂ (hardySpace a b),
      U ≤ leftChiralSubspace (k + 2) (by omega) hab ∧
      FiniteDimensional ℂ U ∧
      Module.finrank ℂ U = K + 1 ∧
      U ⊓ LinearMap.ker (T : hardySpace a b →ₗ[ℂ] hardySpace a b) = ⊥ := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let v : Fin (K + 1) → hardySpace a b := fun r =>
    chiralHardyVector (integerFreePacket (k + 2) K (by omega) r) (k + 2) (by omega) hab
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    apply integerFreePacket_sum_apply_eq_zero_imp hN K ha hab hb (α := α)
    change T (∑ r : Fin (K + 1), α r • v r) = 0
    rw [hα, map_zero]
  let U : Submodule ℂ (hardySpace a b) := Submodule.span ℂ (Set.range v)
  have hU_le : U ≤ leftChiralSubspace (k + 2) (by omega) hab := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span
        ⟨integerFreePacket (k + 2) K (by omega) r,
          isLeftChiral_integerFreePacket (by omega) r, rfl⟩)
  haveI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hU_dim : Module.finrank ℂ U = K + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdisj : U ⊓ LinearMap.ker (T : hardySpace a b →ₗ[ℂ] hardySpace a b) = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨huU, huKer⟩
    rw [Submodule.mem_bot]
    rw [Submodule.mem_span_range_iff_exists_fun] at huU
    obtain ⟨α, rfl⟩ := huU
    have hα0 := integerFreePacket_sum_apply_eq_zero_imp hN K ha hab hb (α := α) huKer
    simp [hα0]
  exact ⟨U, hU_le, inferInstance, hU_dim, hdisj⟩

/-- **Unconditional infinite negative spectrum of `unconditionalHardyOperator`:** for every
`N = k + 2 ≥ 4` and `[a, b] ⊂ (59987 / 160000, 1 / 2)`, `T_{N, a, b}` possesses infinitely many
strictly negative eigen-indices (counting multiplicity). -/
theorem unconditionalHardyOperator_infinite_neg_spectrum {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
    Set.Infinite {i : EigenIndex T | i.1.1.re < 0} := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
  intro hnot_inf
  have hfin : Set.Finite {i : EigenIndex T | i.1.1.re < 0} := Set.not_infinite.mp hnot_inf
  let F := hfin.toFinset
  obtain ⟨U, hU_le, hU_fd, hU_dim, hU_disj⟩ :=
    exists_isotropic_subspace_disjoint_ker hN F.card ha hab hb
  letI : FiniteDimensional ℂ U := hU_fd
  have hU_iso : ∀ u ∈ U, (⟪u, T u⟫_ℂ).re = 0 := fun u hu => by
    rw [leftChiralSubspace_isotropic hN ha hab hb (hU_le hu) (hU_le hu), Complex.zero_re]
  have hineq := finrank_isotropic_le_finrank_inf_ker_add_neg
    (unconditionalHardyOperator_symmetric hN ha hab.le hb) U hU_iso F
    (fun i hi => hfin.mem_toFinset.mpr hi)
  rw [hU_disj, finrank_bot] at hineq
  omega

/-- **Unconditional infinite positive spectrum of `unconditionalHardyOperator`:** for every
`N = k + 2 ≥ 4` and `[a, b] ⊂ (59987 / 160000, 1 / 2)`, `T_{N, a, b}` possesses infinitely many
strictly positive eigen-indices (counting multiplicity). -/
theorem unconditionalHardyOperator_infinite_pos_spectrum {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
    Set.Infinite {i : EigenIndex T | 0 < i.1.1.re} := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
  intro hnot_inf
  have hfin : Set.Finite {i : EigenIndex T | 0 < i.1.1.re} := Set.not_infinite.mp hnot_inf
  let F := hfin.toFinset
  obtain ⟨U, hU_le, hU_fd, hU_dim, hU_disj⟩ :=
    exists_isotropic_subspace_disjoint_ker hN F.card ha hab hb
  letI : FiniteDimensional ℂ U := hU_fd
  have hU_iso : ∀ u ∈ U, (⟪u, T u⟫_ℂ).re = 0 := fun u hu => by
    rw [leftChiralSubspace_isotropic hN ha hab hb (hU_le hu) (hU_le hu), Complex.zero_re]
  have hineq := finrank_isotropic_le_finrank_inf_ker_add_pos
    (unconditionalHardyOperator_symmetric hN ha hab.le hb) U hU_iso F
    (fun i hi => hfin.mem_toFinset.mpr hi)
  rw [hU_disj, finrank_bot] at hineq
  omega

/-- **Unconditional non-vanishing of `unconditionalHardyOperator`** at every `N = k + 2 ≥ 4`. -/
theorem unconditionalHardyOperator_ne_zero {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    unconditionalHardyOperator hN ha hab.le hb ≠ 0 := by
  intro h0
  let T := unconditionalHardyOperator hN ha hab.le hb
  letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
  obtain ⟨i, _⟩ := (unconditionalHardyOperator_infinite_pos_spectrum hN ha hab hb).nonempty
  have hempty : IsEmpty (EigenIndex T) := by
    have : T = 0 := h0
    exact ⟨fun j => by
      have hv := apply_eigenVec T j
      have hnorm : ‖eigenVec T j‖ = 1 := (eigenVec_orthonormal T).1 j
      rw [this, ContinuousLinearMap.zero_apply] at hv
      have hne : j.1.1 ≠ 0 := j.1.2
      have he0 : eigenVec T j = 0 := (smul_eq_zero.mp hv.symm).resolve_left hne
      rw [he0, norm_zero] at hnorm
      norm_num at hnorm⟩
  exact hempty.false i

/-- **Unconditional infinite image rank of `unconditionalHardyOperator` on `leftChiralSubspace`:**
at every `N = k + 2 ≥ 4`, the image `T_{N, a, b}(leftChiralSubspace N)` is infinite-dimensional. -/
theorem not_finiteDimensional_map_leftChiralSubspace {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ¬ FiniteDimensional ℂ
      ↥(Submodule.map (T : hardySpace a b →ₗ[ℂ] hardySpace a b)
        (leftChiralSubspace (k + 2) (by omega) hab)) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let ImSub := Submodule.map (T : hardySpace a b →ₗ[ℂ] hardySpace a b)
    (leftChiralSubspace (k + 2) (by omega) hab)
  intro hfd
  letI : FiniteDimensional ℂ ↥ImSub := hfd
  let K := Module.finrank ℂ ↥ImSub
  have hmem : ∀ r : Fin (K + 1),
      T (chiralHardyVector (integerFreePacket (k + 2) K (by omega) r) (k + 2) (by omega) hab) ∈
        ImSub := fun r =>
    Submodule.mem_map_of_mem
      (Submodule.le_topologicalClosure _
        (Submodule.subset_span
          ⟨integerFreePacket (k + 2) K (by omega) r,
            isLeftChiral_integerFreePacket (by omega) r, rfl⟩))
  let fam : Fin (K + 1) → ↥ImSub := fun r =>
    ⟨T (chiralHardyVector (integerFreePacket (k + 2) K (by omega) r) (k + 2) (by omega) hab),
     hmem r⟩
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hcoe := congrArg (Subtype.val : ↥ImSub → hardySpace a b) hα
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero, fam] at hcoe
    simp_rw [← map_smul] at hcoe
    rw [← map_sum] at hcoe
    exact integerFreePacket_sum_apply_eq_zero_imp hN K ha hab hb hcoe
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

/-- **Unconditional infinite image rank of `unconditionalHardyOperator` on `rightChiralSubspace`:**
at every `N = k + 2 ≥ 4`, the image `T_{N, a, b}(rightChiralSubspace N)` is infinite-dimensional. -/
theorem not_finiteDimensional_map_rightChiralSubspace {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ¬ FiniteDimensional ℂ
      ↥(Submodule.map (T : hardySpace a b →ₗ[ℂ] hardySpace a b)
        (rightChiralSubspace (k + 2) (by omega) hab)) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let ImSub := Submodule.map (T : hardySpace a b →ₗ[ℂ] hardySpace a b)
    (rightChiralSubspace (k + 2) (by omega) hab)
  intro hfd
  letI : FiniteDimensional ℂ ↥ImSub := hfd
  let K := Module.finrank ℂ ↥ImSub
  have hmem : ∀ r : Fin (K + 1),
      T (chiralHardyVector (integerFreePacket (k + 2) K (by omega) r).reflect
        (k + 2) (by omega) hab) ∈ ImSub := fun r =>
    Submodule.mem_map_of_mem
      (Submodule.le_topologicalClosure _
        (Submodule.subset_span
          ⟨(integerFreePacket (k + 2) K (by omega) r).reflect,
            (isLeftChiral_integerFreePacket (by omega) r).reflect, rfl⟩))
  let fam : Fin (K + 1) → ↥ImSub := fun r =>
    ⟨T (chiralHardyVector (integerFreePacket (k + 2) K (by omega) r).reflect
        (k + 2) (by omega) hab),
     hmem r⟩
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hcoe := congrArg (Subtype.val : ↥ImSub → hardySpace a b) hα
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero, fam] at hcoe
    simp_rw [← map_smul] at hcoe
    rw [← map_sum] at hcoe
    exact integerFreePacket_right_sum_apply_eq_zero_imp hN K ha hab hb hcoe
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralHardyVector_norm_sq_ge
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralHardyVector_norm_sq_le
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_cauchy_schwarz_majorant_ge_pow
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.integerFreePacket_symm_cross_pairing
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_infinite_neg_spectrum
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_infinite_pos_spectrum
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_ne_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.not_finiteDimensional_map_leftChiralSubspace
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.not_finiteDimensional_map_rightChiralSubspace
