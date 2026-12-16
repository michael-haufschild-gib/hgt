import GaloisForLFunctions.goldbach.OddCharacters.IsotropicChiralSubspaces
import GaloisForLFunctions.goldbach.OddCharacters.AdaptiveChiralCombAndSturmLiouvilleCoercivity

/-!
# Universal Profile-Uniform `N^(2a)` Chiral Cauchy–Schwarz Barrier and Logarithmic-Harmonic `1 / N`-Grid Sampling Coercivity

This module closes two complementary adaptive-profile problems in `Route ODD`:

1. **Universal profile-independent `N^(2a)` mass-normalized chiral Cauchy–Schwarz lower bound
   (`adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow`):**
   Integrating the holomorphic point-evaluation Hardy probe inequality across `u₀ ∈ [1 / 3, 1 / 2]`
   using the sharp concave floor `u₀ (1 - u₀) ≥ 2 / 9` and `∫_{1/3}^{1/2} ψ(u₀)² du₀ = (1 / 2) φ.mass`
   eliminates all point and derivative dependence on `ψ`:
   for **every** `N ≥ 4`, **every** `0 < a < b`, and **every** nonzero left-chiral profile
   `ψ : CentralProfile` (`φ = splitTestWeight ψ`),
   `((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * φ.mass * N^(2a) ≤ 2 ‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖`.
   Thus no `N`-adaptive shrinking packet, multiscale oscillation, or Sobolev minimizer can ever
   make the mass-normalized chiral Cauchy–Schwarz factor grow slower than `Θ_a(N^(2a))`.

2. **Logarithmic-harmonic Sturm–Liouville kernel decomposition and discrete `1 / N`-grid sampling
   coercivity (`leftChiral_integral_sq_le_grid_samples_add_eulerSq`,
   `grid_sample_l2_lower_bound_of_eulerSq_budget`,
   `exists_central_grid_sample_ge_of_eulerSq_budget`):**
   On each clamped grid cell `[p_k, p_{k+1}] ⊆ [1 / 3, 1 / 2]` (`p_k = max(1/3, min(1/2, k/N))`),
   decomposing `h(u) = u^(-1/2) ψ(u)` into its logarithmic-harmonic interpolant
   `h_log(u) = h(p_k) + ((log u - log p_k) / (log p_{k+1} - log p_k)) (h(p_{k+1}) - h(p_k))`
   (which satisfies `(u h_log'(u))' ≡ 0`) plus a zero-boundary remainder `r = h - h_log` yields the
   unconditional discrete-to-continuous coercivity inequality
   `∫_{1/3}^{1/2} ψ(u)² du ≤ (6 / N) ∑_{k < N} ψ(k / N)² + (729 / (4 N⁴)) ∫_{1/3}^{1/2} (realEulerSqCompanion ψ u)² du`
   for **every** `N ≥ 1` and **every** left-chiral `ψ : CentralProfile`. Under any Euler–Sobolev
   budget `∫ (realEulerSqCompanion ψ)² ≤ (2 / 729) N⁴ ∫ ψ²`, this forces
   `(1 / 24) φ.mass ≤ (1 / N) ∑_{k < N} ψ(k / N)²` and produces an explicit central grid point
   `k ∈ (N / 3, N / 2)` with `ψ(k / N)² ≥ (1 / 24) φ.mass > 0`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace Topology ContDiff Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopUnivCS : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceUnivCS (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-! ## §1. Universal Profile-Independent `N^(2a)` Chiral Cauchy–Schwarz Lower Bound -/

private lemma integral_quadEdgeDecay_sq_pos_aux :
    0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := by
  have hint : Integrable (fun t : ℝ => quadEdgeDecay t ^ 2) := quadEdgeDecay_sq_line_integrable
  have hsub_le :
      (∫ _t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) ≤
        ∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc fun t ht => ?_
    have ht_abs : |t| = t := abs_of_nonneg ht.1
    have h1t : 1 + |t| ≤ 2 := by linarith only [ht.2, ht_abs]
    have hqd : (1 / 2 : ℝ) ≤ quadEdgeDecay t := by
      rw [quadEdgeDecay, Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h1t
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ quadEdgeDecay t ^ 2 := pow_le_pow_left₀ (by norm_num) hqd 2
  have hset_le :
      (∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2) ≤ ∫ t : ℝ, quadEdgeDecay t ^ 2 :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have hconst_eval : (∫ _t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by simp
  linarith only [hsub_le, hset_le, hconst_eval]

private lemma norm_sq_hardy_eq_boundary_integral_aux {a b : ℝ} (w : hardySpace a b) :
    ‖w‖ ^ 2 = ∫ z : ℂ, ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 ∂(boundaryMeasure a b) := by
  have hre : (⟪(w : Lp ℂ 2 (boundaryMeasure a b)),
      (w : Lp ℂ 2 (boundaryMeasure a b))⟫_ℂ).re = ‖w‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (w : Lp ℂ 2 (boundaryMeasure a b))
  rw [← hre, MeasureTheory.L2.inner_def]
  have hpt : ∀ z : ℂ,
      ⟪((w : hardySpace a b) : ℂ → ℂ) z, ((w : hardySpace a b) : ℂ → ℂ) z⟫_ℂ =
        ((‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [RCLike.inner_apply, mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hpt]
  have hint :
      (∫ z : ℂ, ((‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 : ℝ) : ℂ) ∂(boundaryMeasure a b)) =
        ((∫ z : ℂ, ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2 ∂(boundaryMeasure a b) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint, Complex.ofReal_re]

private lemma point_hardy_probe_norm_sq_le_aux {N : ℕ} (hN : 4 ≤ N)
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
  have hF_sq_meas : Measurable (fun s : ℂ => ‖F s‖ ^ 2) := (hF_cont.norm.pow 2).measurable
  have hline_int : ∀ x : ℝ, Integrable (fun t : ℝ => ‖F (mellinLine x t)‖ ^ 2) := by
    intro x
    apply (quadEdgeDecay_sq_line_integrable.const_mul
      (16 * (u₀ * (N : ℝ)) ^ (-2 * a))).mono'
      ((hF_cont.comp (mellinLine_continuous x)).norm.pow 2).aestronglyMeasurable
    filter_upwards with t
    change ‖‖F (mellinLine x t)‖ ^ 2‖ ≤ _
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
          rw [integral_const_mul]; ring
  rw [norm_sq_hardy_eq_boundary_integral_aux]
  have hae_sq :
      (fun z : ℂ => ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2) =ᵐ[boundaryMeasure a b]
        fun z : ℂ => ‖F z‖ ^ 2 := by
    filter_upwards [hw_ae] with z hz; rw [hz]
  rw [integral_congr_ae hae_sq,
    integral_boundaryMeasure hF_sq_meas
      ((integrable_boundaryMeasure_iff hF_sq_meas a b).mpr ⟨hline_int a, hline_int b⟩)]
  linarith only [hline_bound a, hline_bound b]

private lemma chiralHardyVector_norm_sq_ge_point {N : ℕ} (hN : 4 ≤ N) (ψ : CentralProfile)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    (u₀ ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (N : ℝ) ^ (2 * a) ≤
      ‖chiralHardyVector ψ N (by omega) hab‖ ^ 2 := by
  obtain ⟨w, hw_ae⟩ := exists_point_hardy_probe hN hu₀ ha0 hab.le
  have hw_norm := point_hardy_probe_norm_sq_le_aux hN hu₀ ha0 hab.le hw_ae
  have hprobe := chiralHardyVector_inner_probe hN ψ hu₀ ha0 hab hw_ae
  let v := chiralHardyVector ψ N (by omega) hab
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num) hu₀.1
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < u₀ * (N : ℝ) := mul_pos hu₀_pos hNr_pos
  have hI_pos : 0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := integral_quadEdgeDecay_sq_pos_aux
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
  have hdiv :
      (u₀ * ψ u₀ ^ 2) / (32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a)) ≤
        ‖v‖ ^ 2 := by
    rw [div_le_iff₀ hden_pos, mul_comm (‖v‖ ^ 2)]
    exact hcs2
  refine le_trans ?_ hdiv
  apply le_of_eq
  have hrpow_inv : ((u₀ * (N : ℝ)) ^ (-2 * a))⁻¹ = u₀ ^ (2 * a) * (N : ℝ) ^ (2 * a) := by
    rw [show -2 * a = -(2 * a) by ring, Real.rpow_neg hlam_pos.le, inv_inv,
      Real.mul_rpow hu₀_pos.le hNr_pos.le]
  have hu₀_pow : u₀ ^ (1 + 2 * a) = u₀ * u₀ ^ (2 * a) := by
    rw [Real.rpow_add hu₀_pos, Real.rpow_one]
  rw [div_eq_mul_inv (u₀ * ψ u₀ ^ 2), mul_inv, hrpow_inv, hu₀_pow]
  field_simp [hI_pos.ne']

/-- Exact relation `∫_{1/3}^{1/2} ψ(u)² du = (1 / 2) * (splitTestWeight ψ hleft hnz).mass` for
every nonzero left-chiral profile `ψ`. -/
theorem leftChiral_intervalIntegral_sq_eq_half_mass
    (ψ : CentralProfile) (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0) :
    (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2) =
      (1 / 2 : ℝ) * (splitTestWeight ψ hleft hnz).mass := by
  rw [splitTestWeight_mass ψ hleft hnz]
  have hset_eq : (∫ u : ℝ, ψ u ^ 2) = ∫ u in Ioc (1 / 3 : ℝ) (1 / 2), ψ u ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    have h0 : ψ u = 0 := Function.notMem_support.mp fun h => hu ⟨(hleft h).1, (hleft h).2.le⟩
    simp [h0]
  rw [hset_eq, ← intervalIntegral.integral_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)]
  ring

/-- **Universal profile-uniform `N^(2a)` mass-normalized chiral Cauchy–Schwarz barrier:**
for every `N ≥ 4`, every `0 < a < b`, and every nonzero left-chiral profile `ψ : CentralProfile`
(`φ = splitTestWeight ψ`),
`((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * φ.mass * N^(2a) ≤ 2 ‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖`,
with a positive constant completely independent of `ψ`, its support width, or its derivatives. -/
theorem adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow
    {N : ℕ} (hN : 4 ≤ N) (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2)) /
        (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (splitTestWeight ψ hleft hnz).mass * (N : ℝ) ^ (2 * a) ≤
      2 * ‖chiralHardyVector ψ N (by omega) hab‖ *
        ‖chiralHardyVector ψ.reflect N (by omega) hab‖ := by
  let IQ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  have hIQ_pos : 0 < IQ := integral_quadEdgeDecay_sq_pos_aux
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let C_a : ℝ := ((2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) / (16 * IQ)) * (N : ℝ) ^ (2 * a)
  let R : ℝ :=
    2 * ‖chiralHardyVector ψ N (by omega) hab‖ *
      ‖chiralHardyVector ψ.reflect N (by omega) hab‖
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  -- Pointwise lower bound across the entire closed interval `[1 / 3, 1 / 2]`.
  have hpt : ∀ u₀ ∈ Icc (1 / 3 : ℝ) (1 / 2), C_a * ψ u₀ ^ 2 ≤ R := by
    intro u₀ hu₀
    rcases eq_or_lt_of_le hu₀.1 with rfl | hgt
    · have h0 : ψ (1 / 3 : ℝ) = 0 :=
        Function.notMem_support.mp fun hs => (hleft hs).1.ne rfl
      rw [h0]; simpa using hR_nn
    · rcases eq_or_lt_of_le hu₀.2 with rfl | hlt
      · have h0 : ψ (1 / 2 : ℝ) = 0 :=
          Function.notMem_support.mp fun hs => (hleft hs).2.ne rfl
        rw [h0]; simpa using hR_nn
      · have hu_wide : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) := ⟨hgt, hlt.trans (by norm_num)⟩
        have h1u_wide : 1 - u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
          ⟨by linarith only [hlt], by linarith only [hgt]⟩
        have h1 := chiralHardyVector_norm_sq_ge_point hN ψ hu_wide ha0 hab
        have h2 := chiralHardyVector_norm_sq_ge_point hN ψ.reflect h1u_wide ha0 hab
        have hrefl : ψ.reflect (1 - u₀) = ψ u₀ := by simp
        rw [hrefl] at h2
        have hu_pos : 0 < u₀ := lt_trans (by norm_num) hgt
        have h1u_pos : 0 < 1 - u₀ := by linarith only [hlt]
        have hprod_ge : (2 / 9 : ℝ) ≤ u₀ * (1 - u₀) := by
          nlinarith only [hgt, hlt]
        have hrpow_ge :
            (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) ≤ (u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) :=
          Real.rpow_le_rpow (by norm_num) hprod_ge (by positivity)
        let L_u : ℝ :=
          ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ψ u₀ ^ 2 / (16 * IQ)) * (N : ℝ) ^ (2 * a)
        have hCa_le_Lu : C_a * ψ u₀ ^ 2 ≤ L_u := by
          dsimp only [C_a, L_u]
          have h16_pos : 0 < 16 * IQ := by positivity
          have hcoef :
              (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) * ψ u₀ ^ 2 / (16 * IQ) ≤
                (u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ψ u₀ ^ 2 / (16 * IQ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrpow_ge (sq_nonneg _)) h16_pos.le
          have hm := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hNr_pos.le (2 * a))
          refine le_trans (le_of_eq ?_) hm
          ring
        have hLu_sq : L_u ^ 2 ≤ R ^ 2 := by
          have hm := mul_le_mul h1 h2
            (by positivity : 0 ≤ ((1 - u₀) ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * IQ)) *
              (N : ℝ) ^ (2 * a))
            (sq_nonneg _)
          have hrpow_prod :
              ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2)) ^ 2 =
                u₀ ^ (1 + 2 * a) * (1 - u₀) ^ (1 + 2 * a) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_pos hu_pos h1u_pos).le,
              show (1 + 2 * a) / 2 * ((2 : ℕ) : ℝ) = 1 + 2 * a by push_cast; ring,
              Real.mul_rpow hu_pos.le h1u_pos.le]
          have hL_eq :
              L_u ^ 2 = 4 *
                (((u₀ ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a)) *
                  (((1 - u₀) ^ (1 + 2 * a) * ψ u₀ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a))) := by
            dsimp only [L_u]
            field_simp [hIQ_pos.ne']
            rw [hrpow_prod]
            ring
          have hR_eq :
              R ^ 2 = 4 *
                (‖chiralHardyVector ψ N (by omega) hab‖ ^ 2 *
                  ‖chiralHardyVector ψ.reflect N (by omega) hab‖ ^ 2) := by
            dsimp only [R]; ring
          rw [hL_eq, hR_eq]
          exact mul_le_mul_of_nonneg_left hm (by norm_num)
        have hLu_nn : 0 ≤ L_u := by dsimp only [L_u]; positivity
        have hLu_le_R : L_u ≤ R := by
          nlinarith only [hLu_sq, hLu_nn, hR_nn, mul_nonneg hLu_nn hR_nn]
        exact hCa_le_Lu.trans hLu_le_R
  -- Integrate `hpt` across `[1 / 3, 1 / 2]` and substitute `∫ ψ² = (1 / 2) φ.mass`.
  have hint_lhs : IntervalIntegrable (fun u => C_a * ψ u ^ 2) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
    ((ψ.smooth.continuous.pow 2).const_mul C_a).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun _u => R) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
    intervalIntegrable_const
  have hint_le :=
    intervalIntegral.integral_mono_on (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul,
    leftChiral_intervalIntegral_sq_eq_half_mass ψ hleft hnz,
    intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul6 := mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 6)
  refine le_trans (le_of_eq ?_) (hmul6.trans_eq (by dsimp only [R]; ring))
  dsimp only [C_a, IQ]
  ring

/-! ## §2. Logarithmic-Harmonic Sturm–Liouville Kernel Decomposition and `1 / N`-Grid Coercivity -/

private lemma intervalIntegral_sq_le_mul_sq_aux {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ u in a..b, f u * g u) ^ 2 ≤
      (∫ u in a..b, f u ^ 2) * (∫ u in a..b, g u ^ 2) := by
  let A : ℝ := ∫ u in a..b, f u ^ 2
  let B : ℝ := ∫ u in a..b, g u ^ 2
  let C : ℝ := ∫ u in a..b, f u * g u
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg (f u)
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg (g u)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ u in a..b, (f u - t * g u) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
    have hpt : ∀ u : ℝ, (f u - t * g u) ^ 2 =
        (f u ^ 2 - 2 * t * (f u * g u)) + t ^ 2 * g u ^ 2 := fun _ => by ring
    simp_rw [hpt] at hnn
    have hiA : IntervalIntegrable (fun u => f u ^ 2) volume a b :=
      (hf.pow 2).intervalIntegrable_of_Icc hab
    have hiB : IntervalIntegrable (fun u => g u ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    have hiC : IntervalIntegrable (fun u => f u * g u) volume a b :=
      (hf.mul hg).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add (hiA.sub (hiC.const_mul (2 * t))) (hiB.const_mul (t ^ 2)),
      intervalIntegral.integral_sub hiA (hiC.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hC0 : C = 0 := by
      by_contra hC_ne
      have hq := hquad ((A + 1) / (2 * C))
      rw [← hB0, mul_zero, add_zero] at hq
      have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC_ne]
      linarith only [hq, hsimp]
    change C ^ 2 ≤ A * B
    rw [hC0, ← hB0]; norm_num
  · have hq := mul_nonneg (hquad (C / B)) hB_pos.le
    have halg : (A - 2 * (C / B) * C + (C / B) ^ 2 * B) * B = A * B - C ^ 2 := by
      field_simp [hB_pos.ne']; ring
    linarith only [hq, halg]

/-- **Logarithmic-harmonic Sturm–Liouville discrete `1 / N`-grid sampling inequality:**
for every `N ≥ 1` and every left-chiral profile `ψ : CentralProfile` (`IsLeftChiral ψ`),
`∫_{1/3}^{1/2} ψ(u)² du ≤ (6 / N) ∑_{k < N} ψ(k / N)² + (729 / (4 N⁴)) ∫_{1/3}^{1/2} (realEulerSqCompanion ψ u)² du`. -/
theorem leftChiral_integral_sq_le_grid_samples_add_eulerSq
    {N : ℕ} (hN : 1 ≤ N) (ψ : CentralProfile) (hleft : IsLeftChiral ψ) :
    (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2) ≤
      (6 / (N : ℝ)) * (∑ k ∈ range N, ψ ((k : ℝ) / (N : ℝ)) ^ 2) +
        (729 / (4 * (N : ℝ) ^ 4)) *
          (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ → ℝ := fun w => w ^ (-(1 / 2 : ℝ)) * ψ w
  let SL : ℝ → ℝ := fun v => deriv (fun w : ℝ => w * deriv h w) v
  have hh_on : ContDiffOn ℝ ∞ h (Ioi (0 : ℝ)) := fun w hw =>
    ((ContDiffAt.rpow_const_of_ne contDiffAt_id (Set.mem_Ioi.mp hw).ne').mul
      ψ.smooth.contDiffAt).contDiffWithinAt
  have hdh_on : ContDiffOn ℝ ∞ (deriv h) (Ioi (0 : ℝ)) :=
    hh_on.deriv_of_isOpen isOpen_Ioi (by simp)
  have hwdh_on : ContDiffOn ℝ ∞ (fun w : ℝ => w * deriv h w) (Ioi (0 : ℝ)) :=
    contDiffOn_id.mul hdh_on
  have hSL_on : ContDiffOn ℝ ∞ SL (Ioi (0 : ℝ)) :=
    hwdh_on.deriv_of_isOpen isOpen_Ioi (by simp)
  have hIcc_sub : Icc (1 / 3 : ℝ) (1 / 2) ⊆ Ioi (0 : ℝ) :=
    fun u hu => lt_of_lt_of_le (by norm_num) hu.1
  have hh_cont : ContinuousOn h (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hh_on.continuousOn.mono hIcc_sub
  have hdh_cont : ContinuousOn (deriv h) (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hdh_on.continuousOn.mono hIcc_sub
  have hSL_cont : ContinuousOn SL (Icc (1 / 3 : ℝ) (1 / 2)) :=
    hSL_on.continuousOn.mono hIcc_sub
  have hE2_cont : ContinuousOn (realEulerSqCompanion ψ) (Icc (1 / 3 : ℝ) (1 / 2)) :=
    (continuousOn_pow 2).mul hSL_cont
  -- Clamped grid partition `p k = max (1 / 3) (min (1 / 2) (k / N))` of `[1 / 3, 1 / 2]`.
  let p (k : ℕ) : ℝ := max (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
  have hp0 : p 0 = 1 / 3 := by dsimp only [p]; norm_num
  have hpN : p N = 1 / 2 := by dsimp only [p]; rw [div_self hNr_pos.ne']; norm_num
  have hp_mem : ∀ k : ℕ, p k ∈ Icc (1 / 3 : ℝ) (1 / 2) := fun k => by
    dsimp only [p]
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp_mono : ∀ k : ℕ, p k ≤ p (k + 1) := fun k => by
    dsimp only [p]
    have hstep : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNr_pos.le
    exact max_le_max le_rfl (min_le_min le_rfl hstep)
  have hp_width : ∀ k : ℕ, p (k + 1) - p k ≤ 1 / (N : ℝ) := fun k => by
    dsimp only [p]
    have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp [hNr_pos.ne']; ring
    have hmin_diff :
        min (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ) := by
      rcases le_total (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) with h1 | h1
      · have h2 : (1 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
          linarith only [h1, hstep, h1N_pos]
        rw [min_eq_left h2, min_eq_left h1, sub_self]; exact h1N_pos.le
      · rw [min_eq_right h1]
        have h2 := min_le_right (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ))
        linarith only [h2, hstep]
    rcases le_total (1 / 3 : ℝ) (min (1 / 2 : ℝ) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) with ha | ha
    · rw [max_eq_right ha]
      have hb := le_max_right (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
      linarith only [hb, hmin_diff]
    · rw [max_eq_left ha]
      have hb := le_max_left (1 / 3 : ℝ) (min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)))
      linarith only [hb, h1N_pos]
  -- Support in `(1 / 3, 1 / 2)` makes `ψ (p k) = ψ (k / N)` for every `k : ℕ`.
  have hψ_clamp : ∀ k : ℕ, ψ (p k) = ψ ((k : ℝ) / (N : ℝ)) := by
    intro k
    dsimp only [p]
    rcases le_or_gt ((k : ℝ) / (N : ℝ)) (1 / 3 : ℝ) with hle | hgt
    · have hmin : min (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) :=
        min_eq_right (hle.trans (by norm_num))
      rw [hmin, max_eq_left hle]
      have h1 : ψ (1 / 3 : ℝ) = 0 := Function.notMem_support.mp fun hs => (hleft hs).1.ne rfl
      have h2 : ψ ((k : ℝ) / (N : ℝ)) = 0 :=
        Function.notMem_support.mp fun hs => not_lt_of_ge hle (hleft hs).1
      rw [h1, h2]
    · rcases le_or_gt (1 / 2 : ℝ) ((k : ℝ) / (N : ℝ)) with hge | hlt
      · rw [min_eq_left hge, max_eq_right (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)]
        have h1 : ψ (1 / 2 : ℝ) = 0 := Function.notMem_support.mp fun hs => (hleft hs).2.ne rfl
        have h2 : ψ ((k : ℝ) / (N : ℝ)) = 0 :=
          Function.notMem_support.mp fun hs => not_lt_of_ge hge (hleft hs).2
        rw [h1, h2]
      · rw [min_eq_right hlt.le, max_eq_right hgt.le]
  -- Cell inequality via the logarithmic-harmonic interpolant `hlog` + zero-boundary remainder `r`.
  have hcell : ∀ k ∈ range N,
      (∫ u in (p k)..(p (k + 1)), ψ u ^ 2) ≤
        (3 / (N : ℝ)) * (ψ ((k : ℝ) / (N : ℝ)) ^ 2 + ψ (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2) +
          (729 / (4 * (N : ℝ) ^ 4)) *
            (∫ u in (p k)..(p (k + 1)), (realEulerSqCompanion ψ u) ^ 2) := by
    intro k _
    rw [← hψ_clamp k, ← hψ_clamp (k + 1)]
    let x₀ : ℝ := p k
    let x₁ : ℝ := p (k + 1)
    change (∫ u in x₀..x₁, ψ u ^ 2) ≤
      (3 / (N : ℝ)) * (ψ x₀ ^ 2 + ψ x₁ ^ 2) +
        (729 / (4 * (N : ℝ) ^ 4)) * (∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2)
    rcases eq_or_lt_of_le (hp_mono k) with hx_eq | hx_lt
    · dsimp only [x₀, x₁]
      rw [hx_eq, intervalIntegral.integral_same, intervalIntegral.integral_same]
      positivity
    · have hx_le : x₀ ≤ x₁ := hx_lt.le
      have hx_sub : Icc x₀ x₁ ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
        fun u hu => ⟨(hp_mem k).1.trans hu.1, hu.2.trans (hp_mem (k + 1)).2⟩
      have hx_width : x₁ - x₀ ≤ 1 / (N : ℝ) := hp_width k
      have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by norm_num) (hp_mem k).1
      have hx₁_pos : 0 < x₁ := hx₀_pos.trans hx_lt
      have hlog_lt : Real.log x₀ < Real.log x₁ := Real.log_lt_log hx₀_pos hx_lt
      have hlog_pos : 0 < Real.log x₁ - Real.log x₀ := sub_pos.mpr hlog_lt
      let α : ℝ := (h x₁ - h x₀) / (Real.log x₁ - Real.log x₀)
      let hlog : ℝ → ℝ := fun u => h x₀ + α * (Real.log u - Real.log x₀)
      let r : ℝ → ℝ := fun u => h u - hlog u
      have hr0 : r x₀ = 0 := by dsimp only [r, hlog]; ring
      have hr1 : r x₁ = 0 := by
        dsimp only [r, hlog, α]; field_simp [hlog_pos.ne']; ring
      have hd_hlog : ∀ w > (0 : ℝ), HasDerivAt hlog (α * w⁻¹) w := fun w hw =>
        ((hasDerivAt_const w (h x₀)).add
          (((Real.hasDerivAt_log hw.ne').sub_const (Real.log x₀)).const_mul α)).congr_deriv
          (by ring)
      have hd_r : ∀ w > (0 : ℝ), HasDerivAt r (deriv h w - α * w⁻¹) w := fun w hw => by
        have hdh_w : HasDerivAt h (deriv h w) w :=
          ((hh_on.contDiffAt (isOpen_Ioi.mem_nhds hw)).differentiableAt (by simp)).hasDerivAt
        exact hdh_w.sub (hd_hlog w hw)
      have hdr_eq : ∀ w > (0 : ℝ), deriv r w = deriv h w - α * w⁻¹ :=
        fun w hw => (hd_r w hw).deriv
      have hhlog_cont : ContinuousOn hlog (Icc x₀ x₁) :=
        continuousOn_const.add
          (continuousOn_const.mul
            ((Real.continuousOn_log.mono fun u hu =>
                (lt_of_lt_of_le (by norm_num) (hx_sub hu).1).ne').sub continuousOn_const))
      have hr_cont : ContinuousOn r (Icc x₀ x₁) := (hh_cont.mono hx_sub).sub hhlog_cont
      have hdr_cont : ContinuousOn (deriv r) (Icc x₀ x₁) := by
        have haux : ContinuousOn (fun w => deriv h w - α * w⁻¹) (Icc x₀ x₁) :=
          (hdh_cont.mono hx_sub).sub
            (continuousOn_const.mul
              (continuousOn_id.inv₀ fun u hu =>
                (lt_of_lt_of_le (by norm_num) (hx_sub hu).1).ne'))
        exact haux.congr fun u hu => hdr_eq u (lt_of_lt_of_le (by norm_num) (hx_sub hu).1)
      -- Step A: Fourth-order Sturm–Liouville Poincaré bound on `r` (`r x₀ = r x₁ = 0`).
      have hpoinc1 :
          ∫ u in x₀..x₁, r u ^ 2 ≤
            (1 / (2 * (N : ℝ) ^ 2)) * ∫ u in x₀..x₁, (deriv r u) ^ 2 := by
        let D1 : ℝ := ∫ t in x₀..x₁, (deriv r t) ^ 2
        have hD1_nn : 0 ≤ D1 := intervalIntegral.integral_nonneg hx_le fun _ _ => sq_nonneg _
        have hpt_r : ∀ u ∈ Icc x₀ x₁, r u ^ 2 ≤ (u - x₀) * D1 := by
          intro u hu
          have hu_sub_cell : Icc x₀ u ⊆ Icc x₀ x₁ :=
            fun v hv => ⟨hv.1, hv.2.trans hu.2⟩
          have hftc : r u = ∫ t in x₀..u, deriv r t := by
            have hderiv_t : ∀ t ∈ uIcc x₀ u, HasDerivAt r (deriv r t) t := by
              intro t ht
              rw [Set.uIcc_of_le hu.1] at ht
              have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (hx_sub (hu_sub_cell ht)).1
              rw [hdr_eq t ht_pos]
              exact hd_r t ht_pos
            have hint_t : IntervalIntegrable (deriv r) volume x₀ u :=
              (hdr_cont.mono hu_sub_cell).intervalIntegrable_of_Icc hu.1
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_t, hr0, sub_zero]
          have hcs_u := intervalIntegral_sq_le_mul_sq_aux hu.1
            (continuousOn_const (c := (1 : ℝ))) (hdr_cont.mono hu_sub_cell)
          have h1_u : (∫ t in x₀..u, (1 : ℝ) * deriv r t) = r u := by simp [hftc]
          have h2_u : (∫ _t in x₀..u, (1 : ℝ) ^ 2) = u - x₀ := by
            simp [intervalIntegral.integral_const]
          rw [h1_u, h2_u] at hcs_u
          have hmono_u : (∫ t in x₀..u, (deriv r t) ^ 2) ≤ D1 := by
            dsimp only [D1]
            have hIu : IntervalIntegrable (fun t => (deriv r t) ^ 2) volume x₀ u :=
              ((hdr_cont.mono hu_sub_cell).pow 2).intervalIntegrable_of_Icc hu.1
            have hIu1 : IntervalIntegrable (fun t => (deriv r t) ^ 2) volume u x₁ :=
              ((hdr_cont.mono fun v hv => ⟨hu.1.trans hv.1, hv.2⟩).pow 2).intervalIntegrable_of_Icc hu.2
            rw [← intervalIntegral.integral_add_adjacent_intervals hIu hIu1]
            have hrem_nn : 0 ≤ ∫ t in u..x₁, (deriv r t) ^ 2 :=
              intervalIntegral.integral_nonneg hu.2 fun _ _ => sq_nonneg _
            linarith only [hrem_nn]
          exact hcs_u.trans (mul_le_mul_of_nonneg_left hmono_u (sub_nonneg.mpr hu.1))
        have hint_r2 : IntervalIntegrable (fun u => r u ^ 2) volume x₀ x₁ :=
          (hr_cont.pow 2).intervalIntegrable_of_Icc hx_le
        have hint_lin : IntervalIntegrable (fun u => (u - x₀) * D1) volume x₀ x₁ :=
          ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hx_le
        have hle1 := intervalIntegral.integral_mono_on hx_le hint_r2 hint_lin hpt_r
        have hlin_eval : (∫ u in x₀..x₁, (u - x₀) * D1) = ((x₁ - x₀) ^ 2 / 2) * D1 := by
          let G (u : ℝ) : ℝ := ((u - x₀) ^ 2 / 2) * D1
          have hdG : ∀ u ∈ uIcc x₀ x₁, HasDerivAt G ((u - x₀) * D1) u := by
            intro u _
            have h1 : HasDerivAt (fun v => v - x₀) 1 u := (hasDerivAt_id u).sub_const x₀
            exact (((h1.pow 2).div_const 2).mul_const D1).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdG hint_lin]
          dsimp only [G]; ring
        rw [hlin_eval] at hle1
        have hw_sq : (x₁ - x₀) ^ 2 / 2 ≤ 1 / (2 * (N : ℝ) ^ 2) := by
          have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hx_le) hx_width 2
          exact (div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
        exact hle1.trans (mul_le_mul_of_nonneg_right hw_sq hD1_nn)
      have hibp :
          (1 / 3 : ℝ) * (∫ u in x₀..x₁, (deriv r u) ^ 2) ≤
            -(∫ u in x₀..x₁, r u * SL u) := by
        have hu_ge :
            (1 / 3 : ℝ) * (∫ u in x₀..x₁, (deriv r u) ^ 2) ≤
              ∫ u in x₀..x₁, u * (deriv r u) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hx_le
            (((hdr_cont.pow 2).const_mul _).intervalIntegrable_of_Icc hx_le)
            ((continuousOn_id.mul (hdr_cont.pow 2)).intervalIntegrable_of_Icc hx_le)
            fun u hu => mul_le_mul_of_nonneg_right (hx_sub hu).1 (sq_nonneg _)
        refine hu_ge.trans (le_of_eq ?_)
        let Hr (u : ℝ) : ℝ := r u * (u * deriv h u - α)
        have hcont_ud : ContinuousOn (fun u => u * (deriv r u) ^ 2) (Icc x₀ x₁) :=
          continuousOn_id.mul (hdr_cont.pow 2)
        have hcont_rSL : ContinuousOn (fun u => r u * SL u) (Icc x₀ x₁) :=
          hr_cont.mul (hSL_cont.mono hx_sub)
        have hdHr : ∀ u ∈ uIcc x₀ x₁,
            HasDerivAt Hr (u * (deriv r u) ^ 2 + r u * SL u) u := by
          intro u hu
          rw [Set.uIcc_of_le hx_le] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (hx_sub hu).1
          have hd1 : HasDerivAt r (deriv r u) u := by
            rw [hdr_eq u hu_pos]; exact hd_r u hu_pos
          have hd2_base : HasDerivAt (fun w => w * deriv h w) (SL u) u :=
            ((hwdh_on.contDiffAt (isOpen_Ioi.mem_nhds hu_pos)).differentiableAt
              (by simp)).hasDerivAt
          have hd2 : HasDerivAt (fun w => w * deriv h w - α) (SL u) u :=
            hd2_base.sub_const α
          have hflux : u * deriv h u - α = u * deriv r u := by
            rw [hdr_eq u hu_pos]; field_simp [hu_pos.ne']
          exact (hd1.mul hd2).congr_deriv (by rw [hflux]; ring)
        have hint_sum :
            IntervalIntegrable (fun u => u * (deriv r u) ^ 2 + r u * SL u) volume x₀ x₁ :=
          (hcont_ud.add hcont_rSL).intervalIntegrable_of_Icc hx_le
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdHr hint_sum
        rw [intervalIntegral.integral_add
          (hcont_ud.intervalIntegrable_of_Icc hx_le)
          (hcont_rSL.intervalIntegrable_of_Icc hx_le)] at hftc
        have hHr0 : Hr x₁ - Hr x₀ = 0 := by
          dsimp only [Hr]; rw [hr0, hr1, zero_mul, zero_mul, sub_self]
        linarith only [hftc, hHr0]
      have hcs_SL :
          (-(∫ u in x₀..x₁, r u * SL u)) ^ 2 ≤
            81 * (∫ u in x₀..x₁, r u ^ 2) *
              (∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) := by
        rw [neg_sq]
        have h1 := intervalIntegral_sq_le_mul_sq_aux hx_le hr_cont (hSL_cont.mono hx_sub)
        have hSL_le :
            ∫ u in x₀..x₁, (SL u) ^ 2 ≤
              81 * ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hx_le
            (((hSL_cont.mono hx_sub).pow 2).intervalIntegrable_of_Icc hx_le)
            ((((hE2_cont.mono hx_sub).pow 2).const_mul 81).intervalIntegrable_of_Icc hx_le)
            fun u hu => ?_
          have hu_third : (1 / 3 : ℝ) ≤ u := (hx_sub hu).1
          have hu4 : (1 / 81 : ℝ) ≤ u ^ 4 := by
            calc
              (1 / 81 : ℝ) = (1 / 3 : ℝ) ^ 4 := by norm_num
              _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_third 4
          have hrew : 81 * (realEulerSqCompanion ψ u) ^ 2 = (81 * u ^ 4) * (SL u) ^ 2 := by
            unfold realEulerSqCompanion; dsimp only [SL]; ring
          rw [hrew]
          have h81u4 : 1 ≤ 81 * u ^ 4 := by linarith only [hu4]
          nlinarith only [h81u4, sq_nonneg (SL u)]
        have hr2_nn : 0 ≤ ∫ u in x₀..x₁, r u ^ 2 :=
          intervalIntegral.integral_nonneg hx_le fun _ _ => sq_nonneg _
        have hm := mul_le_mul_of_nonneg_left hSL_le hr2_nn
        linarith [h1, hm,
          show (∫ u in x₀..x₁, r u ^ 2) *
              (81 * ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) =
            81 * (∫ u in x₀..x₁, r u ^ 2) *
              (∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2) by ring]
      let Ir : ℝ := ∫ u in x₀..x₁, r u ^ 2
      let IE : ℝ := ∫ u in x₀..x₁, (realEulerSqCompanion ψ u) ^ 2
      have hIr_nn : 0 ≤ Ir := intervalIntegral.integral_nonneg hx_le fun _ _ => sq_nonneg _
      have hchain : ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ir ≤ -(∫ u in x₀..x₁, r u * SL u) := by
        have hm := mul_le_mul_of_nonneg_left hpoinc1
          (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) * (N : ℝ) ^ 2)
        have hsimp : ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * ((1 / (2 * (N : ℝ) ^ 2)) *
            ∫ u in x₀..x₁, (deriv r u) ^ 2) =
          (1 / 3 : ℝ) * ∫ u in x₀..x₁, (deriv r u) ^ 2 := by
          field_simp [hNr_pos.ne']
        rw [hsimp] at hm
        exact hm.trans hibp
      have hsq_chain : (((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ir) ^ 2 ≤ 81 * Ir * IE := by
        have hnn_lhs : 0 ≤ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ir := by positivity
        exact (pow_le_pow_left₀ hnn_lhs hchain 2).trans hcs_SL
      have hIr_le : Ir ≤ (729 / (4 * (N : ℝ) ^ 4)) * IE := by
        rcases eq_or_lt_of_le hIr_nn with h0 | hpos
        · rw [← h0]
          have hIE_nn : 0 ≤ IE :=
            intervalIntegral.integral_nonneg hx_le fun _ _ => sq_nonneg _
          positivity
        · have hrew : (((2 / 3 : ℝ) * (N : ℝ) ^ 2) * Ir) ^ 2 =
              (81 * Ir) * (((4 / 729 : ℝ) * (N : ℝ) ^ 4) * Ir) := by ring
          rw [hrew] at hsq_chain
          have hle_inv := le_of_mul_le_mul_left hsq_chain (by positivity : 0 < 81 * Ir)
          have hmul := mul_le_mul_of_nonneg_left hle_inv
            (by positivity : (0 : ℝ) ≤ 729 / (4 * (N : ℝ) ^ 4))
          refine le_trans (le_of_eq ?_) hmul
          field_simp [hNr_pos.ne']
      -- Step B: Pointwise bound `ψ(u)² ≤ 3 * (ψ x₀² + ψ x₁²) + r(u)²` on `[x₀, x₁]`.
      have hhx0_sq : h x₀ ^ 2 ≤ 3 * ψ x₀ ^ 2 := by
        have hsq : h x₀ ^ 2 = x₀⁻¹ * ψ x₀ ^ 2 := by
          dsimp only [h]
          rw [mul_pow, ← Real.rpow_natCast (x₀ ^ (-(1 / 2 : ℝ))) 2,
            ← Real.rpow_mul hx₀_pos.le,
            show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hsq]
        have hinv_le3 : x₀⁻¹ ≤ 3 := by
          rw [inv_le_comm₀ hx₀_pos (by norm_num)]
          dsimp only [x₀]
          linarith only [(hp_mem k).1]
        exact mul_le_mul_of_nonneg_right hinv_le3 (sq_nonneg _)
      have hhx1_sq : h x₁ ^ 2 ≤ 3 * ψ x₁ ^ 2 := by
        have hsq : h x₁ ^ 2 = x₁⁻¹ * ψ x₁ ^ 2 := by
          dsimp only [h]
          rw [mul_pow, ← Real.rpow_natCast (x₁ ^ (-(1 / 2 : ℝ))) 2,
            ← Real.rpow_mul hx₁_pos.le,
            show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        rw [hsq]
        have hinv_le3 : x₁⁻¹ ≤ 3 := by
          rw [inv_le_comm₀ hx₁_pos (by norm_num)]
          dsimp only [x₁]
          linarith only [(hp_mem (k + 1)).1]
        exact mul_le_mul_of_nonneg_right hinv_le3 (sq_nonneg _)
      have hpt_ψ : ∀ u ∈ Icc x₀ x₁,
          ψ u ^ 2 ≤ 3 * (ψ x₀ ^ 2 + ψ x₁ ^ 2) + r u ^ 2 := by
        intro u hu
        rcases hx_sub hu with ⟨hu_lo, hu_hi⟩
        have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_lo
        let θ : ℝ := (Real.log u - Real.log x₀) / (Real.log x₁ - Real.log x₀)
        have hθ0 : 0 ≤ θ :=
          div_nonneg (sub_nonneg.mpr (Real.log_le_log hx₀_pos hu.1)) hlog_pos.le
        have hθ1 : θ ≤ 1 :=
          (div_le_one hlog_pos).mpr
            (sub_le_sub_right (Real.log_le_log hu_pos hu.2) (Real.log x₀))
        have hhlog_conv : hlog u = (1 - θ) * h x₀ + θ * h x₁ := by
          dsimp only [hlog, α, θ]
          field_simp [hlog_pos.ne']
          ring
        have hhlog_sq : hlog u ^ 2 ≤ h x₀ ^ 2 + h x₁ ^ 2 := by
          rw [hhlog_conv]
          have h1 : 0 ≤ θ * (1 - θ) * (h x₀ - h x₁) ^ 2 :=
            mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (sq_nonneg _)
          have h2 : 0 ≤ θ * h x₀ ^ 2 + (1 - θ) * h x₁ ^ 2 :=
            add_nonneg (mul_nonneg hθ0 (sq_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hθ1) (sq_nonneg _))
          linarith only [h1, h2]
        have hψ_eq_uh : ψ u ^ 2 = u * (hlog u + r u) ^ 2 := by
          have hr_add : hlog u + r u = h u := by dsimp only [r]; ring
          rw [hr_add]
          have hh_sq : h u ^ 2 = u⁻¹ * ψ u ^ 2 := by
            dsimp only [h]
            rw [mul_pow, ← Real.rpow_natCast (u ^ (-(1 / 2 : ℝ))) 2,
              ← Real.rpow_mul hu_pos.le,
              show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          rw [hh_sq, ← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
        have h2ab : (hlog u + r u) ^ 2 ≤ 2 * hlog u ^ 2 + 2 * r u ^ 2 := by
          nlinarith only [sq_nonneg (hlog u - r u)]
        calc
          ψ u ^ 2 = u * (hlog u + r u) ^ 2 := hψ_eq_uh
          _ ≤ u * (2 * hlog u ^ 2 + 2 * r u ^ 2) :=
              mul_le_mul_of_nonneg_left h2ab hu_pos.le
          _ = (2 * u) * hlog u ^ 2 + (2 * u) * r u ^ 2 := by ring
          _ ≤ 1 * (h x₀ ^ 2 + h x₁ ^ 2) + 1 * r u ^ 2 := by
              have h2u : 2 * u ≤ 1 := by linarith only [hu_hi]
              have hm1 : (2 * u) * hlog u ^ 2 ≤ 1 * (h x₀ ^ 2 + h x₁ ^ 2) := by
                have ha := mul_le_mul_of_nonneg_right h2u (sq_nonneg (hlog u))
                have hb := mul_le_mul_of_nonneg_left hhlog_sq (by norm_num : (0 : ℝ) ≤ 1)
                exact ha.trans hb
              have hm2 : (2 * u) * r u ^ 2 ≤ 1 * r u ^ 2 :=
                mul_le_mul_of_nonneg_right h2u (sq_nonneg (r u))
              exact add_le_add hm1 hm2
          _ ≤ 3 * (ψ x₀ ^ 2 + ψ x₁ ^ 2) + r u ^ 2 := by
              linarith only [hhx0_sq, hhx1_sq]
      -- Integrate `hpt_ψ` over `[x₀, x₁]` and substitute `x₁ - x₀ ≤ 1 / N` and `hIr_le`.
      have hint_ψ2 : IntervalIntegrable (fun u => ψ u ^ 2) volume x₀ x₁ :=
        (ψ.smooth.continuous.pow 2).intervalIntegrable _ _
      have hint_c : IntervalIntegrable (fun _u => 3 * (ψ x₀ ^ 2 + ψ x₁ ^ 2)) volume x₀ x₁ :=
        intervalIntegrable_const
      have hint_r2 : IntervalIntegrable (fun u => r u ^ 2) volume x₀ x₁ :=
        (hr_cont.pow 2).intervalIntegrable_of_Icc hx_le
      have hint_cell :=
        intervalIntegral.integral_mono_on hx_le hint_ψ2 (hint_c.add hint_r2) hpt_ψ
      rw [intervalIntegral.integral_add hint_c hint_r2,
        intervalIntegral.integral_const, smul_eq_mul] at hint_cell
      have hc_le :
          (x₁ - x₀) * (3 * (ψ x₀ ^ 2 + ψ x₁ ^ 2)) ≤
            (3 / (N : ℝ)) * (ψ x₀ ^ 2 + ψ x₁ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_right hx_width
          (by positivity : 0 ≤ 3 * (ψ x₀ ^ 2 + ψ x₁ ^ 2))
        refine hm.trans_eq (by ring)
      linarith only [hint_cell, hc_le, hIr_le]
  -- Sum the cell bounds across `k ∈ range N`.
  have hsum_lhs :
      ∑ k ∈ range N, (∫ u in (p k)..(p (k + 1)), ψ u ^ 2) =
        ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2 := by
    have hψ2_int : ∀ k : ℕ,
        IntervalIntegrable (fun u => ψ u ^ 2) volume (p k) (p (k + 1)) :=
      fun k => (ψ.smooth.continuous.pow 2).intervalIntegrable (p k) (p (k + 1))
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := p) (n := N) fun k _ => hψ2_int k
    rwa [hp0, hpN] at hadj
  have hsum_euler :
      ∑ k ∈ range N, (∫ u in (p k)..(p (k + 1)), (realEulerSqCompanion ψ u) ^ 2) =
        ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2 := by
    have hE2_int : ∀ k : ℕ,
        IntervalIntegrable (fun u => (realEulerSqCompanion ψ u) ^ 2) volume (p k) (p (k + 1)) := by
      intro k
      have hsub_k : Icc (p k) (p (k + 1)) ⊆ Icc (1 / 3 : ℝ) (1 / 2) :=
        fun u hu => ⟨(hp_mem k).1.trans hu.1, hu.2.trans (hp_mem (k + 1)).2⟩
      have hc_sq : ContinuousOn (fun u => (realEulerSqCompanion ψ u) ^ 2) (Icc (p k) (p (k + 1))) :=
        (hE2_cont.mono hsub_k).pow 2
      exact hc_sq.intervalIntegrable_of_Icc (hp_mono k)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := p) (n := N) fun k _ => hE2_int k
    rwa [hp0, hpN] at hadj
  let f (k : ℕ) : ℝ := ψ ((k : ℝ) / (N : ℝ)) ^ 2
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Nat.cast_zero, zero_div]
    have h0 : ψ 0 = 0 := Function.notMem_support.mp fun hs => by linarith only [(hleft hs).1]
    rw [h0]; norm_num
  have hfN : f N = 0 := by
    dsimp only [f]
    rw [div_self hNr_pos.ne']
    have h1 : ψ 1 = 0 := Function.notMem_support.mp fun hs => by linarith only [(hleft hs).2]
    rw [h1]; norm_num
  have hshift : (∑ k ∈ range N, f (k + 1)) = ∑ k ∈ range N, f k := by
    have h1 := Finset.sum_range_succ f N
    have h2 := Finset.sum_range_succ' f N
    linarith only [h1, h2, hf0, hfN]
  have hsum_grid :
      ∑ k ∈ range N, (3 / (N : ℝ)) * (f k + f (k + 1)) =
        (6 / (N : ℝ)) * ∑ k ∈ range N, f k := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    ring
  have hsum_all := Finset.sum_le_sum hcell
  rw [hsum_lhs, Finset.sum_add_distrib, hsum_grid, ← Finset.mul_sum, hsum_euler] at hsum_all
  exact hsum_all

/-- **Quantitative rational `1 / N`-grid `ℓ²` coercivity under sub-`N⁴` Euler–Sobolev budget:**
whenever `∫_{1/3}^{1/2} (realEulerSqCompanion ψ u)² du ≤ (2 / 729) N⁴ ∫_{1/3}^{1/2} ψ(u)² du`,
the rational grid average `(1 / N) ∑_{k < N} ψ(k / N)²` is at least `(1 / 24) φ.mass`. -/
theorem grid_sample_l2_lower_bound_of_eulerSq_budget
    {N : ℕ} (hN : 1 ≤ N) (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0)
    (hbudget :
      (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2) ≤
        (2 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2)) :
    (1 / 24 : ℝ) * (splitTestWeight ψ hleft hnz).mass ≤
      (1 / (N : ℝ)) * ∑ k ∈ range N, ψ ((k : ℝ) / (N : ℝ)) ^ 2 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hbase := leftChiral_integral_sq_le_grid_samples_add_eulerSq hN ψ hleft
  have hm := mul_le_mul_of_nonneg_left hbudget
    (by positivity : (0 : ℝ) ≤ 729 / (4 * (N : ℝ) ^ 4))
  have hsimp :
      (729 / (4 * (N : ℝ) ^ 4)) *
          ((2 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2)) =
        (1 / 2 : ℝ) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2) := by
    field_simp [hNr_pos.ne']
    ring
  rw [hsimp] at hm
  have hhalf :
      (1 / 2 : ℝ) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2) ≤
        (6 / (N : ℝ)) * ∑ k ∈ range N, ψ ((k : ℝ) / (N : ℝ)) ^ 2 := by
    linarith only [hbase, hm]
  rw [leftChiral_intervalIntegral_sq_eq_half_mass ψ hleft hnz] at hhalf
  have hdiv := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 1 / 6)
  refine le_trans (le_of_eq (by ring)) (hdiv.trans_eq ?_)
  ring

/-- Under a sub-`(2 / 729) N⁴` Euler–Sobolev budget, every nonzero left-chiral profile `ψ` attains
`ψ(k / N)² ≥ (1 / 24) φ.mass > 0` at some strictly central integer `k` (`N < 3 * k` and
`2 * k < N`), defeating every grid-avoiding comb profile. -/
theorem exists_central_grid_sample_ge_of_eulerSq_budget
    {N : ℕ} (hN : 1 ≤ N) (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0)
    (hbudget :
      (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2) ≤
        (2 / 729 : ℝ) * ((N : ℝ) ^ 4) * (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2)) :
    ∃ k : ℕ, N < 3 * k ∧ 2 * k < N ∧
      (1 / 24 : ℝ) * (splitTestWeight ψ hleft hnz).mass ≤ ψ ((k : ℝ) / (N : ℝ)) ^ 2 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let φ := splitTestWeight ψ hleft hnz
  have hmass_pos : 0 < φ.mass := φ.mass_pos
  have hgrid := grid_sample_l2_lower_bound_of_eulerSq_budget hN ψ hleft hnz hbudget
  have hex : ∃ k ∈ range N, (1 / 24 : ℝ) * φ.mass ≤ ψ ((k : ℝ) / (N : ℝ)) ^ 2 := by
    by_contra hnone
    simp only [not_exists, not_and, not_le] at hnone
    have hsum_lt :
        (∑ k ∈ range N, ψ ((k : ℝ) / (N : ℝ)) ^ 2) <
          ∑ _k ∈ range N, (1 / 24 : ℝ) * φ.mass :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hdiv_lt :
        (1 / (N : ℝ)) * (∑ k ∈ range N, ψ ((k : ℝ) / (N : ℝ)) ^ 2) < (1 / 24 : ℝ) * φ.mass := by
      have hm := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 1 / (N : ℝ))
      refine hm.trans_eq ?_
      field_simp [hNr_pos.ne']
    exact not_le_of_gt hdiv_lt hgrid
  obtain ⟨k, _, hk_ge⟩ := hex
  have hψ_ne : ψ ((k : ℝ) / (N : ℝ)) ≠ 0 := by
    intro h0
    rw [h0] at hk_ge
    have : (0 : ℝ) < (1 / 24 : ℝ) * φ.mass := by positivity
    norm_num at hk_ge
    linarith only [hk_ge, this]
  obtain ⟨hlo, hhi⟩ := hleft (Function.mem_support.mpr hψ_ne)
  have hlo' : (N : ℝ) < 3 * (k : ℝ) := by
    have hm := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hNr_pos).mp hlo
    linarith only [hm]
  have hhi' : 2 * (k : ℝ) < (N : ℝ) := by
    have hm := (div_lt_div_iff₀ hNr_pos (by norm_num : (0 : ℝ) < 2)).mp hhi
    linarith only [hm]
  exact ⟨k, by exact_mod_cast hlo', by exact_mod_cast hhi', hk_ge⟩

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.leftChiral_intervalIntegral_sq_eq_half_mass
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.leftChiral_integral_sq_le_grid_samples_add_eulerSq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.grid_sample_l2_lower_bound_of_eulerSq_budget
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_central_grid_sample_ge_of_eulerSq_budget
