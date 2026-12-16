import GaloisForLFunctions.goldbach.OddCharacters.UniversalAdaptiveCauchySchwarzAndGridSampling
import GaloisForLFunctions.HTGeometry.MellinLinePlancherel

/-!
# Exact Mellin–Plancherel Euler–Sobolev Identity, Clamped Sturm–Liouville Coercivity, and Adaptive Hilbert–Schmidt Goldbach Error Bound

In `UniversalAdaptiveCauchySchwarzAndGridSampling`, logarithmic-harmonic modes
`h_log(u) = c₁ + c₂ log u` annihilate `realEulerSqCompanion` identically on individual intervals,
while `adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow` proves the profile-uniform lower bound
`c(a) * φ.mass * N^(2a) ≤ 2 ‖v_N(ψ)‖ ‖v_N(ψ.reflect)‖`. Can a sequence of smooth left-chiral
profiles `ψ_n` approximate a nontrivial element of `ker(realEulerSqCompanion)` globally on
`(1 / 3, 1 / 2)` so that the Mellin–Plancherel upper bound on `‖v_N(ψ_n)‖ ‖v_N(ψ_n.reflect)‖`
collapses below `Ω(φ_n.mass * N^(2a))`?

This module establishes the exact Mellin–Plancherel Euler–Sobolev identity, refutes kernel collapse,
and derives an explicit profile-adaptive Hilbert–Schmidt Goldbach error bound:

1. **Exact Mellin–Plancherel line identity & Euler–Sobolev Hardy vector upper bound
   (`integral_norm_sq_chiralQuadBoundaryTest_eq`, `chiralHardyVector_norm_sq_le_eulerSq`):**
   For every `ψ : CentralProfile`, `N ≥ 1`, and `a ∈ ℝ`,
   `∫_{t : ℝ} ‖chiralQuadBoundaryTest ψ N a t‖² = 2π N^(2a) ∫_{u ∈ Ioi 0} u^(2a - 1) (realEulerSqCompanion ψ u)²`,
   yielding for `a < b` and `a ≤ 1 / 2`:
   `‖chiralHardyVector ψ N hN hab‖² ≤ (3^(1 - 2a) / (2π)) N^(2a) ∫_{u ∈ Icc (1/3) (2/3)} (realEulerSqCompanion ψ u)²`.

2. **Universal clamped-boundary Euler–Sobolev coercivity (`universal_leftChiral_eulerSq_coercivity`):**
   Comparing the Mellin–Plancherel upper bound at `(N, a, b) = (4, 1 / 4, 1 / 2)` against
   `adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow` cancels `N^(2a)` identically and proves
   `(π² / (2304 * (∫ quadEdgeDecay²)²)) * φ.mass² ≤ (∫_{1/3}^{2/3} (E²ψ)²) * (∫_{1/3}^{2/3} (E²ψ.reflect)²)`
   uniformly across all nonzero left-chiral profiles `ψ`.

3. **Profile-adaptive Euler–Sobolev Hilbert–Schmidt Goldbach error bound
   (`adaptive_chiral_error_sq_le_eulerSq_mul_hsNormSq`):**
   Combining the Euler–Sobolev Hardy vector bound with
   `chiral_goldbach_error_sq_le_two_mul_norm_sq_hsNormSq` bounds
   `|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)|²` explicitly by
   `(9^(1 - 2a) / (2π²)) * (∫ (E²ψ)²) * (∫ (E²ψ.reflect)²) * (k + 2)^(4a) * hsNormSq T_{k + 2, a, b}`
   for every `N`-adaptive left-chiral profile `ψ`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate FourierTransform InnerProductSpace Topology ContDiff Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopEulerPlanch : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

/-! ## §1. Smoothness and Compact Support of `eulerDamp² (chiralCompanion ψ)` -/

private lemma eulerDamp_smooth_and_support_aux {g : ℝ → ℂ}
    (hsm : ContDiff ℝ ∞ g) (hsupp : Function.support g ⊆ Icc (1 / 3 : ℝ) (2 / 3)) :
    ContDiff ℝ ∞ (eulerDamp g) ∧ Function.support (eulerDamp g) ⊆ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hd_sm : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hsm).2
  refine ⟨hsm.sub (Complex.ofRealCLM.contDiff.mul hd_sm), ?_⟩
  intro u hu
  by_contra hnot
  have hopen : IsOpen (Icc (1 / 3 : ℝ) (2 / 3))ᶜ := isClosed_Icc.isOpen_compl
  have hev : g =ᶠ[nhds u] 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hnot) fun v hv =>
      Function.notMem_support.mp fun hsv => hv (hsupp hsv)
  have hg0 : g u = 0 := hev.self_of_nhds
  have hd0 : deriv g u = 0 := by
    rw [hev.deriv_eq]
    exact deriv_const u (0 : ℂ)
  apply hu
  simp [eulerDamp, hg0, hd0]

private lemma eulerDamp_ofReal_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun w : ℝ => f w - w * deriv f w) ∧
      eulerDamp (fun w : ℝ => (f w : ℂ)) =
        fun w : ℝ => ((f w - w * deriv f w : ℝ) : ℂ) := by
  obtain ⟨hf_diff, hf_deriv_sm⟩ := contDiff_infty_iff_deriv.mp hf
  refine ⟨hf.sub (contDiff_id.mul hf_deriv_sm), ?_⟩
  ext w
  have hd : HasDerivAt (fun x : ℝ => (f x : ℂ)) ((deriv f w : ℝ) : ℂ) w :=
    (hf_diff w).hasDerivAt.ofReal_comp
  unfold eulerDamp
  rw [hd.deriv]
  push_cast
  rfl

private lemma eulerDamp_sq_chiralCompanion_eq_ofReal (ψ : CentralProfile)
    {u : ℝ} (hu : 0 < u) :
    eulerDamp (eulerDamp (chiralCompanion ψ)) u =
      ((realEulerSqCompanion ψ u : ℝ) : ℂ) := by
  let gR : ℝ → ℝ := fun w => Real.sqrt w * ψ w
  have hcomp_eq : chiralCompanion ψ = fun w : ℝ => (gR w : ℂ) := by
    ext w
    change (Real.sqrt w : ℂ) * (ψ w : ℂ) = ((Real.sqrt w * ψ w : ℝ) : ℂ)
    push_cast
    rfl
  have hgR_re : gR = fun w : ℝ => (chiralCompanion ψ w).re := by
    ext w
    rw [hcomp_eq]
    exact Complex.ofReal_re (gR w)
  have hgR_sm : ContDiff ℝ ∞ gR := by
    rw [hgR_re]
    exact Complex.reCLM.contDiff.comp (chiralCompanion_smooth ψ)
  obtain ⟨he1_sm, he1_eq⟩ := eulerDamp_ofReal_eq hgR_sm
  obtain ⟨_, he2_eq⟩ := eulerDamp_ofReal_eq he1_sm
  rw [hcomp_eq, he1_eq, he2_eq]
  exact congrArg Complex.ofReal (real_eulerDamp_sq_eq_realEulerSqCompanion ψ hu)

private lemma realEulerSqCompanion_continuous_and_support (ψ : CentralProfile) :
    Continuous (fun u : ℝ => if 0 < u then realEulerSqCompanion ψ u else 0) ∧
      ∀ u : ℝ, 0 < u → u ∉ Icc (1 / 3 : ℝ) (2 / 3) → realEulerSqCompanion ψ u = 0 := by
  have h1 := eulerDamp_smooth_and_support_aux (chiralCompanion_smooth ψ) (chiralCompanion_support ψ)
  have h2 := eulerDamp_smooth_and_support_aux h1.1 h1.2
  have hzero : ∀ u : ℝ, 0 < u → u ∉ Icc (1 / 3 : ℝ) (2 / 3) → realEulerSqCompanion ψ u = 0 := by
    intro u hu hnot
    have hF0 : eulerDamp (eulerDamp (chiralCompanion ψ)) u = 0 :=
      Function.notMem_support.mp fun hs => hnot (h2.2 hs)
    rw [eulerDamp_sq_chiralCompanion_eq_ofReal ψ hu] at hF0
    exact Complex.ofReal_eq_zero.mp hF0
  have hEq :
      (fun u : ℝ => if 0 < u then realEulerSqCompanion ψ u else 0) =
        fun u : ℝ => (eulerDamp (eulerDamp (chiralCompanion ψ)) u).re := by
    ext u
    by_cases hu : 0 < u
    · rw [if_pos hu, eulerDamp_sq_chiralCompanion_eq_ofReal ψ hu, Complex.ofReal_re]
    · rw [if_neg hu]
      have hnot : u ∉ Icc (1 / 3 : ℝ) (2 / 3) := fun hm => hu (lt_of_lt_of_le (by norm_num) hm.1)
      have hF0 : eulerDamp (eulerDamp (chiralCompanion ψ)) u = 0 :=
        Function.notMem_support.mp fun hs => hnot (h2.2 hs)
      rw [hF0, Complex.zero_re]
  rw [hEq]
  exact ⟨Complex.continuous_re.comp h2.1.continuous, hzero⟩

/-! ## §2. Exact Mellin–Plancherel Identity for `chiralQuadBoundaryTest` & Hardy Vector Bound -/

private lemma norm_orthogonalProjectionOnto_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Submodule ℂ E) [CompleteSpace S] (w : E) :
    ‖S.orthogonalProjectionOnto w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let p : E := (S.orthogonalProjectionOnto w : E)
  let q : E := w - p
  have hq_orth : q ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hp_mem : p ∈ S := (S.orthogonalProjectionOnto w).2
  have hinner0 : ⟪p, q⟫_ℂ = 0 := by
    rw [← inner_conj_symm p q, (S.mem_orthogonal' q).mp hq_orth p hp_mem, map_zero]
  have hw_eq : p + q = w := add_sub_cancel p w
  have hpyth : ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p q hinner0
    simpa only [sq] using h
  rw [hw_eq] at hpyth
  have hp_norm : ‖S.orthogonalProjectionOnto w‖ = ‖p‖ := rfl
  rw [hp_norm]
  linarith only [hpyth, sq_nonneg ‖q‖]

/-- **Exact Mellin–Plancherel vertical-line identity for `chiralQuadBoundaryTest`:**
for every `ψ : CentralProfile`, `N ≥ 1`, and `a ∈ ℝ`,
`∫_{t : ℝ} ‖chiralQuadBoundaryTest ψ N a t‖² = 2π N^(2a) ∫_{u ∈ Ioi 0} u^(2a - 1) (realEulerSqCompanion ψ u)²`. -/
theorem integral_norm_sq_chiralQuadBoundaryTest_eq (ψ : CentralProfile) {N : ℕ} (hN : 0 < N)
    (a : ℝ) :
    (∫ t : ℝ, ‖chiralQuadBoundaryTest ψ N a t‖ ^ 2) =
      2 * Real.pi * (N : ℝ) ^ (2 * a) *
        ∫ u in Ioi (0 : ℝ), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2 := by
  let F : ℝ → ℂ := eulerDamp (eulerDamp (chiralCompanion ψ))
  have h1 := eulerDamp_smooth_and_support_aux (chiralCompanion_smooth ψ) (chiralCompanion_support ψ)
  have hF := eulerDamp_smooth_and_support_aux h1.1 h1.2
  have hF_sm : ContDiff ℝ ∞ F := hF.1
  have hF_supp : Function.support F ⊆ Icc (1 / 3 : ℝ) (2 / 3) := hF.2
  -- Pull `F` back along `v ↦ exp(-v)` to relate `mellin F` to the Fourier transform `𝓕 φ`.
  let φ : ℝ → ℂ := fun v => Real.exp (-a * v) • F (Real.exp (-v))
  have hφ_cont : Continuous φ := by
    have hc1 : Continuous (fun v : ℝ => Real.exp (-a * v)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun v : ℝ => F (Real.exp (-v))) :=
      hF_sm.continuous.comp (Real.continuous_exp.comp continuous_neg)
    exact hc1.smul hc2
  let K : Set ℝ := Icc (-Real.log (2 / 3 : ℝ)) (-Real.log (1 / 3 : ℝ))
  have hφ_zero : ∀ v : ℝ, v ∉ K → φ v = 0 := by
    intro v hv
    dsimp only [φ]
    have hFv0 : F (Real.exp (-v)) = 0 := by
      by_contra hne
      have hm := hF_supp hne
      apply hv
      refine ⟨?_, ?_⟩
      · have hle := Real.log_le_log (Real.exp_pos (-v)) hm.2
        rw [Real.log_exp] at hle
        linarith
      · have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) hm.1
        rw [Real.log_exp] at hle
        linarith
    rw [hFv0, smul_zero]
  have hφ_int : Integrable φ volume := by
    have hint_K : IntegrableOn φ K volume := hφ_cont.continuousOn.integrableOn_compact isCompact_Icc
    refine (hint_K.integrable_indicator measurableSet_Icc).congr ?_
    filter_upwards with v
    by_cases hv : v ∈ K
    · exact Set.indicator_of_mem hv φ
    · rw [Set.indicator_of_notMem hv, hφ_zero v hv]
  have hφ_L2 : MemLp φ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hφ_cont.aestronglyMeasurable]
    have hint_K : IntegrableOn (fun v => ‖φ v‖ ^ 2) K volume :=
      (hφ_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    refine (hint_K.integrable_indicator measurableSet_Icc).congr ?_
    filter_upwards with v
    by_cases hv : v ∈ K
    · exact Set.indicator_of_mem hv _
    · rw [Set.indicator_of_notMem hv, hφ_zero v hv, norm_zero, sq, mul_zero]
  -- Pointwise norm-squared rewrite of `chiralQuadBoundaryTest` via `mellin F`.
  have hpt_test : ∀ t : ℝ,
      ‖chiralQuadBoundaryTest ψ N a t‖ ^ 2 =
        (N : ℝ) ^ (2 * a) * ‖𝓕 φ (t / (2 * Real.pi))‖ ^ 2 := by
    intro t
    rw [chiralQuadBoundaryTest_eq_scaled_mellin_eulerSq ψ N a t, norm_mul, mul_pow,
      Complex.norm_natCast_cpow_of_pos hN, mellinLine_re,
      ← Real.rpow_natCast ((N : ℝ) ^ a) 2, ← Real.rpow_mul (Nat.cast_nonneg N),
      show a * ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring]
    congr 1
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    change mellin F (mellinLine a t) = 𝓕 φ (t / (2 * Real.pi))
    rw [mellin_eq_fourier, mellinLine_re, mellinLine_im]
  simp_rw [hpt_test]
  rw [MeasureTheory.integral_const_mul]
  have h2π_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcv := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 φ ξ‖ ^ 2) (2 * Real.pi)
  rw [hcv, abs_of_pos h2π_pos, smul_eq_mul, HTGeometry.integral_norm_sq_fourier hφ_int hφ_L2,
    ← HTGeometry.integral_Ioi_comp_neg_log_div (fun v => ‖φ v‖ ^ 2)]
  have hIoi_congr :
      ∀ u ∈ Ioi (0 : ℝ),
        ‖φ (-Real.log u)‖ ^ 2 * u⁻¹ = u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2 := by
    intro u hu
    have hu_pos : (0 : ℝ) < u := hu
    dsimp only [φ]
    rw [neg_neg, Real.exp_log hu_pos, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow]
    have hexp_sq : Real.exp (-a * -Real.log u) ^ 2 * u⁻¹ = u ^ (2 * a - 1) := by
      have h1 : -a * -Real.log u = Real.log u * a := by ring
      rw [h1, ← Real.rpow_def_of_pos hu_pos, ← Real.rpow_natCast (u ^ a) 2,
        ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]
      congr 1; push_cast; ring
    have hF_real : ‖F u‖ ^ 2 = (realEulerSqCompanion ψ u) ^ 2 := by
      dsimp only [F]
      rw [eulerDamp_sq_chiralCompanion_eq_ofReal ψ hu_pos, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [hF_real]
    calc
      Real.exp (-a * -Real.log u) ^ 2 * (realEulerSqCompanion ψ u) ^ 2 * u⁻¹
        = (Real.exp (-a * -Real.log u) ^ 2 * u⁻¹) * (realEulerSqCompanion ψ u) ^ 2 := by ring
      _ = u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2 := by rw [hexp_sq]
  rw [setIntegral_congr_fun measurableSet_Ioi hIoi_congr]
  ring

/-- **Euler–Sobolev upper bound on `‖chiralHardyVector‖²`:**
for every `ψ : CentralProfile`, `N ≥ 1`, `a < b`, and `a ≤ 1 / 2`,
`‖chiralHardyVector ψ N hN hab‖² ≤ (3^(1 - 2a) / (2π)) N^(2a) ∫_{u ∈ Icc (1/3) (2/3)} (realEulerSqCompanion ψ u)²`. -/
theorem chiralHardyVector_norm_sq_le_eulerSq (ψ : CentralProfile) {N : ℕ} (hN : 0 < N)
    {a b : ℝ} (hab : a < b) (ha_half : a ≤ 1 / 2) :
    ‖chiralHardyVector ψ N hN hab‖ ^ 2 ≤
      ((3 : ℝ) ^ (1 - 2 * a) / (2 * Real.pi)) * (N : ℝ) ^ (2 * a) *
        ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2 := by
  let hm : Measurable (fun t => conj (chiralQuadBoundaryTest ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous ψ hN a).measurable
  let hi := conjugateChiralQuadBoundaryTest_memLp ψ hN a
  let w := (leftLift_memLp hab hm hi).toLp
    (leftLift a (fun t => conj (chiralQuadBoundaryTest ψ N a t)))
  have hproj_le : ‖(hardySpace a b).orthogonalProjectionOnto w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
    norm_orthogonalProjectionOnto_sq_le (hardySpace a b) w
  have hw_eq : ‖w‖ ^ 2 = ∫ t : ℝ, ‖chiralQuadBoundaryTest ψ N a t‖ ^ 2 := by
    dsimp only [w]
    rw [leftLift_norm_sq hab hm hi, HTGeometry.norm_sq_toLp_eq_integral hi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [RCLike.norm_conj]
  have hv_norm :
      ‖chiralHardyVector ψ N hN hab‖ ^ 2 =
        (1 / (2 * Real.pi)) ^ 2 * ‖(hardySpace a b).orthogonalProjectionOnto w‖ ^ 2 := by
    unfold chiralHardyVector
    rw [norm_smul, mul_pow]
    have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hc]
  have h2π_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Bound the `(0, ∞)` weighted integral by `3^(1 - 2a) * ∫_{Icc (1/3) (2/3)} (E²ψ)²`.
  obtain ⟨hcont_pos, hzero_out⟩ := realEulerSqCompanion_continuous_and_support ψ
  have hcont_Icc : ContinuousOn (fun u : ℝ => (realEulerSqCompanion ψ u) ^ 2)
      (Icc (1 / 3 : ℝ) (2 / 3)) := by
    have hEq_on : Set.EqOn (fun u : ℝ => (realEulerSqCompanion ψ u) ^ 2)
        (fun u : ℝ => (if 0 < u then realEulerSqCompanion ψ u else 0) ^ 2)
        (Icc (1 / 3 : ℝ) (2 / 3)) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      simp [hu_pos]
    exact ((hcont_pos.pow 2).continuousOn).congr hEq_on
  have hIoi_eq_Icc :
      (∫ u in Ioi (0 : ℝ), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2) =
        ∫ u in Icc (1 / 3 : ℝ) (2 / 3), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2 := by
    symm
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      measurableSet_Icc.nullMeasurableSet (fun u hu => lt_of_lt_of_le (by norm_num) hu.1) ?_
    refine Eventually.of_forall fun u hu => ?_
    rw [hzero_out u hu.1 hu.2, sq, mul_zero, mul_zero]
  have hIcc_le :
      (∫ u in Icc (1 / 3 : ℝ) (2 / 3), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2) ≤
        (3 : ℝ) ^ (1 - 2 * a) *
          ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    have hcont_w : ContinuousOn (fun u : ℝ => u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2)
        (Icc (1 / 3 : ℝ) (2 / 3)) := by
      refine ContinuousOn.mul (fun u hu => ?_) hcont_Icc
      have hu_ne : u ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hu.1).ne'
      exact (Real.continuousAt_rpow_const u (2 * a - 1) (Or.inl hu_ne)).continuousWithinAt
    refine setIntegral_mono_on
      (hcont_w.integrableOn_compact isCompact_Icc)
      ((hcont_Icc.const_mul _).integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun u hu => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hu_inv : u⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ hu_pos (by norm_num)]
      linarith only [hu.1]
    have hrpow_le : u ^ (2 * a - 1) ≤ (3 : ℝ) ^ (1 - 2 * a) := by
      have hneg : u ^ (2 * a - 1) = (u⁻¹) ^ (1 - 2 * a) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_mul hu_pos.le]
        congr 1; ring
      rw [hneg]
      exact Real.rpow_le_rpow (inv_nonneg.mpr hu_pos.le) hu_inv (by linarith only [ha_half])
    exact mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg _)
  calc
    ‖chiralHardyVector ψ N hN hab‖ ^ 2
        ≤ (1 / (2 * Real.pi)) ^ 2 * ‖w‖ ^ 2 := by
          rw [hv_norm]
          exact mul_le_mul_of_nonneg_left hproj_le (sq_nonneg _)
    _ = (1 / (2 * Real.pi)) ^ 2 *
          (2 * Real.pi * (N : ℝ) ^ (2 * a) *
            ∫ u in Ioi (0 : ℝ), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2) := by
          rw [hw_eq, integral_norm_sq_chiralQuadBoundaryTest_eq ψ hN a]
    _ = ((1 / (2 * Real.pi)) * (N : ℝ) ^ (2 * a)) *
          (∫ u in Icc (1 / 3 : ℝ) (2 / 3), u ^ (2 * a - 1) * (realEulerSqCompanion ψ u) ^ 2) := by
          rw [hIoi_eq_Icc]
          field_simp [h2π_pos.ne']
    _ ≤ ((1 / (2 * Real.pi)) * (N : ℝ) ^ (2 * a)) *
          ((3 : ℝ) ^ (1 - 2 * a) *
            ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2) :=
          mul_le_mul_of_nonneg_left hIcc_le (by positivity)
    _ = ((3 : ℝ) ^ (1 - 2 * a) / (2 * Real.pi)) * (N : ℝ) ^ (2 * a) *
          ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2 := by
          ring

/-! ## §3. Universal Clamped-Boundary Euler–Sobolev Coercivity & Adaptive HS Goldbach Bound -/

/-- **Universal clamped-boundary fourth-order Euler–Sobolev coercivity on left-chiral profiles:**
combining `adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow` with `chiralHardyVector_norm_sq_le_eulerSq`
at `(N, a, b) = (4, 1 / 4, 1 / 2)` cancels `N^(2a)` and proves a uniform `Ω(φ.mass²)` lower bound on
the joint Euler–Sobolev energy product of `ψ` and `ψ.reflect`. -/
theorem universal_leftChiral_eulerSq_coercivity (ψ : CentralProfile) (hleft : IsLeftChiral ψ)
    (hnz : ∃ x, ψ x ≠ 0) :
    let φ := splitTestWeight ψ hleft hnz
    (Real.pi ^ 2 / (2304 * (∫ t : ℝ, quadEdgeDecay t ^ 2) ^ 2)) * φ.mass ^ 2 ≤
      (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2) *
        (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ.reflect u) ^ 2) := by
  intro φ
  let IQ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  have hIQ_pos : 0 < IQ := by
    have hint : Integrable (fun t : ℝ => quadEdgeDecay t ^ 2) := quadEdgeDecay_sq_line_integrable
    have hsub_le :
        (∫ _t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) ≤ ∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2 := by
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
    have hset_le : (∫ t in Icc (0 : ℝ) 1, quadEdgeDecay t ^ 2) ≤ IQ :=
      setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    have hc : (∫ _t in Icc (0 : ℝ) 1, (1 / 4 : ℝ)) = 1 / 4 := by simp
    linarith only [hsub_le, hset_le, hc]
  have hlo := adaptive_chiral_cauchy_schwarz_ge_mass_mul_pow
    (N := 4) (by omega) ψ hleft hnz (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hhi1 := chiralHardyVector_norm_sq_le_eulerSq ψ (N := 4) (by omega)
    (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hhi2 := chiralHardyVector_norm_sq_le_eulerSq ψ.reflect (N := 4) (by omega)
    (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let E1 : ℝ := ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2
  let E2 : ℝ := ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ.reflect u) ^ 2
  have hE1_nn : 0 ≤ E1 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hE2_nn : 0 ≤ E2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have h4_half : ((4 : ℕ) : ℝ) ^ (2 * (1 / 4 : ℝ)) = 2 := by
    have h1 : 2 * (1 / 4 : ℝ) = (1 / 2 : ℝ) := by norm_num
    have h2 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h1, h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h3_sq : ((3 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) ^ 2 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h29_sq : (1 / 27 : ℝ) ≤ ((2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) ^ 2 := by
    have hge : (1 / 9 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2) := by
      rw [show (1 + 2 * (1 / 4 : ℝ)) / 2 = (3 / 4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    refine le_trans (le_of_eq ?_) hsq
    have h9 : (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h9, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num
  have hmass_nn : 0 ≤ φ.mass := (splitTestWeight_mass_lt_one_third ψ hleft hnz).1.le
  change (Real.pi ^ 2 / (2304 * IQ ^ 2)) * φ.mass ^ 2 ≤ E1 * E2
  -- Square `hlo` and bound the RHS by `hhi1` and `hhi2`.
  have hlo_sq :
      ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) / (16 * IQ) * φ.mass * 2) ^ 2 ≤
        4 * ‖chiralHardyVector ψ 4 (by omega) (by norm_num : (1 / 4 : ℝ) < 1 / 2)‖ ^ 2 *
          ‖chiralHardyVector ψ.reflect 4 (by omega) (by norm_num : (1 / 4 : ℝ) < 1 / 2)‖ ^ 2 := by
    rw [h4_half] at hlo
    have hnn : 0 ≤ (3 * (2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) / (16 * IQ) * φ.mass * 2 := by
      have : 0 < IQ := hIQ_pos
      positivity
    exact (pow_le_pow_left₀ hnn hlo 2).trans_eq (by ring)
  have hrhs_le :
      4 * ‖chiralHardyVector ψ 4 (by omega) (by norm_num : (1 / 4 : ℝ) < 1 / 2)‖ ^ 2 *
          ‖chiralHardyVector ψ.reflect 4 (by omega) (by norm_num : (1 / 4 : ℝ) < 1 / 2)‖ ^ 2 ≤
        (12 / Real.pi ^ 2) * (E1 * E2) := by
    rw [h4_half] at hhi1 hhi2
    have hmul := mul_le_mul hhi1 hhi2 (sq_nonneg _) (by positivity)
    have hmul4 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 4)
    refine (le_of_eq (by ring)).trans (hmul4.trans (le_of_eq ?_))
    dsimp only [E1, E2]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrew :
        4 * (((3 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) / (2 * Real.pi) * 2 * E1) *
            ((3 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) / (2 * Real.pi) * 2 * E2)) =
          (4 * ((3 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) ^ 2 / Real.pi ^ 2) * (E1 * E2) := by
      field_simp [hpi_ne]
    rw [hrew, h3_sq]
    ring
  have hlhs_ge :
      (1 / (192 * IQ ^ 2)) * φ.mass ^ 2 ≤
        ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) / (16 * IQ) * φ.mass * 2) ^ 2 := by
    have hrew :
        ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) / (16 * IQ) * φ.mass * 2) ^ 2 =
          ((9 / (64 * IQ ^ 2)) * φ.mass ^ 2) *
            (((2 / 9 : ℝ) ^ ((1 + 2 * (1 / 4 : ℝ)) / 2)) ^ 2) := by
      field_simp [hIQ_pos.ne']; ring
    rw [hrew]
    have hm := mul_le_mul_of_nonneg_left h29_sq
      (by positivity : 0 ≤ (9 / (64 * IQ ^ 2)) * φ.mass ^ 2)
    refine (le_of_eq ?_).trans hm
    field_simp [hIQ_pos.ne']; ring
  have hcomb : (1 / (192 * IQ ^ 2)) * φ.mass ^ 2 ≤ (12 / Real.pi ^ 2) * (E1 * E2) :=
    hlhs_ge.trans (hlo_sq.trans hrhs_le)
  have hmult := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.pi ^ 2 / 12)
  refine (le_of_eq ?_).trans (hmult.trans_eq ?_)
  · field_simp [hIQ_pos.ne']; ring
  · field_simp [Real.pi_pos.ne']

/-- **Explicit profile-adaptive Euler–Sobolev Hilbert–Schmidt Goldbach error bound:**
for every `N = k + 2 ≥ 4`, every nonzero left-chiral profile `ψ : CentralProfile`, and every
Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, the squared weighted Goldbach error is bounded
explicitly in terms of the second-order Euler–Sobolev energies of `ψ` and `ψ.reflect`. -/
theorem adaptive_chiral_error_sq_le_eulerSq_mul_hsNormSq {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ : CentralProfile} (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let T := unconditionalHardyOperator hN ha hab.le hb
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ^ 2 ≤
      ((9 : ℝ) ^ (1 - 2 * a) / (2 * Real.pi ^ 2)) *
        (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2) *
        (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ.reflect u) ^ 2) *
        ((k + 2 : ℕ) : ℝ) ^ (4 * a) *
        ContinuousLinearMap.hsNormSq T := by
  dsimp only
  have hbase := chiral_goldbach_error_sq_le_two_mul_norm_sq_hsNormSq hN hleft hnz ha hab hb
  dsimp only at hbase
  have ha_half : a ≤ 1 / 2 := le_of_lt (lt_trans hab hb)
  have h1 := chiralHardyVector_norm_sq_le_eulerSq ψ (N := k + 2) (by omega) hab ha_half
  have h2 := chiralHardyVector_norm_sq_le_eulerSq ψ.reflect (N := k + 2) (by omega) hab ha_half
  have hhs_nn : 0 ≤ ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab.le hb) :=
    ContinuousLinearMap.hsNormSq_nonneg _
  have hmul12 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hmul12 (by norm_num : (0 : ℝ) ≤ 2)
  have h3_9 : (3 : ℝ) ^ (1 - 2 * a) * (3 : ℝ) ^ (1 - 2 * a) = (9 : ℝ) ^ (1 - 2 * a) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hN_4a : ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ((k + 2 : ℕ) : ℝ) ^ (2 * a) =
      ((k + 2 : ℕ) : ℝ) ^ (4 * a) := by
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_add hpos]
    congr 1; ring
  refine hbase.trans ?_
  have hassoc :
      2 * ‖chiralHardyVector ψ (k + 2) (by omega) hab‖ ^ 2 *
          ‖chiralHardyVector ψ.reflect (k + 2) (by omega) hab‖ ^ 2 =
        2 * (‖chiralHardyVector ψ (k + 2) (by omega) hab‖ ^ 2 *
          ‖chiralHardyVector ψ.reflect (k + 2) (by omega) hab‖ ^ 2) := by ring
  rw [hassoc]
  refine (mul_le_mul_of_nonneg_right hmul2 hhs_nn).trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have halg :
      2 * ((((3 : ℝ) ^ (1 - 2 * a) / (2 * Real.pi)) * ((k + 2 : ℕ) : ℝ) ^ (2 * a) *
            ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2) *
          (((3 : ℝ) ^ (1 - 2 * a) / (2 * Real.pi)) * ((k + 2 : ℕ) : ℝ) ^ (2 * a) *
            ∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ.reflect u) ^ 2)) =
        (((3 : ℝ) ^ (1 - 2 * a) * (3 : ℝ) ^ (1 - 2 * a)) / (2 * Real.pi ^ 2)) *
          (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ u) ^ 2) *
          (∫ u in Icc (1 / 3 : ℝ) (2 / 3), (realEulerSqCompanion ψ.reflect u) ^ 2) *
          (((k + 2 : ℕ) : ℝ) ^ (2 * a) * ((k + 2 : ℕ) : ℝ) ^ (2 * a)) := by
    field_simp [hpi_ne]
  rw [halg, h3_9, hN_4a]

#print axioms integral_norm_sq_chiralQuadBoundaryTest_eq
#print axioms chiralHardyVector_norm_sq_le_eulerSq
#print axioms universal_leftChiral_eulerSq_coercivity
#print axioms adaptive_chiral_error_sq_le_eulerSq_mul_hsNormSq

end
end GaloisForLFunctions.Goldbach.OddCharacters
