import GaloisForLFunctions.goldbach.OddCharacters.IsotropicChiralSubspaces

/-!
# Polylogarithmic four-edge Hilbert–Schmidt scaling and Witt–inertia kernel dichotomy

Combining the exact four-edge Hilbert–Schmidt formula and infinite-dimensional totally isotropic
chiral subspaces of `unconditionalHardyOperator` (`IsotropicChiralSubspaces`) with modulus-uniform
majorants for the diagonal and Beta-model kernels and spectral rank-nullity establishes:

1. **Modulus-uniform diagonal and Beta-model strip bounds, and `(1 + log N)⁴` Hilbert–Schmidt
   scaling (`hsNormSq_unconditionalHardyOperator_le_polylog`):**
   - `diagonalSeries_uniform_halfPlane_bound`: `‖diagonalSeries N w‖ ≤ D₀(a)` uniformly for all
     `N : ℕ` and `Re w ≥ 2a > 0`.
   - `singularSeries_le_four_mul_twinPrimeConstant_mul_sqrt` and `betaModel_uniform_strip_bound`:
     `singularSeries N ≤ 4 * twinPrimeConstant * √N` for `N ≥ 1`, and because `2a > 1 / 2` across
     `a > stage2StripEdge = 59987 / 160000`, `‖betaModel N s z‖ ≤ K₀(a, b) (1 + |Im s|)(1 + |Im z|)`
     uniformly for all `N ≥ 4` and `Re s, Re z ∈ [a, b]`.
   - `twice_card_odd_dirichletCharacter_eq_totient`, `stage2_characterFeature_log_strip_bound`, and
     `stage2_characterKernel_log_sq_strip_bound`: for `N = n + 1 ≥ 3`, `2 * #{χ mod N | χ.Odd} = φ(N)`,
     cancelling the `2 / φ(N)` prefactor in `characterKernel N` to `1` and bounding
     `‖characterKernel N s z‖ ≤ P₀(a) (1 + log N)² (1 + |Im s|)^(1/4) (1 + |Im z|)^(1/4)`.
   - `hsNormSq_unconditionalHardyOperator_le_polylog`, `norm_unconditionalHardyOperator_le_polylog`,
     and `unconditional_goldbach_error_le_pow_mul_log_sq`: on every closed substrip
     `[a, b] ⊂ (59987 / 160000, 1 / 2)`, `hsNormSq T_{N, a, b} ≤ C_HS(a, b) (1 + log N)⁴` and
     `|correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤ C_{φ, a, b} (k + 2)^(2a) (1 + log (k + 2))²`
     (in particular `O_φ(N^(3/4) (log N)²)` unconditionally at `a = 3 / 8`).

2. **Witt–inertia kernel deficit law and infinite bilateral spectral dichotomy:**
   - `apply_eq_zero_of_isotropic_orthogonal_neg` and `apply_eq_zero_of_isotropic_orthogonal_pos`:
     for any compact symmetric operator `S`, an isotropic vector `Re ⟪w, S w⟫_ℂ = 0` orthogonal to
     all negative (or all positive) eigenvectors satisfies `S w = 0`.
   - `finrank_isotropic_le_finrank_inf_ker_add_neg` and `finrank_isotropic_le_finrank_inf_ker_add_pos`:
     for any finite-dimensional isotropic subspace `U`, if the negative (or positive) eigen-indices
     lie in a finite set `F`, then `finrank ℂ U ≤ finrank ℂ (U ⊓ ker S) + F.card`.
   - `unconditionalHardyOperator_infinite_chiral_ker_or_infinite_bilateral_spectrum`: at every
     `N ≥ 4` and `[a, b] ⊂ (59987 / 160000, 1 / 2)`, either `T_{N, a, b}` admits both infinitely
     many strictly positive and infinitely many strictly negative eigen-indices (with squared sum
     `≤ C_HS(a, b) (1 + log N)⁴`), or both `leftChiralSubspace N ⊓ ker T_{N, a, b}` and
     `rightChiralSubspace N ⊓ ker T_{N, a, b}` are infinite-dimensional over `ℂ`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex _root_.RHTower Set Finset MeasureTheory Filter HTGeometry BezoutValuationIncidence
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.CubicEisenstein
open scoped ComplexConjugate InnerProductSpace Topology Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance instDecidableOddCharPolylogInertia (M : ℕ) :
    DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

local instance (priority := high) instInnerHardySpacePolylogInertia (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-! ## Part I: Modulus-uniform diagonal & Beta-model bounds, and `(1 + log N)⁴` HS scaling -/

/-- **Modulus-uniform diagonal series bound:** dropping the coprimality indicator bounds
`‖diagonalSeries N w‖` on `Re w ≥ a > 0` by `D₀(a) = ∑' k, ‖LSeries.term (diagonalCoefficient 1) (1 + a) k‖`,
independently of `N`. -/
theorem diagonalSeries_uniform_halfPlane_bound {a : ℝ} (ha : 0 < a) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (N : ℕ) (w : ℂ), a ≤ w.re → ‖diagonalSeries N w‖ ≤ D₀ := by
  have hsum1 : LSeriesSummable (diagonalCoefficient 1) ((1 + a : ℝ) : ℂ) :=
    diagonalSeries_summable 1 (by simp; exact ha)
  refine ⟨∑' k : ℕ, ‖LSeries.term (diagonalCoefficient 1) ((1 + a : ℝ) : ℂ) k‖,
    tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro N w hw
  have hsumN : LSeriesSummable (diagonalCoefficient N) ((1 + a : ℝ) : ℂ) :=
    diagonalSeries_summable N (by simp; exact ha)
  have h1 := HTGeometry.norm_LSeries_le_tsum_term hsumN
    (z := 1 + w) (by simp [Complex.add_re]; linarith only [hw])
  refine h1.trans (Summable.tsum_le_tsum (fun k => ?_) hsumN.norm hsum1.norm)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  simp only [LSeries.term_of_ne_zero hk.ne', norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [diagonalCoefficient, diagonalCoefficient, if_pos (Nat.coprime_one_right k)]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma sq_pred_div_sub_two_le_self {p : ℕ} (hp : 4 ≤ p) :
    (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ (p : ℝ) := by
  have hp_real : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hden : 0 < ((p : ℝ) - 2) ^ 2 := sq_pos_of_pos (by linarith only [hp_real])
  rw [div_pow, div_le_iff₀ hden]
  have hpoly : (p : ℝ) * ((p : ℝ) - 2) ^ 2 - ((p : ℝ) - 1) ^ 2 =
      ((p : ℝ) - 4) * ((p : ℝ) ^ 2 - (p : ℝ) + 2) + 7 := by ring
  have hquad : 0 < (p : ℝ) ^ 2 - (p : ℝ) + 2 := by nlinarith only [hp_real]
  have hdiff : 0 ≤ ((p : ℝ) - 4) * ((p : ℝ) ^ 2 - (p : ℝ) + 2) + 7 := by
    have hsub : 0 ≤ (p : ℝ) - 4 := by linarith only [hp_real]
    positivity
  linarith only [hpoly, hdiff]

private lemma prod_oddFactors_le_self {N : ℕ} (hN : 1 ≤ N) :
    (∏ p ∈ oddFactors N, (p : ℝ)) ≤ (N : ℝ) := by
  have hsub : oddFactors N ⊆ N.primeFactors := Finset.filter_subset _ _
  have hprod_le : (∏ p ∈ oddFactors N, p) ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
  have hdvd : (∏ p ∈ N.primeFactors, p) ≤ N :=
    Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hnat : (∏ p ∈ oddFactors N, p) ≤ N := hprod_le.trans hdvd
  simpa only [Nat.cast_prod] using (show ((∏ p ∈ oddFactors N, p : ℕ) : ℝ) ≤ (N : ℝ) by
    exact_mod_cast hnat)

/-- **Sub-square-root bound on the Goldbach singular series:** for every `N ≥ 1`,
`singularSeries N ≤ 4 * twinPrimeConstant * √N`. -/
theorem singularSeries_le_four_mul_twinPrimeConstant_mul_sqrt {N : ℕ} (hN : 1 ≤ N) :
    singularSeries N ≤ 4 * twinPrimeConstant * Real.sqrt (N : ℝ) := by
  let P : ℝ := ∏ p ∈ oddFactors N, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hterm_nn : ∀ p ∈ oddFactors N, 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    have h1 : 0 ≤ (p : ℝ) - 1 := by linarith only [hp2]
    have h2 : 0 < (p : ℝ) - 2 := by linarith only [hp2]
    exact div_nonneg h1 h2.le
  have hP_nn : 0 ≤ P := Finset.prod_nonneg hterm_nn
  have hP_sq : P ^ 2 ≤ 4 * (N : ℝ) := by
    dsimp only [P]
    rw [← Finset.prod_pow]
    by_cases h3 : 3 ∈ oddFactors N
    · rw [← Finset.mul_prod_erase (oddFactors N) _ h3]
      have h3_val : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
      rw [h3_val]
      have herase_le :
          (∏ p ∈ (oddFactors N).erase 3, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
            ∏ p ∈ (oddFactors N).erase 3, (p : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun p hp => ?_
        obtain ⟨hne3, hmem⟩ := Finset.mem_erase.mp hp
        have hp2 : 2 < p := (mem_filter.mp hmem).2
        exact sq_pred_div_sub_two_le_self (by omega)
      have herase_sub : (∏ p ∈ (oddFactors N).erase 3, (p : ℝ)) ≤
          ∏ p ∈ oddFactors N, (p : ℝ) := by
        have hnat : (∏ p ∈ (oddFactors N).erase 3, p) ≤ ∏ p ∈ oddFactors N, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 3 _) fun p hp _ => by
            have hp2 : 2 < p := (mem_filter.mp hp).2
            omega
        simpa only [Nat.cast_prod] using
          (show ((∏ p ∈ (oddFactors N).erase 3, p : ℕ) : ℝ) ≤
            ((∏ p ∈ oddFactors N, p : ℕ) : ℝ) by exact_mod_cast hnat)
      have htot := (herase_le.trans herase_sub).trans (prod_oddFactors_le_self hN)
      linarith only [htot]
    · have hall_le :
          (∏ p ∈ oddFactors N, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2) ≤
            ∏ p ∈ oddFactors N, (p : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun p hp => ?_
        have hp2 : 2 < p := (mem_filter.mp hp).2
        have hne3 : p ≠ 3 := fun heq => h3 (heq ▸ hp)
        exact sq_pred_div_sub_two_le_self (by omega)
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have htot := hall_le.trans (prod_oddFactors_le_self hN)
      linarith only [htot, hN_nn]
  have h2sqrt_nn : 0 ≤ 2 * Real.sqrt (N : ℝ) := by positivity
  have h2sqrt_sq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  have hP_le : P ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [← h2sqrt_sq] at hP_sq
    nlinarith only [hP_sq, hP_nn, h2sqrt_nn]
  unfold singularSeries
  calc
    2 * twinPrimeConstant * P
      ≤ 2 * twinPrimeConstant * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hP_le (mul_nonneg zero_le_two twinPrimeConstant_pos.le)
    _ = 4 * twinPrimeConstant * Real.sqrt (N : ℝ) := by ring

/-- **Modulus-uniform Beta-model bound on `[a, b] ⊂ (1 / 4, 1 / 2)`:** since `2a > 1 / 2`, the
`N^(-2a)` decay of `(π / N)^(s + z)` dominates `singularSeries N ≤ 4 * C₂ * N^(1/2)`, giving a
modulus-independent strip bound with explicit `N^(1/2 - 2a) ≤ 1` decay. -/
theorem betaModel_uniform_strip_bound {a b : ℝ} (ha : (1 / 4 : ℝ) < a) (hab : a ≤ b)
    (hb : b < 1 / 2) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {N : ℕ}, 4 ≤ N →
      ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
        ‖betaModel N s z‖ ≤
          K₀ * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) * (1 + |s.im|) * (1 + |z.im|) := by
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hb0 : 0 < b := ha0.trans_le hab
  obtain ⟨E, hE, he⟩ := densityEuler_norm_bound (a := 2 * a) (by positivity)
  obtain ⟨G, hG, hg⟩ := signedBetaGammaFactor_strip_bound_lt_half hb
  obtain ⟨Z, hZ, hzeta⟩ := modelZeta_strip_bound_lt_half ha0 hab hb
  refine ⟨16 * twinPrimeConstant * E * Z * G ^ 2,
    by have := twinPrimeConstant_pos; positivity, ?_⟩
  intro N hN s z hs hz
  have hN1 : 1 ≤ N := by omega
  have hn : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnp : 0 < (N : ℝ) := by linarith only [hn]
  have hlo : 2 * a ≤ (s + z).re := by rw [Complex.add_re]; linarith only [hs.1, hz.1]
  have hhi : (s + z).re ≤ 2 * b := by rw [Complex.add_re]; linarith only [hs.2, hz.2]
  have hpi_le : Real.pi / (N : ℝ) ≤ 1 :=
    (div_le_one hnp).mpr (Real.pi_lt_four.le.trans hn)
  have hp : ‖((Real.pi / (N : ℝ) : ℝ) : ℂ) ^ (s + z)‖ ≤ 4 * (N : ℝ) ^ (-(2 * a)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos Real.pi_pos hnp)]
    have hmono : (Real.pi / (N : ℝ)) ^ (s + z).re ≤ (Real.pi / (N : ℝ)) ^ (2 * a) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos Real.pi_pos hnp) hpi_le hlo
    have hrhs : (Real.pi / (N : ℝ)) ^ (2 * a) ≤ 4 * (N : ℝ) ^ (-(2 * a)) := by
      rw [Real.div_rpow Real.pi_pos.le hnp.le, div_eq_mul_inv, ← Real.rpow_neg hnp.le]
      have h1_pi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.two_le_pi]
      have hpi_pow : Real.pi ^ (2 * a) ≤ 4 :=
        ((Real.rpow_le_rpow_of_exponent_le h1_pi (by linarith only [hab, hb])).trans_eq
          (Real.rpow_one _)).trans Real.pi_lt_four.le
      exact mul_le_mul_of_nonneg_right hpi_pow (Real.rpow_nonneg hnp.le _)
    exact hmono.trans hrhs
  have hS_le : singularSeries N * (4 * (N : ℝ) ^ (-(2 * a))) ≤
      16 * twinPrimeConstant * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) := by
    have hss := singularSeries_le_four_mul_twinPrimeConstant_mul_sqrt hN1
    have hsqrt : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(2 * a)) =
        (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnp, sub_eq_add_neg]
    calc
      singularSeries N * (4 * (N : ℝ) ^ (-(2 * a)))
        ≤ (4 * twinPrimeConstant * Real.sqrt (N : ℝ)) * (4 * (N : ℝ) ^ (-(2 * a))) :=
          mul_le_mul_of_nonneg_right hss (by positivity)
      _ = 16 * twinPrimeConstant * (Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(2 * a))) := by ring
      _ = 16 * twinPrimeConstant * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) := by rw [hsqrt]
  have hab_im : 1 + |(s + z).im| ≤ (1 + |s.im|) * (1 + |z.im|) := by
    rw [Complex.add_im]
    linarith only [abs_add_le s.im z.im, mul_nonneg (abs_nonneg s.im) (abs_nonneg z.im)]
  have hh : (1 + |(s + z).im|) ^ (2 * b) ≤ ((1 + |s.im|) * (1 + |z.im|)) ^ (2 * b) :=
    Real.rpow_le_rpow (by positivity) hab_im (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  have hs1 : (1 + |s.im|) ^ (2 * b) ≤ 1 + |s.im| :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg s.im])
      (by linarith only [hb] : 2 * b ≤ 1)).trans_eq (Real.rpow_one _)
  have hz1 : (1 + |z.im|) ^ (2 * b) ≤ 1 + |z.im| :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg z.im])
      (by linarith only [hb] : 2 * b ≤ 1)).trans_eq (Real.rpow_one _)
  have hZ' : ‖riemannZeta (1 - (s + z))‖ ≤ Z * ((1 + |s.im|) * (1 + |z.im|)) :=
    (hzeta (s + z) hlo hhi).trans
      ((mul_le_mul_of_nonneg_left hh hZ).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hs1 hz1 (by positivity) (by positivity)) hZ))
  simp only [betaModel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (singularSeries_pos _)]
  have hS_pos : 0 ≤ singularSeries N := (singularSeries_pos N).le
  have hEZG_nn : 0 ≤ E * (Z * ((1 + |s.im|) * (1 + |z.im|))) * G * G := by positivity
  calc
    singularSeries N * ‖((Real.pi / (N : ℝ) : ℝ) : ℂ) ^ (s + z)‖ * ‖densityEuler N (s + z)‖ *
        ‖riemannZeta (1 - (s + z))‖ * ‖signedBetaGammaFactor s‖ * ‖signedBetaGammaFactor z‖
      ≤ singularSeries N * (4 * (N : ℝ) ^ (-(2 * a))) * E *
          (Z * ((1 + |s.im|) * (1 + |z.im|))) * G * G := by
        gcongr
        · exact he N _ hlo
        · exact hg s (ha0.le.trans hs.1) hs.2
        · exact hg z (ha0.le.trans hz.1) hz.2
    _ = (singularSeries N * (4 * (N : ℝ) ^ (-(2 * a)))) *
          (E * (Z * ((1 + |s.im|) * (1 + |z.im|))) * G * G) := by ring
    _ ≤ (16 * twinPrimeConstant * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a)) *
          (E * (Z * ((1 + |s.im|) * (1 + |z.im|))) * G * G) :=
        mul_le_mul_of_nonneg_right hS_le hEZG_nn
    _ = (16 * twinPrimeConstant * E * Z * G ^ 2) * (N : ℝ) ^ ((1 / 2 : ℝ) - 2 * a) *
          (1 + |s.im|) * (1 + |z.im|) := by ring

/-- **Exact odd-character count:** for every modulus `n + 1 ≥ 3`, exactly half of the `φ(n + 1)`
Dirichlet characters modulo `n + 1` are odd (`2 * #{χ | χ.Odd} = φ(n + 1)`). -/
theorem twice_card_odd_dirichletCharacter_eq_totient {n : ℕ} (hn : 3 ≤ n + 1) :
    2 * (univ.filter fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd).card = (n + 1).totient := by
  have hne : -(1 : (ZMod (n + 1))ˣ) ≠ 1 := by
    intro he
    have hval : (-1 : ZMod (n + 1)) = 1 := by
      simpa only [Units.val_neg, Units.val_one] using congrArg Units.val he
    have h2 : ((2 : ℕ) : ZMod (n + 1)) = 0 := by
      push_cast
      linear_combination -hval
    have hdvd : n + 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n + 1)).mp h2
    have hle : n + 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h := twice_sum_odd_unitCharacter_mul_star n 1 1
  rw [if_pos rfl, if_neg hne, sub_zero] at h
  have hones :
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd),
        χ (↑(1 : (ZMod (n + 1))ˣ) : ZMod (n + 1)) *
          star (χ (↑(1 : (ZMod (n + 1))ˣ) : ZMod (n + 1)))) =
      (((univ.filter fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd).card : ℕ) : ℂ) := by
    simp [Units.val_one]
  rw [hones] at h
  exact_mod_cast h

/-- **Logarithmic `N`-scaling of `characterFeature χ s`** across `a ≤ Re s ≤ 1` (`a > 59987 / 160000`),
with constant `A₀(a)` independent of `N = n + 1`. -/
theorem stage2_characterFeature_log_strip_bound {a : ℝ} (ha : stage2StripEdge < a) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ {n : ℕ}, 4 ≤ n + 1 →
      ∀ χ : DirichletCharacter ℂ (n + 1), χ ≠ 1 →
        ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 →
          ‖characterFeature χ s‖ ≤
            A₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
  have hgap : 0 < a - stage2StripEdge := sub_pos.mpr ha
  refine ⟨8 * pfConst + (32 + 32 * pfConst) / (a - stage2StripEdge),
    by have := pfConst_pos; positivity, ?_⟩
  intro n hN χ hχ s hs hs1
  have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hq0 : 0 < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hq
  have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg hq
  have hR : 1 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith only [abs_nonneg s.im]) (by norm_num)
  have hlog_prod :
      Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ≤
        8 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    rw [Real.log_mul hq0.ne' (by positivity)]
    have hx : |s.im| + 3 ≤ 16 * (1 + |s.im|) := by linarith only [abs_nonneg s.im]
    have hv := log_le_four_rpow_quarter (by positivity : (0 : ℝ) ≤ |s.im| + 3)
    have hw := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hw
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16] at hw
    have ht_log : Real.log (|s.im| + 3) ≤ 8 * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
      linarith only [hv, hw]
    have hn_log : Real.log ((n + 1 : ℕ) : ℝ) ≤
        8 * Real.log ((n + 1 : ℕ) : ℝ) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((n + 1 : ℕ) : ℝ) * 1 ≤
          Real.log ((n + 1 : ℕ) : ℝ) * (1 + |s.im|) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hR hlog_nn
      have hR_nn : 0 ≤ (1 + |s.im|) ^ (1 / 4 : ℝ) := by positivity
      nlinarith only [h1, hlog_nn, hR_nn]
    linarith only [hn_log, ht_log]
  have hw_gt : (139987 / 160000 : ℝ) < (1 / 2 + s : ℂ).re := by
    unfold stage2StripEdge at ha
    norm_num [Complex.add_re]
    linarith only [ha, hs]
  have hw_top : (1 / 2 + s : ℂ).re ≤ 2 := by
    norm_num [Complex.add_re]
    linarith only [hs1]
  have he := stage2_norm_logDeriv_le stage2DirichletZeroFree_unconditional hχ hw_gt hw_top
  have hsub_re : (1 / 2 + s : ℂ).re - 139987 / 160000 = s.re - stage2StripEdge := by
    unfold stage2StripEdge
    norm_num [Complex.add_re]
    ring
  have him_eq : (1 / 2 + s : ℂ).im = s.im := by norm_num [Complex.add_im]
  rw [hsub_re, him_eq] at he
  change ‖characterFeature χ s‖ ≤ _ at he
  have h1_le : (1 : ℝ) ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    have ha1 : (1 : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by linarith only [hlog_nn]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) :=
          mul_le_mul ha1 hR zero_le_one (by positivity)
  have hL1 : pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3)) ≤
      (8 * pfConst) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    calc
      pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))
        ≤ pfConst * (8 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_prod pfConst_pos.le
      _ = (8 * pfConst) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
          ring
  have hnum : 4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))) ≤
      (32 + 32 * pfConst) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ) := by
    linarith only [hL1, h1_le]
  have hfrac :
      4 * (8 + pfConst * Real.log (((n + 1 : ℕ) : ℝ) * (|s.im| + 3))) /
          (s.re - stage2StripEdge) ≤
        (32 + 32 * pfConst) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) *
          (1 + |s.im|) ^ (1 / 4 : ℝ) / (a - stage2StripEdge) :=
    div_le_div₀ (by have := pfConst_pos; positivity) hnum hgap (sub_le_sub_right hs _)
  refine (he.trans (add_le_add hL1 hfrac)).trans_eq ?_
  ring

/-- **`(1 + log N)²` bound on `characterKernel N`** across `a ≤ Re s, Re z ≤ 1` (`a > 59987 / 160000`),
with constant `P₀(a)` independent of `N = n + 1`. -/
theorem stage2_characterKernel_log_sq_strip_bound {a : ℝ} (ha : stage2StripEdge < a) :
    ∃ P₀ : ℝ, 0 ≤ P₀ ∧ ∀ {n : ℕ}, 4 ≤ n + 1 →
      ∀ s z : ℂ, s.re ∈ Icc a 1 → z.re ∈ Icc a 1 →
        ‖characterKernel (n + 1) s z‖ ≤
          P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
            (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
  obtain ⟨A₀, hA₀, hg⟩ := stage2_characterFeature_log_strip_bound ha
  refine ⟨A₀ ^ 2, sq_nonneg A₀, ?_⟩
  intro n hN s z hs hz
  let S_odd := univ.filter (fun χ : DirichletCharacter ℂ (n + 1) => χ.Odd)
  have hcard : 2 * S_odd.card = (n + 1).totient :=
    twice_card_odd_dirichletCharacter_eq_totient (by omega)
  have htot_pos : 0 < ((n + 1).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.succ_pos n))
  have hpref : ‖(2 : ℂ) / ((n + 1).totient : ℂ)‖ * (S_odd.card : ℝ) = 1 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_natCast]
    have hcard_real : 2 * (S_odd.card : ℝ) = ((n + 1).totient : ℝ) := by exact_mod_cast hcard
    field_simp [htot_pos.ne']
    linarith only [hcard_real]
  have hlog_nn : 0 ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    linarith only [Real.log_nonneg h1]
  unfold characterKernel
  rw [norm_mul]
  calc
    ‖(2 : ℂ) / ((n + 1).totient : ℂ)‖ *
        ‖∑ χ ∈ S_odd, characterFeature χ s * star (characterFeature χ z)‖
      ≤ ‖(2 : ℂ) / ((n + 1).totient : ℂ)‖ *
          ∑ χ ∈ S_odd, ‖characterFeature χ s * star (characterFeature χ z)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le ..) (norm_nonneg _)
    _ ≤ ‖(2 : ℂ) / ((n + 1).totient : ℂ)‖ *
          ∑ _χ ∈ S_odd,
            (A₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |s.im|) ^ (1 / 4 : ℝ)) *
              (A₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) * (1 + |z.im|) ^ (1 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hn := odd_ne_principal (mem_filter.mp hχ).2
        rw [norm_mul, norm_star]
        exact mul_le_mul (hg hN χ hn s hs.1 hs.2) (hg hN χ hn z hz.1 hz.2)
          (norm_nonneg _) (by positivity)
    _ = (‖(2 : ℂ) / ((n + 1).totient : ℂ)‖ * (S_odd.card : ℝ)) *
          (A₀ ^ 2 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
            (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = A₀ ^ 2 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
          (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ) := by
        rw [hpref, one_mul]

/-- **Modulus-explicit `(1 + log N)²` strip decay of `quadBoundaryKernel`:** on any closed substrip
`[a, b] ⊂ (59987 / 160000, 1 / 2)`, there exists `B₀(a, b) ≥ 0` independent of `N = n + 1` such that
`‖quadBoundaryKernel (n + 1) s z‖ ≤ B₀(a, b) (1 + log (n + 1))² (1 + |Im s|)⁻¹ (1 + |Im z|)⁻¹`. -/
theorem stage2_quadBoundaryKernel_log_sq_decay {a b : ℝ}
    (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {n : ℕ}, 4 ≤ n + 1 →
      ∀ s z : ℂ, s.re ∈ Icc a b → z.re ∈ Icc a b →
        ‖quadBoundaryKernel (n + 1) s z‖ ≤
          B₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
            quadEdgeDecay s.im * quadEdgeDecay z.im := by
  have ha_quarter : (1 / 4 : ℝ) < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have ha0 : 0 < a := lt_trans (by norm_num) ha_quarter
  obtain ⟨P₀, hP₀, hp⟩ := stage2_characterKernel_log_sq_strip_bound ha
  obtain ⟨D₀, hD₀, hd⟩ := diagonalSeries_uniform_halfPlane_bound (a := 2 * a) (by positivity)
  obtain ⟨K₀, hK₀, hk⟩ := betaModel_uniform_strip_bound ha_quarter hab hb
  let C₀ : ℝ := P₀ + D₀ + K₀
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨16 * C₀, by positivity, ?_⟩
  intro n hN s z hs hz
  have h1_N : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
    linarith only [Real.log_nonneg h1_N]
  have hlog_sq_ge1 : (1 : ℝ) ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    nlinarith only [hlog_ge1]
  have hhs1 : s.re ∈ Icc a 1 := ⟨hs.1, hs.2.trans (by linarith only [hb])⟩
  have hhz1 : z.re ∈ Icc a 1 := ⟨hz.1, hz.2.trans (by linarith only [hb])⟩
  have hP_le : ‖characterKernel (n + 1) s z‖ ≤
      P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by
    have hq_s : (1 + |s.im|) ^ (1 / 4 : ℝ) ≤ 1 + |s.im| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg s.im])
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hq_z : (1 + |z.im|) ^ (1 / 4 : ℝ) ≤ 1 + |z.im| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [abs_nonneg z.im])
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    refine (hp hN s z hhs1 hhz1).trans ?_
    have hmul := mul_le_mul hq_s hq_z (by positivity) (by positivity)
    calc
      P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
          (1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)
        = (P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) *
            ((1 + |s.im|) ^ (1 / 4 : ℝ) * (1 + |z.im|) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) *
            ((1 + |s.im|) * (1 + |z.im|)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = P₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by ring
  have hD_le : ‖diagonalSeries (n + 1) (s + conj z)‖ ≤
      D₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by
    have h0 := hd (n + 1) (s + conj z) (by simp; linarith only [hs.1, hz.1])
    have h1 : (1 : ℝ) ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by
      have ha_s : (1 : ℝ) ≤ 1 + |s.im| := by linarith only [abs_nonneg s.im]
      have ha_z : (1 : ℝ) ≤ 1 + |z.im| := by linarith only [abs_nonneg z.im]
      have h12 : (1 : ℝ) ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) := by
        simpa using mul_le_mul hlog_sq_ge1 ha_s zero_le_one (by positivity)
      simpa using mul_le_mul h12 ha_z zero_le_one (by positivity)
    exact h0.trans ((le_mul_of_one_le_right hD₀ h1).trans_eq (by ring))
  have hK_le : ‖betaModel (n + 1) s (conj z)‖ ≤
      K₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by
    have h0 := hk hN s (conj z) hs (by simpa using hz)
    simp only [Complex.conj_im, abs_neg] at h0
    have hrpow_le1 : (((n + 1 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - 2 * a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1_N (by linarith only [ha_quarter])
    have hrpow_le_log : (((n + 1 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - 2 * a) ≤
        (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := hrpow_le1.trans hlog_sq_ge1
    refine h0.trans ?_
    calc
      K₀ * (((n + 1 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - 2 * a) * (1 + |s.im|) * (1 + |z.im|)
        = (((n + 1 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - 2 * a) *
            (K₀ * (1 + |s.im|) * (1 + |z.im|)) := by ring
      _ ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (K₀ * (1 + |s.im|) * (1 + |z.im|)) :=
          mul_le_mul_of_nonneg_right hrpow_le_log (by positivity)
      _ = K₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 * (1 + |s.im|) * (1 + |z.im|) := by ring
  have hres_le : ‖residualKernel (n + 1) s z‖ ≤
      (C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) * (1 + |s.im|) * (1 + |z.im|) := by
    have htri := norm_sub_le
      (characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z))
      (betaModel (n + 1) s (conj z))
    have htri' := norm_sub_le (characterKernel (n + 1) s z) (diagonalSeries (n + 1) (s + conj z))
    unfold residualKernel
    change ‖characterKernel (n + 1) s z - diagonalSeries (n + 1) (s + conj z) -
      betaModel (n + 1) s (conj z)‖ ≤ _
    refine (htri.trans (add_le_add (htri'.trans (add_le_add hP_le hD_le)) hK_le)).trans_eq ?_
    dsimp only [C₀]
    ring
  have hh : ∀ w : ℂ, 0 ≤ w.re → (1 + |w.im|) / ‖1 + w‖ ^ 2 ≤ 4 * quadEdgeDecay w.im := by
    intro w hw
    have hv : 0 < 1 + |w.im| := by positivity
    have hr := Complex.re_le_norm (1 + w)
    have hi := Complex.abs_im_le_norm (1 + w)
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at hr hi
    have hden : 1 + |w.im| ≤ 2 * ‖1 + w‖ := by linarith only [hr, hi, hw]
    have hnorm_pos : 0 < ‖1 + w‖ := by linarith only [hden, hv]
    have hsq : (1 + |w.im|) ^ 2 ≤ 4 * ‖1 + w‖ ^ 2 := by
      have := pow_le_pow_left₀ hv.le hden 2
      linarith only [this]
    rw [quadEdgeDecay, Real.rpow_neg_one,
      show 4 * (1 + |w.im|)⁻¹ = 4 / (1 + |w.im|) from (div_eq_mul_inv 4 _).symm,
      div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hv]
    linarith only [hsq]
  have h1 := hh s (ha0.le.trans hs.1)
  have h2 := hh (conj z) (by simpa using ha0.le.trans hz.1)
  simp only [Complex.conj_im, abs_neg] at h2
  have hqd_neg : quadEdgeDecay (-z.im) = quadEdgeDecay z.im := by
    simp [quadEdgeDecay]
  rw [hqd_neg] at h2
  have hCL_nn : 0 ≤ C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by positivity
  have hqd_nn : 0 ≤ quadEdgeDecay s.im := Real.rpow_nonneg (by positivity) _
  rw [quadBoundaryKernel, norm_div, norm_mul, norm_pow, norm_pow]
  calc
    ‖residualKernel (n + 1) s z‖ / (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2)
      ≤ ((C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) * (1 + |s.im|) * (1 + |z.im|)) /
          (‖1 + s‖ ^ 2 * ‖1 + conj z‖ ^ 2) :=
        div_le_div_of_nonneg_right hres_le (by positivity)
    _ = (C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) *
          ((1 + |s.im|) / ‖1 + s‖ ^ 2) * ((1 + |z.im|) / ‖1 + conj z‖ ^ 2) := by ring
    _ ≤ (C₀ * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) *
          (4 * quadEdgeDecay s.im) * (4 * quadEdgeDecay z.im) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hCL_nn) h2
          (div_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg hCL_nn (mul_nonneg zero_le_four hqd_nn))
    _ = (16 * C₀) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 *
          quadEdgeDecay s.im * quadEdgeDecay z.im := by ring

/-- **Explicit `(1 + log N)⁴` upper bound on the four-edge Hilbert–Schmidt energy** of
`unconditionalHardyOperator` across `[a, b] ⊂ (59987 / 160000, 1 / 2)`, with constant `C_HS(a, b)`
independent of `N = n + 1`. -/
theorem hsNormSq_unconditionalHardyOperator_le_polylog {a b : ℝ}
    (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ C_HS : ℝ, 0 ≤ C_HS ∧ ∀ (n : ℕ) (hN : 4 ≤ n + 1),
      ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb) ≤
        C_HS * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 4 := by
  obtain ⟨B₀, hB₀, hdecay⟩ := stage2_quadBoundaryKernel_log_sq_decay ha hab hb
  let I₀ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨4 * B₀ ^ 2 * I₀ ^ 2, by positivity, ?_⟩
  intro n hN
  rw [hsNormSq_unconditionalHardyOperator_eq_four_edge_integral hN ha hab hb]
  let L : ℝ := 1 + Real.log ((n + 1 : ℕ) : ℝ)
  have hL_nn : 0 ≤ L := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
    linarith only [Real.log_nonneg h1]
  have hedge : ∀ {σ₁ σ₂ : ℝ}, σ₁ ∈ Icc a b → σ₂ ∈ Icc a b →
      (∫ t₁ : ℝ, ∫ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
      B₀ ^ 2 * L ^ 4 * I₀ ^ 2 := by
    intro σ₁ σ₂ hσ₁ hσ₂
    have hpt : ∀ t₁ t₂ : ℝ,
        ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2 ≤
          (B₀ ^ 2 * L ^ 4 * quadEdgeDecay t₁ ^ 2) * quadEdgeDecay t₂ ^ 2 := by
      intro t₁ t₂
      have hd := hdecay hN (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)
        (by simpa [mellinLine] using hσ₁) (by simpa [mellinLine] using hσ₂)
      simp only [mellinLine_im] at hd
      exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by dsimp only [L]; ring)
    have hinner_le : ∀ t₁ : ℝ,
        (∫ t₂ : ℝ, ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) ≤
          (B₀ ^ 2 * L ^ 4 * I₀) * quadEdgeDecay t₁ ^ 2 := by
      intro t₁
      have hcont₂ : Continuous (fun t₂ : ℝ =>
          ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
        apply continuous_iff_continuousAt.mpr
        intro t₂
        have hs_mem : (mellinLine σ₁ t₁).re ∈ Ioo stage2StripEdge (3 / 2) := by
          simp only [mellinLine_re]
          exact ⟨ha.trans_le hσ₁.1, by linarith only [hσ₁.2, hb]⟩
        have hz_mem : (mellinLine σ₂ t₂).re ∈ Ioo stage2StripEdge (3 / 2) := by
          simp only [mellinLine_re]
          exact ⟨ha.trans_le hσ₂.1, by linarith only [hσ₂.2, hb]⟩
        exact (((stage2_quadBoundaryKernel_continuousAt stage2DirichletZeroFree_unconditional
          hs_mem hz_mem).comp
          (continuousAt_const.prodMk (mellinLine_continuous σ₂).continuousAt)).norm.pow 2)
      have hint₂ : Integrable (fun t₂ : ℝ =>
          ‖quadBoundaryKernel (n + 1) (mellinLine σ₁ t₁) (mellinLine σ₂ t₂)‖ ^ 2) := by
        apply (quadEdgeDecay_sq_line_integrable.const_mul
          (B₀ ^ 2 * L ^ 4 * quadEdgeDecay t₁ ^ 2)).mono' hcont₂.aestronglyMeasurable
        filter_upwards with t₂
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt t₁ t₂
      have h1 := integral_mono hint₂
        (quadEdgeDecay_sq_line_integrable.const_mul (B₀ ^ 2 * L ^ 4 * quadEdgeDecay t₁ ^ 2))
        (hpt t₁)
      rw [integral_const_mul] at h1
      exact h1.trans_eq (by dsimp only [I₀]; ring)
    -- Bound outer integral over `t₁` even without proving measurability of the inner integral,
    -- since `integral_mono_of_nonneg` only needs `0 ≤ᵐ f` and `Integrable g`!
    have houter := integral_mono_of_nonneg
      (Eventually.of_forall fun t₁ => integral_nonneg (fun _ => sq_nonneg _))
      (quadEdgeDecay_sq_line_integrable.const_mul (B₀ ^ 2 * L ^ 4 * I₀))
      (Eventually.of_forall hinner_le)
    rw [integral_const_mul] at houter
    exact houter.trans_eq (by dsimp only [I₀]; ring)
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h1 := hedge ha_mem ha_mem
  have h2 := hedge ha_mem hb_mem
  have h3 := hedge hb_mem ha_mem
  have h4 := hedge hb_mem hb_mem
  dsimp only [L] at h1 h2 h3 h4
  linarith only [h1, h2, h3, h4]

private lemma opNorm_le_sqrt_hsNormSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
    (hHS : S.IsHilbertSchmidt) :
    ‖S‖ ≤ Real.sqrt (ContinuousLinearMap.hsNormSq S) := by
  refine S.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : H := ((‖x‖ : ℂ)⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx,
        inv_mul_cancel₀ hnx.ne']
    have hu_le : ‖S u‖ ≤ Real.sqrt (ContinuousLinearMap.hsNormSq S) :=
      Real.le_sqrt_of_sq_le (RHTower.norm_sq_apply_le_hsNormSq hHS hu_norm)
    have hx_eq : x = (‖x‖ : ℂ) • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnx.ne'), one_smul]
    calc
      ‖S x‖ = ‖S ((‖x‖ : ℂ) • u)‖ := by rw [← hx_eq]
      _ = ‖x‖ * ‖S u‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnx]
      _ ≤ Real.sqrt (ContinuousLinearMap.hsNormSq S) * ‖x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hu_le hnx.le

/-- **Explicit `(1 + log N)²` operator-norm bound** on `unconditionalHardyOperator` across
`[a, b] ⊂ (59987 / 160000, 1 / 2)`. -/
theorem norm_unconditionalHardyOperator_le_polylog {a b : ℝ}
    (ha : stage2StripEdge < a) (hab : a ≤ b) (hb : b < 1 / 2) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ (n : ℕ) (hN : 4 ≤ n + 1),
      ‖unconditionalHardyOperator hN ha hab hb‖ ≤
        C_op * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨C_HS, hC_HS, hbound⟩ := hsNormSq_unconditionalHardyOperator_le_polylog ha hab hb
  refine ⟨Real.sqrt C_HS, Real.sqrt_nonneg _, ?_⟩
  intro n hN
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hL_nn : 0 ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  calc
    ‖unconditionalHardyOperator hN ha hab hb‖
      ≤ Real.sqrt (ContinuousLinearMap.hsNormSq (unconditionalHardyOperator hN ha hab hb)) :=
        opNorm_le_sqrt_hsNormSq (unconditionalHardyOperator_hilbertSchmidt hN ha hab hb)
    _ ≤ Real.sqrt (C_HS * ((1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2) := by
        refine Real.sqrt_le_sqrt ((hbound n hN).trans_eq ?_)
        ring
    _ = Real.sqrt C_HS * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [Real.sqrt_mul hC_HS, Real.sqrt_sq hL_nn]

/-- **Unconditional `N^(2a) (1 + log N)²` Stage-2 Goldbach correlation bound** across every
`a ∈ (59987 / 160000, 1 / 2)` (giving `O_φ(N^(3/4) (log N)²)` at `a = 3 / 8`). -/
theorem unconditional_goldbach_error_le_pow_mul_log_sq (φ : TestWeight)
    {a : ℝ} (ha : stage2StripEdge < a) (ha_half : a < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, 4 ≤ k + 2 →
      |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)| ≤
        C * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * (1 + Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 := by
  let b : ℝ := (a + 1 / 2) / 2
  have hab : a < b := by dsimp only [b]; linarith only [ha_half]
  have hb : b < 1 / 2 := by dsimp only [b]; linarith only [ha_half]
  obtain ⟨C₁, hC₁, herr⟩ := unconditional_goldbach_error_le_hardyOperator φ ha hab hb
  obtain ⟨C₂, hC₂, hop⟩ := norm_unconditionalHardyOperator_le_polylog ha hab.le hb
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  intro k hN
  calc
    |correlation φ (k + 2) - φ.mass * singularSeries (k + 2)|
      ≤ C₁ * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * ‖unconditionalHardyOperator hN ha hab.le hb‖ :=
        herr k hN
    _ ≤ C₁ * ((k + 2 : ℕ) : ℝ) ^ (2 * a) *
          (C₂ * (1 + Real.log ((k + 1 + 1 : ℕ) : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hop (k + 1) hN) (by positivity)
    _ = (C₁ * C₂) * ((k + 2 : ℕ) : ℝ) ^ (2 * a) * (1 + Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 := by
        ring

/-! ## Part II: Witt–inertia kernel deficit law and infinite bilateral spectral dichotomy -/

section WittInertiaKernelLaw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dense_ker_sup_eigenVec' {S : H →L[ℂ] H} [hcpt : Fact (IsCompactOperator S)]
    (hsym : S.IsSymmetric) :
    ((LinearMap.ker (S : H →ₗ[ℂ] H)) ⊔
      Submodule.span ℂ (Set.range (eigenVec S))).topologicalClosure = ⊤ := by
  let K := (LinearMap.ker (S : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec S))
  have hiSup_le : (⨆ μ : ℂ, Module.End.eigenspace (S : H →ₗ[ℂ] H) μ) ≤ K := by
    refine iSup_le fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ
      intro x hx
      have hx0 : S x = 0 := by simpa [Module.End.mem_eigenspace_iff] using hx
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

private lemma ker_orthogonal_eigenVec' {S : H →L[ℂ] H} [Fact (IsCompactOperator S)]
    (hsym : S.IsSymmetric) {x₀ : H} (hx₀ : S x₀ = 0) (i : EigenIndex S) :
    ⟪x₀, eigenVec S i⟫_ℂ = 0 := by
  have hs : ⟪S x₀, eigenVec S i⟫_ℂ = ⟪x₀, S (eigenVec S i)⟫_ℂ := hsym x₀ (eigenVec S i)
  have h1 : ⟪x₀, S (eigenVec S i)⟫_ℂ = 0 := by rw [← hs, hx₀, inner_zero_left]
  rw [apply_eigenVec S i, inner_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_left i.1.2

private lemma span_eigenVec_finset_sum' {S : H →L[ℂ] H} [Fact (IsCompactOperator S)]
    {y : H} (hy : y ∈ Submodule.span ℂ (Set.range (eigenVec S))) :
    ∃ (I₀ : Finset (EigenIndex S)) (α : EigenIndex S → ℂ),
      y = ∑ i ∈ I₀, α i • eigenVec S i := by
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
      have h1 : (∑ i ∈ S₁ ∪ S₂, if i ∈ S₁ then α₁ i • eigenVec S i else 0) =
          ∑ i ∈ S₁, α₁ i • eigenVec S i := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
      have h2 : (∑ i ∈ S₁ ∪ S₂, if i ∈ S₂ then α₂ i • eigenVec S i else 0) =
          ∑ i ∈ S₂, α₂ i • eigenVec S i := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
      rw [h1, h2]
  | smul c z _ hz =>
      obtain ⟨S₀, α, rfl⟩ := hz
      refine ⟨S₀, fun i => c * α i, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]

private lemma apply_eq_zero_of_forall_eigenVec_orth {S : H →L[ℂ] H}
    [hcpt : Fact (IsCompactOperator S)] (hsym : S.IsSymmetric) {w : H}
    (horth : ∀ i : EigenIndex S, ⟪eigenVec S i, w⟫_ℂ = 0) :
    S w = 0 := by
  have hmem : S w ∈ (⨆ μ : ℂ, Module.End.eigenspace (S : H →ₗ[ℂ] H) μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hiSup_le : (⨆ μ : ℂ, Module.End.eigenspace (S : H →ₗ[ℂ] H) μ) ≤
        (LinearMap.ker (S : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec S)) := by
      refine iSup_le fun μ => ?_
      by_cases hμ : μ = 0
      · subst hμ
        intro x hx
        have hx0 : S x = 0 := by simpa [Module.End.mem_eigenspace_iff] using hx
        exact Submodule.mem_sup_left hx0
      · exact fun x hx => Submodule.mem_sup_right (mem_span_eigenVec ⟨μ, hμ⟩ x hx)
    obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.mp (hiSup_le hu)
    have hx₀_eq : S x₀ = 0 := hx₀
    obtain ⟨I₀, α, rfl⟩ := span_eigenVec_finset_sum' hy
    have hx₀_Sw : ⟪x₀, S w⟫_ℂ = 0 := by
      have hs : ⟪x₀, S w⟫_ℂ = ⟪S x₀, w⟫_ℂ := (hsym x₀ w).symm
      rw [hs, hx₀_eq, inner_zero_left]
    rw [inner_add_left, hx₀_Sw, zero_add, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : ⟪eigenVec S i, S w⟫_ℂ = ⟪S (eigenVec S i), w⟫_ℂ := (hsym (eigenVec S i) w).symm
    rw [inner_smul_left, hs, apply_eigenVec S i, inner_smul_left, horth i, mul_zero, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcpt.out hsym] at hmem
  exact hmem

private lemma eigenValue_re_ne_zero {S : H →L[ℂ] H} [Fact (IsCompactOperator S)]
    (hsym : S.IsSymmetric) (i : EigenIndex S) :
    i.1.1.re ≠ 0 := by
  intro hre
  have heq := eigenValue_real hsym i
  rw [hre, Complex.ofReal_zero] at heq
  exact i.1.2 heq.symm

private lemma apply_eq_zero_of_isotropic_orthogonal_sign {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {w : H} (hiso : (⟪w, S w⟫_ℂ).re = 0)
    (horth_side : ∀ i : EigenIndex S, σ * i.1.1.re < 0 → ⟪eigenVec S i, w⟫_ℂ = 0) :
    S w = 0 := by
  classical
  apply apply_eq_zero_of_forall_eigenVec_orth hsym
  intro j
  have hj_ne : σ * j.1.1.re ≠ 0 := by
    have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
    exact mul_ne_zero hσ_ne (eigenValue_re_ne_zero hsym j)
  rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
  · exact horth_side j hj_neg
  · by_contra hne_c
    let c : ℝ := ‖⟪eigenVec S j, w⟫_ℂ‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hne_c
    let lam : ℝ := σ * j.1.1.re
    have hlam_pos : 0 < lam := hj_pos
    let M : ℝ := ‖S‖ * (2 * ‖w‖ + c) + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (c / 2) (lam * (c / 2) ^ 2 / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_le_half : δ ≤ c / 2 := min_le_left _ _
    have hδ_le_frac : δ ≤ lam * (c / 2) ^ 2 / (2 * M) := min_le_right _ _
    let K := (LinearMap.ker (S : H →ₗ[ℂ] H)) ⊔ Submodule.span ℂ (Set.range (eigenVec S))
    have hw_cl : w ∈ closure (K : Set H) := by
      have htop : (K.topologicalClosure : Set H) = Set.univ :=
        congrArg SetLike.coe (dense_ker_sup_eigenVec' hsym)
      rw [Submodule.topologicalClosure_coe] at htop
      rw [htop]
      trivial
    obtain ⟨u, huK, hdist⟩ := Metric.mem_closure_iff.mp hw_cl δ hδ_pos
    rw [dist_eq_norm] at hdist
    obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.mp huK
    have hx₀_eq : S x₀ = 0 := hx₀
    obtain ⟨I₀, α, rfl⟩ := span_eigenVec_finset_sum' hy
    let I_all : Finset (EigenIndex S) := insert j I₀
    let β : EigenIndex S → ℂ := fun i => if i ∈ I₀ then α i else 0
    have hsum_all : (∑ i ∈ I_all, β i • eigenVec S i) = ∑ i ∈ I₀, α i • eigenVec S i := by
      dsimp only [I_all, β]
      by_cases hjI : j ∈ I₀
      · rw [Finset.insert_eq_of_mem hjI]
        refine Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
      · rw [Finset.sum_insert hjI, if_neg hjI, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    let I_pos := I_all.filter (fun i => 0 < σ * i.1.1.re)
    let I_neg := I_all.filter (fun i => ¬ (0 < σ * i.1.1.re))
    let w_pos : H := x₀ + ∑ i ∈ I_pos, β i • eigenVec S i
    let w_neg : H := ∑ i ∈ I_neg, β i • eigenVec S i
    have hu_split : x₀ + (∑ i ∈ I₀, α i • eigenVec S i) = w_pos + w_neg := by
      rw [← hsum_all, ← Finset.sum_filter_add_sum_filter_not I_all (fun i => 0 < σ * i.1.1.re)]
      dsimp only [w_pos, w_neg, I_pos, I_neg]
      abel
    have horth_e : Orthonormal ℂ (eigenVec S) := orthonormal_eigenVec hsym
    have heig_self : ∀ i : EigenIndex S, ⟪eigenVec S i, eigenVec S i⟫_ℂ = 1 := fun i => by
      rw [inner_self_eq_norm_sq_to_K, horth_e.1 i]; norm_num
    have hIneg_lt : ∀ i ∈ I_neg, σ * i.1.1.re < 0 := by
      intro i hi
      have hnot : ¬ (0 < σ * i.1.1.re) := (Finset.mem_filter.mp hi).2
      have hne_i : σ * i.1.1.re ≠ 0 := by
        have hσ_ne : σ ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
        exact mul_ne_zero hσ_ne (eigenValue_re_ne_zero hsym i)
      exact lt_of_le_of_ne (not_lt.mp hnot) hne_i
    have horth_diff : ⟪w - w_pos, w_neg⟫_ℂ = 0 := by
      dsimp only [w_neg]
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [inner_smul_right]
      have hi_lt := hIneg_lt i hi
      have hw_i : ⟪w, eigenVec S i⟫_ℂ = 0 := by
        rw [← inner_conj_symm w (eigenVec S i), horth_side i hi_lt, _root_.map_zero]
      have hx₀_i : ⟪x₀, eigenVec S i⟫_ℂ = 0 := ker_orthogonal_eigenVec' hsym hx₀ i
      have hpos_i : ⟪∑ k ∈ I_pos, β k • eigenVec S k, eigenVec S i⟫_ℂ = 0 := by
        rw [sum_inner]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_pos : 0 < σ * k.1.1.re := (Finset.mem_filter.mp hk).2
        have hki : k ≠ i := fun h => by rw [h] at hk_pos; linarith only [hk_pos, hi_lt]
        rw [inner_smul_left, horth_e.2 hki, mul_zero]
      dsimp only [w_pos]
      rw [inner_sub_left, inner_add_left, hw_i, hx₀_i, hpos_i]
      ring
    have hw_pos_dist : ‖w - w_pos‖ ≤ δ := by
      have hsub_eq : w - (x₀ + ∑ i ∈ I₀, α i • eigenVec S i) = (w - w_pos) - w_neg := by
        rw [hu_split]; abel
      have hpyth : ‖(w - w_pos) - w_neg‖ ^ 2 = ‖w - w_pos‖ ^ 2 + ‖w_neg‖ ^ 2 := by
        have hre1 : (⟪(w - w_pos) - w_neg, (w - w_pos) - w_neg⟫_ℂ).re =
            ‖(w - w_pos) - w_neg‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((w - w_pos) - w_neg)
        have hre2 : (⟪w - w_pos, w - w_pos⟫_ℂ).re = ‖w - w_pos‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (w - w_pos)
        have hre3 : (⟪w_neg, w_neg⟫_ℂ).re = ‖w_neg‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) w_neg
        have horth_rev : ⟪w_neg, w - w_pos⟫_ℂ = 0 := by
          rw [← inner_conj_symm w_neg (w - w_pos), horth_diff, _root_.map_zero]
        have hexp : ⟪(w - w_pos) - w_neg, (w - w_pos) - w_neg⟫_ℂ =
            ⟪w - w_pos, w - w_pos⟫_ℂ - ⟪w - w_pos, w_neg⟫_ℂ -
              (⟪w_neg, w - w_pos⟫_ℂ - ⟪w_neg, w_neg⟫_ℂ) := by
          rw [inner_sub_left, inner_sub_right (w - w_pos) (w - w_pos) w_neg,
            inner_sub_right w_neg (w - w_pos) w_neg]
        rw [horth_diff, horth_rev, sub_zero, zero_sub, sub_neg_eq_add] at hexp
        have hexp_re := congrArg Complex.re hexp
        rw [Complex.add_re, hre1, hre2, hre3] at hexp_re
        exact hexp_re
      have hsq_lt : ‖w - w_pos‖ ^ 2 ≤ δ ^ 2 := by
        have h1 : ‖w - (x₀ + ∑ i ∈ I₀, α i • eigenVec S i)‖ ^ 2 ≤ δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
        rw [hsub_eq, hpyth] at h1
        have hnn : 0 ≤ ‖w_neg‖ ^ 2 := sq_nonneg _
        linarith only [h1, hnn]
      nlinarith only [hsq_lt, norm_nonneg (w - w_pos), hδ_pos.le]
    have hj_mem_pos : j ∈ I_pos :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self j I₀, hj_pos⟩
    have hinner_j : ⟪eigenVec S j, w_pos⟫_ℂ = β j := by
      dsimp only [w_pos]
      have hxj : ⟪eigenVec S j, x₀⟫_ℂ = 0 := by
        rw [← inner_conj_symm (eigenVec S j) x₀, ker_orthogonal_eigenVec' hsym hx₀ j,
          _root_.map_zero]
      rw [inner_add_right, hxj, zero_add, inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, heig_self j, mul_one]
      · intro k _ hkj
        rw [inner_smul_right, horth_e.2 (Ne.symm hkj), mul_zero]
      · intro hnot
        exact absurd hj_mem_pos hnot
    have hβj_lower : c / 2 ≤ ‖β j‖ := by
      have hdiff_j : ‖⟪eigenVec S j, w⟫_ℂ - β j‖ ≤ δ := by
        rw [← hinner_j, ← inner_sub_right]
        calc
          ‖⟪eigenVec S j, w - w_pos⟫_ℂ‖ ≤ ‖eigenVec S j‖ * ‖w - w_pos‖ :=
            norm_inner_le_norm _ _
          _ = ‖w - w_pos‖ := by rw [horth_e.1 j, one_mul]
          _ ≤ δ := hw_pos_dist
      have htri : c - ‖β j‖ ≤ ‖⟪eigenVec S j, w⟫_ℂ - β j‖ := norm_sub_norm_le _ _
      linarith only [hdiff_j, htri, hδ_le_half]
    have hquad_pos : lam * (c / 2) ^ 2 ≤ σ * (⟪w_pos, S w_pos⟫_ℂ).re := by
      have hSw : S w_pos = ∑ k ∈ I_pos, (β k * k.1.1) • eigenVec S k := by
        dsimp only [w_pos]
        rw [map_add, hx₀_eq, zero_add, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, apply_eigenVec S k, smul_smul]
      have hx₀_Sw : ⟪x₀, S w_pos⟫_ℂ = 0 := by
        rw [hSw, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [inner_smul_right, ker_orthogonal_eigenVec' hsym hx₀ k, mul_zero]
      have hsum_Sw : ⟪∑ i ∈ I_pos, β i • eigenVec S i, S w_pos⟫_ℂ =
          ∑ i ∈ I_pos, ((i.1.1.re * ‖β i‖ ^ 2 : ℝ) : ℂ) := by
        rw [hSw, sum_inner]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · have hi_re : (i.1.1 : ℂ) = (i.1.1.re : ℂ) := (eigenValue_real hsym i).symm
          rw [inner_smul_left, inner_smul_right, heig_self i, mul_one, ← mul_assoc,
            mul_comm (conj (β i)) (β i), Complex.mul_conj, Complex.normSq_eq_norm_sq, hi_re]
          simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_re]
          ring
        · intro k _ hki
          rw [inner_smul_left, inner_smul_right, horth_e.2 (Ne.symm hki), mul_zero, mul_zero]
        · intro hnot
          exact absurd hi hnot
      have hre_eq : (⟪w_pos, S w_pos⟫_ℂ).re = ∑ i ∈ I_pos, i.1.1.re * ‖β i‖ ^ 2 := by
        change (⟪x₀ + ∑ i ∈ I_pos, β i • eigenVec S i, S w_pos⟫_ℂ).re = _
        rw [inner_add_left, hx₀_Sw, zero_add, hsum_Sw, ← Complex.ofReal_sum, Complex.ofReal_re]
      rw [hre_eq, Finset.mul_sum]
      have hsingle : (σ * j.1.1.re) * ‖β j‖ ^ 2 ≤
          ∑ i ∈ I_pos, σ * (i.1.1.re * ‖β i‖ ^ 2) := by
        have hpt := Finset.single_le_sum
          (f := fun i : EigenIndex S => σ * (i.1.1.re * ‖β i‖ ^ 2))
          (fun i hi => by
            have hip : 0 < σ * i.1.1.re := (Finset.mem_filter.mp hi).2
            have heq_i : σ * (i.1.1.re * ‖β i‖ ^ 2) = (σ * i.1.1.re) * ‖β i‖ ^ 2 := by ring
            rw [heq_i]
            positivity)
          hj_mem_pos
        linarith only [hpt]
      have hle_j : lam * (c / 2) ^ 2 ≤ (σ * j.1.1.re) * ‖β j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβj_lower 2) hlam_pos.le
      exact hle_j.trans hsingle
    have hquad_upper : σ * (⟪w_pos, S w_pos⟫_ℂ).re < lam * (c / 2) ^ 2 := by
      have habs_σ : |σ| = 1 := by
        have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
        nlinarith only [this, abs_nonneg σ]
      have hw_pos_norm : ‖w_pos‖ ≤ ‖w‖ + δ := by
        have h1 : ‖w_pos‖ - ‖w‖ ≤ ‖w_pos - w‖ := norm_sub_norm_le w_pos w
        rw [norm_sub_rev] at h1
        linarith only [h1, hw_pos_dist]
      have hdiff_inner : ⟪w_pos, S w_pos⟫_ℂ - ⟪w, S w⟫_ℂ =
          ⟪w_pos - w, S w_pos⟫_ℂ + ⟪w, S (w_pos - w)⟫_ℂ := by
        rw [inner_sub_left, map_sub, inner_sub_right]
        ring
      have hre_le : |(⟪w_pos, S w_pos⟫_ℂ).re| ≤ δ * ‖S‖ * (2 * ‖w‖ + c) := by
        have hre_diff : (⟪w_pos, S w_pos⟫_ℂ).re = (⟪w_pos, S w_pos⟫_ℂ - ⟪w, S w⟫_ℂ).re := by
          rw [Complex.sub_re, hiso, sub_zero]
        rw [hre_diff]
        calc
          |(⟪w_pos, S w_pos⟫_ℂ - ⟪w, S w⟫_ℂ).re|
            ≤ ‖⟪w_pos, S w_pos⟫_ℂ - ⟪w, S w⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖⟪w_pos - w, S w_pos⟫_ℂ‖ + ‖⟪w, S (w_pos - w)⟫_ℂ‖ := by
              rw [hdiff_inner]; exact norm_add_le _ _
          _ ≤ ‖w_pos - w‖ * ‖S w_pos‖ + ‖w‖ * ‖S (w_pos - w)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖w_pos - w‖ * (‖S‖ * ‖w_pos‖) + ‖w‖ * (‖S‖ * ‖w_pos - w‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (S.le_opNorm w_pos) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (S.le_opNorm (w_pos - w)) (norm_nonneg _))
          _ = ‖w - w_pos‖ * ‖S‖ * (‖w_pos‖ + ‖w‖) := by
              rw [norm_sub_rev w_pos w]; ring
          _ ≤ δ * ‖S‖ * (2 * ‖w‖ + c) := by
              have hsum_w : ‖w_pos‖ + ‖w‖ ≤ 2 * ‖w‖ + c := by
                linarith only [hw_pos_norm, hδ_le_half, hc_pos]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right hw_pos_dist (norm_nonneg S))
                hsum_w (by positivity) (by positivity)
      calc
        σ * (⟪w_pos, S w_pos⟫_ℂ).re
          ≤ |σ * (⟪w_pos, S w_pos⟫_ℂ).re| := le_abs_self _
        _ = |(⟪w_pos, S w_pos⟫_ℂ).re| := by rw [abs_mul, habs_σ, one_mul]
        _ ≤ δ * ‖S‖ * (2 * ‖w‖ + c) := hre_le
        _ < δ * M := by
            dsimp only [M]
            nlinarith only [hδ_pos]
        _ ≤ (lam * (c / 2) ^ 2 / (2 * M)) * M :=
            mul_le_mul_of_nonneg_right hδ_le_frac hM_pos.le
        _ = lam * (c / 2) ^ 2 / 2 := by
            field_simp [hM_pos.ne']
        _ < lam * (c / 2) ^ 2 := by
            have hpos_prod : 0 < lam * (c / 2) ^ 2 := by positivity
            linarith only [hpos_prod]
    linarith only [hquad_pos, hquad_upper]

/-- **One-sided isotropic orthogonal kernel law (negative side):** if `Re ⟪w, S w⟫_ℂ = 0` and `w`
is orthogonal to all negative eigenvectors of a compact symmetric operator `S`, then `S w = 0`. -/
theorem apply_eq_zero_of_isotropic_orthogonal_neg {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric)
    {w : H} (hiso : (⟪w, S w⟫_ℂ).re = 0)
    (horth_neg : ∀ i : EigenIndex S, i.1.1.re < 0 → ⟪eigenVec S i, w⟫_ℂ = 0) :
    S w = 0 :=
  apply_eq_zero_of_isotropic_orthogonal_sign hsym (σ := 1) (by norm_num) hiso
    (fun i hi => horth_neg i (by simpa only [one_mul] using hi))

/-- **One-sided isotropic orthogonal kernel law (positive side):** if `Re ⟪w, S w⟫_ℂ = 0` and `w`
is orthogonal to all positive eigenvectors of a compact symmetric operator `S`, then `S w = 0`. -/
theorem apply_eq_zero_of_isotropic_orthogonal_pos {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric)
    {w : H} (hiso : (⟪w, S w⟫_ℂ).re = 0)
    (horth_pos : ∀ i : EigenIndex S, 0 < i.1.1.re → ⟪eigenVec S i, w⟫_ℂ = 0) :
    S w = 0 :=
  apply_eq_zero_of_isotropic_orthogonal_sign hsym (σ := -1) (by norm_num) hiso
    (fun i hi => horth_pos i (by linarith only [hi]))

/-- **Witt–inertia kernel dimension inequality (negative spectral bound):** for any
finite-dimensional `ℂ`-subspace `U ≤ H` on which `Re ⟪u, S u⟫_ℂ = 0`, if all negative eigen-indices
of `S` lie in `F : Finset (EigenIndex S)`, then
`finrank ℂ U ≤ finrank ℂ ↥(U ⊓ LinearMap.ker S) + F.card`. -/
theorem finrank_isotropic_le_finrank_inf_ker_add_neg {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hiso : ∀ u ∈ U, (⟪u, S u⟫_ℂ).re = 0)
    (F : Finset (EigenIndex S))
    (hF : ∀ i : EigenIndex S, i.1.1.re < 0 → i ∈ F) :
    Module.finrank ℂ U ≤
      Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) + F.card := by
  let Φ : U →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun u i => ⟪eigenVec S i.1, (u : H)⟫_ℂ
      map_add' := fun u v => by ext i; exact inner_add_right _ _ _
      map_smul' := fun c u => by ext i; exact inner_smul_right _ _ _ }
  have hker_sub : ∀ u : ↥(LinearMap.ker Φ),
      ((u : U) : H) ∈ U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H) := by
    intro u
    refine ⟨u.1.2, ?_⟩
    change S ((u : U) : H) = 0
    apply apply_eq_zero_of_isotropic_orthogonal_neg hsym (hiso _ u.1.2)
    intro i hi
    have hzero : Φ u.1 ⟨i, hF i hi⟩ = 0 := congrFun u.2 ⟨i, hF i hi⟩
    exact hzero
  let ψ_inj : ↥(LinearMap.ker Φ) →ₗ[ℂ] ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    { toFun := fun u => ⟨((u : U) : H), hker_sub u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ_inj : Function.Injective ψ_inj := fun u₁ u₂ h =>
    Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) → H) h))
  haveI : FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hker_le : Module.finrank ℂ ↥(LinearMap.ker Φ) ≤
      Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrange_le : Module.finrank ℂ ↥(LinearMap.range Φ) ≤ F.card := by
    calc
      Module.finrank ℂ ↥(LinearMap.range Φ) ≤ Module.finrank ℂ (F → ℂ) :=
        Submodule.finrank_le _
      _ = Fintype.card F := Module.finrank_fintype_fun_eq_card ℂ
      _ = F.card := Fintype.card_coe F
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  omega

/-- **Witt–inertia kernel dimension inequality (positive spectral bound):** for any
finite-dimensional `ℂ`-subspace `U ≤ H` on which `Re ⟪u, S u⟫_ℂ = 0`, if all positive eigen-indices
of `S` lie in `F : Finset (EigenIndex S)`, then
`finrank ℂ U ≤ finrank ℂ ↥(U ⊓ LinearMap.ker S) + F.card`. -/
theorem finrank_isotropic_le_finrank_inf_ker_add_pos {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric)
    (U : Submodule ℂ H) [FiniteDimensional ℂ U]
    (hiso : ∀ u ∈ U, (⟪u, S u⟫_ℂ).re = 0)
    (F : Finset (EigenIndex S))
    (hF : ∀ i : EigenIndex S, 0 < i.1.1.re → i ∈ F) :
    Module.finrank ℂ U ≤
      Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) + F.card := by
  let Φ : U →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun u i => ⟪eigenVec S i.1, (u : H)⟫_ℂ
      map_add' := fun u v => by ext i; exact inner_add_right _ _ _
      map_smul' := fun c u => by ext i; exact inner_smul_right _ _ _ }
  have hker_sub : ∀ u : ↥(LinearMap.ker Φ),
      ((u : U) : H) ∈ U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H) := by
    intro u
    refine ⟨u.1.2, ?_⟩
    change S ((u : U) : H) = 0
    apply apply_eq_zero_of_isotropic_orthogonal_pos hsym (hiso _ u.1.2)
    intro i hi
    have hzero : Φ u.1 ⟨i, hF i hi⟩ = 0 := congrFun u.2 ⟨i, hF i hi⟩
    exact hzero
  let ψ_inj : ↥(LinearMap.ker Φ) →ₗ[ℂ] ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    { toFun := fun u => ⟨((u : U) : H), hker_sub u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ_inj : Function.Injective ψ_inj := fun u₁ u₂ h =>
    Subtype.ext (Subtype.ext
      (congrArg (Subtype.val : ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) → H) h))
  haveI : FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hker_le : Module.finrank ℂ ↥(LinearMap.ker Φ) ≤
      Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrange_le : Module.finrank ℂ ↥(LinearMap.range Φ) ≤ F.card := by
    calc
      Module.finrank ℂ ↥(LinearMap.range Φ) ≤ Module.finrank ℂ (F → ℂ) :=
        Submodule.finrank_le _
      _ = Fintype.card F := Module.finrank_fintype_fun_eq_card ℂ
      _ = F.card := Fintype.card_coe F
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  omega

private lemma infinite_isotropic_inf_ker_of_finite_side {S : H →L[ℂ] H}
    [Fact (IsCompactOperator S)] (hsym : S.IsSymmetric)
    (W : Submodule ℂ H) (hiso : ∀ w ∈ W, (⟪w, S w⟫_ℂ).re = 0)
    (hgen : ∀ d : ℕ, ∃ v : Fin (d + 1) → H, (∀ r, v r ∈ W) ∧ LinearIndependent ℂ v)
    (hfin_side :
      (Set.Finite {i : EigenIndex S | i.1.1.re < 0}) ∨
        (Set.Finite {i : EigenIndex S | 0 < i.1.1.re})) :
    ¬ FiniteDimensional ℂ ↥(W ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) := by
  intro hfd
  letI : FiniteDimensional ℂ ↥(W ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) := hfd
  let K := Module.finrank ℂ ↥(W ⊓ LinearMap.ker (S : H →ₗ[ℂ] H))
  rcases hfin_side with hneg | hpos
  · let F := hneg.toFinset
    obtain ⟨v, hvW, hli⟩ := hgen (K + F.card)
    let U : Submodule ℂ H := Submodule.span ℂ (Set.range v)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hvW r)
    haveI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hU_dim : Module.finrank ℂ U = K + F.card + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hU_iso : ∀ u ∈ U, (⟪u, S u⟫_ℂ).re = 0 := fun u hu => hiso u (hUW hu)
    have hineq := finrank_isotropic_le_finrank_inf_ker_add_neg hsym U hU_iso F
      (fun i hi => hneg.mem_toFinset.mpr hi)
    have hsub_le : Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) ≤ K :=
      Submodule.finrank_mono (inf_le_inf_right _ hUW)
    omega
  · let F := hpos.toFinset
    obtain ⟨v, hvW, hli⟩ := hgen (K + F.card)
    let U : Submodule ℂ H := Submodule.span ℂ (Set.range v)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hvW r)
    haveI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    have hU_dim : Module.finrank ℂ U = K + F.card + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hU_iso : ∀ u ∈ U, (⟪u, S u⟫_ℂ).re = 0 := fun u hu => hiso u (hUW hu)
    have hineq := finrank_isotropic_le_finrank_inf_ker_add_pos hsym U hU_iso F
      (fun i hi => hpos.mem_toFinset.mpr hi)
    have hsub_le : Module.finrank ℂ ↥(U ⊓ LinearMap.ker (S : H →ₗ[ℂ] H)) ≤ K :=
      Submodule.finrank_mono (inf_le_inf_right _ hUW)
    omega

end WittInertiaKernelLaw

/-- **Infinite bilateral spectral dichotomy for `unconditionalHardyOperator`:** at every even
Goldbach target `N = k + 2 ≥ 4` and closed substrip `[a, b] ⊂ (59987 / 160000, 1 / 2)`, either
`T_{N, a, b}` possesses both infinitely many strictly positive eigen-indices and infinitely many
strictly negative eigen-indices (counting multiplicity), OR both
`leftChiralSubspace N ⊓ ker T_{N, a, b}` and `rightChiralSubspace N ⊓ ker T_{N, a, b}` are
infinite-dimensional over `ℂ`. -/
theorem unconditionalHardyOperator_infinite_chiral_ker_or_infinite_bilateral_spectrum
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
    (Set.Infinite {i : EigenIndex T | 0 < i.1.1.re} ∧
      Set.Infinite {i : EigenIndex T | i.1.1.re < 0}) ∨
    (¬ FiniteDimensional ℂ
        ↥(leftChiralSubspace (k + 2) (by omega) hab ⊓
          LinearMap.ker (T : hardySpace a b →ₗ[ℂ] hardySpace a b)) ∧
      ¬ FiniteDimensional ℂ
        ↥(rightChiralSubspace (k + 2) (by omega) hab ⊓
          LinearMap.ker (T : hardySpace a b →ₗ[ℂ] hardySpace a b))) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  letI : Fact (IsCompactOperator T) := ⟨unconditionalHardyOperator_compact hN ha hab.le hb⟩
  have ha0 : 0 < a := lt_trans (by unfold stage2StripEdge; norm_num) ha
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  by_cases hboth :
      Set.Infinite {i : EigenIndex T | 0 < i.1.1.re} ∧
        Set.Infinite {i : EigenIndex T | i.1.1.re < 0}
  · exact Or.inl hboth
  · right
    have hfin_side :
        Set.Finite {i : EigenIndex T | i.1.1.re < 0} ∨
          Set.Finite {i : EigenIndex T | 0 < i.1.1.re} := by
      by_cases hpos : Set.Infinite {i : EigenIndex T | 0 < i.1.1.re}
      · left
        have hnot_neg : ¬ Set.Infinite {i : EigenIndex T | i.1.1.re < 0} :=
          fun hneg => hboth ⟨hpos, hneg⟩
        exact Set.not_infinite.mp hnot_neg
      · exact Or.inr (Set.not_infinite.mp hpos)
    constructor
    · apply infinite_isotropic_inf_ker_of_finite_side hsym
        (leftChiralSubspace (k + 2) (by omega) hab)
        (fun w hw => by
          rw [leftChiralSubspace_isotropic hN ha hab hb hw hw, Complex.zero_re])
        (fun d =>
          ⟨fun r => chiralHardyVector (leftChiralPacket d r) (k + 2) (by omega) hab,
            fun r => Submodule.le_topologicalClosure _
              (Submodule.subset_span
                ⟨leftChiralPacket d r, isLeftChiral_leftChiralPacket d r, rfl⟩),
            (bilateralChiralPackets_linearIndependent hN d ha0 hab).comp
              Sum.inl Sum.inl_injective⟩)
        hfin_side
    · apply infinite_isotropic_inf_ker_of_finite_side hsym
        (rightChiralSubspace (k + 2) (by omega) hab)
        (fun w hw => by
          rw [rightChiralSubspace_isotropic hN ha hab hb hw hw, Complex.zero_re])
        (fun d =>
          ⟨fun r => chiralHardyVector (leftChiralPacket d r).reflect (k + 2) (by omega) hab,
            fun r => Submodule.le_topologicalClosure _
              (Submodule.subset_span
                ⟨(leftChiralPacket d r).reflect,
                  (isLeftChiral_leftChiralPacket d r).reflect, rfl⟩),
            (bilateralChiralPackets_linearIndependent hN d ha0 hab).comp
              Sum.inr Sum.inr_injective⟩)
        hfin_side

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.diagonalSeries_uniform_halfPlane_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.singularSeries_le_four_mul_twinPrimeConstant_mul_sqrt
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.betaModel_uniform_strip_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.twice_card_odd_dirichletCharacter_eq_totient
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.stage2_characterFeature_log_strip_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.stage2_characterKernel_log_sq_strip_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.hsNormSq_unconditionalHardyOperator_le_polylog
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.norm_unconditionalHardyOperator_le_polylog
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditional_goldbach_error_le_pow_mul_log_sq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.apply_eq_zero_of_isotropic_orthogonal_neg
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.apply_eq_zero_of_isotropic_orthogonal_pos
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.finrank_isotropic_le_finrank_inf_ker_add_neg
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.finrank_isotropic_le_finrank_inf_ker_add_pos
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unconditionalHardyOperator_infinite_chiral_ker_or_infinite_bilateral_spectrum
