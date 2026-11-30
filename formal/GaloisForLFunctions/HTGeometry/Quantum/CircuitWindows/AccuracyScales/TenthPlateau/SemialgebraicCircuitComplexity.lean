import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SaddleTurnMultiplicity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.CriticalClearance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.Concentration.ExponentialFloor
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # Semi-algebraic operator-norm positivity, cylindrical convex cells, Dyson–Taylor anti-concentration, and Cayley sharpness

This module establishes the semi-algebraic geometry of operator-norm circuit approximation balls
and micro-collar envelopes at tolerance `1 / 10`:

1. **Quantifier-free operator-norm characterization via alternating characteristic-polynomial
   coefficients:**
   - `nonneg_of_prod_X_sub_C_iff_alt_coeffs_nonneg` and `opNorm_le_iff_charpoly_altCoeffs_nonneg`:
     for any `X : Matrix ι ι ℂ` (`D = Fintype.card ι`) and `e ≥ 0`,
     `‖X‖ ≤ e ↔ ((e^2 : ℂ) • 1 - Xᴴ * X).PosSemidef` and
     `‖X‖ ≤ e ↔ ∀ k ∈ Finset.Icc 1 D, 0 ≤ (-1)^k * (((e^2 : ℂ) • 1 - Xᴴ * X).charpoly.coeff (D - k)).re`.
2. **`1`D sign-invariant convex cell partition and `δ`-independent min-max operator-norm band bound:**
   - `polynomial_family_signInvariant_convex_cover` and `signDetermined_set_convex_partition`: any
     finite family `Q : α → Polynomial ℝ` of nonzero degree sum `≤ B` partitions `ℝ` into at most
     `2 * B + 1` pairwise-disjoint convex cells of constant strict sign (`< 0`, `= 0`, `> 0`), so
     every sign-determined set partitions into at most `2 * B + 1` pairwise-disjoint convex pieces.
   - `polyMatrix_minMaxBand_convex_cover`: for degree-`≤ L` polynomial matrix curves indexed by
     `I_tor` (`Θ = Fintype.card I_tor`) against targets indexed by `I_circ` (`K = Fintype.card I_circ`),
     the band `{t : ℝ | minMaxOpNormEnvelope t ∈ Ioc e₀ (e₀ + δ)}` partitions into at most
     `8 * K * Θ * D^2 * L + 1` pairwise-disjoint convex subsets of `ℝ`, independent of `δ` and
     requiring zero semi-concavity.
3. **Fixed-horizon Dyson–Taylor truncation and Gaussian micro-band anti-concentration:**
   - `norm_exp_sub_dysonTaylorSeries_le` and `norm_unitaryEvolution_sub_dysonTaylorPropagator_le`:
     in any complex Banach algebra `𝔸`, the degree-`L` Taylor series of `exp x` has remainder norm
     `≤ ‖x‖^(L + 1) / (L + 1)! * Real.exp ‖x‖`.
   - `dysonTaylorPropagator_line_eq_evalPolyMatrix` and
     `dysonTaylor_band_convex_cover_and_gaussian_bound`: `1`D affine lines of `dysonTaylorPropagator`
     have entrywise polynomial degree `≤ L`, yielding `8 * K * 4^N * L + 1` convex band pieces and
     product-Gaussian micro-band anti-concentration `≤ (8 * K * 4^N * L + 1) * δ / (√(2 π) * c)`.
4. **Continuous `S^1 × (SU(4))^j` `MvPolynomial` system, zero-defect sub-Hilbert clearance, and
   `2^(N + 1)`-crossing unitary Cayley sharpness:**
   - `exists_attained_phaseCircuitMatrixImageAtMost` and
     `continuousCircuit_approx_iff_exists_mvPolynomial_system`: compact attainment on
     `phaseCircuitMatrixImageAtMost N j` and exact existential `MvPolynomial` characterization over
     `ℝ^(32 j + 2)` (`18 * j + 1` manifold equations of degree `≤ 4` and `2^N` PSD inequalities of
     `t`-degree `≤ 2^(N + 1) * L` and gate degree `≤ 2^(N + 1) * (j + 1)`).
   - `gaussian_subhilbert_criticalHeight_tenth_band_prob_zero` and
     `eventually_active_tenth_budget_dim_gt_two_pow`: zero-defect product-Gaussian clearance (`= 0`)
     from `Ioc (1 / 10) (1 / 10 + δ)` (`δ ≤ 1 / 250`) across all sub-Hilbert budgets
     `j ≤ 2^N / (7 * (N + 1))`, forcing `2^N < 15 * j + (2^N - 1)` on every active budget.
   - `cayleyUnitary_tenth_band_exponential_components`: along the linear Hermitian pencil
     `H(t) = H₀ - t • 1`, the exact unitary Cayley curve `(1 - i H(t))(1 + i H(t))⁻¹ ∈ U(2^N)` has
     `≥ 2^N + 1` connected components in `{‖U_Cay(t) + 1‖ ≤ 1 / 10}` and `≥ 2^(N + 1)` connected
     components in `{‖U_Cay(t) + 1‖ ∈ Ioc (1 / 10) (1 / 10 + δ)}` for every `δ ∈ Ioo 0 1`. -/

open Set Filter MeasureTheory ProbabilityTheory Real Topology Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate BigOperators ComplexOrder
namespace GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
open SharpOccupation SharpOccupation.FiniteRecords MaximumIntervals
open WeakBonds PrescribedTimes SpanningDensity.FixedHorizon
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw GaloisForLFunctions.RHTower
noncomputable section

private abbrev Config (N : ℕ) := Fin N → Bool
private abbrev UGroup (N : ℕ) := Matrix.unitaryGroup (Config N) ℂ

/-! ## Section 1: Quantifier-free operator-norm characterization via characteristic-polynomial coefficients -/

section CharpolyPosSemidef

private theorem coeff_X_mul_zero_real (p : Polynomial ℝ) :
    (Polynomial.X * p).coeff 0 = 0 := by
  have h := Polynomial.coeff_X_pow_mul' p 1 0
  rw [pow_one, if_neg (by omega)] at h
  exact h

private theorem prod_X_sub_C_coeff_alt {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ) :
    ∀ m : ℕ,
      (-1 : ℝ) ^ s.card * (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i))).coeff m =
        (-1 : ℝ) ^ m * (∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))).coeff m := by
  induction s using Finset.induction_on with
  | empty =>
      intro m
      simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul]
      cases m with
      | zero => simp
      | succ k => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
      intro m
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      let P_s := ∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i))
      let Q_s := ∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))
      change (-1 : ℝ) ^ (s.card + 1) * ((Polynomial.X - Polynomial.C (μ a)) * P_s).coeff m =
        (-1 : ℝ) ^ m * ((Polynomial.X + Polynomial.C (μ a)) * Q_s).coeff m
      cases m with
      | zero =>
          rw [sub_mul, add_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
            coeff_X_mul_zero_real, coeff_X_mul_zero_real, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, zero_sub, zero_add, pow_zero, one_mul, pow_succ]
          linear_combination μ a * ih 0
      | succ k =>
          rw [sub_mul, add_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
            Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, pow_succ, pow_succ]
          linear_combination (-1 : ℝ) * ih k + μ a * ih (k + 1)

private theorem prod_X_add_C_coeffs_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {μ : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    ∀ m : ℕ, 0 ≤ (∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))).coeff m := by
  induction s using Finset.induction_on with
  | empty =>
      intro m
      rw [Finset.prod_empty]
      cases m with
      | zero => simp
      | succ k => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha]
      have hμa : 0 ≤ μ a := hμ a (Finset.mem_insert_self a s)
      have ih_s := ih (fun i hi => hμ i (Finset.mem_insert_of_mem hi))
      let Q_s := ∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))
      change 0 ≤ ((Polynomial.X + Polynomial.C (μ a)) * Q_s).coeff m
      cases m with
      | zero =>
          rw [add_mul, Polynomial.coeff_add, coeff_X_mul_zero_real, Polynomial.coeff_C_mul,
            zero_add]
          exact mul_nonneg hμa (ih_s 0)
      | succ k =>
          rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          exact add_nonneg (ih_s k) (mul_nonneg hμa (ih_s (k + 1)))

private theorem prod_X_add_C_top_and_vanish {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ : ι → ℝ) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))).coeff s.card = 1 ∧
    ∀ m : ℕ, s.card < m → (∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))).coeff m = 0 := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨by simp, fun m hm => ?_⟩
      cases m with
      | zero => omega
      | succ k => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      let Q_s := ∏ i ∈ s, (Polynomial.X + Polynomial.C (μ i))
      change ((Polynomial.X + Polynomial.C (μ a)) * Q_s).coeff (s.card + 1) = 1 ∧
        ∀ m : ℕ, s.card + 1 < m → ((Polynomial.X + Polynomial.C (μ a)) * Q_s).coeff m = 0
      refine ⟨?_, fun m hm => ?_⟩
      · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          ih.1, ih.2 (s.card + 1) (Nat.lt_succ_self s.card), mul_zero, add_zero]
      · cases m with
        | zero => omega
        | succ k =>
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
              ih.2 k (by omega), ih.2 (k + 1) (by omega), mul_zero, add_zero]

/-- Elementary symmetric / Descartes characterization for real-rooted monic polynomials:
for any finite family `μ : ι → ℝ` (`D = Fintype.card ι`), all roots satisfy `0 ≤ μ i` if and only
if the `D` alternating coefficients `(-1)^k * (∏ i, (X - C (μ i))).coeff (D - k)` (`1 ≤ k ≤ D`)
are nonnegative. -/
theorem nonneg_of_prod_X_sub_C_iff_alt_coeffs_nonneg {ι : Type*} [Fintype ι] (μ : ι → ℝ) :
    (∀ i : ι, 0 ≤ μ i) ↔
      ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
        0 ≤ (-1 : ℝ) ^ k *
          (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))).coeff (Fintype.card ι - k) := by
  classical
  let D := Fintype.card ι
  let P : Polynomial ℝ := ∏ i : ι, (Polynomial.X - Polynomial.C (μ i))
  let Q : Polynomial ℝ := ∏ i : ι, (Polynomial.X + Polynomial.C (μ i))
  have halt_rel (k : ℕ) (hk : k ≤ D) :
      (-1 : ℝ) ^ k * P.coeff (D - k) = Q.coeff (D - k) := by
    have h1 := prod_X_sub_C_coeff_alt Finset.univ μ (D - k)
    rw [Finset.card_univ] at h1
    change (-1 : ℝ) ^ D * P.coeff (D - k) = (-1 : ℝ) ^ (D - k) * Q.coeff (D - k) at h1
    have hpar : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (D - k) * (-1 : ℝ) ^ D := by
      have hsq : (-1 : ℝ) ^ (k + (D - k) + D) = 1 := by
        rw [Nat.add_sub_of_le hk, ← two_mul, pow_mul]
        norm_num
      have hmul : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (D - k) * (-1 : ℝ) ^ D) = 1 := by
        rw [← pow_add, ← pow_add, ← add_assoc]
        exact hsq
      have hself : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination ((-1 : ℝ) ^ (D - k) * (-1 : ℝ) ^ D) * hself - (-1 : ℝ) ^ k * hmul
    calc (-1 : ℝ) ^ k * P.coeff (D - k)
        = (-1 : ℝ) ^ (D - k) * ((-1 : ℝ) ^ D * P.coeff (D - k)) := by rw [hpar]; ring
      _ = (-1 : ℝ) ^ (D - k) * ((-1 : ℝ) ^ (D - k) * Q.coeff (D - k)) := by rw [h1]
      _ = ((-1 : ℝ) ^ (D - k) * (-1 : ℝ) ^ (D - k)) * Q.coeff (D - k) := by ring
      _ = Q.coeff (D - k) := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  constructor
  · intro hμ k hk
    have hk_le : k ≤ D := (Finset.mem_Icc.mp hk).2
    rw [halt_rel k hk_le]
    exact prod_X_add_C_coeffs_nonneg Finset.univ (fun i _ => hμ i) (D - k)
  · intro hcoeff i₀
    by_contra hneg
    push Not at hneg
    let u : ℝ := -μ i₀
    have hu_pos : 0 < u := by dsimp only [u]; linarith only [hneg]
    have heval_zero : Q.eval u = 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [u]
    obtain ⟨htop, hvanish⟩ := prod_X_add_C_top_and_vanish Finset.univ μ
    rw [Finset.card_univ] at htop hvanish
    change Q.coeff D = 1 at htop
    have hdeg_le : Q.natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hvanish
    have heval_sum : Q.eval u = ∑ m ∈ Finset.range (D + 1), Q.coeff m * u ^ m :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le) u
    rw [Finset.sum_range_succ, htop, one_mul] at heval_sum
    have hlow_nn : 0 ≤ ∑ m ∈ Finset.range D, Q.coeff m * u ^ m := by
      refine Finset.sum_nonneg fun m hm => ?_
      have hm_lt : m < D := Finset.mem_range.mp hm
      let k := D - m
      have hk_mem : k ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hmk : D - k = m := by omega
      have hQ_m : 0 ≤ Q.coeff m := by
        rw [← hmk, ← halt_rel k (by omega)]
        exact hcoeff k hk_mem
      exact mul_nonneg hQ_m (pow_nonneg hu_pos.le m)
    have hu_pow_pos : 0 < u ^ D := pow_pos hu_pos D
    linarith only [heval_zero, heval_sum, hlow_nn, hu_pow_pos]

/-- Exact quantifier-free semi-algebraic characterization of the operator-norm ball:
for every finite index type `ι` (`D = Fintype.card ι`), every `X : Matrix ι ι ℂ`, and every
`e ≥ 0`, `‖X‖ ≤ e` holds iff `(e^2 • 1 - Xᴴ * X).PosSemidef`, which holds iff all `D` alternating
characteristic-polynomial coefficients `(-1)^k * (((e^2 • 1 - Xᴴ * X).charpoly).coeff (D - k)).re`
(`1 ≤ k ≤ D`) are nonnegative. -/
theorem opNorm_le_iff_charpoly_altCoeffs_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) {e : ℝ} (he : 0 ≤ e) :
    (‖X‖ ≤ e ↔ ((e ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) - Xᴴ * X).PosSemidef) ∧
    (‖X‖ ≤ e ↔
      ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
        0 ≤ (-1 : ℝ) ^ k *
          ((((e ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) - Xᴴ * X).charpoly.coeff
            (Fintype.card ι - k)).re)) := by
  let S : Matrix ι ι ℂ := Xᴴ * X
  have hS_herm : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  let U_u := hS_herm.eigenvectorUnitary
  let U : Matrix ι ι ℂ := U_u.val
  let lam : ι → ℝ := hS_herm.eigenvalues
  have hS_spec : S = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U :=
    GaloisForLFunctions.HTGeometry.isHermitian_eq_conj_diagonal hS_herm
  have hU_su : star U * U = 1 := (Unitary.mem_iff.mp U_u.2).1
  have hU_us : U * star U = 1 := (Unitary.mem_iff.mp U_u.2).2
  have hconj_S : Uᴴ * S * U = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [← star_eq_conjTranspose, hS_spec]
    calc star U * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U) * U
        = (star U * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (star U * U) := by
            simp only [mul_assoc]
      _ = Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hU_su, one_mul, mul_one]
  have hlam_nn (i : ι) : 0 ≤ lam i := by
    have hpsd : (X * U)ᴴ * (X * U) = Matrix.diagonal (fun j => (lam j : ℂ)) := by
      calc (X * U)ᴴ * (X * U) = Uᴴ * (Xᴴ * X) * U := by
            rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
        _ = Matrix.diagonal (fun j => (lam j : ℂ)) := hconj_S
    have hd := (Matrix.posSemidef_conjTranspose_mul_self (X * U)).diag_nonneg (i := i)
    rw [hpsd, Matrix.diagonal_apply_eq] at hd
    have hre := (Complex.nonneg_iff.mp hd).1
    simpa only [Complex.ofReal_re] using hre
  let μ : ι → ℝ := fun i => e ^ 2 - lam i
  let M : Matrix ι ι ℂ := (e ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) - S
  have hM_spec : M = U * Matrix.diagonal (fun i => (μ i : ℂ)) * star U := by
    dsimp only [M]
    conv_lhs => rw [← hU_us, hS_spec]
    ext a b
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      μ, Complex.ofReal_sub, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hnorm_iff_μ : ‖X‖ ≤ e ↔ ∀ i : ι, 0 ≤ μ i := by
    by_cases hι : Nonempty ι
    · letI := hι
      have hS_norm : ‖S‖ = ‖X‖ ^ 2 := by
        rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self X]
      have hS_diag : ‖S‖ = ‖fun i : ι => (lam i : ℂ)‖ := by
        rw [hS_spec, GaloisForLFunctions.HTGeometry.l2_opNorm_unitary_conj_eq U_u.2,
          Matrix.l2_opNorm_diagonal]
      have hsq_iff : ‖X‖ ≤ e ↔ ‖X‖ ^ 2 ≤ e ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self_iff (norm_nonneg X) he
      rw [hsq_iff, ← hS_norm, hS_diag, pi_norm_le_iff_of_nonneg (sq_nonneg e)]
      refine forall_congr' fun i => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hlam_nn i)]
      dsimp only [μ]
      exact ⟨fun h => sub_nonneg.mpr h, fun h => sub_nonneg.mp h⟩
    · haveI : IsEmpty ι := not_nonempty_iff.mp hι
      have hX0 : X = 0 := Matrix.ext fun i => isEmptyElim i
      rw [hX0, norm_zero]
      exact ⟨fun _ i => isEmptyElim i, fun _ => he⟩
  have hpsd_iff_μ : M.PosSemidef ↔ ∀ i : ι, 0 ≤ μ i := by
    constructor
    · intro hM i
      have hconj_M : Uᴴ * M * U = Matrix.diagonal (fun j => (μ j : ℂ)) := by
        rw [← star_eq_conjTranspose, hM_spec]
        calc star U * (U * Matrix.diagonal (fun j => (μ j : ℂ)) * star U) * U
            = (star U * U) * Matrix.diagonal (fun j => (μ j : ℂ)) * (star U * U) := by
                simp only [mul_assoc]
          _ = Matrix.diagonal (fun j => (μ j : ℂ)) := by rw [hU_su, one_mul, mul_one]
      have hd := (hM.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
      rw [hconj_M, Matrix.diagonal_apply_eq] at hd
      have hre := (Complex.nonneg_iff.mp hd).1
      simpa only [Complex.ofReal_re] using hre
    · intro hμ
      let R : Matrix ι ι ℂ :=
        Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * star U
      have hRR : Rᴴ * R = M := by
        dsimp only [R]
        rw [Matrix.conjTranspose_mul, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        have hD_herm : (Matrix.diagonal fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))ᴴ =
            Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) := by
          ext a b
          by_cases hab : a = b
          · subst hab; simp
          · simp [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
        have hD_sq : Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) =
            Matrix.diagonal (fun i => (μ i : ℂ)) := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ i)]
        rw [hD_herm, hM_spec, star_eq_conjTranspose]
        calc U * Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
              (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ)) *
                Matrix.diagonal (fun i => ((Real.sqrt (μ i) : ℝ) : ℂ))) * Uᴴ := by
                simp only [mul_assoc]
          _ = U * Matrix.diagonal (fun i => (μ i : ℂ)) * Uᴴ := by rw [hD_sq]
      rw [← hRR]
      exact Matrix.posSemidef_conjTranspose_mul_self R
  have hchar : M.charpoly =
      (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))).map Complex.ofRealHom := by
    rw [hM_spec, Matrix.charpoly_mul_comm, ← mul_assoc, hU_su, one_mul, Matrix.charpoly_diagonal,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcoeff_re (m : ℕ) :
      (M.charpoly.coeff m).re = (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))).coeff m := by
    rw [hchar, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
  refine ⟨hnorm_iff_μ.trans hpsd_iff_μ.symm, ?_⟩
  rw [hnorm_iff_μ, nonneg_of_prod_X_sub_C_iff_alt_coeffs_nonneg μ]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  change _ ↔ 0 ≤ (-1 : ℝ) ^ k * (M.charpoly.coeff (Fintype.card ι - k)).re
  rw [hcoeff_re]

end CharpolyPosSemidef

/-! ## Section 2: `1`D sign-invariant convex cell partition and `δ`-independent min-max operator-norm band bound -/

section CylindricalConvexCells

/-- Any finite family `Q : α → Polynomial ℝ` indexed by `F : Finset α` with nonzero degree sum at
most `B` induces a partition of `ℝ` into at most `2 * B + 1` pairwise-disjoint convex cells on
each of which every `Q a` (`a ∈ F`) has constant strict sign (`< 0`, `= 0`, or `> 0`). -/
theorem polynomial_family_signInvariant_convex_cover {α : Type*} [DecidableEq α]
    (F : Finset α) (Q : α → Polynomial ℝ) (B : ℕ)
    (hdeg : (∑ a ∈ F.filter (fun a => Q a ≠ 0), (Q a).natDegree) ≤ B) :
    ∃ cell : Fin (2 * B + 1) → Set ℝ,
      (⋃ m : Fin (2 * B + 1), cell m) = Set.univ ∧
      Pairwise (fun m₁ m₂ => Disjoint (cell m₁) (cell m₂)) ∧
      (∀ m : Fin (2 * B + 1), Convex ℝ (cell m)) ∧
      ∀ m : Fin (2 * B + 1), ∀ a ∈ F,
        (∀ t ∈ cell m, (Q a).eval t < 0) ∨
        (∀ t ∈ cell m, (Q a).eval t = 0) ∨
        (∀ t ∈ cell m, 0 < (Q a).eval t) := by
  classical
  let F_nz := F.filter (fun a => Q a ≠ 0)
  let R_set : Finset ℝ := F_nz.biUnion (fun a => (Q a).roots.toFinset)
  have hp_le : R_set.card ≤ B := by
    calc R_set.card
        ≤ ∑ a ∈ F_nz, (Q a).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ F_nz, Multiset.card (Q a).roots :=
          Finset.sum_le_sum fun a _ => Multiset.toFinset_card_le _
      _ ≤ ∑ a ∈ F_nz, (Q a).natDegree :=
          Finset.sum_le_sum fun a _ => Polynomial.card_roots' (Q a)
      _ ≤ B := hdeg
  have hroot_mem {a : α} {t : ℝ} (ha : a ∈ F) (hQa : Q a ≠ 0) (hev : (Q a).eval t = 0) :
      t ∈ R_set := by
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hQa⟩, ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQa).mpr hev)
  have hconst_of_no_root {I : Set ℝ} (hconv : Convex ℝ I) (hno : ∀ t ∈ I, t ∉ R_set)
      {a : α} (ha : a ∈ F) :
      (∀ t ∈ I, (Q a).eval t < 0) ∨
      (∀ t ∈ I, (Q a).eval t = 0) ∨
      (∀ t ∈ I, 0 < (Q a).eval t) := by
    by_cases hQa : Q a = 0
    · exact Or.inr (Or.inl fun t _ => by simp [hQa])
    · by_cases hI_emp : I = ∅
      · exact Or.inl fun t ht => (hI_emp ▸ ht).elim
      · obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hI_emp
        have hnz : ∀ t ∈ I, (Q a).eval t ≠ 0 := fun t ht hev =>
          hno t ht (hroot_mem ha hQa hev)
        rcases lt_or_gt_of_ne (hnz t₀ ht₀) with hlt0 | hgt0
        · refine Or.inl fun t ht => ?_
          rcases lt_or_gt_of_ne (hnz t ht) with hlt | hgt
          · exact hlt
          · exfalso
            have huIcc_sub : uIcc t₀ t ⊆ I := by
              rw [uIcc_eq_union]
              exact Set.union_subset (hconv.ordConnected.out ht₀ ht) (hconv.ordConnected.out ht ht₀)
            have hmem0 : (0 : ℝ) ∈ Icc (min ((Q a).eval t₀) ((Q a).eval t))
                (max ((Q a).eval t₀) ((Q a).eval t)) :=
              ⟨(min_le_left _ _).trans hlt0.le, hgt.le.trans (le_max_right _ _)⟩
            obtain ⟨z, hz_u, hz_ev⟩ :=
              intermediate_value_uIcc (Q a).continuous.continuousOn hmem0
            exact hnz z (huIcc_sub hz_u) hz_ev
        · refine Or.inr (Or.inr fun t ht => ?_)
          rcases lt_or_gt_of_ne (hnz t ht) with hlt | hgt
          · exfalso
            have huIcc_sub : uIcc t₀ t ⊆ I := by
              rw [uIcc_eq_union]
              exact Set.union_subset (hconv.ordConnected.out ht₀ ht) (hconv.ordConnected.out ht ht₀)
            have hmem0 : (0 : ℝ) ∈ Icc (min ((Q a).eval t₀) ((Q a).eval t))
                (max ((Q a).eval t₀) ((Q a).eval t)) :=
              ⟨(min_le_right _ _).trans hlt.le, hgt0.le.trans (le_max_left _ _)⟩
            obtain ⟨z, hz_u, hz_ev⟩ :=
              intermediate_value_uIcc (Q a).continuous.continuousOn hmem0
            exact hnz z (huIcc_sub hz_u) hz_ev
          · exact hgt
  let p := R_set.card
  by_cases hp0 : p = 0
  · have hR_emp : R_set = ∅ := Finset.card_eq_zero.mp hp0
    let cell : Fin (2 * B + 1) → Set ℝ := fun m => if m.val = 0 then Set.univ else ∅
    refine ⟨cell, ?_, ?_, ?_, ?_⟩
    · ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨⟨0, by omega⟩, by simp [cell]⟩
    · intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      dsimp only [cell] at ht₁ ht₂
      split_ifs at ht₁ ht₂ with h1 h2
      · exact hne (Fin.ext (h1.trans h2.symm))
      · exact ht₂.elim
      · exact ht₁.elim
      · exact ht₁.elim
    · intro m
      dsimp only [cell]; split_ifs
      · exact convex_univ
      · exact convex_empty
    · intro m a ha
      dsimp only [cell]; split_ifs with hm
      · exact hconst_of_no_root convex_univ (fun t _ ht => by simp [hR_emp] at ht) ha
      · exact Or.inl fun _ ht => ht.elim
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    let r : Fin p ↪o ℝ := R_set.orderEmbOfFin rfl
    let cell : Fin (2 * B + 1) → Set ℝ := fun m =>
      if hm_le : m.val ≤ 2 * p then
        if hm_even : m.val % 2 = 0 then
          let k := m.val / 2
          if hk0 : k = 0 then Iio (r ⟨0, hp_pos⟩)
          else if hkp : k < p then Ioo (r ⟨k - 1, by omega⟩) (r ⟨k, hkp⟩)
          else Ioi (r ⟨p - 1, by omega⟩)
        else
          {r ⟨m.val / 2, by omega⟩}
      else ∅
    let cnt (t : ℝ) : ℕ := (Finset.univ.filter (fun j : Fin p => r j ≤ t)).card
    have hcnt_le (t : ℝ) : cnt t ≤ p := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin p)) (fun j => r j ≤ t))
    have hR_iff (t : ℝ) : t ∈ R_set ↔ ∃ j : Fin p, r j = t := by
      constructor
      · intro ht
        have hmem : t ∈ Finset.map r.toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ]
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem R_set rfl j
    have hcnt_Iic (k : ℕ) (hk : k ≤ p) {t : ℝ}
        (hiff : ∀ j : Fin p, r j ≤ t ↔ j.val < k) : cnt t = k := by
      have hset : (Finset.univ.filter fun j : Fin p => r j ≤ t) =
          Finset.univ.filter (fun j : Fin p => j.val < k) := by
        ext j; simp [hiff j]
      dsimp only [cnt]
      rw [hset]
      let emb : Fin k ↪ Fin p := ⟨fun i => ⟨i.val, i.isLt.trans_le hk⟩,
        fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
      have hmap : (Finset.univ.filter fun j : Fin p => j.val < k) = Finset.univ.map emb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcell_id {m : Fin (2 * B + 1)} {t : ℝ} (ht : t ∈ cell m) :
        m.val = if t ∈ R_set then 2 * cnt t - 1 else 2 * cnt t := by
      dsimp only [cell] at ht
      split_ifs at ht with hm_le hm_even hk0 hkp
      · have hnotR : t ∉ R_set := by
          rw [hR_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Iio] at ht
          have h0_le : r ⟨0, hp_pos⟩ ≤ r j :=
            r.map_rel_iff.mpr (show (⟨0, hp_pos⟩ : Fin p) ≤ j from Nat.zero_le j.val)
          linarith only [ht, h0_le]
        have hc0 : cnt t = 0 := hcnt_Iic 0 (Nat.zero_le p) fun j => by
          rw [Set.mem_Iio] at ht
          simp only [Nat.not_lt_zero, iff_false, not_le]
          exact lt_of_lt_of_le ht
            (r.map_rel_iff.mpr (show (⟨0, hp_pos⟩ : Fin p) ≤ j from Nat.zero_le j.val))
        rw [if_neg hnotR, hc0]; omega
      · let k := m.val / 2
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hnotR : t ∉ R_set := by
          rw [hR_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Ioo] at ht
          by_cases hjk : j.val ≤ k - 1
          · have hle : r j ≤ r ⟨k - 1, by omega⟩ := r.map_rel_iff.mpr hjk
            linarith only [ht.1, hle]
          · have hge : r ⟨k, hkp⟩ ≤ r j := r.map_rel_iff.mpr (show k ≤ j.val by omega)
            linarith only [ht.2, hge]
        have hck : cnt t = k := hcnt_Iic k hkp.le fun j => by
          rw [Set.mem_Ioo] at ht
          constructor
          · intro hle
            by_contra hge
            have hge' : r ⟨k, hkp⟩ ≤ r j := r.map_rel_iff.mpr (show k ≤ j.val by omega)
            linarith only [ht.2, hle, hge']
          · intro hlt
            have hle' : r j ≤ r ⟨k - 1, by omega⟩ :=
              r.map_rel_iff.mpr (show j.val ≤ k - 1 by omega)
            exact hle'.trans ht.1.le
        rw [if_neg hnotR, hck]; omega
      · let k := m.val / 2
        have hnotR : t ∉ R_set := by
          rw [hR_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Ioi] at ht
          have hle : r j ≤ r ⟨p - 1, by omega⟩ := r.map_rel_iff.mpr (show j.val ≤ p - 1 by omega)
          linarith only [ht, hle]
        have hcp : cnt t = p := hcnt_Iic p le_rfl fun j => by
          rw [Set.mem_Ioi] at ht
          simp only [j.isLt, iff_true]
          exact (r.map_rel_iff.mpr (show j.val ≤ p - 1 by omega)).trans ht.le
        rw [if_neg hnotR, hcp]; omega
      · rw [Set.mem_singleton_iff] at ht
        let k := m.val / 2
        have hk_lt : k < p := by omega
        subst ht
        have hinR : r ⟨k, hk_lt⟩ ∈ R_set := Finset.orderEmbOfFin_mem R_set rfl ⟨k, hk_lt⟩
        have hck : cnt (r ⟨k, hk_lt⟩) = k + 1 := hcnt_Iic (k + 1) (by omega) fun j => by
          rw [r.map_rel_iff]
          change j.val ≤ k ↔ j.val < k + 1
          omega
        rw [if_pos hinR, hck]; omega
      · exact ht.elim
    refine ⟨cell, ?_, ?_, ?_, ?_⟩
    · ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases htR : t ∈ R_set
      · obtain ⟨j, rfl⟩ := (hR_iff t).mp htR
        refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
        dsimp only [cell]
        have hle : 2 * j.val + 1 ≤ 2 * p := by omega
        have hod : ¬ ((2 * j.val + 1) % 2 = 0) := by omega
        rw [dif_pos hle, dif_neg hod, Set.mem_singleton_iff]
        congr 1
        apply Fin.ext
        dsimp only
        omega
      · let k := cnt t
        have hk_le : k ≤ p := hcnt_le t
        refine ⟨⟨2 * k, by omega⟩, ?_⟩
        dsimp only [cell]
        have hle : 2 * k ≤ 2 * p := by omega
        have hev : (2 * k) % 2 = 0 := by omega
        have hdiv : (2 * k) / 2 = k := by omega
        rw [dif_pos hle, dif_pos hev]
        simp only [hdiv]
        split_ifs with hk0 hkp
        · rw [Set.mem_Iio]
          by_contra hge; push Not at hge
          have hmem_flt : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ.filter (fun j : Fin p => r j ≤ t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hpos_k : 0 < k := Finset.card_pos.mpr ⟨_, hmem_flt⟩
          omega
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hdown : ∀ i j : Fin p, i ≤ j → r j ≤ t → r i ≤ t :=
            fun i j hij hjt => (r.map_rel_iff.mpr hij).trans hjt
          have hnot_k : ¬ (r ⟨k, hkp⟩ ≤ t) := by
            intro hkt
            have hsub : (Finset.univ.filter fun j : Fin p => j.val ≤ k) ⊆
                Finset.univ.filter (fun j : Fin p => r j ≤ t) := by
              intro j hj
              have hjk : j ≤ ⟨k, hkp⟩ := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j ⟨k, hkp⟩ hjk hkt⟩
            let emb1 : Fin (k + 1) ↪ Fin p := ⟨fun i => ⟨i.val, by omega⟩,
              fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
            have hcard1 : (Finset.univ.filter fun j : Fin p => j.val ≤ k).card = k + 1 := by
              have hm : (Finset.univ.filter fun j : Fin p => j.val ≤ k) = Finset.univ.map emb1 := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb1,
                  Function.Embedding.coeFn_mk]
                refine ⟨fun hj => ⟨⟨j.val, by omega⟩, rfl⟩, ?_⟩
                rintro ⟨i, hi⟩
                have hval : i.val = j.val := congrArg Fin.val hi
                have hi_lt := i.isLt
                omega
              rw [hm, Finset.card_map, Finset.card_univ, Fintype.card_fin]
            have hle_c := Finset.card_le_card hsub
            change (Finset.univ.filter fun j : Fin p => j.val ≤ k).card ≤ k at hle_c
            omega
          have hle_km1 : r ⟨k - 1, by omega⟩ ≤ t := by
            by_contra hgt; push Not at hgt
            have hsub : (Finset.univ.filter fun j : Fin p => r j ≤ t) ⊆
                Finset.univ.filter (fun j : Fin p => j.val < k - 1) := by
              intro j hj
              have hjt : r j ≤ t := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hge_j
              have hge_r : r ⟨k - 1, by omega⟩ ≤ r j :=
                r.map_rel_iff.mpr (show k - 1 ≤ j.val by omega)
              linarith only [hjt, hgt, hge_r]
            let emb2 : Fin (k - 1) ↪ Fin p := ⟨fun i => ⟨i.val, by omega⟩,
              fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
            have hcard2 : (Finset.univ.filter fun j : Fin p => j.val < k - 1).card = k - 1 := by
              have hm : (Finset.univ.filter fun j : Fin p => j.val < k - 1) = Finset.univ.map emb2 := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb2,
                  Function.Embedding.coeFn_mk]
                refine ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
                rintro ⟨i, hi⟩
                have hval : i.val = j.val := congrArg Fin.val hi
                have hi_lt := i.isLt
                omega
              rw [hm, Finset.card_map, Finset.card_univ, Fintype.card_fin]
            have hle_c := Finset.card_le_card hsub
            change k ≤ (Finset.univ.filter fun j : Fin p => j.val < k - 1).card at hle_c
            omega
          have hne_km1 : r ⟨k - 1, by omega⟩ ≠ t := fun heq =>
            htR ((hR_iff t).mpr ⟨⟨k - 1, by omega⟩, heq⟩)
          exact ⟨lt_of_le_of_ne hle_km1 hne_km1, not_le.mp hnot_k⟩
        · have hkp_eq : k = p := by omega
          have huniv : Finset.univ.filter (fun j : Fin p => r j ≤ t) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (by simp [Fintype.card_fin, ← hkp_eq]; rfl)
          have hmem_last : (⟨p - 1, by omega⟩ : Fin p) ∈ Finset.univ.filter (fun j => r j ≤ t) := by
            rw [huniv]; exact Finset.mem_univ _
          have hle_last : r ⟨p - 1, by omega⟩ ≤ t := (Finset.mem_filter.mp hmem_last).2
          have hne_last : r ⟨p - 1, by omega⟩ ≠ t := fun heq =>
            htR ((hR_iff t).mpr ⟨⟨p - 1, by omega⟩, heq⟩)
          exact lt_of_le_of_ne hle_last hne_last
    · intro m₁ m₂ hne
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      exact hne (Fin.ext ((hcell_id ht₁).trans (hcell_id ht₂).symm))
    · intro m
      dsimp only [cell]
      split_ifs
      · exact convex_Iio _
      · exact convex_Ioo _ _
      · exact convex_Ioi _
      · exact convex_singleton _
      · exact convex_empty
    · intro m a ha
      have hconv_m : Convex ℝ (cell m) := by
        dsimp only [cell]
        split_ifs
        · exact convex_Iio _
        · exact convex_Ioo _ _
        · exact convex_Ioi _
        · exact convex_singleton _
        · exact convex_empty
      by_cases hm_le : m.val ≤ 2 * p
      · by_cases hm_even : m.val % 2 = 0
        · refine hconst_of_no_root hconv_m (fun t ht htR => ?_) ha
          have hid := hcell_id ht
          rw [if_pos htR] at hid
          have hc_pos : 1 ≤ cnt t := by
            obtain ⟨j, rfl⟩ := (hR_iff t).mp htR
            exact Finset.card_pos.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
          omega
        · have hsing : cell m = {r ⟨m.val / 2, by omega⟩} := by
            dsimp only [cell]; rw [dif_pos hm_le, dif_neg hm_even]
          rw [hsing]
          rcases lt_trichotomy ((Q a).eval (r ⟨m.val / 2, by omega⟩)) 0 with hlt | heq | hgt
          · exact Or.inl fun t ht => by rwa [Set.mem_singleton_iff.mp ht]
          · exact Or.inr (Or.inl fun t ht => by rwa [Set.mem_singleton_iff.mp ht])
          · exact Or.inr (Or.inr fun t ht => by rwa [Set.mem_singleton_iff.mp ht])
      · have hemp : cell m = ∅ := by dsimp only [cell]; rw [dif_neg hm_le]
        rw [hemp]
        exact Or.inl fun _ ht => ht.elim

/-- Any set `S : Set ℝ` whose membership depends only on the pointwise signs (`< 0`, `= 0`, `> 0`)
of a polynomial family `Q : α → Polynomial ℝ` (`∑_{Q a ≠ 0} natDegree(Q a) ≤ B`) partitions into
at most `2 * B + 1` pairwise-disjoint convex subsets of `ℝ`. -/
theorem signDetermined_set_convex_partition {α : Type*} [DecidableEq α]
    (F : Finset α) (Q : α → Polynomial ℝ) (B : ℕ)
    (hdeg : (∑ a ∈ F.filter (fun a => Q a ≠ 0), (Q a).natDegree) ≤ B)
    (S : Set ℝ)
    (hdet : ∀ t₁ t₂ : ℝ,
      (∀ a ∈ F,
        ((Q a).eval t₁ < 0 ↔ (Q a).eval t₂ < 0) ∧
        ((Q a).eval t₁ = 0 ↔ (Q a).eval t₂ = 0) ∧
        (0 < (Q a).eval t₁ ↔ 0 < (Q a).eval t₂)) →
      (t₁ ∈ S ↔ t₂ ∈ S)) :
    ∃ piece : Fin (2 * B + 1) → Set ℝ,
      (⋃ m : Fin (2 * B + 1), piece m) = S ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin (2 * B + 1), Convex ℝ (piece m) := by
  classical
  obtain ⟨cell, hcov, hdisj, hconv, hsign⟩ :=
    polynomial_family_signInvariant_convex_cover F Q B hdeg
  let piece : Fin (2 * B + 1) → Set ℝ := fun m =>
    if (cell m ∩ S).Nonempty then cell m else ∅
  have hcell_sub_S (m : Fin (2 * B + 1)) (hne : (cell m ∩ S).Nonempty) : cell m ⊆ S := by
    obtain ⟨t₀, ht₀_c, ht₀_S⟩ := hne
    intro t ht_c
    refine (hdet t₀ t (fun a ha => ?_)).mp ht₀_S
    rcases hsign m a ha with hneg | hzero | hpos
    · have h0 := hneg t₀ ht₀_c
      have h1 := hneg t ht_c
      exact ⟨by simp [h0, h1], by simp [h0.ne, h1.ne],
        by simp [not_lt_of_gt h0, not_lt_of_gt h1]⟩
    · have h0 := hzero t₀ ht₀_c
      have h1 := hzero t ht_c
      exact ⟨by simp [h0, h1], by simp [h0, h1], by simp [h0, h1]⟩
    · have h0 := hpos t₀ ht₀_c
      have h1 := hpos t ht_c
      exact ⟨by simp [not_lt_of_gt h0, not_lt_of_gt h1], by simp [h0.ne', h1.ne'],
        by simp [h0, h1]⟩
  refine ⟨piece, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun m => ?_
      dsimp only [piece]
      split_ifs with hne
      · exact hcell_sub_S m hne
      · exact Set.empty_subset S
    · intro t htS
      have ht_univ : t ∈ ⋃ m, cell m := by rw [hcov]; trivial
      obtain ⟨m, htm⟩ := Set.mem_iUnion.mp ht_univ
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      dsimp only [piece]
      rw [if_pos ⟨t, htm, htS⟩]
      exact htm
  · intro m₁ m₂ hne
    refine (hdisj hne).mono ?_ ?_
    · dsimp only [piece]; split_ifs <;> simp
    · dsimp only [piece]; split_ifs <;> simp
  · intro m
    dsimp only [piece]; split_ifs
    · exact hconv m
    · exact convex_empty

/-- Evaluate a complex polynomial matrix given by real and imaginary `Polynomial ℝ` entries. -/
def evalPolyMatrix {ι : Type*} (P_re P_im : Matrix ι ι (Polynomial ℝ)) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟨(P_re i j).eval t, (P_im i j).eval t⟩

/-- Min-max operator-norm envelope `min_{a ∈ I_circ} max_{b ∈ I_tor} ‖A_b(t) - W_a‖` along a
finite family of polynomial matrix curves. -/
def minMaxOpNormEnvelope {I_circ I_tor ι : Type*} [Fintype I_circ] [Nonempty I_circ]
    [Fintype I_tor] [Nonempty I_tor] [Fintype ι] [DecidableEq ι]
    (P_re P_im : I_tor → Matrix ι ι (Polynomial ℝ))
    (W : I_circ → Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a =>
    Finset.univ.sup' Finset.univ_nonempty fun b =>
      ‖evalPolyMatrix (P_re b) (P_im b) t - W a‖

private def polyComplexRe (q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff n).re * Polynomial.X ^ n

private def polyComplexIm (q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff n).im * Polynomial.X ^ n

private theorem polyComplexRe_eval_and_deg (q : Polynomial ℂ) (t : ℝ) :
    (polyComplexRe q).eval t = (q.eval (t : ℂ)).re ∧
    (polyComplexRe q).natDegree ≤ q.natDegree := by
  refine ⟨?_, ?_⟩
  · unfold polyComplexRe
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := q) (x := (t : ℂ)),
      Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  · unfold polyComplexRe
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    have hn_le : n ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ n).trans hn_le

private theorem polyComplexIm_eval_and_deg (q : Polynomial ℂ) (t : ℝ) :
    (polyComplexIm q).eval t = (q.eval (t : ℂ)).im ∧
    (polyComplexIm q).natDegree ≤ q.natDegree := by
  refine ⟨?_, ?_⟩
  · unfold polyComplexIm
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range (p := q) (x := (t : ℂ)),
      Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_add]
  · unfold polyComplexIm
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    have hn_le : n ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ n).trans hn_le

private theorem charpoly_deg_finsetSum_le {α_s A : Type*} [AddCommMonoid A]
    (deg : A → ℕ) (hdeg0 : deg 0 = 0)
    (hdeg_add : ∀ a b : A, deg (a + b) ≤ max (deg a) (deg b))
    (s : Finset α_s) (g : α_s → A) (B : ℕ)
    (hg : ∀ x ∈ s, deg (g x) ≤ B) : deg (∑ x ∈ s, g x) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hdeg0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hdeg_add _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun x hx => hg x (Finset.mem_insert_of_mem hx)))

private theorem charpoly_abstract_coeff_bound {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] (M : Matrix ι ι A) (deg : A → ℕ) (hdeg0 : deg 0 = 0) (hdeg1 : deg 1 = 0)
    (hdeg_neg : ∀ a : A, deg (-a) = deg a)
    (hdeg_add : ∀ a b : A, deg (a + b) ≤ max (deg a) (deg b))
    (hdeg_mul : ∀ a b : A, deg (a * b) ≤ deg a + deg b)
    (d : ℕ) (hM : ∀ i j : ι, deg (M i j) ≤ d) (m : ℕ) :
    deg ((M.charpoly).coeff m) ≤ Fintype.card ι * d := by
  have hentry (i j : ι) (r : ℕ) : deg ((M.charmatrix i j).coeff r) ≤ d := by
    rw [Matrix.charmatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      rcases r with _ | _ | r
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, hdeg_neg]
        exact hM i i
      · simp [hdeg1]
      · simp [Polynomial.coeff_X, hdeg0]
    · rw [Matrix.diagonal_apply_ne _ hij, zero_sub]
      rcases r with _ | r
      · simp only [Polynomial.coeff_neg, Polynomial.coeff_C_zero, hdeg_neg]
        exact hM i j
      · simp [hdeg0]
  have hprod (s : Finset ι) (f : ι → Polynomial A)
      (hf : ∀ i ∈ s, ∀ r, deg ((f i).coeff r) ≤ d) :
      ∀ r, deg ((∏ i ∈ s, f i).coeff r) ≤ s.card * d := by
    induction s using Finset.induction_on with
    | empty =>
        intro r
        simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
        cases r <;> simp [Polynomial.coeff_one, hdeg0, hdeg1]
    | insert a s ha ih =>
        intro r
        rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Polynomial.coeff_mul,
          Nat.succ_mul]
        have ih_s := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        refine charpoly_deg_finsetSum_le deg hdeg0 hdeg_add _ _ _ fun uv _ => ?_
        exact (hdeg_mul _ _).trans
          (by have := hf a (Finset.mem_insert_self a s) uv.1; have := ih_s uv.2; omega)
  have hsign_coeff (u : ℤˣ) (P : Polynomial A) :
      deg ((((u : ℤ) : Polynomial A) * P).coeff m) ≤ deg (P.coeff m) := by
    rcases Int.units_eq_one_or u with hs | hs
    · rw [hs, Units.val_one, Int.cast_one, one_mul]
    · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Polynomial.coeff_neg, hdeg_neg]
  rw [Matrix.charpoly, Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine charpoly_deg_finsetSum_le deg hdeg0 hdeg_add _ _ _ fun σ _ => ?_
  refine (hsign_coeff (Equiv.Perm.sign σ) (∏ i : ι, M.charmatrix (σ i) i)).trans ?_
  simpa only [Finset.card_univ] using
    hprod Finset.univ (fun i => M.charmatrix (σ i) i) (fun i _ => hentry (σ i) i) m

private theorem charpoly_polyMatrix_coeff_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (d : ℕ)
    (hM : ∀ i j : ι, (M i j).natDegree ≤ d) (m : ℕ) :
    ((M.charpoly).coeff m).natDegree ≤ Fintype.card ι * d :=
  charpoly_abstract_coeff_bound M Polynomial.natDegree Polynomial.natDegree_zero
    Polynomial.natDegree_one Polynomial.natDegree_neg
    (fun a b => Polynomial.natDegree_add_le a b)
    (fun a b => Polynomial.natDegree_mul_le (p := a) (q := b)) d hM m

private theorem eval_map_ofRealHom_eq (p : Polynomial ℝ) (t : ℝ) :
    (p.map Complex.ofRealHom).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂, Polynomial.eval_add, Complex.ofReal_add]
  | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
        Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]

/-- `δ`-independent semi-algebraic convex-cell bound for min-max operator-norm bands:
for any finite curve family `P_re, P_im : I_tor → Matrix ι ι (Polynomial ℝ)` of entrywise degree
at most `L` (`Θ = Fintype.card I_tor`, `D = Fintype.card ι`), any finite target family
`W : I_circ → Matrix ι ι ℂ` (`K = Fintype.card I_circ`), and any `e₀ δ : ℝ`, the micro-band
`{t : ℝ | minMaxOpNormEnvelope P_re P_im W t ∈ Ioc e₀ (e₀ + δ)}` partitions into at most
`8 * K * Θ * D^2 * L + 1` pairwise-disjoint convex subsets of `ℝ`. -/
theorem polyMatrix_minMaxBand_convex_cover {I_circ I_tor ι : Type*}
    [Fintype I_circ] [Nonempty I_circ] [Fintype I_tor] [Nonempty I_tor]
    [Fintype ι] [DecidableEq ι]
    (P_re P_im : I_tor → Matrix ι ι (Polynomial ℝ)) (L : ℕ)
    (hL : ∀ (b : I_tor) (i j : ι), (P_re b i j).natDegree ≤ L ∧ (P_im b i j).natDegree ≤ L)
    (W : I_circ → Matrix ι ι ℂ) (e₀ δ : ℝ) :
    let B_cells := 8 * Fintype.card I_circ * Fintype.card I_tor * (Fintype.card ι) ^ 2 * L + 1
    ∃ piece : Fin B_cells → Set ℝ,
      (⋃ m : Fin B_cells, piece m) =
        {t : ℝ | minMaxOpNormEnvelope P_re P_im W t ∈ Ioc e₀ (e₀ + δ)} ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin B_cells, Convex ℝ (piece m) := by
  classical
  intro B_cells
  let D := Fintype.card ι
  let K := Fintype.card I_circ
  let Θ := Fintype.card I_tor
  let B_deg := 4 * K * Θ * D ^ 2 * L
  have hB_eq : 2 * B_deg + 1 = B_cells := by dsimp only [B_deg, B_cells, K, Θ, D]; ring
  let Idx := Bool × I_circ × I_tor × Fin D
  let rad (s : Bool) : ℝ := if s then max 0 (e₀ + δ) else max 0 e₀
  let A_poly (a : I_circ) (b : I_tor) : Matrix ι ι (Polynomial ℂ) :=
    Matrix.of fun i j =>
      (P_re b i j).map Complex.ofRealHom +
        Polynomial.C Complex.I * (P_im b i j).map Complex.ofRealHom -
        Polynomial.C (W a i j)
  let A_star_poly (a : I_circ) (b : I_tor) : Matrix ι ι (Polynomial ℂ) :=
    Matrix.of fun i j =>
      (P_re b j i).map Complex.ofRealHom -
        Polynomial.C Complex.I * (P_im b j i).map Complex.ofRealHom -
        Polynomial.C (star (W a j i))
  let M_poly (s : Bool) (a : I_circ) (b : I_tor) : Matrix ι ι (Polynomial ℂ) :=
    Polynomial.C ((rad s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι (Polynomial ℂ)) -
      A_star_poly a b * A_poly a b
  let Q_fam : Idx → Polynomial ℝ := fun ⟨s, a, b, k⟩ =>
    Polynomial.C ((-1 : ℝ) ^ (k.val + 1)) *
      polyComplexRe (((M_poly s a b).charpoly).coeff (D - (k.val + 1)))
  have hA_eval (a : I_circ) (b : I_tor) (t : ℝ) :
      (A_poly a b).map (Polynomial.evalRingHom (t : ℂ)) =
        evalPolyMatrix (P_re b) (P_im b) t - W a := by
    ext i j
    simp only [A_poly, evalPolyMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_map_ofRealHom_eq]
    apply Complex.ext <;> simp
  have hAs_eval (a : I_circ) (b : I_tor) (t : ℝ) :
      (A_star_poly a b).map (Polynomial.evalRingHom (t : ℂ)) =
        (evalPolyMatrix (P_re b) (P_im b) t - W a)ᴴ := by
    ext i j
    simp only [A_star_poly, evalPolyMatrix, Matrix.map_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_map_ofRealHom_eq]
    apply Complex.ext <;> simp
  have hM_eval (s : Bool) (a : I_circ) (b : I_tor) (t : ℝ) :
      (M_poly s a b).map (Polynomial.evalRingHom (t : ℂ)) =
        ((rad s ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) -
          (evalPolyMatrix (P_re b) (P_im b) t - W a)ᴴ *
            (evalPolyMatrix (P_re b) (P_im b) t - W a)) := by
    have hmul_map : (A_star_poly a b * A_poly a b).map (Polynomial.evalRingHom (t : ℂ)) =
        (A_star_poly a b).map (Polynomial.evalRingHom (t : ℂ)) *
          (A_poly a b).map (Polynomial.evalRingHom (t : ℂ)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_finsetSum, Polynomial.eval_mul]
    ext i j
    dsimp only [M_poly]
    rw [Matrix.map_apply, Matrix.sub_apply, RingHom.map_sub]
    change (Polynomial.evalRingHom (t : ℂ))
        ((Polynomial.C ((rad s ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι (Polynomial ℂ))) i j) -
      ((A_star_poly a b * A_poly a b).map (Polynomial.evalRingHom (t : ℂ))) i j = _
    rw [hmul_map, hAs_eval a b t, hA_eval a b t, Matrix.sub_apply]
    congr 1
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.map_mul]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq, Complex.ofReal_pow]
    · simp [Matrix.one_apply_ne hij]
  have hQ_eval (s : Bool) (a : I_circ) (b : I_tor) (k : Fin D) (t : ℝ) :
      (Q_fam (s, a, b, k)).eval t =
        (-1 : ℝ) ^ (k.val + 1) *
          ((((rad s ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) -
            (evalPolyMatrix (P_re b) (P_im b) t - W a)ᴴ *
              (evalPolyMatrix (P_re b) (P_im b) t - W a)).charpoly.coeff
                (D - (k.val + 1))).re) := by
    dsimp only [Q_fam]
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      (polyComplexRe_eval_and_deg (((M_poly s a b).charpoly).coeff (D - (k.val + 1))) t).1]
    congr 1
    rw [← hM_eval s a b t, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  have hQ_deg (idx : Idx) : (Q_fam idx).natDegree ≤ 2 * D * L := by
    rcases idx with ⟨s, a, b, k⟩
    have hA_d (i j : ι) : (A_poly a b i j).natDegree ≤ L := by
      dsimp only [A_poly, Matrix.of_apply]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans (hL b i j).1
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_map_le.trans (hL b i j).2)
    have hAs_d (i j : ι) : (A_star_poly a b i j).natDegree ≤ L := by
      dsimp only [A_star_poly, Matrix.of_apply]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_map_le.trans (hL b j i).1
      · exact (Polynomial.natDegree_C_mul_le _ _).trans
          (Polynomial.natDegree_map_le.trans (hL b j i).2)
    have hM_d (i j : ι) : (M_poly s a b i j).natDegree ≤ 2 * L := by
      dsimp only [M_poly]
      rw [Matrix.sub_apply]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      · rw [Matrix.mul_apply]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
        exact (Polynomial.natDegree_mul_le (p := A_star_poly a b i z)
          (q := A_poly a b z j)).trans (by have := hAs_d i z; have := hA_d z j; omega)
    have hchar_d := charpoly_polyMatrix_coeff_natDegree_le (M_poly s a b) (2 * L) hM_d
      (D - (k.val + 1))
    have h2DL : Fintype.card ι * (2 * L) = 2 * D * L := by dsimp only [D]; ring
    rw [h2DL] at hchar_d
    dsimp only [Q_fam]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (polyComplexRe_eval_and_deg _ 0).2.trans hchar_d
  have hsum_deg :
      (∑ idx ∈ (Finset.univ : Finset Idx).filter (fun idx => Q_fam idx ≠ 0),
        (Q_fam idx).natDegree) ≤ B_deg := by
    calc (∑ idx ∈ (Finset.univ : Finset Idx).filter (fun idx => Q_fam idx ≠ 0),
            (Q_fam idx).natDegree)
        ≤ ∑ _idx ∈ (Finset.univ : Finset Idx), (2 * D * L) := by
          refine le_trans (Finset.sum_le_sum fun idx _ => hQ_deg idx) ?_
          rw [Finset.sum_const, Finset.sum_const]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = B_deg := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [Idx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
          dsimp only [B_deg, K, Θ, D]
          ring
  have henv_le_iff (s : Bool) (e_val : ℝ) (hs_eq : e_val = if s then e₀ + δ else e₀) (t : ℝ) :
      minMaxOpNormEnvelope P_re P_im W t ≤ e_val ↔
        (0 ≤ e_val ∧ ∃ a : I_circ, ∀ (b : I_tor) (k : Fin D),
          0 ≤ (Q_fam (s, a, b, k)).eval t) := by
    have henv_nn : 0 ≤ minMaxOpNormEnvelope P_re P_im W t := by
      unfold minMaxOpNormEnvelope
      rw [Finset.le_inf'_iff]
      intro a _
      obtain ⟨b₀⟩ := ‹Nonempty I_tor›
      exact (norm_nonneg _).trans
        (Finset.le_sup' (fun b => ‖evalPolyMatrix (P_re b) (P_im b) t - W a‖) (Finset.mem_univ b₀))
    by_cases he_nn : 0 ≤ e_val
    · have hrad_eq : rad s = e_val := by
        dsimp only [rad]
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢
          rw [← hs_eq, max_eq_right he_nn]
        · simp only [↓reduceIte] at hs_eq ⊢
          rw [← hs_eq, max_eq_right he_nn]
      unfold minMaxOpNormEnvelope
      rw [Finset.inf'_le_iff]
      simp only [Finset.mem_univ, true_and, Finset.sup'_le_iff, forall_true_left, he_nn]
      refine exists_congr fun a => forall_congr' fun b => ?_
      rw [(opNorm_le_iff_charpoly_altCoeffs_nonneg
        (evalPolyMatrix (P_re b) (P_im b) t - W a) he_nn).2, ← hrad_eq]
      constructor
      · intro hall k
        rw [hQ_eval s a b k t]
        exact hall (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by dsimp [D]; omega⟩)
      · intro hall m hm
        obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hm
        let k : Fin D := ⟨m - 1, by dsimp [D] at hmD ⊢; omega⟩
        have hk1 : k.val + 1 = m := by dsimp [k]; omega
        have hq := hall k
        rw [hQ_eval s a b k t, hk1] at hq
        exact hq
    · exact ⟨fun hle => (he_nn (henv_nn.trans hle)).elim, fun ⟨h1, _⟩ => (he_nn h1).elim⟩
  let S_band : Set ℝ := {t : ℝ | minMaxOpNormEnvelope P_re P_im W t ∈ Ioc e₀ (e₀ + δ)}
  obtain ⟨piece₀, hcov₀, hdisj₀, hconv₀⟩ :=
    signDetermined_set_convex_partition Finset.univ Q_fam B_deg hsum_deg S_band
      (fun t₁ t₂ hsame => by
        have hnonneg_eq (idx : Idx) : 0 ≤ (Q_fam idx).eval t₁ ↔ 0 ≤ (Q_fam idx).eval t₂ := by
          obtain ⟨_, hzero, hpos⟩ := hsame idx (Finset.mem_univ idx)
          simp only [le_iff_eq_or_lt, eq_comm (a := (0 : ℝ)), hzero, hpos]
        change (e₀ < minMaxOpNormEnvelope P_re P_im W t₁ ∧
            minMaxOpNormEnvelope P_re P_im W t₁ ≤ e₀ + δ) ↔
          (e₀ < minMaxOpNormEnvelope P_re P_im W t₂ ∧
            minMaxOpNormEnvelope P_re P_im W t₂ ≤ e₀ + δ)
        rw [← not_le (b := e₀), ← not_le (b := e₀),
          henv_le_iff false e₀ rfl t₁, henv_le_iff false e₀ rfl t₂,
          henv_le_iff true (e₀ + δ) rfl t₁, henv_le_iff true (e₀ + δ) rfl t₂]
        simp_rw [hnonneg_eq])
  rw [← hB_eq]
  exact ⟨piece₀, hcov₀, hdisj₀, hconv₀⟩

end CylindricalConvexCells

/-! ## Section 3: Fixed-horizon Dyson–Taylor truncation and Gaussian micro-band anti-concentration -/

section DysonTaylor

/-- Degree-`L` truncated exponential series `∑_{m=0}^L (m!)⁻¹ • x^m` in any `ℂ`-algebra `𝔸`. -/
def dysonTaylorSeries {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (L : ℕ) (x : 𝔸) : 𝔸 :=
  ∑ m ∈ Finset.range (L + 1), ((m.factorial : ℂ)⁻¹) • x ^ m

/-- Degree-`L` Dyson–Taylor propagator `∑_{m=0}^L (m!)⁻¹ • (-i t H)^m`. -/
def dysonTaylorPropagator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (t : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  dysonTaylorSeries L (t • ((-Complex.I) • H))

private theorem factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
      have h1 : a + (b + 1) = (a + b) + 1 := by omega
      rw [h1, Nat.factorial_succ (a + b), Nat.factorial_succ b]
      calc a.factorial * ((b + 1) * b.factorial)
          = (b + 1) * (a.factorial * b.factorial) := by ring
        _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul (by omega) ih

/-- Banach-algebra Taylor remainder bound: in any complete normed `ℂ`-algebra `𝔸`,
`‖exp x - dysonTaylorSeries L x‖ ≤ ‖x‖^(L + 1) / (L + 1)! * Real.exp ‖x‖`. -/
theorem norm_exp_sub_dysonTaylorSeries_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (L : ℕ) (x : 𝔸) :
    ‖NormedSpace.exp x - dysonTaylorSeries L x‖ ≤
      ‖x‖ ^ (L + 1) / ((L + 1).factorial : ℝ) * Real.exp ‖x‖ := by
  have hsum_exp : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have htail :
      HasSum (fun k : ℕ => (((k + (L + 1)).factorial : ℂ)⁻¹) • x ^ (k + (L + 1)))
        (NormedSpace.exp x - dysonTaylorSeries L x) :=
    (hasSum_nat_add_iff' (L + 1)).mpr hsum_exp
  have hsum_real0 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  let c_L : ℝ := ‖x‖ ^ (L + 1) / ((L + 1).factorial : ℝ)
  have hsum_maj :
      HasSum (fun k : ℕ => c_L * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k)) (c_L * Real.exp ‖x‖) :=
    hsum_real0.mul_left c_L
  have hterm_le (k : ℕ) :
      ‖(((k + (L + 1)).factorial : ℂ)⁻¹) • x ^ (k + (L + 1))‖ ≤
        c_L * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖x ^ (k + (L + 1))‖ ≤ ‖x‖ ^ (k + (L + 1)) :=
      norm_pow_le' x (by omega : 0 < k + (L + 1))
    have hfact_nat : (L + 1).factorial * k.factorial ≤ (k + (L + 1)).factorial := by
      rw [add_comm k (L + 1)]
      exact factorial_mul_factorial_le_add (L + 1) k
    have hfact_pos : (0 : ℝ) < ((L + 1).factorial : ℝ) * (k.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hfact_cast : ((L + 1).factorial : ℝ) * (k.factorial : ℝ) ≤
        ((k + (L + 1)).factorial : ℝ) := by exact_mod_cast hfact_nat
    have hinv_le : (((k + (L + 1)).factorial : ℝ))⁻¹ ≤
        (((L + 1).factorial : ℝ) * (k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfact_pos hfact_cast
    calc (((k + (L + 1)).factorial : ℝ))⁻¹ * ‖x ^ (k + (L + 1))‖
        ≤ (((L + 1).factorial : ℝ) * (k.factorial : ℝ))⁻¹ * ‖x‖ ^ (k + (L + 1)) :=
          mul_le_mul hinv_le hpow (norm_nonneg _) (by positivity)
      _ = c_L * (((k.factorial : ℝ)⁻¹) * ‖x‖ ^ k) := by
          dsimp only [c_L]
          rw [pow_add, mul_inv]
          ring
  have htail_norm_summable :
      Summable (fun k : ℕ => ‖(((k + (L + 1)).factorial : ℂ)⁻¹) • x ^ (k + (L + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_maj.summable
  rw [← htail.tsum_eq, ← hsum_maj.tsum_eq]
  exact (norm_tsum_le_tsum_norm htail_norm_summable).trans
    (Summable.tsum_le_tsum hterm_le htail_norm_summable hsum_maj.summable)

/-- Fixed-horizon Dyson–Taylor approximation bound for `unitaryEvolution H t`:
`‖unitaryEvolution H t - dysonTaylorPropagator L t H‖ ≤ (|t| * ‖H‖)^(L + 1) / (L + 1)! * exp(|t| * ‖H‖)`. -/
theorem norm_unitaryEvolution_sub_dysonTaylorPropagator_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (t : ℝ) (H : Matrix ι ι ℂ) :
    ‖GaloisForLFunctions.HTGeometry.unitaryEvolution H t - dysonTaylorPropagator L t H‖ ≤
      (|t| * ‖H‖) ^ (L + 1) / ((L + 1).factorial : ℝ) * Real.exp (|t| * ‖H‖) := by
  have hx_norm : ‖t • ((-Complex.I) • H)‖ = |t| * ‖H‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h := norm_exp_sub_dysonTaylorSeries_le L (t • ((-Complex.I) • H))
  rwa [hx_norm] at h

/-- Along any `1`D affine matrix line `t ↦ H_base + (t : ℂ) • H_dir`, the degree-`L` Dyson–Taylor
propagator at time `τ₀` coincides with a complex polynomial matrix whose real and imaginary entries
have `Polynomial.natDegree ≤ L`. -/
theorem dysonTaylorPropagator_line_eq_evalPolyMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (τ₀ : ℝ)
    (H_base H_dir : Matrix ι ι ℂ) :
    ∃ P_re P_im : Matrix ι ι (Polynomial ℝ),
      (∀ i j : ι, (P_re i j).natDegree ≤ L ∧ (P_im i j).natDegree ≤ L) ∧
      ∀ t : ℝ,
        dysonTaylorPropagator L τ₀ (H_base + (t : ℂ) • H_dir) = evalPolyMatrix P_re P_im t := by
  let c₀ : ℂ := (τ₀ : ℂ) * (-Complex.I)
  let X_poly : Matrix ι ι (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (c₀ * H_base i j) + Polynomial.C (c₀ * H_dir i j) * Polynomial.X
  let T_poly : Matrix ι ι (Polynomial ℂ) :=
    ∑ m ∈ Finset.range (L + 1), Polynomial.C ((m.factorial : ℂ)⁻¹) • (X_poly ^ m)
  have hX_deg (i j : ι) : (X_poly i j).natDegree ≤ 1 := by
    dsimp only [X_poly, Matrix.of_apply]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C (c₀ * H_base i j)).le.trans (Nat.zero_le 1)
    · simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le (c₀ * H_dir i j) 1
  have hpow_deg : ∀ m : ℕ, ∀ i j : ι, ((X_poly ^ m) i j).natDegree ≤ m := by
    intro m
    induction m with
    | zero =>
        intro i j
        rw [pow_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
    | succ m ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
        exact (Polynomial.natDegree_mul_le (p := (X_poly ^ m) i z) (q := X_poly z j)).trans
          (Nat.add_le_add (ih i z) (hX_deg z j))
  have hT_deg (i j : ι) : (T_poly i j).natDegree ≤ L := by
    dsimp only [T_poly]
    rw [Matrix.sum_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hm_le : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hpow_deg m i j).trans hm_le)
  let P_re : Matrix ι ι (Polynomial ℝ) := Matrix.of fun i j => polyComplexRe (T_poly i j)
  let P_im : Matrix ι ι (Polynomial ℝ) := Matrix.of fun i j => polyComplexIm (T_poly i j)
  refine ⟨P_re, P_im, fun i j =>
    ⟨(polyComplexRe_eval_and_deg (T_poly i j) 0).2.trans (hT_deg i j),
     (polyComplexIm_eval_and_deg (T_poly i j) 0).2.trans (hT_deg i j)⟩, fun t => ?_⟩
  have hX_eval : X_poly.map (Polynomial.evalRingHom (t : ℂ)) =
      τ₀ • ((-Complex.I) • (H_base + (t : ℂ) • H_dir)) := by
    ext i j
    simp only [X_poly, c₀, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Complex.real_smul, smul_eq_mul]
    ring
  have hpow_eval : ∀ m : ℕ, (X_poly ^ m).map (Polynomial.evalRingHom (t : ℂ)) =
      (τ₀ • ((-Complex.I) • (H_base + (t : ℂ) • H_dir))) ^ m := by
    intro m
    induction m with
    | zero =>
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
    | succ m ih =>
        rw [pow_succ, pow_succ, ← ih, ← hX_eval]
        ext i j
        simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_finsetSum, Polynomial.eval_mul]
  have hT_eval (i j : ι) : (T_poly i j).eval (t : ℂ) =
      dysonTaylorPropagator L τ₀ (H_base + (t : ℂ) • H_dir) i j := by
    dsimp only [T_poly, dysonTaylorPropagator, dysonTaylorSeries]
    rw [Matrix.sum_apply, Matrix.sum_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
    congr 1
    have hp := congrFun (congrFun (hpow_eval m) i) j
    simpa only [Matrix.map_apply, Polynomial.coe_evalRingHom] using hp
  ext i j
  dsimp only [evalPolyMatrix, P_re, P_im, Matrix.of_apply]
  apply Complex.ext
  · simp only [(polyComplexRe_eval_and_deg (T_poly i j) t).1, hT_eval i j]
  · simp only [(polyComplexIm_eval_and_deg (T_poly i j) t).1, hT_eval i j]

/-- Multi-parameter Dyson–Taylor min-max operator-norm envelope across `I_circ` on `Register N`. -/
def dysonMinMaxEnvelope {κ I_circ : Type*} [Fintype κ] [Fintype I_circ] [Nonempty I_circ]
    {N : ℕ} (L : ℕ) (τ₀ : ℝ) (H₀ : Register N) (H_step : κ → Register N)
    (W : I_circ → Register N) (x : κ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a =>
    ‖dysonTaylorPropagator L τ₀ (H₀ + ∑ i : κ, (x i : ℂ) • H_step i) - W a‖

/-- `1`D cylindrical convex-cell partition (`≤ 8 * K * 4^N * L + 1` pieces) and product-Gaussian
micro-band anti-concentration for the multi-parameter Dyson–Taylor envelope on `Register N`. -/
theorem dysonTaylor_band_convex_cover_and_gaussian_bound
    {κ I_circ : Type*} [Fintype κ] [DecidableEq κ] [Fintype I_circ] [Nonempty I_circ]
    {N : ℕ} (i₀ : κ) (L : ℕ) (τ₀ : ℝ) (H₀ : Register N) (H_step : κ → Register N)
    (W : I_circ → Register N) (e₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    let M_cells := 8 * Fintype.card I_circ * 4 ^ N * L + 1
    (∀ y : κ → ℝ, ∃ piece : Fin M_cells → Set ℝ,
      (⋃ m : Fin M_cells, piece m) =
        {t : ℝ | dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ t) ∈
          Ioc e₀ (e₀ + δ)} ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin M_cells, Convex ℝ (piece m)) ∧
    (∀ {Ω : Set (κ → ℝ)}, MeasurableSet Ω → ∀ {c : ℝ}, 0 < c →
      (∀ (y : κ → ℝ) (I : Set ℝ), Convex ℝ I →
        (I ∩ {t : ℝ | Function.update y i₀ t ∈ Ω}).Nonempty →
        I ⊆ {t : ℝ | dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ t) ∈
          Ioc e₀ (e₀ + δ)} →
        ∃ sgn : Bool, ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ → ∀ ε > 0,
          ∃ h ∈ Ioc (0 : ℝ) (t₂ - t₁),
            (c - ε) * h ≤ (if sgn then 1 else -1) *
              (dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ (t₁ + h)) -
                dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ t₁))) →
      (Measure.pi fun _ : κ => gaussianReal 0 1).real
        {x ∈ Ω | dysonMinMaxEnvelope L τ₀ H₀ H_step W x ∈ Ioc e₀ (e₀ + δ)} ≤
        (M_cells : ℝ) * δ / (Real.sqrt (2 * Real.pi) * c)) := by
  classical
  intro M_cells
  have hcard_cfg : (Fintype.card (Config N)) ^ 2 = 4 ^ N := by
    simp only [Config, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, mul_comm N 2, pow_mul]
    norm_num
  have hM_eq : 8 * Fintype.card I_circ * Fintype.card Unit * (Fintype.card (Config N)) ^ 2 * L + 1 =
      M_cells := by
    rw [Fintype.card_unit, mul_one, hcard_cfg]
  have h1d : ∀ y : κ → ℝ, ∃ piece : Fin M_cells → Set ℝ,
      (⋃ m : Fin M_cells, piece m) =
        {t : ℝ | dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ t) ∈
          Ioc e₀ (e₀ + δ)} ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin M_cells, Convex ℝ (piece m) := by
    intro y
    let H_base : Register N := H₀ + ∑ i ∈ Finset.univ.erase i₀, (y i : ℂ) • H_step i
    have hline (t : ℝ) :
        H₀ + (∑ i : κ, (Function.update y i₀ t i : ℂ) • H_step i) =
          H_base + (t : ℂ) • H_step i₀ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      have herase : (∑ i ∈ Finset.univ.erase i₀, (Function.update y i₀ t i : ℂ) • H_step i) =
          ∑ i ∈ Finset.univ.erase i₀, (y i : ℂ) • H_step i :=
        Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [herase]
      dsimp only [H_base]
      abel
    obtain ⟨P_re, P_im, hdeg, heval⟩ :=
      dysonTaylorPropagator_line_eq_evalPolyMatrix L τ₀ H_base (H_step i₀)
    obtain ⟨piece₀, hcov₀, hdisj₀, hconv₀⟩ :=
      polyMatrix_minMaxBand_convex_cover (I_tor := Unit) (fun _ => P_re) (fun _ => P_im) L
        (fun _ => hdeg) W e₀ δ
    have henv_eq (t : ℝ) :
        minMaxOpNormEnvelope (I_tor := Unit) (fun _ => P_re) (fun _ => P_im) W t =
          dysonMinMaxEnvelope L τ₀ H₀ H_step W (Function.update y i₀ t) := by
      unfold minMaxOpNormEnvelope dysonMinMaxEnvelope
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun a _ => ?_
      have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Unit =>
          ‖evalPolyMatrix P_re P_im t - W a‖) = ‖evalPolyMatrix P_re P_im t - W a‖ := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun _ _ => le_rfl
        · exact Finset.le_sup' (fun _ : Unit => ‖evalPolyMatrix P_re P_im t - W a‖)
            (Finset.mem_univ ())
      rw [hsup, ← heval t, hline t]
    simp_rw [henv_eq] at hcov₀
    rw [← hM_eq]
    exact ⟨piece₀, hcov₀, hdisj₀, hconv₀⟩
  refine ⟨h1d, fun {Ω} hΩ {c} hc hdini => ?_⟩
  let F_env : (κ → ℝ) → ℝ := dysonMinMaxEnvelope L τ₀ H₀ H_step W
  have hF_cont : Continuous F_env := by
    have hH_cont : Continuous (fun x : κ → ℝ =>
        τ₀ • ((-Complex.I) • (H₀ + ∑ i : κ, (x i : ℂ) • H_step i))) := by
      have hsum_cont : Continuous (fun x : κ → ℝ => ∑ i : κ, (x i : ℂ) • H_step i) := by
        refine continuous_finsetSum _ fun i _ => ?_
        have hsmul : (fun x : κ → ℝ => (x i : ℂ) • H_step i) =
            (fun x : κ → ℝ => (x i) • H_step i) := by
          funext x; ext u v; simp [Complex.real_smul]
        rw [hsmul]
        exact (continuous_apply i).smul continuous_const
      exact ((hsum_cont.const_add H₀).const_smul (-Complex.I)).const_smul τ₀
    have hprop_cont : Continuous (fun x : κ → ℝ =>
        dysonTaylorPropagator L τ₀ (H₀ + ∑ i : κ, (x i : ℂ) • H_step i)) := by
      unfold dysonTaylorPropagator dysonTaylorSeries
      exact continuous_finsetSum _ fun m _ => (hH_cont.pow m).const_smul ((m.factorial : ℂ)⁻¹)
    unfold F_env dysonMinMaxEnvelope
    exact Continuous.finset_inf'_apply Finset.univ_nonempty fun a _ =>
      (hprop_cont.sub continuous_const).norm
  let Ω_band : Set (κ → ℝ) := {x ∈ Ω | F_env x ∈ Ioc e₀ (e₀ + δ)}
  have hΩ_band_meas : MeasurableSet Ω_band := hΩ.inter (hF_cont.measurable measurableSet_Ioc)
  have hset_idem : {x ∈ Ω_band | F_env x ∈ Ioc e₀ (e₀ + δ)} = Ω_band := by
    ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.2⟩⟩
  change (Measure.pi fun _ : κ => gaussianReal 0 1).real Ω_band ≤ _
  rw [← hset_idem]
  refine gaussian_levelBand_dini_anticoncentration i₀ hF_cont.measurable hΩ_band_meas
    M_cells hc hδ zero_lt_one (fun y => ?_)
  obtain ⟨piece, hcov, _, hconv⟩ := h1d y
  let I_piece (m : Fin M_cells) : Set ℝ :=
    if (piece m ∩ {t : ℝ | Function.update y i₀ t ∈ Ω}).Nonempty then piece m else ∅
  have hpiece_sub (m : Fin M_cells) :
      piece m ⊆ {t : ℝ | F_env (Function.update y i₀ t) ∈ Ioc e₀ (e₀ + δ)} := by
    rw [← hcov]
    exact Set.subset_iUnion piece m
  have hsgn_ex (m : Fin M_cells) :
      ∃ sgn : Bool, ∀ t₁ ∈ I_piece m, ∀ t₂ ∈ I_piece m, t₁ < t₂ → ∀ ε > 0,
        ∃ h ∈ Ioc (0 : ℝ) (t₂ - t₁),
          (c - ε) * h ≤ (if sgn then 1 else -1) *
            (F_env (Function.update y i₀ (t₁ + h)) - F_env (Function.update y i₀ t₁)) := by
    dsimp only [I_piece]
    split_ifs with hne
    · exact hdini y (piece m) (hconv m) hne (hpiece_sub m)
    · exact ⟨true, fun _ ht => ht.elim⟩
  choose sgn hsgn using hsgn_ex
  refine ⟨I_piece, sgn, ?_, fun m => ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    have ht_band : F_env (Function.update y i₀ t) ∈ Ioc e₀ (e₀ + δ) := ht.2
    have ht_un : t ∈ ⋃ m, piece m := by rw [hcov]; exact ht_band
    obtain ⟨m, htm⟩ := Set.mem_iUnion.mp ht_un
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    dsimp only [I_piece]
    rw [if_pos ⟨t, htm, ht.1⟩]
    exact htm
  · dsimp only [I_piece]; split_ifs
    · exact hconv m
    · exact convex_empty
  · exact (hF_cont.comp (continuous_pi fun j => by
      by_cases hj : j = i₀
      · subst hj; simpa only [Function.update_self] using continuous_id'
      · simpa only [Function.update_of_ne hj] using continuous_const)).continuousOn
  · intro t₁ ht₁ _ t₂ ht₂ hlt ε hε
    exact hsgn m t₁ ht₁ t₂ ht₂ hlt ε hε

end DysonTaylor

/-! ## Section 4: Continuous `S^1 × (SU(4))^j` `MvPolynomial` system, sub-Hilbert zero-defect clearance, and Cayley sharpness -/

section ContinuousGateSystemAndCayley

/-- Compactness of `phaseCircuitMatrixImageAtMost N j` turns projective operator-norm infimum
distance `infDist M C_j ≤ e` into an exact existential witness `(c, C)`. -/
theorem exists_attained_phaseCircuitMatrixImageAtMost {N j : ℕ} (M : Register N) (e : ℝ) :
    Metric.infDist M (GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N j) ≤ e ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ C : TwoQubitCircuit N,
        C.gateCount ≤ j ∧ ‖M - c • (C.eval : Register N)‖ ≤ e := by
  constructor
  · intro hle
    obtain ⟨V, hV_mem, hdist⟩ :=
      (GaloisForLFunctions.HTGeometry.isCompact_phaseCircuitMatrixImageAtMost N j).exists_infDist_eq_dist
        (GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost_nonempty N j) M
    obtain ⟨c, hc, C, hC, rfl⟩ :=
      GaloisForLFunctions.HTGeometry.mem_phaseCircuitMatrixImageAtMost_iff.mp hV_mem
    refine ⟨c, hc, C, hC, ?_⟩
    rw [← dist_eq_norm, ← hdist]
    exact hle
  · rintro ⟨c, hc, C, hC, hnorm⟩
    have hmem : c • (C.eval : Register N) ∈
        GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N j :=
      GaloisForLFunctions.HTGeometry.mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨c, hc, C, hC, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (by rwa [dist_eq_norm])

/-- Real coordinate index type for `S^1 × (SU(4))^j ⊂ ℝ^(32 j + 2)`. -/
abbrev GateRealParam (j : ℕ) :=
  Bool ⊕ (Fin j × (Bool × Bool) × (Bool × Bool) × Bool)

/-- Strictly upper-triangular index pairs `(a, b)` on `Fin 4` (`Fintype.card = 6`). -/
abbrev UpperTriFin4 := {ab : Fin 4 × Fin 4 // ab.1 < ab.2}

/-- Index type for the `18 * j + 1` real polynomial equations defining `S^1 × (SU(4))^j`. -/
abbrev GateConstraintIdx (j : ℕ) :=
  Unit ⊕ (Fin j × (Fin 4 ⊕ (UpperTriFin4 × Bool) ⊕ Bool))

private def fin4EquivBoolPairSemi : Fin 4 ≃ Bool × Bool where
  toFun i := match i with
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  invFun p := match p with
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

private def mvPolyComplexRe {σ : Type*} (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d).re

private def mvPolyComplexIm {σ : Type*} (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d).im

private theorem mvPolyComplexRe_props {σ : Type*} (q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (mvPolyComplexRe q) =
      (MvPolynomial.eval (fun v => (x v : ℂ)) q).re ∧
    (mvPolyComplexRe q).totalDegree ≤ q.totalDegree ∧
    ∀ v : σ, (mvPolyComplexRe q).degreeOf v ≤ q.degreeOf v := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · unfold mvPolyComplexRe
    rw [map_sum, MvPolynomial.eval_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial]
    have hprod_real : (∏ v ∈ d.support, (x v : ℂ) ^ d v) =
        ((∏ v ∈ d.support, x v ^ d v : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  · unfold mvPolyComplexRe
    refine (MvPolynomial.totalDegree_finsetSum q.support _).trans (Finset.sup_le fun d hd => ?_)
    exact (MvPolynomial.totalDegree_monomial_le d _).trans (MvPolynomial.le_totalDegree hd)
  · unfold mvPolyComplexRe
    refine (MvPolynomial.degreeOf_sum_le v q.support _).trans (Finset.sup_le fun d hd => ?_)
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm_eq : m = d := by
      by_cases hr : (q.coeff d).re = 0
      · simp [hr] at hm
      · rwa [MvPolynomial.support_monomial, if_neg hr, Finset.mem_singleton] at hm
    subst hm_eq
    exact MvPolynomial.le_degreeOf_of_mem_support v hd

private theorem mvPolyComplexIm_props {σ : Type*} (q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (mvPolyComplexIm q) =
      (MvPolynomial.eval (fun v => (x v : ℂ)) q).im ∧
    (mvPolyComplexIm q).totalDegree ≤ q.totalDegree := by
  refine ⟨?_, ?_⟩
  · unfold mvPolyComplexIm
    rw [map_sum, MvPolynomial.eval_eq, Complex.im_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial]
    have hprod_real : (∏ v ∈ d.support, (x v : ℂ) ^ d v) =
        ((∏ v ∈ d.support, x v ^ d v : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_real, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rfl
  · unfold mvPolyComplexIm
    refine (MvPolynomial.totalDegree_finsetSum q.support _).trans (Finset.sup_le fun d hd => ?_)
    exact (MvPolynomial.totalDegree_monomial_le d _).trans (MvPolynomial.le_totalDegree hd)

private theorem mvTotalDegree_neg {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_neg]

private theorem det_mvPoly_totalDegree_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℂ)) (d : ℕ)
    (hM : ∀ i j : ι, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ_p _ => ?_)
  have hprod : (∏ i : ι, M (σ_p i) i).totalDegree ≤ Fintype.card ι * d := by
    calc (∏ i : ι, M (σ_p i) i).totalDegree
        ≤ ∑ i : ι, (M (σ_p i) i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => hM (σ_p i) i
      _ = Fintype.card ι * d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ_p) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_mul]; exact hprod
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      mvTotalDegree_neg]
    exact hprod

private theorem charpoly_mvPoly_coeff_totalDegree_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℂ)) (d_tot : ℕ)
    (htot : ∀ i j : ι, (M i j).totalDegree ≤ d_tot) (m : ℕ) :
    ((M.charpoly).coeff m).totalDegree ≤ Fintype.card ι * d_tot :=
  charpoly_abstract_coeff_bound M MvPolynomial.totalDegree MvPolynomial.totalDegree_zero
    MvPolynomial.totalDegree_one mvTotalDegree_neg MvPolynomial.totalDegree_add
    MvPolynomial.totalDegree_mul d_tot htot m

private theorem charpoly_mvPoly_coeff_degreeOf_le {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℂ)) (d_var : ℕ) (v : σ)
    (hvar : ∀ i j : ι, (M i j).degreeOf v ≤ d_var) (m : ℕ) :
    ((M.charpoly).coeff m).degreeOf v ≤ Fintype.card ι * d_var :=
  charpoly_abstract_coeff_bound M (MvPolynomial.degreeOf v) (MvPolynomial.degreeOf_zero v)
    (MvPolynomial.degreeOf_one v) (MvPolynomial.degreeOf_neg v) (MvPolynomial.degreeOf_add_le v)
    (MvPolynomial.degreeOf_mul_le v) d_var hvar m

/-- Specialization of `MvPolynomial (Unit ⊕ GateRealParam j) ℝ` at a fixed scalar `t : ℝ`
into gate-only polynomials `MvPolynomial (GateRealParam j) ℝ`. -/
def specializeTimeMvPoly {j : ℕ} (t : ℝ) :
    MvPolynomial (Unit ⊕ GateRealParam j) ℝ →+* MvPolynomial (GateRealParam j) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ => MvPolynomial.C t) MvPolynomial.X)

private def specTimeComplexHom {j : ℕ} (t₀ : ℝ) :
    MvPolynomial (Unit ⊕ GateRealParam j) ℂ →+* MvPolynomial (GateRealParam j) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun _ => MvPolynomial.C (t₀ : ℂ)) MvPolynomial.X)

private theorem specTimeMvPoly_comm_re {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (Unit ⊕ GateRealParam j) ℂ) :
    specializeTimeMvPoly t₀ (mvPolyComplexRe q) =
      mvPolyComplexRe (specTimeComplexHom t₀ q) := by
  classical
  let JVar := Unit ⊕ GateRealParam j
  ext d
  conv_lhs =>
    unfold mvPolyComplexRe
    rw [map_sum]
  have hmon (m : JVar →₀ ℕ) (z : ℂ) :
      specializeTimeMvPoly t₀ (MvPolynomial.monomial m z.re) =
        mvPolyComplexRe (specTimeComplexHom t₀ (MvPolynomial.monomial m z)) := by
    have hprod_R : specializeTimeMvPoly t₀ (MvPolynomial.monomial m z.re) =
        MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
          (z.re * t₀ ^ m (.inl ())) := by
      unfold specializeTimeMvPoly
      rw [MvPolynomial.eval₂Hom_monomial]
      have hfinsupp : (m.prod fun u k =>
          (Sum.elim (fun _ : Unit => MvPolynomial.C t₀) MvPolynomial.X u :
            MvPolynomial (GateRealParam j) ℝ) ^ k) =
          MvPolynomial.C (t₀ ^ m (.inl ())) *
            MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn)) 1 := by
        rw [Finsupp.prod]
        let S_l := m.support.filter (fun u : JVar => u = .inl ())
        let S_r := m.support.filter (fun u : JVar => u ≠ .inl ())
        have hun : m.support = S_l ∪ S_r := by
          ext u; simp only [S_l, S_r, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint S_l S_r :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        conv_lhs => rw [hun, Finset.prod_union hdisj]
        congr 1
        · by_cases hl : (.inl () : JVar) ∈ m.support
          · have hSl : S_l = {.inl ()} := by
              ext u
              simp only [S_l, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨And.right, fun h => ⟨h ▸ hl, h⟩⟩
            rw [hSl, Finset.prod_singleton, Sum.elim_inl, ← map_pow]
          · have hm0 : m (.inl ()) = 0 := Finsupp.notMem_support_iff.mp hl
            have hSl : S_l = ∅ := by
              ext u; simp only [S_l, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hu heq; subst heq; exact hl hu
            rw [hSl, Finset.prod_empty, hm0, pow_zero, map_one]
        · have hmon_one : MvPolynomial.monomial
              (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
              (1 : ℝ) =
              ∏ v ∈ (m.comapDomain Sum.inr (Sum.inr_injective.injOn)).support,
                (MvPolynomial.X v : MvPolynomial (GateRealParam j) ℝ) ^ (m (.inr v)) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [Finsupp.comapDomain_apply]
          rw [hmon_one]
          let emb_r : GateRealParam j ↪ JVar := ⟨Sum.inr, Sum.inr_injective⟩
          have hSr : S_r =
              (m.comapDomain Sum.inr (Sum.inr_injective.injOn)).support.map emb_r := by
            ext u
            simp only [S_r, Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_map,
              Finsupp.comapDomain_apply, emb_r, Function.Embedding.coeFn_mk]
            rcases u with ⟨⟩ | v
            · constructor
              · rintro ⟨_, h⟩; exact (h rfl).elim
              · rintro ⟨_, _, hv⟩; exact nomatch hv
            · constructor
              · rintro ⟨hmv, _⟩; exact ⟨v, hmv, rfl⟩
              · rintro ⟨v', hmv', hv'⟩; cases Sum.inr.inj hv'; exact ⟨hmv', fun h => nomatch h⟩
          rw [hSr, Finset.prod_map]
          rfl
      rw [hfinsupp, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
    have hprod_C : specTimeComplexHom t₀ (MvPolynomial.monomial m z) =
        MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
          (z * (t₀ : ℂ) ^ m (.inl ())) := by
      unfold specTimeComplexHom
      rw [MvPolynomial.eval₂Hom_monomial]
      have hfinsupp : (m.prod fun u k =>
          (Sum.elim (fun _ : Unit => MvPolynomial.C (t₀ : ℂ)) MvPolynomial.X u :
            MvPolynomial (GateRealParam j) ℂ) ^ k) =
          MvPolynomial.C ((t₀ : ℂ) ^ m (.inl ())) *
            MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn)) 1 := by
        rw [Finsupp.prod]
        let S_l := m.support.filter (fun u : JVar => u = .inl ())
        let S_r := m.support.filter (fun u : JVar => u ≠ .inl ())
        have hun : m.support = S_l ∪ S_r := by
          ext u; simp only [S_l, S_r, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint S_l S_r :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        conv_lhs => rw [hun, Finset.prod_union hdisj]
        congr 1
        · by_cases hl : (.inl () : JVar) ∈ m.support
          · have hSl : S_l = {.inl ()} := by
              ext u
              simp only [S_l, Finset.mem_filter, Finset.mem_singleton]
              exact ⟨And.right, fun h => ⟨h ▸ hl, h⟩⟩
            rw [hSl, Finset.prod_singleton, Sum.elim_inl, ← map_pow]
          · have hm0 : m (.inl ()) = 0 := Finsupp.notMem_support_iff.mp hl
            have hSl : S_l = ∅ := by
              ext u; simp only [S_l, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hu heq; subst heq; exact hl hu
            rw [hSl, Finset.prod_empty, hm0, pow_zero, map_one]
        · have hmon_one : MvPolynomial.monomial
              (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
              (1 : ℂ) =
              ∏ v ∈ (m.comapDomain Sum.inr (Sum.inr_injective.injOn)).support,
                (MvPolynomial.X v : MvPolynomial (GateRealParam j) ℂ) ^ (m (.inr v)) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [Finsupp.comapDomain_apply]
          rw [hmon_one]
          let emb_r : GateRealParam j ↪ JVar := ⟨Sum.inr, Sum.inr_injective⟩
          have hSr : S_r =
              (m.comapDomain Sum.inr (Sum.inr_injective.injOn)).support.map emb_r := by
            ext u
            simp only [S_r, Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_map,
              Finsupp.comapDomain_apply, emb_r, Function.Embedding.coeFn_mk]
            rcases u with ⟨⟩ | v
            · constructor
              · rintro ⟨_, h⟩; exact (h rfl).elim
              · rintro ⟨_, _, hv⟩; exact nomatch hv
            · constructor
              · rintro ⟨hmv, _⟩; exact ⟨v, hmv, rfl⟩
              · rintro ⟨v', hmv', hv'⟩; cases Sum.inr.inj hv'; exact ⟨hmv', fun h => nomatch h⟩
          rw [hSr, Finset.prod_map]
          rfl
      rw [hfinsupp, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod_R, hprod_C]
    have hre_z : (z * (t₀ : ℂ) ^ m (.inl ())).re = z.re * t₀ ^ m (.inl ()) := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    unfold mvPolyComplexRe
    by_cases hw0 : z * (t₀ : ℂ) ^ m (.inl ()) = 0
    · rw [hw0] at hre_z ⊢
      simp [← hre_z]
    · rw [MvPolynomial.support_monomial, if_neg hw0, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, if_pos rfl, hre_z]
  have hre_add (p₁ p₂ : MvPolynomial (GateRealParam j) ℂ) :
      (mvPolyComplexRe (p₁ + p₂)).coeff d =
        (mvPolyComplexRe p₁).coeff d + (mvPolyComplexRe p₂).coeff d := by
    have hc (p : MvPolynomial (GateRealParam j) ℂ) :
        (mvPolyComplexRe p).coeff d = (p.coeff d).re := by
      unfold mvPolyComplexRe
      rw [MvPolynomial.coeff_sum]
      by_cases hd : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hne; simp only [MvPolynomial.coeff_monomial, if_neg hne]
        · intro h; exact (h hd).elim
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hd, Complex.zero_re]
        · intro b hb
          have hne : b ≠ d := fun heq => hd (heq ▸ hb)
          simp only [MvPolynomial.coeff_monomial, if_neg hne]
    rw [hc, hc, hc, MvPolynomial.coeff_add, Complex.add_re]
  have hre_sum {α_i : Type} (s : Finset α_i) (f : α_i → MvPolynomial (GateRealParam j) ℂ) :
      (mvPolyComplexRe (∑ a ∈ s, f a)).coeff d =
        ∑ a ∈ s, (mvPolyComplexRe (f a)).coeff d := by
    classical
    induction s using Finset.induction_on with
    | empty => unfold mvPolyComplexRe; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hre_add, ih]
  have hq_eq : q = ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m) := q.as_sum
  conv_rhs => rw [hq_eq, map_sum]
  rw [MvPolynomial.coeff_sum, hre_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [hmon m (q.coeff m)]

private theorem specTimeComplexHom_rename {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (GateRealParam j) ℂ) :
    specTimeComplexHom t₀ (MvPolynomial.rename Sum.inr q) = q := by
  induction q using MvPolynomial.induction_on with
  | C z => simp [specTimeComplexHom]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih]
      simp [specTimeComplexHom]

private theorem specTimeComplexHom_conj {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (Unit ⊕ GateRealParam j) ℂ) :
    specTimeComplexHom t₀ (MvPolynomial.map (starRingEnd ℂ) q) =
      MvPolynomial.map (starRingEnd ℂ) (specTimeComplexHom t₀ q) := by
  induction q using MvPolynomial.induction_on with
  | C z => simp [specTimeComplexHom]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p u ih =>
      rw [map_mul, MvPolynomial.map_X, map_mul, ih, map_mul, map_mul]
      congr 1
      rcases u with ⟨⟩ | v <;> simp [specTimeComplexHom]

private theorem list_prod_matrix_map {ι R₁ R₂ : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
    (L_m : List (Matrix ι ι R₁)) :
    (L_m.prod).map f = (L_m.map (fun B => B.map f)).prod := by
  induction L_m with
  | nil =>
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [Matrix.one_apply_ne hxy]
  | cons B tail ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      ext x y; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

/-- Explicit existential `MvPolynomial` characterization for fixed-architecture continuous
`S^1 × (SU(4))^j` circuit approximation along any degree-`≤ L` polynomial matrix curve on
`Register N`: `32 * j + 2` real gate/phase variables, `18 * j + 1` manifold equations of
`totalDegree ≤ 4`, and `2^N` PSD inequalities of `t`-degree `≤ 2^(N + 1) * L` and gate-degree
`≤ 2^(N + 1) * (j + 1)`. -/
theorem continuousCircuit_approx_iff_exists_mvPolynomial_system
    {N j L : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (hL : ∀ x y : Config N, (P_re x y).natDegree ≤ L ∧ (P_im x y).natDegree ≤ L)
    {e : ℝ} (he : 0 ≤ e) :
    Fintype.card (GateRealParam j) = 32 * j + 2 ∧
    Fintype.card (GateConstraintIdx j) = 18 * j + 1 ∧
    ∃ (eq_sys : GateConstraintIdx j → MvPolynomial (GateRealParam j) ℝ)
      (ineq_sys : Fin (2 ^ N) → MvPolynomial (Unit ⊕ GateRealParam j) ℝ),
      (∀ idx : GateConstraintIdx j, (eq_sys idx).totalDegree ≤ 4) ∧
      (∀ k : Fin (2 ^ N),
        (ineq_sys k).degreeOf (.inl ()) ≤ 2 ^ (N + 1) * L ∧
        ∀ t₀ : ℝ, (specializeTimeMvPoly t₀ (ineq_sys k)).totalDegree ≤ 2 ^ (N + 1) * (j + 1)) ∧
      ∀ t : ℝ,
        (∃ c : ℂ, ‖c‖ = 1 ∧ ∃ gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ,
          ‖evalPolyMatrix P_re P_im t - c • (arch.contraction gates : Register N)‖ ≤ e) ↔
        ∃ ξ : GateRealParam j → ℝ,
          (∀ idx : GateConstraintIdx j, MvPolynomial.eval ξ (eq_sys idx) = 0) ∧
          ∀ k : Fin (2 ^ N), 0 ≤ MvPolynomial.eval (Sum.elim (fun _ => t) ξ) (ineq_sys k) := by
  have hcard_var : Fintype.card (GateRealParam j) = 32 * j + 2 := by
    simp only [GateRealParam, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    ring
  have hcard_upper : Fintype.card UpperTriFin4 = 6 := by decide
  have hcard_eq : Fintype.card (GateConstraintIdx j) = 18 * j + 1 := by
    simp only [GateConstraintIdx, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, hcard_upper]
    ring
  refine ⟨hcard_var, hcard_eq, ?_⟩
  classical
  -- 1. Build S^1 × (SU(4))^j equations
  let G_mv (r : Fin j) : Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (GateRealParam j) ℂ) :=
    Matrix.of fun p q =>
      MvPolynomial.X (.inr (r, p, q, false)) +
        MvPolynomial.C Complex.I * MvPolynomial.X (.inr (r, p, q, true))
  let G_star_mv (r : Fin j) :
      Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (GateRealParam j) ℂ) :=
    Matrix.of fun p q =>
      MvPolynomial.X (.inr (r, q, p, false)) -
        MvPolynomial.C Complex.I * MvPolynomial.X (.inr (r, q, p, true))
  let U_err (r : Fin j) : Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (GateRealParam j) ℂ) :=
    G_star_mv r * G_mv r - 1
  let det_err (r : Fin j) : MvPolynomial (GateRealParam j) ℂ := (G_mv r).det - 1
  let eq_sys : GateConstraintIdx j → MvPolynomial (GateRealParam j) ℝ := fun idx =>
    match idx with
    | .inl () =>
        MvPolynomial.X (.inl false) ^ 2 + MvPolynomial.X (.inl true) ^ 2 - 1
    | .inr (r, .inl a) =>
        mvPolyComplexRe (U_err r (fin4EquivBoolPairSemi a) (fin4EquivBoolPairSemi a))
    | .inr (r, .inr (.inl (ab, false))) =>
        mvPolyComplexRe (U_err r (fin4EquivBoolPairSemi ab.1.1) (fin4EquivBoolPairSemi ab.1.2))
    | .inr (r, .inr (.inl (ab, true))) =>
        mvPolyComplexIm (U_err r (fin4EquivBoolPairSemi ab.1.1) (fin4EquivBoolPairSemi ab.1.2))
    | .inr (r, .inr (.inr false)) => mvPolyComplexRe (det_err r)
    | .inr (r, .inr (.inr true)) => mvPolyComplexIm (det_err r)
  have hG_tot (r : Fin j) (p q : Bool × Bool) : (G_mv r p q).totalDegree ≤ 1 := by
    dsimp only [G_mv, Matrix.of_apply]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hGs_tot (r : Fin j) (p q : Bool × Bool) : (G_star_mv r p q).totalDegree ≤ 1 := by
    dsimp only [G_star_mv, Matrix.of_apply]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [mvTotalDegree_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hU_tot (r : Fin j) (p q : Bool × Bool) : (U_err r p q).totalDegree ≤ 2 := by
    dsimp only [U_err]
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [Matrix.mul_apply]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by have := hGs_tot r p z; have := hG_tot r z q; omega)
    · rw [mvTotalDegree_neg]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [Matrix.one_apply_ne hpq]
  have hdet_tot (r : Fin j) : (det_err r).totalDegree ≤ 4 := by
    dsimp only [det_err]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simpa using det_mvPoly_totalDegree_le (G_mv r) 1 (hG_tot r)
    · rw [mvTotalDegree_neg]; simp
  have heq_deg (idx : GateConstraintIdx j) : (eq_sys idx).totalDegree ≤ 4 := by
    rcases idx with ⟨⟩ | ⟨r, a | ⟨⟨ab, b_im⟩ | b_det⟩⟩
    · dsimp only [eq_sys]
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
        · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
      · rw [mvTotalDegree_neg]; simp
    · exact ((mvPolyComplexRe_props _ (fun _ => 0)).2.1.trans (hU_tot r _ _)).trans (by decide)
    · cases b_im
      · exact ((mvPolyComplexRe_props _ (fun _ => 0)).2.1.trans (hU_tot r _ _)).trans (by decide)
      · exact ((mvPolyComplexIm_props _ (fun _ => 0)).2.trans (hU_tot r _ _)).trans (by decide)
    · cases b_det
      · exact (mvPolyComplexRe_props _ (fun _ => 0)).2.1.trans (hdet_tot r)
      · exact (mvPolyComplexIm_props _ (fun _ => 0)).2.trans (hdet_tot r)
  -- 2. Build the 2^N characteristic-polynomial inequalities in MvPolynomial (Unit ⊕ GateRealParam j) ℝ
  let JVar := Unit ⊕ GateRealParam j
  let liftTimePoly (p : Polynomial ℝ) : MvPolynomial JVar ℂ :=
    Polynomial.aeval (MvPolynomial.X (.inl ()) : MvPolynomial JVar ℂ) (p.map Complex.ofRealHom)
  let A_mv : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) :=
    Matrix.of fun x y =>
      liftTimePoly (P_re x y) + MvPolynomial.C Complex.I * liftTimePoly (P_im x y)
  let c_mv : MvPolynomial JVar ℂ :=
    MvPolynomial.X (.inr (.inl false)) +
      MvPolynomial.C Complex.I * MvPolynomial.X (.inr (.inl true))
  let gateLift_mv (r : Fin j) : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) :=
    Matrix.of fun x y =>
      if ∀ q : Fin N, q ≠ (arch.sites r).1 → q ≠ (arch.sites r).2 → x q = y q then
        MvPolynomial.rename Sum.inr
          (G_mv r (x (arch.sites r).1, x (arch.sites r).2) (y (arch.sites r).1, y (arch.sites r).2))
      else 0
  let W_mv : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) :=
    c_mv • ((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod
  let Diff_mv : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) := A_mv - W_mv
  let Diff_star_mv : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) :=
    Matrix.of fun x y => MvPolynomial.map (starRingEnd ℂ) (Diff_mv y x)
  let M_mv : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ) :=
    (MvPolynomial.C ((e ^ 2 : ℝ) : ℂ) : MvPolynomial JVar ℂ) •
      (1 : Matrix (Config N) (Config N) (MvPolynomial JVar ℂ)) -
      Diff_star_mv * Diff_mv
  have hDN_eq : Fintype.card (Config N) = 2 ^ N := by simp [Config]
  let ineq_sys : Fin (2 ^ N) → MvPolynomial JVar ℝ := fun k =>
    MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1)) *
      mvPolyComplexRe (((M_mv.charpoly).coeff (2 ^ N - (k.val + 1))))
  have hmap_conj_tot {σ_v : Type} (q : MvPolynomial σ_v ℂ) :
      (MvPolynomial.map (starRingEnd ℂ) q).totalDegree ≤ q.totalDegree :=
    MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset (starRingEnd ℂ) q)
  have hmap_conj_deg {σ_v : Type} (v : σ_v) (q : MvPolynomial σ_v ℂ) :
      (MvPolynomial.map (starRingEnd ℂ) q).degreeOf v ≤ q.degreeOf v := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_mono (MvPolynomial.support_map_subset (starRingEnd ℂ) q)
  have hlift_tdeg (p : Polynomial ℝ) : (liftTimePoly p).degreeOf (.inl ()) ≤ p.natDegree := by
    dsimp only [liftTimePoly]
    rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
    have hn_lt : n < (p.map Complex.ofRealHom).natDegree + 1 := Finset.mem_range.mp hn
    have hn_le : n ≤ p.natDegree :=
      (Nat.lt_succ_iff.mp hn_lt).trans Polynomial.natDegree_map_le
    rw [Algebra.smul_def]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (by simp [hn_le])
  have hrename_inr_tdeg (q : MvPolynomial (GateRealParam j) ℂ) :
      (MvPolynomial.rename Sum.inr q : MvPolynomial JVar ℂ).degreeOf (.inl ()) = 0 := by
    induction q using MvPolynomial.induction_on with
    | C z => simp
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero
          ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ih₁.le ih₂.le))
    | mul_X p v ih =>
        rw [map_mul, MvPolynomial.rename_X, MvPolynomial.degreeOf_mul_X_of_ne _ (by simp), ih]
  have hlist_prod_deg {σ_v : Type} (d_step : ℕ)
      (L_mat : List (Matrix (Config N) (Config N) (MvPolynomial σ_v ℂ)))
      (hL_tot : ∀ B ∈ L_mat, ∀ x y, (B x y).totalDegree ≤ d_step) :
      ∀ x y, (L_mat.prod x y).totalDegree ≤ L_mat.length * d_step := by
    induction L_mat with
    | nil =>
        intro x y
        simp only [List.prod_nil, List.length_nil, zero_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [Matrix.one_apply_ne hxy]
    | cons B tail ih =>
        intro x y
        rw [List.prod_cons, List.length_cons, Nat.succ_mul, Matrix.mul_apply]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
        have hB := hL_tot B List.mem_cons_self x z
        have htail := ih (fun B' hB' => hL_tot B' (List.mem_cons_of_mem B hB')) z y
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hlist_prod_tdeg
      (L_mat : List (Matrix (Config N) (Config N) (MvPolynomial JVar ℂ)))
      (hL_zero : ∀ B ∈ L_mat, ∀ x y, (B x y).degreeOf (.inl ()) = 0) :
      ∀ x y, (L_mat.prod x y).degreeOf (.inl ()) = 0 := by
    induction L_mat with
    | nil =>
        intro x y
        simp only [List.prod_nil]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [Matrix.one_apply_ne hxy]
    | cons B tail ih =>
        intro x y
        rw [List.prod_cons, Matrix.mul_apply]
        refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans
          (Finset.sup_le fun z _ => ?_))
        have hB := hL_zero B List.mem_cons_self x z
        have htail := ih (fun B' hB' => hL_zero B' (List.mem_cons_of_mem B hB')) z y
        exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)
  have hW_tdeg (x y : Config N) : (W_mv x y).degreeOf (.inl ()) = 0 := by
    dsimp only [W_mv]
    rw [Matrix.smul_apply, smul_eq_mul]
    have hc0 : c_mv.degreeOf (.inl ()) = 0 := by
      dsimp only [c_mv]
      refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (MvPolynomial.degreeOf_X_of_ne (by simp)).le
      · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
          (MvPolynomial.degreeOf_X_of_ne (by simp)).le
    have hp0 : (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod x y).degreeOf
        (.inl ()) = 0 := by
      refine hlist_prod_tdeg _ (fun B hB u v => ?_) x y
      rw [List.mem_reverse, List.mem_ofFn] at hB
      obtain ⟨r, rfl⟩ := hB
      dsimp only [gateLift_mv, Matrix.of_apply]
      split_ifs
      · exact hrename_inr_tdeg _
      · simp
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega))
  have hDiff_tdeg (x y : Config N) : (Diff_mv x y).degreeOf (.inl ()) ≤ L := by
    dsimp only [Diff_mv]
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · dsimp only [A_mv, Matrix.of_apply]
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
      · exact (hlift_tdeg _).trans (hL x y).1
      · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((hlift_tdeg _).trans (hL x y).2)
    · rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg, ← MvPolynomial.degreeOf_eq_sup,
        hW_tdeg x y]
      exact Nat.zero_le L
  have hM_tdeg (x y : Config N) : (M_mv x y).degreeOf (.inl ()) ≤ 2 * L := by
    dsimp only [M_mv]
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.one_apply_eq, mul_one, MvPolynomial.degreeOf_C]
        exact Nat.zero_le _
      · simp [Matrix.one_apply_ne hxy]
    · rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg, ← MvPolynomial.degreeOf_eq_sup,
        Matrix.mul_apply]
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun z _ => ?_)
      have h1 : (Diff_star_mv x z).degreeOf (.inl ()) ≤ L := by
        dsimp only [Diff_star_mv, Matrix.of_apply]
        exact (hmap_conj_deg (Sum.inl () : JVar) (Diff_mv z x)).trans (hDiff_tdeg z x)
      have h2 := hDiff_tdeg z y
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)
  let specTimeC (t₀ : ℝ) : MvPolynomial JVar ℂ →+* MvPolynomial (GateRealParam j) ℂ :=
    specTimeComplexHom t₀
  have hspec_comm_re (t₀ : ℝ) (q : MvPolynomial JVar ℂ) :
      specializeTimeMvPoly t₀ (mvPolyComplexRe q) = mvPolyComplexRe (specTimeC t₀ q) :=
    specTimeMvPoly_comm_re t₀ q
  have hspec_rename (t₀ : ℝ) (q : MvPolynomial (GateRealParam j) ℂ) :
      specTimeC t₀ (MvPolynomial.rename Sum.inr q) = q :=
    specTimeComplexHom_rename t₀ q
  have hspec_conj (t₀ : ℝ) (q : MvPolynomial JVar ℂ) :
      specTimeC t₀ (MvPolynomial.map (starRingEnd ℂ) q) =
        MvPolynomial.map (starRingEnd ℂ) (specTimeC t₀ q) :=
    specTimeComplexHom_conj t₀ q
  have hlist_map_prod {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂)
      (L_m : List (Matrix (Config N) (Config N) R₁)) :
      (L_m.prod).map f = (L_m.map (fun B => B.map f)).prod :=
    list_prod_matrix_map f L_m
  have hineq_bounds (k : Fin (2 ^ N)) :
      (ineq_sys k).degreeOf (.inl ()) ≤ 2 ^ (N + 1) * L ∧
      ∀ t₀ : ℝ, (specializeTimeMvPoly t₀ (ineq_sys k)).totalDegree ≤ 2 ^ (N + 1) * (j + 1) := by
    refine ⟨?_, fun t₀ => ?_⟩
    · have hchar_t := charpoly_mvPoly_coeff_degreeOf_le M_mv (2 * L) (Sum.inl () : JVar) hM_tdeg
        (2 ^ N - (k.val + 1))
      rw [hDN_eq] at hchar_t
      have hrew : 2 ^ N * (2 * L) = 2 ^ (N + 1) * L := by rw [pow_succ]; ring
      dsimp only [ineq_sys]
      refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
      exact ((mvPolyComplexRe_props _ (fun _ => 0)).2.2 (Sum.inl () : JVar)).trans
        (hchar_t.trans_eq hrew)
    · have hA_spec_tot (x y : Config N) : ((A_mv.map (specTimeC t₀)) x y).totalDegree = 0 := by
        dsimp only [A_mv]
        rw [Matrix.map_apply, Matrix.of_apply, map_add, map_mul]
        have h1 : specTimeC t₀ (liftTimePoly (P_re x y)) =
            MvPolynomial.C (((P_re x y).eval t₀ : ℝ) : ℂ) := by
          dsimp only [liftTimePoly]
          induction (P_re x y) using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
              rw [Polynomial.map_add, map_add, map_add, ih₁, ih₂, Polynomial.eval_add,
                Complex.ofReal_add, MvPolynomial.C_add]
          | monomial n a =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                RingHom.map_mul, RingHom.map_pow]
              dsimp only [specTimeC, specTimeComplexHom]
              rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                Sum.elim_inl, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul, Polynomial.eval_monomial,
                Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
        have h2 : specTimeC t₀ (liftTimePoly (P_im x y)) =
            MvPolynomial.C (((P_im x y).eval t₀ : ℝ) : ℂ) := by
          dsimp only [liftTimePoly]
          induction (P_im x y) using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
              rw [Polynomial.map_add, map_add, map_add, ih₁, ih₂, Polynomial.eval_add,
                Complex.ofReal_add, MvPolynomial.C_add]
          | monomial n a =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                RingHom.map_mul, RingHom.map_pow]
              dsimp only [specTimeC, specTimeComplexHom]
              rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
                Sum.elim_inl, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul, Polynomial.eval_monomial,
                Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
        have hI : specTimeC t₀ (MvPolynomial.C Complex.I) = MvPolynomial.C Complex.I := by
          simp [specTimeC, specTimeComplexHom]
        rw [h1, h2, hI, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
        exact MvPolynomial.totalDegree_C _
      have hW_spec_tot (x y : Config N) : ((W_mv.map (specTimeC t₀)) x y).totalDegree ≤ j + 1 := by
        dsimp only [W_mv]
        rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
        have hc_t : (specTimeC t₀ c_mv).totalDegree ≤ 1 := by
          dsimp only [c_mv]
          rw [map_add, map_mul]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · simp [specTimeC, specTimeComplexHom]
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (by simp [specTimeC, specTimeComplexHom])
        have hprod_eq : (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod).map
            (specTimeC t₀) =
            (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).map
              (fun B => B.map (specTimeC t₀))).prod :=
          hlist_map_prod (specTimeC t₀) _
        have hp_t : ((((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod).map
            (specTimeC t₀) x y).totalDegree ≤ j := by
          rw [hprod_eq]
          have hlen : (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).map
              (fun B => B.map (specTimeC t₀))).length = j := by simp
          have hb := hlist_prod_deg 1
            (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).map
              (fun B => B.map (specTimeC t₀)))
            (fun B hB u v => by
              rw [List.mem_map] at hB
              obtain ⟨B₀, hB₀, rfl⟩ := hB
              rw [List.mem_reverse, List.mem_ofFn] at hB₀
              obtain ⟨r, rfl⟩ := hB₀
              dsimp only [gateLift_mv]
              rw [Matrix.map_apply, Matrix.of_apply]
              split_ifs
              · rw [hspec_rename t₀]
                exact hG_tot r _ _
              · simp) x y
          rw [hlen, mul_one] at hb
          exact hb
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by change (specTimeC t₀ c_mv).totalDegree +
            ((((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod).map
              (specTimeC t₀) x y).totalDegree ≤ j + 1; omega)
      have hDiff_spec_tot (x y : Config N) :
          ((Diff_mv.map (specTimeC t₀)) x y).totalDegree ≤ j + 1 := by
        dsimp only [Diff_mv]
        rw [Matrix.map_apply, Matrix.sub_apply, map_sub, sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · change ((A_mv.map (specTimeC t₀)) x y).totalDegree ≤ j + 1
          rw [hA_spec_tot x y]; exact Nat.zero_le _
        · rw [mvTotalDegree_neg]
          exact hW_spec_tot x y
      have hM_spec_tot (x y : Config N) :
          ((M_mv.map (specTimeC t₀)) x y).totalDegree ≤ 2 * (j + 1) := by
        dsimp only [M_mv]
        rw [Matrix.map_apply, Matrix.sub_apply, map_sub, sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [Matrix.smul_apply, smul_eq_mul, map_mul]
          by_cases hxy : x = y
          · subst hxy
            rw [Matrix.one_apply_eq, map_one, mul_one]
            dsimp only [specTimeC, specTimeComplexHom]
            rw [MvPolynomial.eval₂Hom_C, MvPolynomial.totalDegree_C]
            exact Nat.zero_le _
          · simp [Matrix.one_apply_ne hxy]
        · rw [mvTotalDegree_neg, Matrix.mul_apply, map_sum]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
          rw [map_mul]
          have h1 : (specTimeC t₀ (Diff_star_mv x z)).totalDegree ≤ j + 1 := by
            dsimp only [Diff_star_mv, Matrix.of_apply]
            rw [hspec_conj t₀]
            exact (hmap_conj_tot _).trans (hDiff_spec_tot z x)
          have h2 : (specTimeC t₀ (Diff_mv z y)).totalDegree ≤ j + 1 := by
            change ((Diff_mv.map (specTimeC t₀)) z y).totalDegree ≤ j + 1
            exact hDiff_spec_tot z y
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hchar_tot := charpoly_mvPoly_coeff_totalDegree_le (M_mv.map (specTimeC t₀))
        (2 * (j + 1)) hM_spec_tot (2 ^ N - (k.val + 1))
      rw [hDN_eq] at hchar_tot
      have hrew : 2 ^ N * (2 * (j + 1)) = 2 ^ (N + 1) * (j + 1) := by rw [pow_succ]; ring
      dsimp only [ineq_sys]
      rw [map_mul, hspec_comm_re]
      have hC_spec : specializeTimeMvPoly (j := j) t₀
          (MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1))) =
          (MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1)) : MvPolynomial (GateRealParam j) ℝ) := by
        simp [specializeTimeMvPoly]
      rw [hC_spec, ← Polynomial.coeff_map, ← Matrix.charpoly_map]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (mvPolyComplexRe_props _ (fun _ => 0)).2.1.trans (hchar_tot.trans_eq hrew)
  refine ⟨eq_sys, ineq_sys, heq_deg, hineq_bounds, fun t => ?_⟩
  -- 3. Prove exact equivalence between S^1 × (SU(4))^j witnesses and real solutions ξ
  let decodePhase (ξ : GateRealParam j → ℝ) : ℂ := ⟨ξ (.inl false), ξ (.inl true)⟩
  let decodeGate (ξ : GateRealParam j → ℝ) (r : Fin j) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun p q => ⟨ξ (.inr (r, p, q, false)), ξ (.inr (r, p, q, true))⟩
  have hG_eval (ξ : GateRealParam j → ℝ) (r : Fin j) :
      (G_mv r).map (MvPolynomial.eval (fun v => (ξ v : ℂ))) = decodeGate ξ r := by
    ext p q
    simp only [G_mv, decodeGate, Matrix.map_apply, Matrix.of_apply,
      map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    apply Complex.ext <;> simp
  have hGs_eval (ξ : GateRealParam j → ℝ) (r : Fin j) :
      (G_star_mv r).map (MvPolynomial.eval (fun v => (ξ v : ℂ))) = (decodeGate ξ r)ᴴ := by
    ext p q
    simp only [G_star_mv, decodeGate, Matrix.map_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, map_sub, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    apply Complex.ext <;> simp
  have hU_err_eval (ξ : GateRealParam j → ℝ) (r : Fin j) (p q : Bool × Bool) :
      MvPolynomial.eval (fun v => (ξ v : ℂ)) (U_err r p q) =
        ((decodeGate ξ r)ᴴ * decodeGate ξ r - 1) p q := by
    dsimp only [U_err]
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, ← hGs_eval ξ r, ← hG_eval ξ r]
      rfl
    · by_cases hpq : p = q
      · subst hpq; simp
      · simp [Matrix.one_apply_ne hpq]
  have hdet_err_eval (ξ : GateRealParam j → ℝ) (r : Fin j) :
      MvPolynomial.eval (fun v => (ξ v : ℂ)) (det_err r) = (decodeGate ξ r).det - 1 := by
    dsimp only [det_err]
    rw [map_sub, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hG_eval ξ r]
  have heq_iff (ξ : GateRealParam j → ℝ) :
      (∀ idx : GateConstraintIdx j, MvPolynomial.eval ξ (eq_sys idx) = 0) ↔
        (‖decodePhase ξ‖ = 1 ∧
          ∀ r : Fin j, decodeGate ξ r ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ) := by
    have hphase_iff :
        MvPolynomial.eval ξ (eq_sys (.inl ())) = 0 ↔ ‖decodePhase ξ‖ = 1 := by
      dsimp only [eq_sys, decodePhase]
      simp only [map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X]
      have hnormSq : Complex.normSq (⟨ξ (.inl false), ξ (.inl true)⟩ : ℂ) =
          ξ (.inl false) ^ 2 + ξ (.inl true) ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [sub_eq_zero, ← hnormSq, Complex.norm_def]
      exact ⟨fun h => by rw [h, Real.sqrt_one],
        fun h => by
          have hsq := congrArg (· ^ 2) h
          simpa only [one_pow, Real.sq_sqrt (Complex.normSq_nonneg _)] using hsq⟩
    constructor
    · intro hall
      refine ⟨hphase_iff.mp (hall (.inl ())), fun r => ?_⟩
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
      let E_mat := (decodeGate ξ r)ᴴ * decodeGate ξ r - 1
      have hE_herm : E_matᴴ = E_mat := by
        dsimp only [E_mat]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_one]
      have hE_zero : E_mat = 0 := by
        ext p q
        let a := fin4EquivBoolPairSemi.symm p
        let b := fin4EquivBoolPairSemi.symm q
        have hpa : fin4EquivBoolPairSemi a = p := fin4EquivBoolPairSemi.apply_symm_apply p
        have hqb : fin4EquivBoolPairSemi b = q := fin4EquivBoolPairSemi.apply_symm_apply q
        rcases lt_trichotomy a b with hab | hab | hba
        · have hre0 := hall (.inr (r, .inr (.inl (⟨(a, b), hab⟩, false))))
          have him0 := hall (.inr (r, .inr (.inl (⟨(a, b), hab⟩, true))))
          dsimp only [eq_sys] at hre0 him0
          rw [(mvPolyComplexRe_props _ ξ).1, hpa, hqb, hU_err_eval] at hre0
          rw [(mvPolyComplexIm_props _ ξ).1, hpa, hqb, hU_err_eval] at him0
          exact Complex.ext hre0 him0
        · have hpq : p = q := by rw [← hpa, ← hqb, hab]
          subst hpq
          have hre0 := hall (.inr (r, .inl a))
          dsimp only [eq_sys] at hre0
          rw [(mvPolyComplexRe_props _ ξ).1, hpa, hU_err_eval] at hre0
          have hself : star (E_mat p p) = E_mat p p := by
            simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hE_herm p) p
          have him0 : (E_mat p p).im = 0 := by
            have hi := congrArg Complex.im hself
            simp only [Complex.star_def, Complex.conj_im] at hi
            linarith
          exact Complex.ext hre0 him0
        · have hre0 := hall (.inr (r, .inr (.inl (⟨(b, a), hba⟩, false))))
          have him0 := hall (.inr (r, .inr (.inl (⟨(b, a), hba⟩, true))))
          dsimp only [eq_sys] at hre0 him0
          rw [(mvPolyComplexRe_props _ ξ).1, hqb, hpa, hU_err_eval] at hre0
          rw [(mvPolyComplexIm_props _ ξ).1, hqb, hpa, hU_err_eval] at him0
          have hqp : E_mat q p = 0 := Complex.ext hre0 him0
          have hsym : E_mat p q = star (E_mat q p) := by
            simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hE_herm p) q).symm
          rw [hsym, hqp, star_zero, Matrix.zero_apply]
      have hdet_re := hall (.inr (r, .inr (.inr false)))
      have hdet_im := hall (.inr (r, .inr (.inr true)))
      dsimp only [eq_sys] at hdet_re hdet_im
      rw [(mvPolyComplexRe_props _ ξ).1, hdet_err_eval] at hdet_re
      rw [(mvPolyComplexIm_props _ ξ).1, hdet_err_eval] at hdet_im
      have hdet0 : (decodeGate ξ r).det - 1 = 0 := Complex.ext hdet_re hdet_im
      rw [star_eq_conjTranspose]
      exact ⟨sub_eq_zero.mp hE_zero, sub_eq_zero.mp hdet0⟩
    · rintro ⟨hc, hsu⟩ idx
      rcases idx with ⟨⟩ | ⟨r, a | ⟨⟨ab, b_im⟩ | b_det⟩⟩
      · exact hphase_iff.mpr hc
      · obtain ⟨hu_r, _⟩ := Matrix.mem_specialUnitaryGroup_iff.mp (hsu r)
        have h1 : (decodeGate ξ r)ᴴ * decodeGate ξ r - 1 = 0 :=
          sub_eq_zero.mpr (by rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hu_r)
        dsimp only [eq_sys]
        rw [(mvPolyComplexRe_props _ ξ).1, hU_err_eval, h1, Matrix.zero_apply, Complex.zero_re]
      · obtain ⟨hu_r, _⟩ := Matrix.mem_specialUnitaryGroup_iff.mp (hsu r)
        have h1 : (decodeGate ξ r)ᴴ * decodeGate ξ r - 1 = 0 :=
          sub_eq_zero.mpr (by rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hu_r)
        cases b_im
        · dsimp only [eq_sys]
          rw [(mvPolyComplexRe_props _ ξ).1, hU_err_eval, h1, Matrix.zero_apply, Complex.zero_re]
        · dsimp only [eq_sys]
          rw [(mvPolyComplexIm_props _ ξ).1, hU_err_eval, h1, Matrix.zero_apply, Complex.zero_im]
      · obtain ⟨_, hd_r⟩ := Matrix.mem_specialUnitaryGroup_iff.mp (hsu r)
        have hd0 : (decodeGate ξ r).det - 1 = 0 := sub_eq_zero.mpr hd_r
        cases b_det
        · dsimp only [eq_sys]
          rw [(mvPolyComplexRe_props _ ξ).1, hdet_err_eval, hd0, Complex.zero_re]
        · dsimp only [eq_sys]
          rw [(mvPolyComplexIm_props _ ξ).1, hdet_err_eval, hd0, Complex.zero_im]
  -- Evaluate M_mv at (t, ξ) when decodeGate ξ r ∈ SU(4)
  have hM_mv_eval (ξ : GateRealParam j → ℝ)
      (gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ)
      (hgates : ∀ r : Fin j, (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) = decodeGate ξ r) :
      let evJ : JVar → ℂ := fun u => Complex.ofReal (Sum.elim (fun _ : Unit => t) ξ u)
      M_mv.map (MvPolynomial.eval evJ) =
        ((e ^ 2 : ℂ) • (1 : Register N) -
          (evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N))ᴴ *
            (evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N))) := by
    intro evJ
    have hev_inr (q : MvPolynomial (GateRealParam j) ℂ) :
        MvPolynomial.eval evJ (MvPolynomial.rename Sum.inr q) =
          MvPolynomial.eval (fun v => (ξ v : ℂ)) q := by
      rw [MvPolynomial.eval_rename]; rfl
    have hev_lift (p : Polynomial ℝ) :
        MvPolynomial.eval evJ (liftTimePoly p) = ((p.eval t : ℝ) : ℂ) := by
      dsimp only [liftTimePoly]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, map_add, map_add, ih₁, ih₂, Polynomial.eval_add,
            Complex.ofReal_add]
      | monomial n a =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_monomial,
            Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
          rfl
    have hA_ev : A_mv.map (MvPolynomial.eval evJ) = evalPolyMatrix P_re P_im t := by
      ext x y
      simp only [A_mv, evalPolyMatrix, Matrix.map_apply, Matrix.of_apply,
        map_add, map_mul, MvPolynomial.eval_C, hev_lift]
      apply Complex.ext <;> simp
    have hgateLift_ev (r : Fin j) :
        (gateLift_mv r).map (MvPolynomial.eval evJ) =
          (arch.gateLift r (gates r) : Register N) := by
      ext x y
      simp only [gateLift_mv, Matrix.map_apply, Matrix.of_apply]
      unfold GaloisForLFunctions.HTGeometry.TwoQubitArchitecture.gateLift
        GaloisForLFunctions.HTGeometry.twoQubitLift
      rw [GaloisForLFunctions.HTGeometry.unitaryGroupReindex_coe]
      change _ = (Quantum.tensorGate
        (GaloisForLFunctions.HTGeometry.specialUnitaryAsUnitary (gates r)) 1).val
          ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig
            (arch.sites r).1 (arch.sites r).2 (arch.distinct r)).symm.symm x)
          ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig
            (arch.sites r).1 (arch.sites r).2 (arch.distinct r)).symm.symm y)
      rw [Quantum.tensorGate_val, Equiv.symm_symm]
      let a := (arch.sites r).1
      let b := (arch.sites r).2
      change _ = (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x a, x b) (y a, y b) *
        (1 : Matrix ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool)
          ({q : Fin N // q ≠ a ∧ q ≠ b} → Bool) ℂ) (fun q => x q.1) (fun q => y q.1)
      rw [Matrix.one_apply]
      by_cases hall : ∀ q : Fin N, q ≠ a → q ≠ b → x q = y q
      · rw [if_pos hall, hev_inr]
        have hrest : (fun q : {q : Fin N // q ≠ a ∧ q ≠ b} => x q.1) = fun q => y q.1 :=
          funext fun q => hall q.1 q.2.1 q.2.2
        rw [if_pos hrest, mul_one, hgates r, ← hG_eval ξ r, Matrix.map_apply]
      · rw [if_neg hall, map_zero]
        have hrest : (fun q : {q : Fin N // q ≠ a ∧ q ≠ b} => x q.1) ≠ fun q => y q.1 := by
          intro heq; apply hall; intro q hqa hqb; exact congrFun heq ⟨q, hqa, hqb⟩
        rw [if_neg hrest, mul_zero]
    have hW_ev : W_mv.map (MvPolynomial.eval evJ) =
        decodePhase ξ • (arch.contraction gates : Register N) := by
      have hc_ev : MvPolynomial.eval evJ c_mv = decodePhase ξ := by
        dsimp only [c_mv, decodePhase, evJ]
        simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Sum.elim_inr]
        apply Complex.ext <;> simp
      have hprod_ev : (((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod).map
          (MvPolynomial.eval evJ) = (arch.contraction gates : Register N) := by
        rw [hlist_map_prod, List.map_reverse, List.map_ofFn]
        have hfn : ((fun B => B.map (MvPolynomial.eval evJ)) ∘ fun r => gateLift_mv r) =
            fun r => (arch.gateLift r (gates r) : Register N) := funext hgateLift_ev
        rw [hfn]
        let word : List (UGroup N) := List.ofFn fun r => arch.gateLift r (gates r)
        have hcoe_prod : ∀ L_u : List (UGroup N),
            ((L_u.prod : UGroup N) : Register N) =
              (L_u.map (fun U : UGroup N => (U : Register N))).prod := by
          intro L_u
          induction L_u with
          | nil => rfl
          | cons U tail ih =>
              rw [List.prod_cons, List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
        have hmap_w : List.map (fun U : UGroup N => (U : Register N)) word =
            List.ofFn fun r => (arch.gateLift r (gates r) : Register N) := by
          dsimp only [word]; rw [List.map_ofFn]; rfl
        rw [← hmap_w, ← List.map_reverse,
          GaloisForLFunctions.HTGeometry.TwoQubitArchitecture.contraction,
          show (List.ofFn fun r => arch.gateLift r (gates r)) = word from rfl,
          hcoe_prod]
      ext x y
      dsimp only [W_mv]
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hc_ev]
      change decodePhase ξ *
        ((((List.ofFn fun r : Fin j => gateLift_mv r).reverse).prod).map
          (MvPolynomial.eval evJ)) x y = _
      rw [hprod_ev, Matrix.smul_apply, smul_eq_mul]
    have hDiff_ev : Diff_mv.map (MvPolynomial.eval evJ) =
        evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N) := by
      ext x y
      dsimp only [Diff_mv]
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
      change (A_mv.map (MvPolynomial.eval evJ)) x y -
        (W_mv.map (MvPolynomial.eval evJ)) x y = _
      rw [hA_ev, hW_ev, Matrix.sub_apply]
    have hconj_ev (q : MvPolynomial JVar ℂ) :
        MvPolynomial.eval evJ (MvPolynomial.map (starRingEnd ℂ) q) =
          star (MvPolynomial.eval evJ q) := by
      induction q using MvPolynomial.induction_on with
      | C z => simp
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, star_add, ih₁, ih₂]
      | mul_X p u ih =>
          rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, star_mul', ih]
          congr 1
          simp [evJ]
    have hDiffs_ev : Diff_star_mv.map (MvPolynomial.eval evJ) =
        (evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N))ᴴ := by
      ext x y
      dsimp only [Diff_star_mv]
      rw [Matrix.map_apply, Matrix.of_apply, hconj_ev]
      change star ((Diff_mv.map (MvPolynomial.eval evJ)) y x) = _
      rw [hDiff_ev, Matrix.conjTranspose_apply]
    have hmul_ev : (Diff_star_mv * Diff_mv).map (MvPolynomial.eval evJ) =
        Diff_star_mv.map (MvPolynomial.eval evJ) *
          Diff_mv.map (MvPolynomial.eval evJ) := by
      ext x y; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    ext x y
    dsimp only [M_mv]
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
    change _ - ((Diff_star_mv * Diff_mv).map (MvPolynomial.eval evJ)) x y = _
    rw [hmul_ev, hDiffs_ev, hDiff_ev, Matrix.sub_apply]
    congr 1
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.ofReal_pow]
    · simp [Matrix.one_apply_ne hxy]
  have hineq_eval_iff (ξ : GateRealParam j → ℝ)
      (gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ)
      (hgates : ∀ r : Fin j, (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) = decodeGate ξ r) :
      (∀ k : Fin (2 ^ N), 0 ≤ MvPolynomial.eval (Sum.elim (fun _ => t) ξ) (ineq_sys k)) ↔
        ‖evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N)‖ ≤ e := by
    rw [(opNorm_le_iff_charpoly_altCoeffs_nonneg
      (evalPolyMatrix P_re P_im t - decodePhase ξ • (arch.contraction gates : Register N)) he).2,
      hDN_eq]
    have hper_k (k : Fin (2 ^ N)) :
        MvPolynomial.eval (Sum.elim (fun _ : Unit => t) ξ) (ineq_sys k) =
          (-1 : ℝ) ^ (k.val + 1) *
            ((((e ^ 2 : ℂ) • (1 : Register N) -
              (evalPolyMatrix P_re P_im t -
                decodePhase ξ • (arch.contraction gates : Register N))ᴴ *
                (evalPolyMatrix P_re P_im t -
                  decodePhase ξ • (arch.contraction gates : Register N))).charpoly.coeff
                    (2 ^ N - (k.val + 1))).re) := by
      dsimp only [ineq_sys]
      rw [map_mul, MvPolynomial.eval_C, (mvPolyComplexRe_props _ _).1]
      congr 1
      rw [← hM_mv_eval ξ gates hgates, Matrix.charpoly_map, Polynomial.coeff_map]
    constructor
    · intro hall m hm
      obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hm
      let k : Fin (2 ^ N) := ⟨m - 1, by omega⟩
      have hk1 : k.val + 1 = m := by dsimp [k]; omega
      have hq := hall k
      rw [hper_k k, hk1] at hq
      exact hq
    · intro hall k
      rw [hper_k k]
      exact hall (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  constructor
  · rintro ⟨c, hc, gates, hnorm⟩
    let ξ : GateRealParam j → ℝ := fun v =>
      match v with
      | .inl false => c.re
      | .inl true => c.im
      | .inr (r, p, q, false) => ((gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) p q).re
      | .inr (r, p, q, true) => ((gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) p q).im
    have hc_eq : decodePhase ξ = c := Complex.ext rfl rfl
    have hg_eq (r : Fin j) : decodeGate ξ r = (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
      ext p q; exact Complex.ext rfl rfl
    refine ⟨ξ, (heq_iff ξ).mpr ⟨by rw [hc_eq]; exact hc, fun r => by rw [hg_eq r]; exact (gates r).2⟩,
      (hineq_eval_iff ξ gates (fun r => (hg_eq r).symm)).mpr (by rwa [hc_eq])⟩
  · rintro ⟨ξ, heq0, hineq0⟩
    obtain ⟨hc, hsu⟩ := (heq_iff ξ).mp heq0
    let gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
      fun r => ⟨decodeGate ξ r, hsu r⟩
    exact ⟨decodePhase ξ, hc, gates, (hineq_eval_iff ξ gates (fun _ => rfl)).mp hineq0⟩

/-- Active-budget dimension floor near `1 / 10`: for all sufficiently large `N`, every gate budget
`j` whose `torusCriticalHeight e V j` enters `Ioc (1 / 10) (1 / 10 + δ)` (`δ ≤ 1 / 250`) satisfies
`2^N / (7 * (N + 1)) < j` and `2^N < 15 * j + (2^N - 1)`. -/
theorem eventually_active_tenth_budget_dim_gt_two_pow :
    ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (e : Config N ≃ Fin (d + 1)) (V : UGroup N) (j : ℕ) {δ : ℝ},
      δ ≤ 1 / 250 →
      torusCriticalHeight e V j ∈ Ioc (1 / 10) (1 / 10 + δ) →
      2 ^ N / (7 * (N + 1)) < j ∧ 2 ^ N < 15 * j + (2 ^ N - 1) := by
  filter_upwards [eventually_torusCriticalHeight_gt_thirteen_125, eventually_ge_atTop 1]
    with N hclear hN1 d e V j δ hδ hmem
  have hj_gt : 2 ^ N / (7 * (N + 1)) < j := by
    by_contra hle
    push Not at hle
    have hgt := hclear d e V j hle
    linarith only [hgt, hmem.2, hδ]
  have hj_pos : 1 ≤ j := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hj_gt)
  have h2_pos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  exact ⟨hj_gt, by omega⟩

private theorem prefixGenerator_maximallyProjective_ae_semi (k : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : PrefixIndex (k + 1) => gaussianReal 0 1),
      MaximallyProjectiveEnergy (prefixGenerator (k + 1) x).2.isHermitian.eigenvalues := by
  obtain ⟨θ₀, hθ₀⟩ := exists_chainShell_maximallyProjective_witness k
  let P := chainPauliFin (k + 3)
  have hP := chainPauliFin_isHermitian (k + 3)
  have hnull := (polynomialMatrixProjectiveGenericSet_dense_residual_fullMeasure
    (spectralGenericMatrix P) θ₀ (isHermitian_spectralEnsembleMatrix hP θ₀).eigenvalues
    hθ₀ hθ₀.injective (by
      intro i
      rw [map_spectralGenericMatrix_eq θ₀]
      exact charpolyRelation_eigenvalues (isHermitian_spectralEnsembleMatrix hP θ₀) i)).2.2
  have hac : centredProductGaussian (Fin (Fintype.card (ChainLabel (k + 3)))) 1 ≪ volume := by
    simpa [centredProductGaussian] using productGaussian_absolutelyContinuous
      (Fintype.card (ChainLabel (k + 3))) one_ne_zero (fun _ => 0)
  have hg : ∀ᵐ x ∂(centredProductGaussian (Fin (Fintype.card (ChainLabel (k + 3)))) 1),
      x ∈ polynomialMatrixProjectiveGenericSet (spectralGenericMatrix P) :=
    ae_iff.mpr (hac hnull)
  have hmu_eq : centredProductGaussian (Fin (Fintype.card (ChainLabel (k + 3)))) 1 =
      (Measure.pi fun _ : PrefixIndex (k + 1) => gaussianReal 0 1) := rfl
  rw [hmu_eq] at hg
  filter_upwards [hg] with x hx
  have hmax_ens : MaximallyProjectiveEnergy (isHermitian_spectralEnsembleMatrix hP x).eigenvalues :=
    (mem_genericSet_iff_maximallyProjective hP x).mp hx
  let u : PathShell (k + 1) := WithLp.toLp 2 (fun l => x ((pathCoeffEquiv (k + 1)).symm l))
  have hx_eq : (fun i => u (pathCoeffEquiv (k + 1) i)) = x := by
    funext i; simp [u]
  let e := qubitConfigFin (k + 3)
  let M := spectralEnsembleMatrix (chainPauliFin (k + 3)) x
  have hM : M.IsHermitian := isHermitian_spectralEnsembleMatrix hP x
  have hm_re := Matrix.IsHermitian.maximallyProjective_reindexAlgEquiv e.symm hM hmax_ens
  have he : Matrix.reindex e.symm e.symm M = (prefixGenerator (k + 1) x).val := by
    have hh : Matrix.reindex e e (pathHamiltonian u) = M := by
      simpa only [M, hx_eq] using reindex_pathHamiltonian u
    have hgen : (prefixGenerator (k + 1) x).val = pathHamiltonian u := by
      unfold prefixGenerator
      simpa only [u, WithLp.ofLp_toLp, Equiv.symm_apply_apply] using numberedGenerator_shell u
    rw [hgen, ← hh]
    ext a b; simp [Matrix.reindex_apply]
  have heig_eq : (prefixGenerator (k + 1) x).2.isHermitian.eigenvalues =
      (hM.reindex e.symm).eigenvalues := by
    refine (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr ?_
    change (prefixGenerator (k + 1) x).val.charpoly = (Matrix.reindex e.symm e.symm M).charpoly
    rw [he]
  rwa [heig_eq]

/-- Zero-defect product-Gaussian clearance from `(1 / 10, 1 / 10 + δ]` across all polynomial and
sub-Hilbert gate budgets: for all sufficiently large `k` (`N = k + 3`), and every `δ ≤ 1 / 250`,
the `1`D Gaussian Pauli chain `prefixGenerator (k + 1) x` has probability **identically `0`** of
`criticalHeight` entering `Ioc (1 / 10) (1 / 10 + δ)` at any budget `j ≤ 2^(k + 3) / (7 * (k + 4))`. -/
theorem gaussian_subhilbert_criticalHeight_tenth_band_prob_zero :
    ∀ᶠ k : ℕ in atTop, ∀ {δ : ℝ}, δ ≤ 1 / 250 →
      (Measure.pi fun _ : PrefixIndex (k + 1) => gaussianReal 0 1)
        {x : PrefixIndex (k + 1) → ℝ |
          ∃ j ≤ 2 ^ (k + 3) / (7 * (k + 4)),
            criticalHeight (prefixGenerator (k + 1) x) j ∈ Ioc (1 / 10) (1 / 10 + δ)} = 0 := by
  have hevN := eventually_torusCriticalHeight_gt_thirteen_125
  rw [Filter.eventually_atTop] at hevN ⊢
  obtain ⟨N₀, hN₀⟩ := hevN
  refine ⟨N₀, fun k hk {δ} hδ => ?_⟩
  let N := k + 3
  have hNk : N₀ ≤ N := by dsimp [N]; omega
  let d := 2 ^ N - 1
  have hd_succ : d + 1 = 2 ^ N := Nat.sub_add_cancel Nat.one_le_two_pow
  let e_cfg : Config N ≃ Fin (d + 1) :=
    (qubitConfigFin N).trans (finCongr hd_succ.symm)
  have hae := prefixGenerator_maximallyProjective_ae_semi k
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae)
  intro hmax_x
  obtain ⟨j, hj_le, hj_mem⟩ := hx
  have hmax_e : MaximallyProjectiveEnergy
      (fun i : Fin (d + 1) => (prefixGenerator (k + 1) x).2.isHermitian.eigenvalues (e_cfg.symm i)) :=
    GaloisForLFunctions.HTGeometry.MaximallyProjectiveEnergy.comp_equiv_relabel hmax_x e_cfg.symm
  have hch_eq : criticalHeight (prefixGenerator (k + 1) x) j =
      torusCriticalHeight e_cfg
        (hermitianEigenbasisUnitary (prefixGenerator (k + 1) x).2.isHermitian) j :=
    criticalHeight_eq_torusCriticalHeight e_cfg (prefixGenerator (k + 1) x) hmax_e j
  have hj_le' : j ≤ 2 ^ N / (7 * (N + 1)) := by
    simpa only [N, show k + 3 + 1 = k + 4 by omega] using hj_le
  have hgt := hN₀ N hNk d e_cfg
    (hermitianEigenbasisUnitary (prefixGenerator (k + 1) x).2.isHermitian) j hj_le'
  rw [← hch_eq] at hgt
  linarith only [hgt, hj_mem.2, hδ]

/-- Diagonal Hermitian base Hamiltonian `H₀ = diag(400 · val)` on `Register N`. -/
def cayleyBaseHamiltonian (N : ℕ) : selfAdjoint (Register N) :=
  ⟨Matrix.diagonal (fun a : Config N => ((400 * (qubitConfigFin N a : ℕ) : ℝ) : ℂ)), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]⟩

/-- Exact unitary Cayley curve `(1 - i (H₀ - t • 1))(1 + i (H₀ - t • 1))⁻¹ ∈ U(2^N)`. -/
def cayleyUnitaryCurve (N : ℕ) (t : ℝ) : Register N :=
  Matrix.diagonal fun a : Config N =>
    ((1 : ℂ) - Complex.I * (((400 * (qubitConfigFin N a : ℕ) : ℝ) - t : ℝ) : ℂ)) *
      ((1 : ℂ) + Complex.I * (((400 * (qubitConfigFin N a : ℕ) : ℝ) - t : ℝ) : ℂ))⁻¹

/-- Exponential `1`D connected-component proliferation of the exact unitary Cayley curve at `1 / 10`:
even at `j = 0`, `K = 1`, `L = 1` (single target `-1 ∈ C_0`, linear Hermitian pencil `H₀ - t • 1`),
`cayleyUnitaryCurve N t` lies in `unitary (Register N)`, satisfies the exact Cayley identity
`(1 + i H(t)) U_Cay(t) = 1 - i H(t)`, has at least `2^N + 1` distinct connected components in the
sublevel set `{t : ‖U_Cay(t) + 1‖ ≤ 1 / 10}`, and has at least `2^(N + 1)` distinct connected
components in the micro-collar band `{t : ‖U_Cay(t) + 1‖ ∈ Ioc (1 / 10) (1 / 10 + δ)}` for every
`δ ∈ Ioo 0 1`. -/
theorem cayleyUnitary_tenth_band_exponential_components (N : ℕ) :
    (∀ t : ℝ,
      cayleyUnitaryCurve N t ∈ unitary (Register N) ∧
      ((1 : Register N) + Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1)) *
        cayleyUnitaryCurve N t =
        (1 : Register N) - Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1)) ∧
    (∃ s_val : Fin (2 ^ N + 1) → ℝ,
      StrictMono s_val ∧
      (∀ m : Fin (2 ^ N + 1), ‖cayleyUnitaryCurve N (s_val m) + 1‖ ≤ 1 / 10) ∧
      Function.Injective (fun m : Fin (2 ^ N + 1) =>
        connectedComponentIn {t : ℝ | ‖cayleyUnitaryCurve N t + 1‖ ≤ 1 / 10} (s_val m))) ∧
    (∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 →
      ∃ u_cross : Fin (2 ^ (N + 1)) → ℝ,
        StrictMono u_cross ∧
        (∀ i : Fin (2 ^ (N + 1)),
          ‖cayleyUnitaryCurve N (u_cross i) + 1‖ ∈ Ioc (1 / 10) (1 / 10 + δ)) ∧
        Function.Injective (fun i : Fin (2 ^ (N + 1)) =>
          connectedComponentIn
            {t : ℝ | ‖cayleyUnitaryCurve N t + 1‖ ∈ Ioc (1 / 10) (1 / 10 + δ)} (u_cross i))) := by
  let E_a (a : Config N) : ℝ := 400 * (qubitConfigFin N a : ℕ)
  have hden_ne (x : ℝ) : (1 : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hnorm_entry (x : ℝ) :
      ‖((1 : ℂ) - Complex.I * (x : ℂ)) * ((1 : ℂ) + Complex.I * (x : ℂ))⁻¹‖ = 1 := by
    have hns_p : Complex.normSq ((1 : ℂ) + Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
      simp [Complex.normSq_apply, sq]
    have hns_m : Complex.normSq ((1 : ℂ) - Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [norm_mul, norm_inv, Complex.norm_def, Complex.norm_def, hns_p, hns_m,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hunit_and_cayley : ∀ t : ℝ,
      cayleyUnitaryCurve N t ∈ unitary (Register N) ∧
      ((1 : Register N) + Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1)) *
        cayleyUnitaryCurve N t =
        (1 : Register N) - Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1) := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [Unitary.mem_iff]
      have hstar_diag : star (cayleyUnitaryCurve N t) =
          Matrix.diagonal fun a : Config N =>
            star (((1 : ℂ) - Complex.I * ((E_a a - t : ℝ) : ℂ)) *
              ((1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ))⁻¹) := by
        rw [Matrix.star_eq_conjTranspose]
        ext a b
        by_cases hab : a = b
        · subst hab; simp [cayleyUnitaryCurve, E_a]
        · simp [cayleyUnitaryCurve, Matrix.diagonal_apply_ne _ hab,
            Matrix.diagonal_apply_ne _ (Ne.symm hab)]
      have hsc (a : Config N) :
          star (((1 : ℂ) - Complex.I * ((E_a a - t : ℝ) : ℂ)) *
            ((1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ))⁻¹) *
          (((1 : ℂ) - Complex.I * ((E_a a - t : ℝ) : ℂ)) *
            ((1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ))⁻¹) = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          hnorm_entry, one_pow, Complex.ofReal_one]
      refine ⟨?_, ?_⟩
      · change star (cayleyUnitaryCurve N t) * cayleyUnitaryCurve N t = 1
        rw [hstar_diag]
        unfold cayleyUnitaryCurve
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          exact hsc a
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      · change cayleyUnitaryCurve N t * star (cayleyUnitaryCurve N t) = 1
        rw [hstar_diag]
        unfold cayleyUnitaryCurve
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [mul_comm]
          exact hsc a
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    · have hpencil_plus :
          (1 : Register N) + Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1) =
            Matrix.diagonal fun a : Config N =>
              (1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [cayleyBaseHamiltonian, E_a, Complex.ofReal_sub]
        · simp [cayleyBaseHamiltonian, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      have hpencil_minus :
          (1 : Register N) - Complex.I • ((cayleyBaseHamiltonian N).val - (t : ℂ) • 1) =
            Matrix.diagonal fun a : Config N =>
              (1 : ℂ) - Complex.I * ((E_a a - t : ℝ) : ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [cayleyBaseHamiltonian, E_a, Complex.ofReal_sub]
        · simp [cayleyBaseHamiltonian, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      rw [hpencil_plus, hpencil_minus]
      unfold cayleyUnitaryCurve
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext a
      have hne := hden_ne (E_a a - t)
      dsimp only [E_a] at hne ⊢
      calc ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
            (((1 : ℂ) - Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
              ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹)
          = ((1 : ℂ) - Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
              (((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
                ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹) := by ring
        _ = (1 : ℂ) - Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ) := by
              rw [mul_inv_cancel₀ hne, mul_one]
  -- Exact diagonal formula for cayleyUnitaryCurve N t + 1
  have hplus_one (t : ℝ) :
      cayleyUnitaryCurve N t + 1 =
        Matrix.diagonal fun a : Config N =>
          (2 : ℂ) * ((1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ))⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [cayleyUnitaryCurve, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      have hne := hden_ne (E_a a - t)
      dsimp only [E_a] at hne ⊢
      calc ((1 : ℂ) - Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
            ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹ + 1
          = ((1 : ℂ) - Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
              ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹ +
            ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ)) *
              ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹ := by
              rw [mul_inv_cancel₀ hne]
        _ = (2 : ℂ) * ((1 : ℂ) + Complex.I * ((400 * ↑↑(qubitConfigFin N a) - t : ℝ) : ℂ))⁻¹ := by
              ring
    · simp [cayleyUnitaryCurve, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  have hplus_entry_norm (x : ℝ) :
      ‖(2 : ℂ) * ((1 : ℂ) + Complex.I * (x : ℂ))⁻¹‖ = 2 / Real.sqrt (1 + x ^ 2) := by
    have hns : Complex.normSq ((1 : ℂ) + Complex.I * (x : ℂ)) = 1 + x ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_def, hns, div_eq_mul_inv]
  let g_cay (t : ℝ) : ℝ := ‖cayleyUnitaryCurve N t + 1‖
  have hg_cont : Continuous g_cay := by
    have hmat_cont : Continuous (fun t : ℝ => cayleyUnitaryCurve N t + 1) := by
      simp_rw [hplus_one]
      refine continuous_matrix fun a b => ?_
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq]
        have hd_cont : Continuous (fun t : ℝ =>
            (1 : ℂ) + Complex.I * ((E_a a - t : ℝ) : ℂ)) := by fun_prop
        exact continuous_const.mul (hd_cont.inv₀ fun t => hden_ne (E_a a - t))
      · simp only [Matrix.diagonal_apply_ne _ hab]
        exact continuous_const
    exact hmat_cont.norm
  -- Valley points s_val m = 400 * m - 200 (m : Fin (2^N + 1)) and peak points t_peak k = 400 * k
  let s_val (m : Fin (2 ^ N + 1)) : ℝ := 400 * (m.val : ℝ) - 200
  let t_peak (k : Fin (2 ^ N)) : ℝ := 400 * (k.val : ℝ)
  have hs_mono : StrictMono s_val := fun m₁ m₂ hlt => by
    have hlt_r : (m₁.val : ℝ) < (m₂.val : ℝ) := Nat.cast_lt.mpr hlt
    dsimp only [s_val]; linarith only [hlt_r]
  have hs_valley (m : Fin (2 ^ N + 1)) : g_cay (s_val m) ≤ 1 / 10 := by
    dsimp only [g_cay]
    rw [hplus_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro a
    rw [hplus_entry_norm]
    let d_int : ℤ := 2 * ((qubitConfigFin N a).val : ℤ) - (2 * (m.val : ℤ) - 1)
    have hd_odd : d_int ≠ 0 := by omega
    have hd_abs_ge1 : (1 : ℝ) ≤ |(d_int : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |d_int| := Int.one_le_abs hd_odd
      exact_mod_cast h1
    have hdiff_eq : E_a a - s_val m = 200 * (d_int : ℝ) := by
      dsimp only [E_a, s_val, d_int]
      push_cast
      ring
    have hsq_ge : (20 : ℝ) ≤ Real.sqrt (1 + (E_a a - s_val m) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq_d : (1 : ℝ) ≤ (d_int : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith only [hd_abs_ge1]
      rw [hdiff_eq]
      nlinarith only [hsq_d]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith only [hsq_ge]
  have ht_peak (k : Fin (2 ^ N)) : g_cay (t_peak k) = 2 := by
    dsimp only [g_cay]
    rw [hplus_one, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg two_pos.le]
      intro a
      rw [hplus_entry_norm]
      have hge1 : (1 : ℝ) ≤ Real.sqrt (1 + (E_a a - t_peak k) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (E_a a - t_peak k)])
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith only [hge1]
    · let a₀ : Config N := (qubitConfigFin N).symm k
      have hle := norm_le_pi_norm
        (fun a : Config N => (2 : ℂ) * ((1 : ℂ) + Complex.I * ((E_a a - t_peak k : ℝ) : ℂ))⁻¹) a₀
      have h0 : E_a a₀ - t_peak k = 0 := by
        dsimp only [E_a, t_peak, a₀]
        rw [(qubitConfigFin N).apply_symm_apply]
        ring
      have hlhs : ‖(2 : ℂ) * ((1 : ℂ) + Complex.I * ((E_a a₀ - t_peak k : ℝ) : ℂ))⁻¹‖ = 2 := by
        rw [hplus_entry_norm, h0]; norm_num
      rwa [hlhs] at hle
  -- Separation helper: if x < z < y with x, y ∈ S and z ∉ S, connectedComponentIn S x ≠ connectedComponentIn S y
  have hsep_comp {S : Set ℝ} {x y z : ℝ} (hx : x ∈ S) (hz_lt1 : x < z) (hz_lt2 : z < y)
      (hz_not : z ∉ S) : connectedComponentIn S x ≠ connectedComponentIn S y := by
    intro heq
    have hconn : IsPreconnected (connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn
    have hx_c : x ∈ connectedComponentIn S x := mem_connectedComponentIn hx
    have hy_c : y ∈ connectedComponentIn S x := by
      by_cases hy : y ∈ S
      · rw [heq]; exact mem_connectedComponentIn hy
      · rw [connectedComponentIn_eq_empty hy] at heq
        exact (Set.notMem_empty x (heq ▸ hx_c)).elim
    have hz_c : z ∈ connectedComponentIn S x :=
      hconn.ordConnected.out hx_c hy_c ⟨hz_lt1.le, hz_lt2.le⟩
    exact hz_not (connectedComponentIn_subset S x hz_c)
  have hcomp_inj_of_mono {n_pts : ℕ} {S : Set ℝ} {pts : Fin n_pts → ℝ}
      (hmono : StrictMono pts) (hmem : ∀ i, pts i ∈ S)
      (hsep : ∀ i j : Fin n_pts, i < j → ∃ z ∈ Ioo (pts i) (pts j), z ∉ S) :
      Function.Injective (fun i : Fin n_pts => connectedComponentIn S (pts i)) := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨z, hz_in, hz_not⟩ := hsep i j hij
      exact (hsep_comp (hmem i) hz_in.1 hz_in.2 hz_not heq).elim
    · rfl
    · obtain ⟨z, hz_in, hz_not⟩ := hsep j i hji
      exact (hsep_comp (hmem j) hz_in.1 hz_in.2 hz_not heq.symm).elim
  refine ⟨hunit_and_cayley, ⟨s_val, hs_mono, hs_valley, ?_⟩, fun {δ} hδ => ?_⟩
  · refine hcomp_inj_of_mono hs_mono hs_valley fun m₁ m₂ hlt => ?_
    let k₀ : Fin (2 ^ N) := ⟨m₁.val, by omega⟩
    refine ⟨t_peak k₀, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [s_val, t_peak, k₀]; linarith
    · have hm_le : (m₁.val + 1 : ℝ) ≤ (m₂.val : ℝ) := by exact_mod_cast (show m₁.val + 1 ≤ m₂.val by omega)
      dsimp only [s_val, t_peak, k₀]; linarith only [hm_le]
    · change ¬ (g_cay (t_peak k₀) ≤ 1 / 10)
      rw [ht_peak k₀]; norm_num
  · let tgt : ℝ := 1 / 10 + δ / 2
    have htgt_gt : 1 / 10 < tgt := by dsimp [tgt]; linarith only [hδ.1]
    have htgt_le : tgt ≤ 1 / 10 + δ := by dsimp [tgt]; linarith only [hδ.1]
    have htgt_lt2 : tgt < 2 := by dsimp [tgt]; linarith only [hδ.2]
    have hleft_ex (k : Fin (2 ^ N)) :
        ∃ u ∈ Ioo (s_val k.castSucc) (t_peak k), g_cay u = tgt := by
      have hlt_end : s_val k.castSucc < t_peak k := by
        dsimp only [s_val, t_peak, Fin.val_castSucc]; linarith
      have hlo := hs_valley k.castSucc
      have hhi := ht_peak k
      obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc hlt_end.le hg_cont.continuousOn
        ⟨hlo.trans htgt_gt.le, by rw [hhi]; exact htgt_lt2.le⟩
      have hu_ne1 : u ≠ s_val k.castSucc := fun heq => by
        subst heq; linarith only [hlo, hu_eq, htgt_gt]
      have hu_ne2 : u ≠ t_peak k := fun heq => by
        subst heq; linarith only [hhi, hu_eq, htgt_lt2]
      exact ⟨u, ⟨lt_of_le_of_ne hu_Icc.1 hu_ne1.symm, lt_of_le_of_ne hu_Icc.2 hu_ne2⟩, hu_eq⟩
    have hright_ex (k : Fin (2 ^ N)) :
        ∃ u ∈ Ioo (t_peak k) (s_val k.succ), g_cay u = tgt := by
      have hlt_end : t_peak k < s_val k.succ := by
        dsimp only [s_val, t_peak, Fin.val_succ]; push_cast; linarith
      have hhi := ht_peak k
      have hlo := hs_valley k.succ
      obtain ⟨u, hu_Icc, hu_eq⟩ := intermediate_value_Icc' hlt_end.le hg_cont.continuousOn
        ⟨hlo.trans htgt_gt.le, by rw [hhi]; exact htgt_lt2.le⟩
      have hu_ne1 : u ≠ t_peak k := fun heq => by
        subst heq; linarith only [hhi, hu_eq, htgt_lt2]
      have hu_ne2 : u ≠ s_val k.succ := fun heq => by
        subst heq; linarith only [hlo, hu_eq, htgt_gt]
      exact ⟨u, ⟨lt_of_le_of_ne hu_Icc.1 hu_ne1.symm, lt_of_le_of_ne hu_Icc.2 hu_ne2⟩, hu_eq⟩
    choose u_L hu_L_in hu_L_eq using hleft_ex
    choose u_R hu_R_in hu_R_eq using hright_ex
    have h2N1 : ∀ i : Fin (2 ^ (N + 1)), i.val / 2 < 2 ^ N := fun i => by
      have hi : (i : ℕ) < 2 ^ N * 2 := i.isLt.trans_eq (pow_succ 2 N)
      omega
    let u_cross (i : Fin (2 ^ (N + 1))) : ℝ :=
      if i.val % 2 = 0 then u_L ⟨i.val / 2, h2N1 i⟩ else u_R ⟨i.val / 2, h2N1 i⟩
    have hu_bounds (i : Fin (2 ^ (N + 1))) :
        s_val (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).castSucc < u_cross i ∧
        u_cross i < s_val (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).succ := by
      dsimp only [u_cross]
      let k : Fin (2 ^ N) := ⟨i.val / 2, h2N1 i⟩
      split_ifs with hev
      · exact ⟨(hu_L_in k).1, (hu_L_in k).2.trans (hu_R_in k).1 |>.trans (hu_R_in k).2⟩
      · exact ⟨(hu_L_in k).1.trans (hu_L_in k).2 |>.trans (hu_R_in k).1, (hu_R_in k).2⟩
    have hu_mono : StrictMono u_cross := by
      intro i j hij
      by_cases hsame : i.val / 2 = j.val / 2
      · have hi_ev : i.val % 2 = 0 := by omega
        have hj_od : ¬ (j.val % 2 = 0) := by omega
        let k : Fin (2 ^ N) := ⟨i.val / 2, h2N1 i⟩
        have hk_eq : (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)) = k := Fin.ext hsame.symm
        dsimp only [u_cross]
        rw [if_pos hi_ev, if_neg hj_od, hk_eq]
        exact (hu_L_in k).2.trans (hu_R_in k).1
      · have hdiv_lt : i.val / 2 < j.val / 2 := by omega
        have hs_le : s_val (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).succ ≤
            s_val (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc := by
          rcases eq_or_lt_of_le (show i.val / 2 + 1 ≤ j.val / 2 by omega) with heq | hlt
          · have hfin_eq : (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).succ =
                (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc := Fin.ext heq
            rw [hfin_eq]
          · exact (hs_mono (show (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).succ <
              (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc from hlt)).le
        exact ((hu_bounds i).2.trans_le hs_le).trans (hu_bounds j).1
    have hu_mem (i : Fin (2 ^ (N + 1))) :
        g_cay (u_cross i) ∈ Ioc (1 / 10) (1 / 10 + δ) := by
      have heq : g_cay (u_cross i) = tgt := by
        dsimp only [u_cross]
        split_ifs
        · exact hu_L_eq _
        · exact hu_R_eq _
      rw [heq]
      exact ⟨htgt_gt, htgt_le⟩
    refine ⟨u_cross, hu_mono, hu_mem, hcomp_inj_of_mono hu_mono hu_mem fun i j hij => ?_⟩
    by_cases hsame : i.val / 2 = j.val / 2
    · have hi_ev : i.val % 2 = 0 := by omega
      have hj_od : ¬ (j.val % 2 = 0) := by omega
      let k : Fin (2 ^ N) := ⟨i.val / 2, h2N1 i⟩
      have hk_eq : (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)) = k := Fin.ext hsame.symm
      refine ⟨t_peak k, ⟨?_, ?_⟩, ?_⟩
      · dsimp only [u_cross]; rw [if_pos hi_ev]; exact (hu_L_in k).2
      · dsimp only [u_cross]; rw [if_neg hj_od, hk_eq]; exact (hu_R_in k).1
      · change ¬ (g_cay (t_peak k) ∈ Ioc (1 / 10) (1 / 10 + δ))
        rw [ht_peak k]
        intro hm
        linarith only [hm.2, hδ.2]
    · have hdiv_lt : i.val / 2 < j.val / 2 := by omega
      let m_mid := (⟨i.val / 2, h2N1 i⟩ : Fin (2 ^ N)).succ
      have hs_le : s_val m_mid ≤ s_val (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc := by
        rcases eq_or_lt_of_le (show i.val / 2 + 1 ≤ j.val / 2 by omega) with heq | hlt
        · have hfin_eq : m_mid = (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc := Fin.ext heq
          rw [hfin_eq]
        · exact (hs_mono (show m_mid < (⟨j.val / 2, h2N1 j⟩ : Fin (2 ^ N)).castSucc from hlt)).le
      refine ⟨s_val m_mid, ⟨(hu_bounds i).2, hs_le.trans_lt (hu_bounds j).1⟩, ?_⟩
      change ¬ (g_cay (s_val m_mid) ∈ Ioc (1 / 10) (1 / 10 + δ))
      intro hm
      linarith only [hs_valley m_mid, hm.1]

end ContinuousGateSystemAndCayley

#print axioms nonneg_of_prod_X_sub_C_iff_alt_coeffs_nonneg
#print axioms opNorm_le_iff_charpoly_altCoeffs_nonneg
#print axioms polynomial_family_signInvariant_convex_cover
#print axioms signDetermined_set_convex_partition
#print axioms polyMatrix_minMaxBand_convex_cover
#print axioms norm_exp_sub_dysonTaylorSeries_le
#print axioms norm_unitaryEvolution_sub_dysonTaylorPropagator_le
#print axioms dysonTaylorPropagator_line_eq_evalPolyMatrix
#print axioms dysonTaylor_band_convex_cover_and_gaussian_bound
#print axioms exists_attained_phaseCircuitMatrixImageAtMost
#print axioms continuousCircuit_approx_iff_exists_mvPolynomial_system
#print axioms eventually_active_tenth_budget_dim_gt_two_pow
#print axioms gaussian_subhilbert_criticalHeight_tenth_band_prob_zero
#print axioms cayleyUnitary_tenth_band_exponential_components

end
end GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
