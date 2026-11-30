import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.TuranNazarovChoiBounds
import GaloisForLFunctions.HTGeometry.FiniteQubitPauliComplexBasis
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.FirstWaitLaw

/-! # Projector-norm Choi distance, critical Choi degree phase transition, and Rényi-`2` cut purity

This module resolves the single-functional Bessel bottleneck past `choose(2N, 2)`, establishes the
sharp holomorphic Choi degree phase transition, and classifies constant-degree sesquilinear Rényi-`2`
cut-purity circuit barriers:

1. **Projector-norm Choi distance `choiProjectorDist` and Montgomery–Vaughan concentration past
   `choose(2N, 2)`:**
   - `orthProj_norm_ge_and_compl_le_of_mem`, `choiProjectorDist_le_sqrt_one_sub_chordal`, and
     `tenthPlateauOnset_le_of_choiProjectorDist_gt_chordal`: orthogonal projection onto the
     complex subspace `circuitChoiSubspace N r s` bounds `choiProjectorDist N r s U` by
     `√(1 - (1 - e^2 / 2)^(2 r)) < 1` whenever `infDist U C_s ≤ e`, whereas the naive unit-sphere
     chord distance `‖Φ_U^⊗r - Φ_{z•1}^⊗r‖` exceeds `1` for all `r ≥ 139` at distance `1 / 10`
     (`exists_unitary_dist_tenth_choiProjectorDist_eq_and_chord_gt_one`).
   - `angular_expSum_meanSquare_le`, `intervalIntegral_orthProj_choi_le`, and
     `projectorNorm_past_matchgate_onset_and_occupation`: summing the Montgomery–Vaughan upper
     bound over an orthonormal basis of `circuitChoiSubspace N r s` bounds the time-integrated
     circuit-projection mass by `(T + 52 / Γ) * r! * finrank(S_circ) / 2^(N r)`. At `N ≥ 64`,
     `s = N * (2 * N - 1) + 1`, and `r = 192 * N * Nat.log 2 N`, this ratio is `≤ 2^(-164 N^2)`
     against `(199 / 200)^(2 r) ≥ 2^(-39 N^2)`, proving `tenthPlateauOnset H s ≤ 52 / Γ` and
     `(1 - 2^-(125 N^2 - 1)) * T` plateau occupation on every window `T ≥ 52 / Γ`, with almost-sure
     specialization to `1`D Gaussian Pauli chains (`gaussian_prefix_past_matchgate_ae`) and a
     Pigeonhole horizon floor `Γ * (B_r - 1) ≤ 2 * r * ‖H‖` (`collectiveEnergyGap_le_pigeonhole`).
2. **Exact symmetric-Pauli Choi spanning and critical degree phase transition:**
   - `exists_pauliRotation_twoQubitCircuit` and `pureTensorPower_mem_circuitChoiSubspace_of_le`:
     every `N`-qubit Pauli rotation `c • 1 + i s_re • P` (`c^2 + s_re^2 = 1`, `N ≥ 2`) is realized
     up to unit phase by at most `2 * N - 3` two-qubit `SU(4)` gates; multivariate Lagrange
     extraction of `x_1 ⋯ x_k` and induction on `k ≤ r` place `Φ_M^⊗r` inside
     `circuitChoiSubspace N r s` for **all** `M : Register N` whenever `r * (2 * N - 3) ≤ s`.
   - `choiProjectorDist_eq_zero_of_mul_le` and `choiProjectorDist_past_matchgate_phase_transition`:
     at `s = N * (2 * N - 1) + 1`, `choiProjectorDist N r s M = 0` identically for **every**
     `r ≤ N + 1` (`2 ≤ N`), pinching the critical holomorphic Choi annihilator degree inside
     `[N + 2, 192 * N * Nat.log 2 N]`.
3. **Degree-`(2, 2)` bipartite Rényi-`2` Choi purity barriers and multi-cut saturation:**
   - `bipartiteChoiPurity_ge_of_crossCutGateCount`, `universal_bipartiteChoiPurity_ge`,
     `sum_allCuts_crossCutGateCount_eq`, `sum_balancedCuts_crossCutGateCount_eq`, and
     `gateCount_ge_of_balancedCuts_purity_lt`: columnwise orthogonal projection and Bessel
     inequality prove `(1 - e^2)^2 / 4^k ≤ bipartiteChoiPurity S U.val` whenever a circuit with
     `≤ k` gates across `S` approximates `U` within `e`, yielding balanced-cut double-counting
     gate lower bounds up to `N - 1`.
   - `exists_reversalCircuit_saturates_all_prefixCuts` and
     `exists_completePairCircuit_crosses_all_cuts`: a single `⌊N / 2⌋`-gate phase-swap circuit
     simultaneously attains the universal floor `4^(-min m (N - m))` across all `N + 1` contiguous
     `1`D prefix cuts, while an `N.choose 2`-gate circuit (`< N * (2 * N - 1)`) crosses every cut
     `S ⊆ Fin N` exactly `S.card * Sᶜ.card` times. -/

open Set Filter MeasureTheory ProbabilityTheory Real Topology Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate BigOperators Nat
namespace GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
open SharpOccupation SharpOccupation.FiniteRecords MaximumIntervals
open WeakBonds PrescribedTimes SpanningDensity.FixedHorizon
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw GaloisForLFunctions.RHTower
noncomputable section

private abbrev Config (N : ℕ) := Fin N → Bool
private abbrev UGroup (N : ℕ) := Matrix.unitaryGroup (Config N) ℂ
private abbrev CutPair {N : ℕ} (S : Finset (Fin N)) := (S → Bool) × (S → Bool)

/-! ## Section 1: Projector-norm Choi distance and Montgomery–Vaughan concentration past `choose(2N, 2)` -/

section ProjectorNormConcentration

/-- Pythagorean orthogonal-projection bound in any complex inner product space: if `‖x‖ = 1`,
`w ∈ S`, and `‖w‖ = 1`, then `‖⟨w, x⟩‖^2 ≤ ‖Π_S x‖^2`, `‖x - Π_S x‖^2 = 1 - ‖Π_S x‖^2`, and
`‖x - Π_S x‖ ≤ √(1 - ‖⟨w, x⟩‖^2)`. -/
theorem orthProj_norm_ge_and_compl_le_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    {x w : E} (hx : ‖x‖ = 1) (hw_mem : w ∈ S) (hw_norm : ‖w‖ = 1) :
    ‖inner ℂ w x‖ ^ 2 ≤ ‖(S.orthogonalProjectionOnto x : E)‖ ^ 2 ∧
    ‖x - (S.orthogonalProjectionOnto x : E)‖ ^ 2 =
      1 - ‖(S.orthogonalProjectionOnto x : E)‖ ^ 2 ∧
    ‖x - (S.orthogonalProjectionOnto x : E)‖ ≤ Real.sqrt (1 - ‖inner ℂ w x‖ ^ 2) := by
  let p : E := (S.orthogonalProjectionOnto x : E)
  let q : E := x - p
  have hp_mem : p ∈ S := (S.orthogonalProjectionOnto x).2
  have hq_orth : q ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hpq0 : inner ℂ p q = 0 := (Submodule.mem_orthogonal S q).mp hq_orth p hp_mem
  have hqp0 : inner ℂ q p = 0 := inner_eq_zero_symm.mp hpq0
  have hwq0 : inner ℂ w q = 0 := (Submodule.mem_orthogonal S q).mp hq_orth w hw_mem
  have hxpq : p + q = x := add_sub_cancel p x
  have hwx : inner ℂ w x = inner ℂ w p := by
    rw [← hxpq, inner_add_right, hwq0, add_zero]
  have hcs : ‖inner ℂ w x‖ ≤ ‖p‖ := by
    rw [hwx]
    exact (norm_inner_le_norm w p).trans_eq (by rw [hw_norm, one_mul])
  have hcs_sq : ‖inner ℂ w x‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    have h1 : ((‖p + q‖ ^ 2 : ℝ) : ℂ) = inner ℂ (p + q) (p + q) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    have h2 : inner ℂ (p + q) (p + q) = ((‖p‖ ^ 2 : ℝ) : ℂ) + ((‖q‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, hpq0, hqp0, add_zero, zero_add,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    rwa [hxpq] at hre
  have hq_sq : ‖q‖ ^ 2 = 1 - ‖p‖ ^ 2 := by
    rw [hx, one_pow] at hpyth
    linarith only [hpyth]
  refine ⟨hcs_sq, hq_sq, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg q)]
  exact Real.sqrt_le_sqrt (by linarith only [hq_sq, hcs_sq])

/-- Linear span in `ℋ_Choi^⊗r` of the `r`-fold normalized Choi tensors of all `TwoQubitCircuit N`
with gate count at most `s`. -/
def circuitChoiSubspace (N r s : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin r → Config N × Config N)) :=
  replicaTargetSpan r (fun C : {C : TwoQubitCircuit N // C.gateCount ≤ s} =>
    matrixNormalizedChoi (C.val.eval : Register N))

/-- Full orthogonal-complement projector distance `‖Π_{S_circ(r, s)ᗮ} Φ_M^⊗r‖_2`. -/
def choiProjectorDist (N r s : ℕ) (M : Register N) : ℝ :=
  let x := finitePureTensorPowerEuclidean r (matrixNormalizedChoi M)
  ‖x - ((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
    EuclideanSpace ℂ (Fin r → Config N × Config N))‖

private theorem norm_matrixNormalizedChoi_unitary_aux {N : ℕ} {A : Register N}
    (hA : A ∈ unitary (Register N)) :
    ‖(WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ (Config N × Config N))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ _)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    unfold matrixNormalizedChoi
    have hcard_pos : (0 : ℝ) < Fintype.card (Config N) := Nat.cast_pos.mpr Fintype.card_pos
    have hterm (x y : Config N) :
        ‖A x y / Real.sqrt (Fintype.card (Config N))‖ ^ 2 =
          ‖A x y‖ ^ 2 / Fintype.card (Config N) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt hcard_pos.le]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum_col (x : Config N) : (∑ y : Config N, ‖A x y‖ ^ 2) = 1 := by
      have h1 := congrFun (congrFun (Unitary.mem_iff.mp hA).2 x) x
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h2 : ((∑ y : Config N, ‖A x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h1, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h2
    simp_rw [hsum_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hcard_pos.ne']
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ _),
    sq_nonneg (‖(WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ _)‖ - 1)]

private theorem norm_pureTensorPower_unitary_aux {N : ℕ} (r : ℕ) {A : Register N}
    (hA : A ∈ unitary (Register N)) :
    ‖finitePureTensorPowerEuclidean r (matrixNormalizedChoi A)‖ = 1 := by
  have hsq := norm_sq_finitePureTensorPowerEuclidean_eq_pow r (matrixNormalizedChoi A)
  rw [norm_matrixNormalizedChoi_unitary_aux hA, one_pow, one_pow] at hsq
  nlinarith only [hsq, norm_nonneg (finitePureTensorPowerEuclidean r (matrixNormalizedChoi A)),
    sq_nonneg (‖finitePureTensorPowerEuclidean r (matrixNormalizedChoi A)‖ - 1)]

private theorem norm_choi_sub_le_opNorm_aux {N : ℕ} (A B : Register N) :
    ‖(WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ (Config N × Config N)) -
      WithLp.toLp 2 (matrixNormalizedChoi B)‖ ≤ ‖A - B‖ := by
  have hsq :
      ‖(WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ (Config N × Config N)) -
        WithLp.toLp 2 (matrixNormalizedChoi B)‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    let X := A - B
    have hcard_eq : (Fintype.card (Config N) : ℝ) = (2 : ℝ) ^ N := by simp [Config]
    have hterm (x y : Config N) :
        ‖((WithLp.toLp 2 (matrixNormalizedChoi A) : EuclideanSpace ℂ (Config N × Config N)) -
          WithLp.toLp 2 (matrixNormalizedChoi B)).ofLp (x, y)‖ ^ 2 =
          ((2 : ℝ) ^ N)⁻¹ * ‖X x y‖ ^ 2 := by
      dsimp [matrixNormalizedChoi, X]
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (by positivity), hcard_eq, div_eq_inv_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcol (y : Config N) : (∑ x : Config N, ‖X x y‖ ^ 2) ≤ ‖X‖ ^ 2 := by
      let e_y : EuclideanSpace ℂ (Config N) := PiLp.single 2 y 1
      have he_norm : ‖e_y‖ = 1 := by simp [e_y]
      have hact : ‖(WithLp.toLp 2 (X *ᵥ e_y.ofLp) : EuclideanSpace ℂ (Config N))‖ ≤ ‖X‖ := by
        have hle := Matrix.l2_opNorm_mulVec X e_y
        rwa [he_norm, mul_one] at hle
      have hsq_col : ‖(WithLp.toLp 2 (X *ᵥ e_y.ofLp) : EuclideanSpace ℂ (Config N))‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hact 2
      rw [EuclideanSpace.norm_sq_eq] at hsq_col
      refine le_trans ?_ hsq_col
      refine Finset.sum_le_sum fun x _ => ?_
      have hxy : (X *ᵥ e_y.ofLp) x = X x y := by
        simp [Matrix.mulVec, dotProduct, e_y]
      rw [WithLp.ofLp_toLp, hxy]
    have hfrob : (∑ x : Config N, ∑ y : Config N, ‖X x y‖ ^ 2) ≤ ((2 : ℝ) ^ N) * ‖X‖ ^ 2 := by
      rw [Finset.sum_comm]
      calc (∑ y : Config N, ∑ x : Config N, ‖X x y‖ ^ 2)
          ≤ ∑ _y : Config N, ‖X‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
        _ = ((2 : ℝ) ^ N) * ‖X‖ ^ 2 := by simp [Fintype.card_fin, Fintype.card_bool]
    calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Config N, ∑ y : Config N, ‖X x y‖ ^ 2
        ≤ ((2 : ℝ) ^ N)⁻¹ * (((2 : ℝ) ^ N) * ‖X‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfrob (inv_nonneg.mpr (by positivity))
      _ = ‖X‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem pureTensorPower_smul_aux {N r : ℕ} (z : ℂ) (M : Register N) :
    finitePureTensorPowerEuclidean r (matrixNormalizedChoi (z • M)) =
      (z ^ r) • finitePureTensorPowerEuclidean r (matrixNormalizedChoi M) := by
  ext p
  simp only [finitePureTensorPowerEuclidean, finitePureTensorPower, matrixNormalizedChoi,
    Matrix.smul_apply, smul_eq_mul, mul_div_assoc, PiLp.smul_apply, WithLp.ofLp_toLp,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact Pythagorean identity and unit ceiling for `choiProjectorDist` on `U(2^N)`. -/
theorem choiProjectorDist_sq_eq_and_le_one {N r s : ℕ} {U : Register N}
    (hU : U ∈ unitary (Register N)) :
    let x := finitePureTensorPowerEuclidean r (matrixNormalizedChoi U)
    choiProjectorDist N r s U ^ 2 =
      1 - ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
        EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2 ∧
    choiProjectorDist N r s U ≤ 1 := by
  intro x
  have hx : ‖x‖ = 1 := norm_pureTensorPower_unitary_aux r hU
  let C₀ : {C : TwoQubitCircuit N // C.gateCount ≤ s} := ⟨TwoQubitCircuit.one N, Nat.zero_le s⟩
  let w := finitePureTensorPowerEuclidean r (matrixNormalizedChoi (C₀.val.eval : Register N))
  have hw_mem : w ∈ circuitChoiSubspace N r s :=
    Submodule.subset_span (Set.mem_range_self C₀)
  have hw_norm : ‖w‖ = 1 := norm_pureTensorPower_unitary_aux r C₀.val.eval.2
  obtain ⟨_, hsq, _⟩ := orthProj_norm_ge_and_compl_le_of_mem (circuitChoiSubspace N r s)
    hx hw_mem hw_norm
  have hle1 : choiProjectorDist N r s U ^ 2 ≤ 1 := by
    change ‖x - _‖ ^ 2 ≤ 1
    rw [hsq]
    linarith only [sq_nonneg ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
      EuclideanSpace ℂ (Fin r → Config N × Config N))‖]
  exact ⟨hsq, (sq_le_one_iff₀ (norm_nonneg _)).mp hle1⟩

/-- Exact complex-subspace Pythagorean upper bound on `choiProjectorDist`: whenever
`U ∈ unitary (Register N)` satisfies `Metric.infDist U (phaseCircuitMatrixImageAtMost N s) ≤ e`
(`0 ≤ e`, `e^2 ≤ 2`), `(1 - e^2 / 2)^(2 r) ≤ ‖Π_{S_circ} Φ_U^⊗r‖^2` and
`choiProjectorDist N r s U ≤ √(1 - (1 - e^2 / 2)^(2 r))`. -/
theorem choiProjectorDist_le_sqrt_one_sub_chordal {N r s : ℕ}
    {U : Register N} (hU : U ∈ unitary (Register N))
    {e : ℝ} (he0 : 0 ≤ e) (he2 : e ^ 2 ≤ 2)
    (hdist : Metric.infDist U (phaseCircuitMatrixImageAtMost N s) ≤ e) :
    let x := finitePureTensorPowerEuclidean r (matrixNormalizedChoi U)
    (1 - e ^ 2 / 2) ^ (2 * r) ≤
      ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
        EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2 ∧
    choiProjectorDist N r s U ≤ Real.sqrt (1 - (1 - e ^ 2 / 2) ^ (2 * r)) := by
  intro x
  have hx_n : ‖x‖ = 1 := norm_pureTensorPower_unitary_aux r hU
  have hproj_ge_all : ∀ δ > 0, e + δ ≤ Real.sqrt 2 →
      (1 - (e + δ) ^ 2 / 2) ^ (2 * r) ≤
        ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
          EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2 := by
    intro δ hδ hcap
    have hC_ne : (phaseCircuitMatrixImageAtMost N s).Nonempty :=
      ⟨(1 : ℂ) • ((TwoQubitCircuit.one N).eval : Register N),
        mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨1, norm_one, TwoQubitCircuit.one N, Nat.zero_le _, rfl⟩⟩
    obtain ⟨M_c, hM_mem, hM_lt⟩ := (Metric.infDist_lt_iff hC_ne).mp
      (lt_of_le_of_lt hdist (lt_add_of_pos_right e hδ))
    obtain ⟨z, hz, C, hC, rfl⟩ := mem_phaseCircuitMatrixImageAtMost_iff.mp hM_mem
    rw [dist_eq_norm] at hM_lt
    have hM_unit : z • (C.eval : Register N) ∈ unitary (Register N) := by
      rw [Unitary.mem_iff]
      have hC_u := Unitary.mem_iff.mp C.eval.2
      have hzz : (starRingEnd ℂ) z * z = 1 := by
        rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
      exact ⟨by rw [star_smul, smul_mul_smul_comm, Complex.star_def, hzz, hC_u.1, one_smul],
        by rw [star_smul, smul_mul_smul_comm, Complex.star_def, mul_comm, hzz, hC_u.2, one_smul]⟩
    let u_c : EuclideanSpace ℂ (Config N × Config N) := WithLp.toLp 2 (matrixNormalizedChoi U)
    let v_c : EuclideanSpace ℂ (Config N × Config N) :=
      WithLp.toLp 2 (matrixNormalizedChoi (z • (C.eval : Register N)))
    have hu_n : ‖u_c‖ = 1 := norm_matrixNormalizedChoi_unitary_aux hU
    have hv_n : ‖v_c‖ = 1 := norm_matrixNormalizedChoi_unitary_aux hM_unit
    have heδ0 : 0 ≤ e + δ := add_nonneg he0 hδ.le
    have heδ2 : (e + δ) ^ 2 ≤ 2 := by
      have h1 := pow_le_pow_left₀ heδ0 hcap 2
      rwa [Real.sq_sqrt two_pos.le] at h1
    have hchoi_le : ‖v_c - u_c‖ ≤ e + δ := by
      rw [norm_sub_rev]
      exact (norm_choi_sub_le_opNorm_aux U _).trans hM_lt.le
    have hinner_ge : 1 - (e + δ) ^ 2 / 2 ≤ ‖inner ℂ v_c u_c‖ :=
      (re_and_norm_inner_ge_of_unit_sub_le hv_n hu_n heδ0 hchoi_le).2 heδ2
    let w := finitePureTensorPowerEuclidean r (matrixNormalizedChoi (z • (C.eval : Register N)))
    have hw_n : ‖w‖ = 1 := norm_pureTensorPower_unitary_aux r hM_unit
    have hw_mem : w ∈ circuitChoiSubspace N r s := by
      dsimp only [w]
      rw [pureTensorPower_smul_aux]
      exact (circuitChoiSubspace N r s).smul_mem (z ^ r)
        (Submodule.subset_span (Set.mem_range_self (⟨C, hC⟩ : {C : TwoQubitCircuit N // C.gateCount ≤ s})))
    obtain ⟨hge_p, _, _⟩ := orthProj_norm_ge_and_compl_le_of_mem
      (circuitChoiSubspace N r s) hx_n hw_mem hw_n
    have hwx_eq : ‖inner ℂ w x‖ = ‖inner ℂ v_c u_c‖ ^ r := by
      dsimp only [w, x, v_c, u_c]
      rw [inner_finitePureTensorPowerEuclidean_eq_pow, norm_pow]
    have hwx_ge : (1 - (e + δ) ^ 2 / 2) ^ (2 * r) ≤ ‖inner ℂ w x‖ ^ 2 := by
      rw [hwx_eq, ← pow_mul, mul_comm r 2]
      exact pow_le_pow_left₀ (by linarith only [heδ2]) hinner_ge (2 * r)
    exact hwx_ge.trans hge_p
  have hproj_ge : (1 - e ^ 2 / 2) ^ (2 * r) ≤
      ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
        EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2 := by
    by_cases hstrict : e < Real.sqrt 2
    · have htend : Tendsto (fun δ : ℝ => (1 - (e + δ) ^ 2 / 2) ^ (2 * r))
          (𝓝[>] 0) (𝓝 ((1 - e ^ 2 / 2) ^ (2 * r))) := by
        have hc : Continuous (fun δ : ℝ => (1 - (e + δ) ^ 2 / 2) ^ (2 * r)) := by fun_prop
        simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          (1 - (e + δ) ^ 2 / 2) ^ (2 * r) ≤
            ‖((circuitChoiSubspace N r s).orthogonalProjectionOnto x :
              EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2 := by
        have hlt_mem : Iio (Real.sqrt 2 - e) ∈ 𝓝[>] (0 : ℝ) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hstrict))
        filter_upwards [self_mem_nhdsWithin, hlt_mem] with δ hδ_pos hδ_lt
        exact hproj_ge_all δ hδ_pos (by linarith only [mem_Iio.mp hδ_lt])
      exact le_of_tendsto_of_tendsto htend tendsto_const_nhds hev
    · have he_eq : e = Real.sqrt 2 := by
        refine le_antisymm ?_ (not_lt.mp hstrict)
        rw [← Real.sqrt_sq he0]; exact Real.sqrt_le_sqrt he2
      rw [he_eq, Real.sq_sqrt two_pos.le, div_self two_ne_zero, sub_self]
      rcases eq_or_ne r 0 with rfl | hr_ne
      · simp only [mul_zero, pow_zero]
        have hx1 : x = finitePureTensorPowerEuclidean 0
            (matrixNormalizedChoi (((TwoQubitCircuit.one N).eval : Register N))) := by
          ext p; simp [x, finitePureTensorPowerEuclidean, finitePureTensorPower]
        have hx_mem : x ∈ circuitChoiSubspace N 0 s := by
          rw [hx1]
          exact Submodule.subset_span
            (Set.mem_range_self (⟨TwoQubitCircuit.one N, Nat.zero_le s⟩ :
              {C : TwoQubitCircuit N // C.gateCount ≤ s}))
        have hproj_eq : ((circuitChoiSubspace N 0 s).orthogonalProjectionOnto x :
            EuclideanSpace ℂ (Fin 0 → Config N × Config N)) = x :=
          Submodule.starProjection_eq_self_iff.mpr hx_mem
        rw [hproj_eq, hx_n, one_pow]
      · rw [zero_pow (Nat.mul_ne_zero two_ne_zero hr_ne)]
        exact sq_nonneg _
  obtain ⟨hsq, _⟩ := choiProjectorDist_sq_eq_and_le_one (r := r) (s := s) hU
  refine ⟨hproj_ge, ?_⟩
  have hnn : 0 ≤ choiProjectorDist N r s U := norm_nonneg _
  calc choiProjectorDist N r s U
      = Real.sqrt (choiProjectorDist N r s U ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (1 - (1 - e ^ 2 / 2) ^ (2 * r)) :=
        Real.sqrt_le_sqrt (by linarith only [hsq, hproj_ge])

/-- Projector-norm `1 / 10` onset witness: if `√(1 - (199 / 200)^(2 r)) < choiProjectorDist N r s (exp(-i t H))`
at `t ∈ [0, T]`, then `1 / 10 < orbitCircuitDistance H s t` and `tenthPlateauOnset H s ≤ T`. -/
theorem tenthPlateauOnset_le_of_choiProjectorDist_gt_chordal {N r s : ℕ}
    (H : selfAdjoint (Register N)) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hgt : Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r)) <
      choiProjectorDist N r s (unitaryEvolution H.val t)) :
    1 / 10 < orbitCircuitDistance H s t ∧ tenthPlateauOnset H s ≤ T := by
  have hdist_gt : 1 / 10 < orbitCircuitDistance H s t := by
    by_contra hle
    have hbound := (choiProjectorDist_le_sqrt_one_sub_chordal (r := r) (s := s)
      (unitaryEvolution_mem_unitary H.2 t) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ^ 2 ≤ 2) (not_lt.mp hle)).2
    have h199 : 1 - (1 / 10 : ℝ) ^ 2 / 2 = (199 / 200 : ℝ) := by norm_num
    rw [h199] at hbound
    exact (not_lt_of_ge hbound) hgt
  refine ⟨hdist_gt, ?_⟩
  have h0_zero : orbitCircuitDistance H s 0 = 0 := by
    apply le_antisymm _ Metric.infDist_nonneg
    have hmem : (1 : ℂ) • ((TwoQubitCircuit.one N).eval : Register N) ∈
        phaseCircuitMatrixImageAtMost N s :=
      mem_phaseCircuitMatrixImageAtMost_iff.mpr ⟨1, norm_one, TwoQubitCircuit.one N, Nat.zero_le _, rfl⟩
    have hu0 : unitaryEvolution H.val 0 = 1 := by simp [unitaryEvolution]
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    rw [dist_eq_norm, hu0, one_smul, TwoQubitCircuit.one_eval,
      Submonoid.coe_one, sub_self, norm_zero]
  have hcont : Continuous (orbitCircuitDistance H s) := (orbitCircuitDistance_lipschitz H s).continuous
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (1 / 10 : ℝ) (by norm_num)
  let r₀ := δ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ_pos
  have hr₀_all : ∀ τ ∈ Icc 0 r₀, orbitCircuitDistance H s τ < 1 / 10 := by
    intro τ hτ
    have hdist_τ : dist τ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      linarith only [hτ.2, hδ_pos, show r₀ = δ / 2 from rfl]
    have h1 := hδ_ball hdist_τ
    rw [Real.dist_eq, h0_zero, sub_zero] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  exact (tenthPlateauOnset_spec H hr₀_pos ht.1 hr₀_all hdist_gt).2.1.le.trans ht.2

/-- Exact sharpness of `choiProjectorDist` at `√(1 - (199 / 200)^(2 r))` vs. vacuity (`> 1`) of
the naive unit-sphere chord difference `‖Φ_{U_α}^⊗r - Φ_{z•1}^⊗r‖` for all `r ≥ 139` (`N ≥ 1`). -/
theorem exists_unitary_dist_tenth_choiProjectorDist_eq_and_chord_gt_one {N r : ℕ}
    (hN : 1 ≤ N) (hr : 139 ≤ r) :
    ∃ U_α : Register N,
      U_α ∈ unitary (Register N) ∧
      ‖U_α - (1 : Register N)‖ = 1 / 10 ∧
      choiProjectorDist N r 0 U_α = Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r)) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        1 < ‖finitePureTensorPowerEuclidean r (matrixNormalizedChoi U_α) -
          finitePureTensorPowerEuclidean r (matrixNormalizedChoi (z • (1 : Register N)))‖ := by
  obtain ⟨U_α, W, hU_unit, hU_dist, hW_norm, hW_van, hW_eq⟩ :=
    exists_unitary_dist_tenth_choiPoly_eq_chordal hN (by omega : 1 ≤ r)
  refine ⟨U_α, hU_unit, hU_dist, ?_, ?_⟩
  · apply le_antisymm
    · have hmem1 : (1 : Register N) ∈ phaseCircuitMatrixImageAtMost N 0 := by
        have hm := mem_phaseCircuitMatrixImageAtMost_iff.mpr
          ⟨1, norm_one, TwoQubitCircuit.one N, Nat.zero_le 0, rfl⟩
        rwa [one_smul, TwoQubitCircuit.one_eval, Submonoid.coe_one] at hm
      have hinf : Metric.infDist U_α (phaseCircuitMatrixImageAtMost N 0) ≤ 1 / 10 := by
        refine (Metric.infDist_le_dist_of_mem hmem1).trans ?_
        rw [dist_eq_norm, hU_dist]
      have hub := (choiProjectorDist_le_sqrt_one_sub_chordal (r := r) (s := 0)
        hU_unit (by norm_num) (by norm_num) hinf).2
      have h199 : 1 - (1 / 10 : ℝ) ^ 2 / 2 = (199 / 200 : ℝ) := by norm_num
      rwa [h199] at hub
    · let x := finitePureTensorPowerEuclidean r (matrixNormalizedChoi U_α)
      let p := ((circuitChoiSubspace N r 0).orthogonalProjectionOnto x :
        EuclideanSpace ℂ (Fin r → Config N × Config N))
      have hp_orth : inner ℂ W p = 0 := by
        have hp_mem : p ∈ circuitChoiSubspace N r 0 :=
          ((circuitChoiSubspace N r 0).orthogonalProjectionOnto x).2
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
          (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hp_mem
        rintro _ ⟨C, rfl⟩
        simpa only [evalHomogeneousChoiPoly, one_smul] using hW_van C.val C.property 1
      have hWx : inner ℂ W x = inner ℂ W (x - p) := by
        rw [inner_sub_right, hp_orth, sub_zero]
      calc Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r))
          = ‖evalHomogeneousChoiPoly W U_α‖ := hW_eq.symm
        _ = ‖inner ℂ W (x - p)‖ := by unfold evalHomogeneousChoiPoly; rw [hWx]
        _ ≤ ‖W‖ * ‖x - p‖ := norm_inner_le_norm W (x - p)
        _ = choiProjectorDist N r 0 U_α := by rw [hW_norm, one_mul]; rfl
  · intro z hz
    let x := finitePureTensorPowerEuclidean r (matrixNormalizedChoi U_α)
    let w := finitePureTensorPowerEuclidean r (matrixNormalizedChoi (z • (1 : Register N)))
    have hz_unit : z • (1 : Register N) ∈ unitary (Register N) := by
      rw [Unitary.mem_iff]
      have hzz : (starRingEnd ℂ) z * z = 1 := by
        rw [Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
      exact ⟨by rw [star_smul, smul_mul_smul_comm, star_one, mul_one, Complex.star_def, hzz, one_smul],
        by rw [star_smul, smul_mul_smul_comm, star_one, mul_one, Complex.star_def, mul_comm, hzz, one_smul]⟩
    have hx_n : ‖x‖ = 1 := norm_pureTensorPower_unitary_aux r hU_unit
    have hw_n : ‖w‖ = 1 := norm_pureTensorPower_unitary_aux r hz_unit
    have horth : inner ℂ W w = 0 := by
      have h0 := hW_van (TwoQubitCircuit.one N) le_rfl z
      simpa only [evalHomogeneousChoiPoly, TwoQubitCircuit.one_eval, Submonoid.coe_one] using h0
    have hbessel := two_orth_bessel_sq hW_norm hw_n hx_n horth
    have hWx_sq : ‖inner ℂ W x‖ ^ 2 = 1 - (199 / 200 : ℝ) ^ (2 * r) := by
      change ‖evalHomogeneousChoiPoly W U_α‖ ^ 2 = _
      rw [hW_eq, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))]
    have hwx_le_sq : ‖inner ℂ w x‖ ^ 2 ≤ ((199 / 200 : ℝ) ^ r) ^ 2 := by
      have hpow : (199 / 200 : ℝ) ^ (2 * r) = ((199 / 200 : ℝ) ^ r) ^ 2 := by
        rw [mul_comm 2 r, pow_mul]
      linarith only [hbessel, hWx_sq, hpow]
    have hwx_le : ‖inner ℂ w x‖ ≤ (199 / 200 : ℝ) ^ r :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hwx_le_sq
    have hpow_lt : (199 / 200 : ℝ) ^ r < 1 / 2 := by
      calc (199 / 200 : ℝ) ^ r
          ≤ (199 / 200 : ℝ) ^ 139 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ < 1 / 2 := by norm_num
    have hre_le : (inner ℂ w x).re ≤ (199 / 200 : ℝ) ^ r :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hwx_le)
    have hdiff_sq : ‖x - w‖ ^ 2 = 2 - 2 * (inner ℂ w x).re := by
      have h1 : ((‖x - w‖ ^ 2 : ℝ) : ℂ) = inner ℂ (x - w) (x - w) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, inner_sub_left, inner_sub_right, inner_sub_right] at h2
      have hxx : (inner ℂ x x).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hx_n]; norm_num
      have hww : (inner ℂ w w).re = 1 := by rw [inner_self_eq_norm_sq_to_K, hw_n]; norm_num
      have hxw : (inner ℂ x w).re = (inner ℂ w x).re := by
        rw [← inner_conj_symm w x, Complex.conj_re]
      simp only [Complex.sub_re, hxx, hww, hxw] at h2
      linarith only [h2]
    have hgt1 : 1 < ‖x - w‖ ^ 2 := by linarith only [hdiff_sq, hre_le, hpow_lt]
    by_contra hle
    have hle' : ‖x - w‖ ≤ 1 := not_lt.mp hle
    nlinarith only [hgt1, hle', norm_nonneg (x - w)]

/-- Angular-frequency Montgomery–Vaughan interval mean-square upper bound: if `ω : ι → ℝ` has
pairwise separation `|ω i - ω j| ≥ Γ > 0` (`i ≠ j`), then on every interval `[a, a + T]`,
`∫ t in a..a + T, ‖∑ i, c i * exp(-i t ω_i)‖^2 ≤ (T + 52 / Γ) * ∑ i, ‖c i‖^2`. -/
theorem angular_expSum_meanSquare_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (ω : ι → ℝ) (c : ι → ℂ) {Γ a T : ℝ} (hΓ : 0 < Γ)
    (hsep : ∀ i j : ι, i ≠ j → Γ ≤ |ω i - ω j|) :
    (∫ t in a..a + T,
      ‖∑ i : ι, c i * Complex.exp (-(Complex.I * ((t * ω i : ℝ) : ℂ)))‖ ^ 2) ≤
      (T + 52 / Γ) * ∑ i : ι, ‖c i‖ ^ 2 := by
  let u : ι → ℝ := fun i => -ω i / (2 * Real.pi)
  let D : ℝ := Γ / (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hD_pos : 0 < D := div_pos hΓ h2pi_pos
  have hu_sep : ∀ i j : ι, i ≠ j → D ≤ |u i - u j| := by
    intro i j hij
    dsimp only [u, D]
    have hdiff : -ω i / (2 * Real.pi) - -ω j / (2 * Real.pi) =
        -(ω i - ω j) / (2 * Real.pi) := by ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos h2pi_pos]
    exact div_le_div_of_nonneg_right (hsep i j hij) h2pi_pos.le
  have hmv := GaloisForLFunctions.HTGeometry.interval_integral_normSq_expSum_le u c
    (a := a) (ℓ := T) hD_pos hu_sep
  have h26 : 26 / (Real.pi * D) = 52 / Γ := by
    dsimp only [D]; field_simp [Real.pi_ne_zero, hΓ.ne']; ring
  have hterm (t : ℝ) (i : ι) :
      GaloisForLFunctions.HTGeometry.mvExp (u i) t =
        Complex.exp (-(Complex.I * ((t * ω i : ℝ) : ℂ))) := by
    unfold GaloisForLFunctions.HTGeometry.mvExp
    dsimp only [u]
    congr 1
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi_ne]
  rw [h26] at hmv
  refine (le_of_eq ?_).trans hmv
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp_rw [hterm t]

private def symOfOrderedTupleProj {N r : ℕ} (α : Fin r → Config N) : Sym (Config N) r :=
  ⟨(Finset.univ : Finset (Fin r)).val.map α, by simp⟩

private theorem count_symOfOrderedTupleProj_eq {N r : ℕ} (α : Fin r → Config N) (x : Config N) :
    (symOfOrderedTupleProj α).val.count x = orderedReplicaMultiplicity α x := by
  dsimp only [symOfOrderedTupleProj, orderedReplicaMultiplicity]
  rw [Multiset.count_map]
  simp [Finset.card_def, Finset.filter_val, eq_comm]

private theorem symFiber_card_pos_and_le_factorial {N r : ℕ} (m : Sym (Config N) r) :
    let F := Finset.univ.filter fun α : Fin r → Config N => symOfOrderedTupleProj α = m
    1 ≤ F.card ∧ F.card ≤ r.factorial := by
  classical
  intro F
  let hist : Config N → ℕ := fun x => m.val.count x
  have hsum_cnt : ∀ l : Multiset (Config N), (∑ x : Config N, l.count x) = l.card := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.card_cons]
  have hhist_sum : ∑ x : Config N, hist x = r := (hsum_cnt ↑m).trans m.2
  have hhist_mem : hist ∈ (Finset.univ : Finset (Config N)).piAntidiag r :=
    Finset.mem_piAntidiag.mpr ⟨hhist_sum, fun _ _ => Finset.mem_univ _⟩
  have hF_eq : F = Finset.univ.filter (fun α : Fin r → Config N => orderedReplicaMultiplicity α = hist) := by
    ext α
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; funext x; exact (count_symOfOrderedTupleProj_eq α x).symm
    · intro h; exact Subtype.ext (Multiset.ext.mpr fun x =>
        (count_symOfOrderedTupleProj_eq α x).trans (congrFun h x))
  rw [hF_eq, GaloisForLFunctions.HTGeometry.card_fiber_orderedReplicaMultiplicity hhist_mem]
  refine ⟨Nat.multinomial_pos _ _, ?_⟩
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Config N)) hist
  rw [hhist_sum] at hspec
  have hprod_pos : 1 ≤ ∏ i : Config N, (hist i).factorial :=
    Finset.one_le_prod' fun i _ => Nat.factorial_pos (hist i)
  calc Nat.multinomial Finset.univ hist
      = 1 * Nat.multinomial Finset.univ hist := (one_mul _).symm
    _ ≤ (∏ i : Config N, (hist i).factorial) * Nat.multinomial Finset.univ hist :=
        Nat.mul_le_mul_right _ hprod_pos
    _ = r.factorial := hspec

private theorem tupleEigenmode_orthonormal_proj {N r : ℕ} (V : UGroup N) :
    Orthonormal ℂ (fun α : Fin r → Config N =>
      (WithLp.toLp 2 (fun p : Fin r → Config N × Config N =>
        ∏ k : Fin r, V.val (p k).1 (α k) * star (V.val (p k).2 (α k))) :
        EuclideanSpace ℂ (Fin r → Config N × Config N))) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum fun (k : Fin r) (uv : Config N × Config N) =>
    (V.val uv.1 (β k) * star (V.val uv.2 (β k))) *
      star (V.val uv.1 (α k) * star (V.val uv.2 (α k)))).symm]
  have hsingle (x y : Config N) :
      (∑ uv : Config N × Config N,
        (V.val uv.1 y * star (V.val uv.2 y)) * star (V.val uv.1 x * star (V.val uv.2 x))) =
        if x = y then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    have hprod : (∑ u : Config N, ∑ v : Config N,
        (V.val u y * star (V.val v y)) * star (V.val u x * star (V.val v x))) =
        (∑ u : Config N, star (V.val u x) * V.val u y) *
          (∑ v : Config N, V.val v x * star (V.val v y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [star_mul, star_star]; ring
    rw [hprod]
    have hv1 := congrFun (congrFun V.2.1 x) y
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hv1
    simp only [Matrix.conjTranspose_apply] at hv1
    have hv2 := congrFun (congrFun V.2.1 y) x
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at hv2
    simp only [Matrix.conjTranspose_apply] at hv2
    have hv2' : (∑ v : Config N, V.val v x * star (V.val v y)) = if y = x then 1 else 0 := by
      rw [← hv2]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [hv1, hv2']
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  simp_rw [hsingle]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · rw [if_neg hαβ]
    have hex : ∃ k : Fin r, α k ≠ β k := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- Subspace-summed Montgomery–Vaughan upper bound on `r`-replica Choi projection mass:
for any `H : selfAdjoint (Register N)` with `r`-replica frequency gap `Γ > 0` and any subspace
`S ≤ ℋ_Choi^⊗r`, on every interval `[a, a + T]` (`0 ≤ T`),
`∫ t in a..a + T, ‖Π_S Φ_{exp(-i t H)}^⊗r‖^2 ≤ (T + 52 / Γ) * r! * finrank(S) / 2^(N r)`. -/
theorem intervalIntegral_orthProj_choi_le {N r : ℕ}
    (H : selfAdjoint (Register N))
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin r → Config N × Config N)))
    {Γ a T : ℝ} (hΓ : 0 < Γ) (_hT0 : 0 ≤ T)
    (hgap : HasCollectiveEnergyGap H.2.isHermitian.eigenvalues r Γ) :
    (∫ t in a..a + T,
      ‖(S.orthogonalProjectionOnto
        (finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t))) :
        EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2) ≤
      (T + 52 / Γ) * (((r.factorial : ℝ) * (Module.finrank ℂ S : ℝ)) / (2 : ℝ) ^ (N * r)) := by
  classical
  let E := H.2.isHermitian.eigenvalues
  let V : UGroup N := hermitianEigenbasisUnitary H.2.isHermitian
  let Dom := Fin r → Config N × Config N
  let Ψ : (Fin r → Config N) → EuclideanSpace ℂ Dom := fun α =>
    WithLp.toLp 2 (fun p : Dom => ∏ k : Fin r, V.val (p k).1 (α k) * star (V.val (p k).2 (α k)))
  have hΨ_orth : Orthonormal ℂ Ψ := tupleEigenmode_orthonormal_proj V
  let F_fib (m : Sym (Config N) r) : Finset (Fin r → Config N) :=
    Finset.univ.filter fun α => symOfOrderedTupleProj α = m
  have hF_bounds := symFiber_card_pos_and_le_factorial (N := N) (r := r)
  have hF_pos (m : Sym (Config N) r) : (0 : ℝ) < (F_fib m).card :=
    Nat.cast_pos.mpr (hF_bounds m).1
  let Ξ : Sym (Config N) r → EuclideanSpace ℂ Dom := fun m =>
    (((Real.sqrt (F_fib m).card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ α ∈ F_fib m, Ψ α
  have hΞ_orth : Orthonormal ℂ Ξ := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    dsimp only [Ξ]
    rw [inner_smul_left, inner_smul_right, sum_inner, Complex.conj_ofReal]
    have hsum_inner (α : Fin r → Config N) (hα : α ∈ F_fib m₁) :
        inner ℂ (Ψ α) (∑ β ∈ F_fib m₂, Ψ β) = if m₁ = m₂ then 1 else 0 := by
      rw [inner_sum]
      by_cases hm : m₁ = m₂
      · subst hm
        rw [if_pos rfl, Finset.sum_eq_single α]
        · exact (orthonormal_iff_ite.mp hΨ_orth α α).trans (by simp)
        · intro β _ hβα; exact (orthonormal_iff_ite.mp hΨ_orth α β).trans (if_neg hβα.symm)
        · intro hnot; exact (hnot hα).elim
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun β hβ => ?_
        have hne : α ≠ β := fun heq => hm ((Finset.mem_filter.mp hα).2.symm.trans
          (heq ▸ (Finset.mem_filter.mp hβ).2))
        exact (orthonormal_iff_ite.mp hΨ_orth α β).trans (if_neg hne)
    rw [Finset.sum_congr rfl hsum_inner, Finset.sum_const, nsmul_eq_mul]
    by_cases hm : m₁ = m₂
    · subst hm
      rw [if_pos rfl, mul_one]
      have hpos := hF_pos m₁
      have hr_ne : Real.sqrt (F_fib m₁).card ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have h1 : (Real.sqrt (F_fib m₁).card)⁻¹ *
          ((Real.sqrt (F_fib m₁).card)⁻¹ * ((F_fib m₁).card : ℝ)) = 1 := by
        field_simp [hr_ne]; exact (Real.sq_sqrt hpos.le).symm
      exact_mod_cast h1
    · rw [if_neg hm, mul_zero, mul_zero, mul_zero]
  let c_dim : ℝ := ((Real.sqrt ((2 : ℝ) ^ N))⁻¹) ^ r
  have hc_dim_sq : c_dim ^ 2 = ((2 : ℝ) ^ (N * r))⁻¹ := by
    dsimp only [c_dim]
    rw [← pow_mul, mul_comm r 2, pow_mul, inv_pow, Real.sq_sqrt (by positivity), inv_pow, ← pow_mul]
  have hexpand_orbit (t : ℝ) :
      finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t)) =
        ∑ m : Sym (Config N) r,
          (((c_dim * Real.sqrt (F_fib m).card : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ)))) • Ξ m := by
    have hsingle_entry (u v : Config N) (t₀ : ℝ) :
        matrixNormalizedChoi (unitaryEvolution H.val t₀) (u, v) =
          ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) *
            ∑ x : Config N, V.val u x * star (V.val v x) *
              Complex.exp (-(Complex.I * ((t₀ * E x : ℝ) : ℂ))) := by
      unfold matrixNormalizedChoi
      have hcard_eq : (Fintype.card (Config N) : ℝ) = (2 : ℝ) ^ N := by simp [Config]
      rw [hcard_eq, div_eq_inv_mul]
      congr 1
      rw [unitaryEvolution_spectral H.2.isHermitian t₀]
      change ((V.val * Matrix.diagonal (fun a => Complex.exp (-(Complex.I * (t₀ * E a)))) *
        star V.val) u v) = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      push_cast; ring
    have htuple_sum :
        finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t)) =
          ∑ α : Fin r → Config N,
            ((c_dim : ℂ) * Complex.exp (-(Complex.I *
              ((t * GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy E α : ℝ) : ℂ)))) • Ψ α := by
      ext p
      simp only [finitePureTensorPowerEuclidean, finitePureTensorPower, WithLp.ofLp_toLp,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Ψ]
      simp_rw [hsingle_entry (p _).1 (p _).2 t]
      rw [Finset.prod_mul_distrib (f := fun _ : Fin r => ((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum]
      have hc_cast : (((Real.sqrt ((2 : ℝ) ^ N))⁻¹ : ℂ) ^ r) = (c_dim : ℂ) := by
        dsimp only [c_dim]; push_cast; rfl
      rw [hc_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hprod_split :
          (∏ k : Fin r, (V.val (p k).1 (α k) * star (V.val (p k).2 (α k))) *
            Complex.exp (-(Complex.I * ((t * E (α k) : ℝ) : ℂ)))) =
          Complex.exp (-(Complex.I *
            ((t * GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy E α : ℝ) : ℂ))) *
            ∏ k : Fin r, V.val (p k).1 (α k) * star (V.val (p k).2 (α k)) := by
        rw [Finset.prod_mul_distrib (f := fun k => V.val (p k).1 (α k) * star (V.val (p k).2 (α k))),
          mul_comm, ← Complex.exp_sum]
        congr 2
        unfold GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_neg_distrib]
      rw [hprod_split, ← mul_assoc]
    rw [htuple_sum, ← Finset.sum_fiberwise_of_maps_to (g := symOfOrderedTupleProj)
      (fun α _ => Finset.mem_univ (symOfOrderedTupleProj α))]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcre_m (α : Fin r → Config N) (hα : α ∈ F_fib m) :
        GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy E α = symCollectiveEnergy E m := by
      have hm_eq := (Finset.mem_filter.mp hα).2
      rw [GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy_eq_sum_multiplicity]
      unfold GaloisForLFunctions.HTGeometry.replicaMultiplicityEnergy symCollectiveEnergy
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← count_symOfOrderedTupleProj_eq α x, hm_eq]
    have hfib_eq : (Finset.univ.filter fun α : Fin r → Config N => symOfOrderedTupleProj α = m) =
        F_fib m := rfl
    rw [hfib_eq]
    have hconst_coeff : (∑ α ∈ F_fib m,
        ((c_dim : ℂ) * Complex.exp (-(Complex.I *
          ((t * GaloisForLFunctions.HTGeometry.collectiveReplicaEnergy E α : ℝ) : ℂ)))) • Ψ α) =
        ((c_dim : ℂ) * Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ)))) •
          ∑ α ∈ F_fib m, Ψ α := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun α hα => by rw [hcre_m α hα]
    rw [hconst_coeff]
    dsimp only [Ξ]; rw [smul_smul]; congr 1
    have hpos := hF_pos m
    have hsqrt_ne : ((Real.sqrt (F_fib m).card : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    push_cast; field_simp [hsqrt_ne]
  let bS := stdOrthonormalBasis ℂ S
  let eS : Fin (Module.finrank ℂ S) → EuclideanSpace ℂ Dom := fun j => (bS j : EuclideanSpace ℂ Dom)
  have hproj_norm_sq (v : EuclideanSpace ℂ Dom) :
      ‖(S.orthogonalProjectionOnto v : EuclideanSpace ℂ Dom)‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℂ S), ‖inner ℂ (eS j) v‖ ^ 2 := by
    let pS : S := S.orthogonalProjectionOnto v
    have hp_norm : ‖(pS : EuclideanSpace ℂ Dom)‖ ^ 2 = ‖bS.repr pS‖ ^ 2 := by
      rw [bS.repr.norm_map pS]; rfl
    rw [hp_norm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bS.repr_apply_apply]
    have hsub_orth : v - (pS : EuclideanSpace ℂ Dom) ∈ Sᗮ :=
      Submodule.sub_starProjection_mem_orthogonal v
    have h0 : inner ℂ (eS j) (v - (pS : EuclideanSpace ℂ Dom)) = 0 :=
      (Submodule.mem_orthogonal S _).mp hsub_orth (eS j) (bS j).2
    have heq_in : inner ℂ (bS j) pS = inner ℂ (eS j) v := by
      change inner ℂ (eS j) (pS : EuclideanSpace ℂ Dom) = inner ℂ (eS j) v
      have h1 : inner ℂ (eS j) v - inner ℂ (eS j) (pS : EuclideanSpace ℂ Dom) = 0 := by
        rw [← inner_sub_right]; exact h0
      exact (sub_eq_zero.mp h1).symm
    rw [heq_in]
  let coeff (j : Fin (Module.finrank ℂ S)) (m : Sym (Config N) r) : ℂ :=
    ((c_dim * Real.sqrt (F_fib m).card : ℝ) : ℂ) * inner ℂ (eS j) (Ξ m)
  have dinner_eq (j : Fin (Module.finrank ℂ S)) (t : ℝ) :
      inner ℂ (eS j)
        (finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t))) =
        ∑ m : Sym (Config N) r,
          coeff j m * Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ))) := by
    rw [hexpand_orbit t, inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_right]; dsimp only [coeff]; ring
  have hcont_j (j : Fin (Module.finrank ℂ S)) :
      Continuous (fun t : ℝ =>
        ‖inner ℂ (eS j)
          (finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t)))‖ ^ 2) := by
    simp_rw [dinner_eq j]
    fun_prop
  have hint_sum :
      (∫ t in a..a + T,
        ‖(S.orthogonalProjectionOnto
          (finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t))) :
          EuclideanSpace ℂ Dom)‖ ^ 2) =
      ∑ j : Fin (Module.finrank ℂ S),
        ∫ t in a..a + T,
          ‖∑ m : Sym (Config N) r,
            coeff j m * Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ)))‖ ^ 2 := by
    simp_rw [hproj_norm_sq]
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcont_j j).intervalIntegrable a (a + T)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact intervalIntegral.integral_congr fun t _ => by rw [dinner_eq j t]
  rw [hint_sum]
  have hper_j (j : Fin (Module.finrank ℂ S)) :
      (∫ t in a..a + T,
        ‖∑ m : Sym (Config N) r,
          coeff j m * Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ)))‖ ^ 2) ≤
      (T + 52 / Γ) * (((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) * 1) := by
    refine (angular_expSum_meanSquare_le (symCollectiveEnergy E) (coeff j) hΓ hgap).trans ?_
    have hT52_pos : 0 ≤ T + 52 / Γ := by linarith only [_hT0, div_pos (by norm_num : (0 : ℝ) < 52) hΓ]
    refine mul_le_mul_of_nonneg_left ?_ hT52_pos
    have hterm_le (m : Sym (Config N) r) :
        ‖coeff j m‖ ^ 2 ≤ ((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) * ‖inner ℂ (Ξ m) (eS j)‖ ^ 2 := by
      dsimp only [coeff]
      have hsym_in : ‖inner ℂ (eS j) (Ξ m)‖ = ‖inner ℂ (Ξ m) (eS j)‖ := by
        rw [← inner_conj_symm (Ξ m) (eS j), Complex.norm_conj]
      rw [norm_mul, hsym_in, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by dsimp [c_dim]; positivity) (Real.sqrt_nonneg _)),
        mul_pow, mul_pow, Real.sq_sqrt (hF_pos m).le, hc_dim_sq]
      have hcard_le : ((F_fib m).card : ℝ) ≤ (r.factorial : ℝ) := by
        exact_mod_cast (hF_bounds m).2
      rw [div_eq_mul_inv, mul_comm (r.factorial : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard_le (by positivity)) (sq_nonneg _)
    calc (∑ m : Sym (Config N) r, ‖coeff j m‖ ^ 2)
        ≤ ∑ m : Sym (Config N) r,
            ((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) * ‖inner ℂ (Ξ m) (eS j)‖ ^ 2 :=
          Finset.sum_le_sum fun m _ => hterm_le m
      _ = ((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) *
            ∑ m : Sym (Config N) r, ‖inner ℂ (Ξ m) (eS j)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hb := hΞ_orth.sum_inner_products_le (s := Finset.univ) (eS j)
          have he_norm : ‖eS j‖ = 1 := bS.orthonormal.1 j
          rwa [he_norm, one_pow] at hb
  calc (∑ j : Fin (Module.finrank ℂ S),
          ∫ t in a..a + T,
            ‖∑ m : Sym (Config N) r,
              coeff j m * Complex.exp (-(Complex.I * ((t * symCollectiveEnergy E m : ℝ) : ℂ)))‖ ^ 2)
      ≤ ∑ _j : Fin (Module.finrank ℂ S),
          (T + 52 / Γ) * (((r.factorial : ℝ) / (2 : ℝ) ^ (N * r)) * 1) :=
        Finset.sum_le_sum fun j _ => hper_j j
    _ = (T + 52 / Γ) * (((r.factorial : ℝ) * (Module.finrank ℂ S : ℝ)) / (2 : ℝ) ^ (N * r)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem nat_lt_two_pow_sub_three_proj : ∀ L : ℕ, 6 ≤ L → L < 2 ^ (L - 3)
  | L, hL => by
      obtain ⟨d, rfl⟩ : ∃ d, L = d + 6 := ⟨L - 6, by omega⟩
      clear hL
      induction d with
      | zero => decide
      | succ d ih =>
          have heq : d + 1 + 6 - 3 = (d + 6 - 3) + 1 := by omega
          rw [heq, pow_succ]; omega

private theorem ten_mul_le_two_pow_proj : ∀ L : ℕ, 6 ≤ L → 10 * L ≤ 2 ^ L
  | L, hL => by
      obtain ⟨d, rfl⟩ : ∃ d, L = d + 6 := ⟨L - 6, by omega⟩
      clear hL
      induction d with
      | zero => decide
      | succ d ih =>
          have heq : d + 1 + 6 = (d + 6) + 1 := by omega
          rw [heq, pow_succ]; omega

private theorem three_mul_two_log_add_six_le_proj (N : ℕ) (hN : 64 ≤ N) :
    3 * (2 * Nat.log 2 N + 6) ≤ N := by
  let L := Nat.log 2 N
  have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hN)
  have hpow_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  suffices hp : 3 * (2 * L + 6) ≤ 2 ^ L from hp.trans hpow_le
  obtain ⟨d, hd⟩ : ∃ d, L = d + 6 := ⟨L - 6, by omega⟩
  rw [hd]; clear hL6 hpow_le hd L hN N
  induction d with
  | zero => decide
  | succ d ih =>
      have heq : d + 1 + 6 = (d + 6) + 1 := by omega
      rw [heq, pow_succ]; omega

private theorem finrank_circuitChoiSubspace_le {N s : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    Module.finrank ℂ (circuitChoiSubspace N r s) ≤
      (N * N) ^ s * (r * s + s * 16).choose (s * 16) := by
  let q₀ : Fin N := ⟨0, hN⟩
  let pos : {C : TwoQubitCircuit N // C.gateCount ≤ s} →
      TwoQubitCircuit.twoQubitCircuitArchitectureIndex N s :=
    fun C k => if hk : k.val < C.val.gateCount then C.val.reversePosition ⟨k.val, hk⟩ else (q₀, q₀)
  let G : {C : TwoQubitCircuit N // C.gateCount ≤ s} → Fin s → Register N :=
    fun C k => if hk : k.val < C.val.gateCount then C.val.reverseGate ⟨k.val, hk⟩ else 1
  have hG : ∀ C k, TwoQubitCircuit.IsTwoQubitGate (pos C k).1 (pos C k).2 (G C k) := by
    intro C k
    by_cases hk : k.val < C.val.gateCount
    · dsimp only [pos, G]; rw [dif_pos hk, dif_pos hk]
      exact C.val.reverseGate_isTwoQubitGate ⟨k.val, hk⟩
    · dsimp only [pos, G]; rw [dif_neg hk, dif_neg hk]
      exact TwoQubitCircuit.isTwoQubitGate_one q₀ q₀
  have hpad {m : ℕ} (f : Fin m → Register N) :
      ∀ {s' : ℕ}, m ≤ s' →
        (List.ofFn (fun k : Fin s' => if hk : k.val < m then f ⟨k.val, hk⟩ else 1)).prod =
          (List.ofFn f).prod := by
    intro s' hms
    induction s', hms using Nat.le_induction with
    | base =>
        have hfn : (fun k : Fin m => if hk : k.val < m then f ⟨k.val, hk⟩ else 1) = f :=
          funext fun k => dif_pos k.isLt
        rw [hfn]
    | succ d _ ih =>
        have hlast : ¬ (Fin.last d).val < m := by rw [Fin.val_last]; omega
        rw [List.ofFn_succ', List.prod_concat, dif_neg hlast, mul_one]
        exact ih
  have htarget : (fun (C : {C : TwoQubitCircuit N // C.gateCount ≤ s})
      (p : Config N × Config N) =>
        (List.ofFn (G C)).prod p.1 p.2 / Real.sqrt (Fintype.card (Config N))) =
      fun C => matrixNormalizedChoi (C.val.eval : Register N) := by
    funext C p
    have hprod : (List.ofFn (G C)).prod = (C.val.eval : Register N) :=
      (hpad C.val.reverseGate C.property).trans C.val.reverseGate_prod_eq_eval
    rw [hprod]; rfl
  unfold circuitChoiSubspace
  rw [← htarget]
  exact TwoQubitCircuit.finrank_replicaTargetSpan_twoQubitCircuitChoi_complete_totalDegree_le
    pos G hG r

private theorem past_matchgate_projMass_ratio_le {N : ℕ} (hN : 64 ≤ N) :
    let s := N * (2 * N - 1) + 1
    let r := 192 * N * Nat.log 2 N
    (((r.factorial : ℝ) * (Module.finrank ℂ (circuitChoiSubspace N r s) : ℝ)) /
        (2 : ℝ) ^ (N * r)) / ((199 / 200 : ℝ) ^ (2 * r)) ≤
      ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ := by
  intro s r
  let L := Nat.log 2 N
  have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hN)
  have hr_pos : 1 ≤ r := by dsimp [r, L]; nlinarith only [hN, hL6]
  have hs_le : s ≤ 2 * N ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    dsimp [s]
    have h2 : (k + 1) * (2 * (k + 1) - 1) + (k + 1) = 2 * (k + 1) ^ 2 := by
      change (k + 1) * (2 * k + 1) + (k + 1) = 2 * (k + 1) ^ 2; ring
    omega
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hN_ge_pow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hL_pow : L < 2 ^ (L - 3) := nat_lt_two_pow_sub_three_proj L hL6
  have h3_log : 3 * (2 * L + 6) ≤ N := three_mul_two_log_add_six_le_proj N hN
  have hr_plus_lt : r + 16 ≤ 2 ^ (2 * L + 6) := by
    have hr_lt : 192 * N * L < 2 ^ (2 * L + 6) := by
      have heq_exp : 2 * L + 6 = 8 + (L + 1) + (L - 3) := by omega
      rw [heq_exp, pow_add, pow_add, show 2 ^ 8 = 256 by norm_num]
      calc 192 * N * L = 192 * (N * L) := Nat.mul_assoc 192 N L
        _ ≤ 256 * (N * L) := Nat.mul_le_mul_right (N * L) (by norm_num)
        _ < 256 * (2 ^ (L + 1) * 2 ^ (L - 3)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hN_lt hL_pow) (by norm_num)
        _ = 256 * 2 ^ (L + 1) * 2 ^ (L - 3) := (Nat.mul_assoc _ _ _).symm
    have hdvd1 : 64 ∣ r := ⟨3 * N * L, by dsimp [r]; ring⟩
    have hdvd2 : 64 ∣ 2 ^ (2 * L + 6) := by
      rw [pow_add, show 2 ^ 6 = 64 by decide, mul_comm]; exact dvd_mul_right 64 _
    obtain ⟨a, ha⟩ := hdvd1
    obtain ⟨b, hb⟩ := hdvd2
    have hmod_le : r < 2 ^ (2 * L + 6) := hr_lt
    rw [ha, hb] at hmod_le ⊢
    have hab : a + 1 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hmod_le)
    nlinarith only [hab]
  have hchoose_ub : (r * s + s * 16).choose (s * 16) ≤ (r + 16) ^ (s * 16) := by
    let m := r * s
    let k := s * 16
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; exact_mod_cast Nat.mul_pos hr_pos hs_pos
    have hk_pos : (0 : ℝ) < k := by dsimp [k]; exact_mod_cast Nat.mul_pos hs_pos (by decide)
    let x : ℝ := (k : ℝ) / (m : ℝ)
    have hx_pos : 0 < x := div_pos hk_pos hm_pos
    have hbinom : ((m + k).choose k : ℝ) * x ^ k ≤ (1 + x) ^ (m + k) := by
      rw [add_comm (1 : ℝ) x, add_pow]
      have hmem : k ∈ Finset.range (m + k + 1) := Finset.mem_range.mpr (by omega)
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => by positivity) hmem)
      simp [mul_comm]
    have h1x_pow : (1 + x) ^ (m + k) / x ^ k =
        (1 + (k : ℝ) / (m : ℝ)) ^ m * (1 + (m : ℝ) / (k : ℝ)) ^ k := by
      rw [pow_add, mul_div_assoc]; congr 1; rw [← div_pow]; congr 1
      dsimp [x]; field_simp [hm_pos.ne', hk_pos.ne']; ring
    have hexp_bound : (1 + (k : ℝ) / (m : ℝ)) ^ m ≤ (3 : ℝ) ^ k := by
      calc (1 + (k : ℝ) / (m : ℝ)) ^ m
          ≤ (Real.exp ((k : ℝ) / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((k : ℝ) / (m : ℝ))]) m
        _ = (Real.exp 1) ^ k := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one]; congr 1; field_simp [hm_pos.ne']
        _ ≤ (3 : ℝ) ^ k :=
            pow_le_pow_left₀ (Real.exp_nonneg 1) (Real.exp_one_lt_d9.le.trans (by norm_num)) k
    have hmk_eq : (m : ℝ) / (k : ℝ) = (r : ℝ) / 16 := by
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [m, k]; push_cast; field_simp [hs_ne]
    have hreal_le : ((m + k).choose k : ℝ) ≤ ((r + 16 : ℕ) : ℝ) ^ k := by
      have hle1 : ((m + k).choose k : ℝ) ≤ (1 + x) ^ (m + k) / x ^ k :=
        (le_div_iff₀ (pow_pos hx_pos k)).mpr hbinom
      rw [h1x_pow, hmk_eq] at hle1
      refine hle1.trans ?_
      calc (1 + (k : ℝ) / (m : ℝ)) ^ m * (1 + (r : ℝ) / 16) ^ k
          ≤ (3 : ℝ) ^ k * (1 + (r : ℝ) / 16) ^ k :=
            mul_le_mul_of_nonneg_right hexp_bound (by positivity)
        _ = (3 * (1 + (r : ℝ) / 16)) ^ k := (mul_pow _ _ k).symm
        _ ≤ ((r + 16 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    exact_mod_cast hreal_le
  have hD_le : Module.finrank ℂ (circuitChoiSubspace N r s) ≤ 2 ^ ((68 * L + 196) * N ^ 2) := by
    refine (finrank_circuitChoiSubspace_le (by omega) r).trans ?_
    calc (N * N) ^ s * (r * s + s * 16).choose (s * 16)
        ≤ (N * N) ^ s * (r + 16) ^ (s * 16) := Nat.mul_le_mul_left _ hchoose_ub
      _ ≤ (2 ^ (L + 1) * 2 ^ (L + 1)) ^ s * (2 ^ (2 * L + 6)) ^ (s * 16) :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_left (Nat.mul_le_mul hN_lt.le hN_lt.le) s)
            (Nat.pow_le_pow_left hr_plus_lt (s * 16))
      _ = 2 ^ ((34 * L + 98) * s) := by
          rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ ((34 * L + 98) * (2 * N ^ 2)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs_le)
      _ = 2 ^ ((68 * L + 196) * N ^ 2) := by congr 1; ring
  have hfac_le : r.factorial ≤ 2 ^ ((2 * L + 6) * r) := by
    have hr_le : r ≤ 2 ^ (2 * L + 6) := (Nat.le_add_right r 16).trans hr_plus_lt
    calc r.factorial ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ (2 * L + 6)) ^ r := Nat.pow_le_pow_left hr_le r
      _ = 2 ^ ((2 * L + 6) * r) := (pow_mul 2 _ r).symm
  have h199_ge : ((2 : ℝ) ^ (39 * N ^ 2))⁻¹ ≤ (199 / 200 : ℝ) ^ (2 * r) := by
    have hhalf_le : ((2 : ℝ)⁻¹) ^ (2 * r) ≤ (199 / 200 : ℝ) ^ (2 * r) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * r)
    have h2r_le : 2 * r ≤ 39 * N ^ 2 := by
      have h10L : 10 * L ≤ N := (ten_mul_le_two_pow_proj L hL6).trans hN_ge_pow
      dsimp [r]
      nlinarith only [h10L, hN]
    have hpow_mono : ((2 : ℝ) ^ (39 * N ^ 2))⁻¹ ≤ ((2 : ℝ) ^ (2 * r))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h2r_le)
    exact hpow_mono.trans ((inv_pow (2 : ℝ) (2 * r)).symm.le.trans hhalf_le)
  have hexp_total :
      (2 * L + 6) * r + (68 * L + 196) * N ^ 2 + 39 * N ^ 2 + 125 * N ^ 2 ≤ N * r := by
    have h23 : 2 * N ≤ 3 * (N - (2 * L + 6)) := by omega
    have h128 : 128 * L * N ^ 2 ≤ (N - (2 * L + 6)) * r := by
      dsimp [r]
      calc 128 * L * N ^ 2 = 64 * L * N * (2 * N) := by ring
        _ ≤ 64 * L * N * (3 * (N - (2 * L + 6))) := Nat.mul_le_mul_left _ h23
        _ = (N - (2 * L + 6)) * (192 * N * L) := by ring
    have hsplit : (N - (2 * L + 6)) * r + (2 * L + 6) * r = N * r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 * L + 6 ≤ N)]
    have hL_coeff : (68 * L + 196) + 39 + 125 ≤ 128 * L := by omega
    have hquad_le : (68 * L + 196) * N ^ 2 + 39 * N ^ 2 + 125 * N ^ 2 ≤ 128 * L * N ^ 2 := by
      calc (68 * L + 196) * N ^ 2 + 39 * N ^ 2 + 125 * N ^ 2
          = ((68 * L + 196) + 39 + 125) * N ^ 2 := by ring
        _ ≤ (128 * L) * N ^ 2 := Nat.mul_le_mul_right _ hL_coeff
    omega
  have hnum_le : (r.factorial : ℝ) * (Module.finrank ℂ (circuitChoiSubspace N r s) : ℝ) ≤
      (2 : ℝ) ^ ((2 * L + 6) * r + (68 * L + 196) * N ^ 2) := by
    rw [pow_add]
    exact mul_le_mul (by exact_mod_cast hfac_le) (by exact_mod_cast hD_le)
      (Nat.cast_nonneg _) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  calc ((r.factorial : ℝ) * (Module.finrank ℂ (circuitChoiSubspace N r s) : ℝ)) / (2 : ℝ) ^ (N * r)
      ≤ (2 : ℝ) ^ ((2 * L + 6) * r + (68 * L + 196) * N ^ 2) / (2 : ℝ) ^ (N * r) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ * ((2 : ℝ) ^ (39 * N ^ 2))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hmul_pow :
            ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ * ((2 : ℝ) ^ (39 * N ^ 2))⁻¹ * (2 : ℝ) ^ (N * r) =
            (2 : ℝ) ^ (N * r) / (2 : ℝ) ^ (39 * N ^ 2 + 125 * N ^ 2) := by
          rw [pow_add, div_eq_mul_inv, _root_.mul_inv_rev]; ring
        rw [hmul_pow, le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ * (199 / 200 : ℝ) ^ (2 * r) :=
        mul_le_mul_of_nonneg_left h199_ge (by positivity)

/-- Flagship projector-norm breakthrough past `choose(2N, 2) = N * (2 * N - 1)` (`N ≥ 64`):
for every `H : selfAdjoint (Register N)` with `r`-replica collective gap `Γ > 0` at
`r = 192 * N * Nat.log 2 N` and `s = N * (2 * N - 1) + 1`:
1. **Explicit gap-horizon `1 / 10` onset:** there exists `t_★ ∈ [0, 52 / Γ]` where
   `choiProjectorDist N r s (exp(-i t_★ H)) > √(1 - (199 / 200)^(2 r))`, hence
   `1 / 10 < orbitCircuitDistance H s t_★` and `tenthPlateauOnset H s ≤ 52 / Γ`.
2. **Late-time window occupation:** on every interval `[a, a + T]` with `52 / Γ ≤ T`,
   `(1 - 2^-(125 * N^2 - 1)) * T ≤ (volume {t ∈ Icc a (a + T) | 1 / 10 < orbitCircuitDistance H s t}).toReal`. -/
theorem projectorNorm_past_matchgate_onset_and_occupation {N : ℕ} (hN : 64 ≤ N)
    (H : selfAdjoint (Register N)) {Γ : ℝ} (hΓ : 0 < Γ)
    (hgap : HasCollectiveEnergyGap H.2.isHermitian.eigenvalues (192 * N * Nat.log 2 N) Γ) :
    let s := N * (2 * N - 1) + 1
    let r := 192 * N * Nat.log 2 N
    (∃ t_star ∈ Icc (0 : ℝ) (52 / Γ),
      Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r)) <
        choiProjectorDist N r s (unitaryEvolution H.val t_star) ∧
      1 / 10 < orbitCircuitDistance H s t_star) ∧
    tenthPlateauOnset H s ≤ 52 / Γ ∧
    (∀ a T : ℝ, 52 / Γ ≤ T →
      (1 - ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹) * T ≤
        (volume {t ∈ Icc a (a + T) | 1 / 10 < orbitCircuitDistance H s t}).toReal) := by
  intro s r
  let S_c := circuitChoiSubspace N r s
  have hratio := past_matchgate_projMass_ratio_le hN
  change (((r.factorial : ℝ) * (Module.finrank ℂ S_c : ℝ)) / (2 : ℝ) ^ (N * r)) /
      ((199 / 200 : ℝ) ^ (2 * r)) ≤ ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ at hratio
  have h2_125 : 2 * ((2 : ℝ) ^ (125 * N ^ 2))⁻¹ = ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹ := by
    have hpos_exp : 1 ≤ 125 * N ^ 2 := by nlinarith only [hN]
    have hpow : (2 : ℝ) ^ (125 * N ^ 2) = 2 * (2 : ℝ) ^ (125 * N ^ 2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos_exp, pow_succ, mul_comm]
    rw [hpow, _root_.mul_inv_rev]; field_simp
  have hbad_vol : ∀ a T : ℝ, 52 / Γ ≤ T →
      (volume {t ∈ Icc a (a + T) |
        choiProjectorDist N r s (unitaryEvolution H.val t) ≤
          Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r))}).toReal ≤
        ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹ * T := by
    intro a T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (div_pos (by norm_num) hΓ) hT
    let g_proj : ℝ → ℝ := fun t =>
      ‖(S_c.orthogonalProjectionOnto
        (finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t))) :
        EuclideanSpace ℂ (Fin r → Config N × Config N))‖ ^ 2
    have hg_cont : Continuous g_proj := by
      have hlin := S_c.orthogonalProjectionOnto.continuous
      have horb_cont : Continuous (fun t : ℝ =>
          finitePureTensorPowerEuclidean r (matrixNormalizedChoi (unitaryEvolution H.val t))) := by
        refine (EuclideanSpace.equiv (Fin r → Config N × Config N) ℂ).symm.continuous.comp
          (continuous_pi fun p => ?_)
        simp only [finitePureTensorPower, matrixNormalizedChoi]
        have hentry_cont (u v : Config N) :
            Continuous (fun t : ℝ => unitaryEvolution H.val t u v) := by
          let hH_herm : Matrix.IsHermitian (H.val : Matrix (Config N) (Config N) ℂ) :=
            H.2.isHermitian
          let V_eig : UGroup N := hermitianEigenbasisUnitary hH_herm
          let E_eig : Config N → ℝ := hH_herm.eigenvalues
          have hsp (t : ℝ) : unitaryEvolution H.val t u v =
              ∑ z : Config N,
                (V_eig.val u z * Complex.exp (-(Complex.I * (t * E_eig z)))) *
                  star V_eig.val z v := by
            have h2 := congrFun (congrFun (unitaryEvolution_spectral hH_herm t) u) v
            rw [Matrix.mul_apply] at h2
            simp only [Matrix.mul_diagonal] at h2
            exact h2
          simp_rw [hsp]
          fun_prop
        fun_prop
      exact ((hlin.comp horb_cont).subtype_val.norm).pow 2
    let A_bad : Set ℝ := {t ∈ Icc a (a + T) |
      choiProjectorDist N r s (unitaryEvolution H.val t) ≤
        Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r))}
    have hdist_cont : Continuous (fun t : ℝ =>
        choiProjectorDist N r s (unitaryEvolution H.val t)) := by
      have hsq_eq (t : ℝ) : choiProjectorDist N r s (unitaryEvolution H.val t) =
          Real.sqrt (1 - g_proj t) := by
        obtain ⟨hsq, _⟩ := choiProjectorDist_sq_eq_and_le_one (r := r) (s := s)
          (unitaryEvolution_mem_unitary H.2 t)
        have hnn : 0 ≤ choiProjectorDist N r s (unitaryEvolution H.val t) := norm_nonneg _
        calc choiProjectorDist N r s (unitaryEvolution H.val t)
            = Real.sqrt (choiProjectorDist N r s (unitaryEvolution H.val t) ^ 2) :=
              (Real.sqrt_sq hnn).symm
          _ = Real.sqrt (1 - g_proj t) := by rw [hsq]
      simp_rw [hsq_eq]
      exact Real.continuous_sqrt.comp (continuous_const.sub hg_cont)
    have hA_meas : MeasurableSet A_bad :=
      measurableSet_Icc.inter (measurableSet_le hdist_cont.measurable measurable_const)
    have hA_fin : volume A_bad < ⊤ := by
      refine lt_of_le_of_lt (measure_mono fun t ht => ht.1) ?_
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    let c_thr : ℝ := (199 / 200 : ℝ) ^ (2 * r)
    have hc_pos : 0 < c_thr := by dsimp [c_thr]; positivity
    have hpt_ge (t : ℝ) (_ht : t ∈ Ioc a (a + T)) :
        A_bad.indicator (fun _ => c_thr) t ≤ g_proj t := by
      by_cases hm : t ∈ A_bad
      · rw [Set.indicator_of_mem hm]
        obtain ⟨hsq, _⟩ := choiProjectorDist_sq_eq_and_le_one (r := r) (s := s)
          (unitaryEvolution_mem_unitary H.2 t)
        have hle_sq := pow_le_pow_left₀ (by unfold choiProjectorDist; exact norm_nonneg _) hm.2 2
        rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))] at hle_sq
        change c_thr ≤ g_proj t
        change choiProjectorDist N r s (unitaryEvolution H.val t) ^ 2 = 1 - g_proj t at hsq
        dsimp only [c_thr]
        linarith only [hsq, hle_sq]
      · rw [Set.indicator_of_notMem hm]
        exact sq_nonneg _
    let A_ioc : Set ℝ := A_bad ∩ Ioc a (a + T)
    have hA_ioc_meas : MeasurableSet A_ioc := hA_meas.inter measurableSet_Ioc
    have hvol_eq : volume A_bad = volume A_ioc := by
      have hsub_ae : A_bad ≤ᵐ[volume] A_ioc := by
        have hIcc_ae : (Icc a (a + T) : Set ℝ) =ᵐ[volume] Ioc a (a + T) :=
          Ioc_ae_eq_Icc.symm
        filter_upwards [hIcc_ae] with t ht ht_bad
        exact ⟨ht_bad, ht.mp ht_bad.1⟩
      exact le_antisymm (measure_mono_ae hsub_ae) (measure_mono inter_subset_left)
    have hint_ind : c_thr * (volume A_bad).toReal ≤ ∫ t in a..a + T, g_proj t := by
      rw [intervalIntegral.integral_of_le (by linarith only [hT_pos]), hvol_eq]
      have hind_int : IntegrableOn (A_bad.indicator fun _ => c_thr) (Ioc a (a + T)) :=
        ((integrable_indicator_iff hA_meas).mpr
          (integrableOn_const (hs := hA_fin.ne))).integrableOn
      have hg_int : IntegrableOn g_proj (Ioc a (a + T)) :=
        hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hind_int hg_int measurableSet_Ioc hpt_ge
      have hlhs : (∫ t in Ioc a (a + T), A_bad.indicator (fun _ => c_thr) t) =
          c_thr * (volume A_ioc).toReal := by
        rw [← integral_indicator measurableSet_Ioc]
        have hind2 : (Ioc a (a + T)).indicator (A_bad.indicator fun _ => c_thr) =
            A_ioc.indicator (fun _ => c_thr) := by
          ext t
          by_cases h1 : t ∈ Ioc a (a + T) <;> by_cases h2 : t ∈ A_bad <;>
            simp [A_ioc, h1, h2]
        rw [hind2, integral_indicator hA_ioc_meas, setIntegral_const, Measure.real,
          smul_eq_mul, mul_comm]
      linarith only [hmono, hlhs]
    have hmv_ub := intervalIntegral_orthProj_choi_le H S_c (a := a) (T := T) hΓ hT_pos.le hgap
    have hdiv_le : (volume A_bad).toReal ≤
        (T + 52 / Γ) * ((((r.factorial : ℝ) * (Module.finrank ℂ S_c : ℝ)) / (2 : ℝ) ^ (N * r)) / c_thr) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hc_pos).mpr (by rw [mul_comm]; exact hint_ind.trans hmv_ub)
    calc (volume A_bad).toReal
        ≤ (T + 52 / Γ) * (((2 : ℝ) ^ (125 * N ^ 2))⁻¹) :=
          hdiv_le.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ ≤ (2 * T) * (((2 : ℝ) ^ (125 * N ^ 2))⁻¹) :=
          mul_le_mul_of_nonneg_right (by linarith only [hT]) (by positivity)
      _ = ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹ * T := by rw [← h2_125]; ring
  have hT52_pos : 0 < 52 / Γ := div_pos (by norm_num) hΓ
  have hex_star : ∃ t_star ∈ Icc (0 : ℝ) (52 / Γ),
      Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r)) <
        choiProjectorDist N r s (unitaryEvolution H.val t_star) := by
    by_contra hall; push Not at hall
    have heq_Icc : {t ∈ Icc (0 : ℝ) (52 / Γ) |
        choiProjectorDist N r s (unitaryEvolution H.val t) ≤
          Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r))} = Icc (0 : ℝ) (52 / Γ) := by
      ext t; simp only [mem_setOf_eq, and_iff_left_iff_imp]; exact hall t
    have hbad0 := hbad_vol 0 (52 / Γ) le_rfl
    rw [zero_add, heq_Icc, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT52_pos.le] at hbad0
    have hlt_one : ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹ < 1 := by
      refine inv_lt_one_of_one_lt₀ ?_
      have hge2 : 2 ≤ 125 * N ^ 2 := by nlinarith only [hN]
      have hge1 : 1 ≤ 125 * N ^ 2 - 1 := by omega
      calc (1 : ℝ) < 2 ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (125 * N ^ 2 - 1) := pow_le_pow_right₀ (by norm_num) hge1
    nlinarith only [hbad0, hlt_one, hT52_pos]
  obtain ⟨t_star, ht_mem, ht_gt⟩ := hex_star
  obtain ⟨hdist_star, honset_le⟩ := tenthPlateauOnset_le_of_choiProjectorDist_gt_chordal H ht_mem ht_gt
  refine ⟨⟨t_star, ht_mem, ht_gt, hdist_star⟩, honset_le, ?_⟩
  intro a T hT
  have hT_pos : 0 < T := lt_of_lt_of_le hT52_pos hT
  let S_good : Set ℝ := {t ∈ Icc a (a + T) | 1 / 10 < orbitCircuitDistance H s t}
  let A_bad : Set ℝ := {t ∈ Icc a (a + T) |
    choiProjectorDist N r s (unitaryEvolution H.val t) ≤
      Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r))}
  have hcov : Icc a (a + T) ⊆ S_good ∪ A_bad := by
    intro t ht
    by_cases hgt : Real.sqrt (1 - (199 / 200 : ℝ) ^ (2 * r)) <
        choiProjectorDist N r s (unitaryEvolution H.val t)
    · apply Or.inl
      refine ⟨ht, ?_⟩
      by_contra hle
      have hb := (choiProjectorDist_le_sqrt_one_sub_chordal (r := r) (s := s)
        (unitaryEvolution_mem_unitary H.2 t) (by norm_num) (by norm_num) (not_lt.mp hle)).2
      have h199 : 1 - (1 / 10 : ℝ) ^ 2 / 2 = (199 / 200 : ℝ) := by norm_num
      rw [h199] at hb
      exact (not_lt_of_ge hb) hgt
    · exact Or.inr ⟨ht, not_lt.mp hgt⟩
  have hfin_good : volume S_good ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono fun t ht => ht.1) ?_).ne
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hfin_bad : volume A_bad ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono fun t ht => ht.1) ?_).ne
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hunion_le : T ≤ (volume S_good).toReal + (volume A_bad).toReal := by
    have hm : volume (Icc a (a + T)) ≤ volume S_good + volume A_bad :=
      (measure_mono hcov).trans (measure_union_le S_good A_bad)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_good, hfin_bad⟩) hm
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_ofReal hT_pos.le,
      ENNReal.toReal_add hfin_good hfin_bad] at htr
    exact htr
  have hbad_le := hbad_vol a T hT
  linarith only [hunion_le, hbad_le]

/-- Pigeonhole ceiling on `r`-replica collective frequency gaps: for every `H : selfAdjoint (Register N)`
with `2 ≤ (2^N + r - 1).choose r` and `HasCollectiveEnergyGap H.2.isHermitian.eigenvalues r Γ`,
`Γ * (((2^N + r - 1).choose r : ℝ) - 1) ≤ 2 * (r : ℝ) * ‖H.val‖`. -/
theorem collectiveEnergyGap_le_pigeonhole {N r : ℕ}
    (H : selfAdjoint (Register N)) {Γ : ℝ}
    (hcard : 2 ≤ (2 ^ N + r - 1).choose r)
    (hgap : HasCollectiveEnergyGap H.2.isHermitian.eigenvalues r Γ) :
    Γ * (((2 ^ N + r - 1).choose r : ℝ) - 1) ≤ 2 * (r : ℝ) * ‖H.val‖ := by
  classical
  let hH : Matrix.IsHermitian (H.val : Matrix (Config N) (Config N) ℂ) := H.2.isHermitian
  let E := hH.eigenvalues
  have hE_abs (x : Config N) : |E x| ≤ ‖H.val‖ := by
    have hnorm : ‖(H.val : Matrix (Config N) (Config N) ℂ)‖ =
        ‖fun j : Config N => (hH.eigenvalues j : ℂ)‖ := by
      conv_lhs => rw [GaloisForLFunctions.HTGeometry.isHermitian_eq_conj_diagonal hH]
      rw [GaloisForLFunctions.HTGeometry.l2_opNorm_unitary_conj_eq hH.eigenvectorUnitary.2,
        Matrix.l2_opNorm_diagonal]
    calc |E x| = ‖(hH.eigenvalues x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖fun j : Config N => (hH.eigenvalues j : ℂ)‖ :=
          norm_le_pi_norm (fun j : Config N => (hH.eigenvalues j : ℂ)) x
      _ = ‖H.val‖ := hnorm.symm
  have hω_abs (m : Sym (Config N) r) : |symCollectiveEnergy E m| ≤ (r : ℝ) * ‖H.val‖ := by
    unfold symCollectiveEnergy
    have hsum_cnt : (∑ x : Config N, m.val.count x) = r := by
      have h1 : ∀ l : Multiset (Config N), (∑ x : Config N, l.count x) = l.card := fun l => by
        induction l using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [Multiset.count_cons, Finset.sum_add_distrib, ih, Multiset.card_cons]
      exact (h1 ↑m).trans m.2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ x : Config N, |(m.val.count x : ℝ) * E x|)
        = ∑ x : Config N, (m.val.count x : ℝ) * |E x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ ∑ x : Config N, (m.val.count x : ℝ) * ‖H.val‖ :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hE_abs x) (Nat.cast_nonneg _)
      _ = (∑ x : Config N, (m.val.count x : ℝ)) * ‖H.val‖ := (Finset.sum_mul _ _ _).symm
      _ = (r : ℝ) * ‖H.val‖ := by rw [← Nat.cast_sum, hsum_cnt]
  let B_r := (2 ^ N + r - 1).choose r
  have hcard_sym : Fintype.card (Sym (Config N) r) = B_r := by
    rw [Sym.card_sym_eq_choose]
    have hc : Fintype.card (Config N) = 2 ^ N := by simp [Config]
    rw [hc]
  by_cases hΓ0 : Γ ≤ 0
  · have h1 : (0 : ℝ) ≤ (B_r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (B_r : ℝ) := by exact_mod_cast hcard
      linarith only [this]
    have h2 : Γ * ((B_r : ℝ) - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΓ0 h1
    exact h2.trans (by positivity)
  · push Not at hΓ0
    have hinj : Function.Injective (symCollectiveEnergy E : Sym (Config N) r → ℝ) := by
      intro m₁ m₂ heq
      by_contra hne
      have hg := hgap m₁ m₂ hne
      rw [heq, sub_self, abs_zero] at hg
      linarith only [hΓ0, hg]
    let img : Finset ℝ := Finset.univ.image (symCollectiveEnergy E : Sym (Config N) r → ℝ)
    have himg_card : img.card = (B_r - 1) + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard_sym]
      omega
    have hsep_img : ∀ a ∈ img, ∀ b ∈ img, a ≠ b → Γ ≤ |a - b| := by
      intro a ha b hb hab
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp hb
      exact hgap m₁ m₂ (fun h => hab (congrArg _ h))
    have hord := GaloisForLFunctions.HTGeometry.orderEmbOfFin_index_sep img himg_card hsep_img
      ⟨0, by omega⟩ ⟨B_r - 1, by omega⟩ (by simp)
    simp only [Nat.cast_zero, sub_zero] at hord
    have hcast_sub : ((B_r - 1 : ℕ) : ℝ) = (B_r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ B_r), Nat.cast_one]
    rw [hcast_sub, mul_comm] at hord
    let u_max := img.orderEmbOfFin himg_card ⟨B_r - 1, by omega⟩
    let u_min := img.orderEmbOfFin himg_card ⟨0, by omega⟩
    obtain ⟨m_max, _, hm_max⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem img himg_card ⟨B_r - 1, by omega⟩)
    obtain ⟨m_min, _, hm_min⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem img himg_card ⟨0, by omega⟩)
    have hmax_le : u_max ≤ (r : ℝ) * ‖H.val‖ := by
      change img.orderEmbOfFin himg_card ⟨B_r - 1, _⟩ ≤ (r : ℝ) * ‖H.val‖
      rw [← hm_max]
      exact (le_abs_self _).trans (hω_abs m_max)
    have hmin_ge : -((r : ℝ) * ‖H.val‖) ≤ u_min := by
      change -((r : ℝ) * ‖H.val‖) ≤ img.orderEmbOfFin himg_card ⟨0, _⟩
      rw [← hm_min]
      exact neg_le_of_abs_le (hω_abs m_min)
    linarith only [hord, hmax_le, hmin_ge]

private theorem prefixGenerator_maximallyProjective_ae (k : ℕ) :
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

/-- Almost-sure `1 / 10` onset and `(1 - 2^-(125 N^2 - 1))` late-time occupation past `choose(2N, 2)`
on the finite-dimensional `1`D Gaussian Pauli chain disorder space `PrefixIndex (k + 1) → ℝ`
(`k ≥ 61`, `N = k + 3 ≥ 64`). -/
theorem gaussian_prefix_past_matchgate_ae (k : ℕ) (hk : 61 ≤ k) :
    let N := k + 3
    let s := N * (2 * N - 1) + 1
    ∀ᵐ x ∂(Measure.pi fun _ : PrefixIndex (k + 1) => gaussianReal 0 1),
      ∃ Γ > 0,
        tenthPlateauOnset (prefixGenerator (k + 1) x) s ≤ 52 / Γ ∧
        ∀ a T : ℝ, 52 / Γ ≤ T →
          (1 - ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹) * T ≤
            (volume {t ∈ Icc a (a + T) |
              1 / 10 < orbitCircuitDistance (prefixGenerator (k + 1) x) s t}).toReal := by
  intro N s
  have hN64 : 64 ≤ N := by dsimp [N]; omega
  let r := 192 * N * Nat.log 2 N
  have hL6 : 6 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hN64)
  have hr1 : 1 ≤ r := by dsimp [r]; nlinarith only [hN64, hL6]
  filter_upwards [prefixGenerator_maximallyProjective_ae k] with x hmax
  obtain ⟨Γ, hΓ_pos, hgap⟩ :=
    exists_pos_collectiveEnergyGap_of_maximallyProjective (by omega : 1 ≤ N) hr1 hmax
  obtain ⟨_, honset, hocc⟩ := projectorNorm_past_matchgate_onset_and_occupation hN64
    (prefixGenerator (k + 1) x) hΓ_pos hgap
  exact ⟨Γ, hΓ_pos, honset, hocc⟩

end ProjectorNormConcentration

/-! ## Section 2: Symmetric-Pauli Choi spanning and critical degree phase transition -/

section SymmetricPauliChoiSpanning

private def fin4EquivBoolPairProj : Fin 4 ≃ Bool × Bool where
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

private def twoQubitPauliMat (p q : Option (Fin 3)) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun uv xy => boolPauliOption p uv.1 xy.1 * boolPauliOption q uv.2 xy.2

private def twoQubitPauliRot (p q : Option (Fin 3)) (c s_re : ℝ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (c : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
    (Complex.I * (s_re : ℂ)) • twoQubitPauliMat p q

private theorem boolPauliOption_mul_self_eq_one (p : Option (Fin 3)) :
    boolPauliOption p * boolPauliOption p = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases p with
  | none => cases x <;> cases y <;> simp [boolPauliOption]
  | some q =>
      fin_cases q <;> cases x <;> cases y <;>
        simp [boolPauliOption, finiteQubitPauli, Complex.I_mul_I]

private theorem twoQubitPauliRot_mem_specialUnitary {p q : Option (Fin 3)}
    (hnot : ¬ (p = none ∧ q = none)) {c s_re : ℝ} (hcs : c ^ 2 + s_re ^ 2 = 1) :
    twoQubitPauliRot p q c s_re ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ := by
  let P₂ : Matrix (Bool × Bool) (Bool × Bool) ℂ := twoQubitPauliMat p q
  have hP₂_star : star P₂ = P₂ := by
    rw [Matrix.star_eq_conjTranspose]
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [Matrix.conjTranspose_apply, P₂, twoQubitPauliMat, Matrix.of_apply, star_mul']
    have hp := congrFun (congrFun (boolPauliOption_isHermitian p) u₁) v₁
    have hq := congrFun (congrFun (boolPauliOption_isHermitian q) u₂) v₂
    rw [Matrix.conjTranspose_apply] at hp hq
    rw [hp, hq, mul_comm]
  have hP₂_sq : P₂ * P₂ = 1 := by
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hprod : (∑ a : Bool, ∑ b : Bool,
        (boolPauliOption p u₁ a * boolPauliOption q u₂ b) *
          (boolPauliOption p a v₁ * boolPauliOption q b v₂)) =
        (boolPauliOption p * boolPauliOption p) u₁ v₁ *
          (boolPauliOption q * boolPauliOption q) u₂ v₂ := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    change _ = (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (u₁, u₂) (v₁, v₂)
    simp only [P₂, twoQubitPauliMat, Matrix.of_apply]
    rw [hprod, boolPauliOption_mul_self_eq_one p, boolPauliOption_mul_self_eq_one q]
    cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> simp
  have hcsC : ((c : ℂ) ^ 2 + (s_re : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    calc star ((c : ℂ) • (1 : Matrix _ _ ℂ) + (Complex.I * (s_re : ℂ)) • P₂) *
          ((c : ℂ) • 1 + (Complex.I * (s_re : ℂ)) • P₂)
        = ((c : ℂ) • (1 : Matrix _ _ ℂ) + (-Complex.I * (s_re : ℂ)) • P₂) *
            ((c : ℂ) • 1 + (Complex.I * (s_re : ℂ)) • P₂) := by
          rw [star_add, star_smul, star_one, star_smul, hP₂_star, Complex.star_def,
            Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
      _ = ((c : ℂ) * (c : ℂ) + (-Complex.I * (s_re : ℂ)) * (Complex.I * (s_re : ℂ))) •
            (1 : Matrix _ _ ℂ) +
          ((c : ℂ) * (Complex.I * (s_re : ℂ)) + (-Complex.I * (s_re : ℂ)) * (c : ℂ)) • P₂ := by
          rw [add_mul, mul_add, mul_add]
          simp only [smul_mul_smul_comm, one_mul, mul_one, hP₂_sq]
          ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
      _ = 1 := by
          have hsc : (c : ℂ) * (c : ℂ) + (-Complex.I * (s_re : ℂ)) * (Complex.I * (s_re : ℂ)) = 1 := by
            linear_combination (-(s_re : ℂ) ^ 2) * Complex.I_sq + hcsC
          have hmid : (c : ℂ) * (Complex.I * (s_re : ℂ)) + (-Complex.I * (s_re : ℂ)) * (c : ℂ) = 0 := by
            ring
          rw [hsc, hmid, one_smul, zero_smul, add_zero]
  · let hH : P₂.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; exact hP₂_star
    let U : Matrix (Bool × Bool) (Bool × Bool) ℂ := hH.eigenvectorUnitary
    let lam : Bool × Bool → ℝ := hH.eigenvalues
    have hU_mem : U ∈ unitary (Matrix (Bool × Bool) (Bool × Bool) ℂ) := hH.eigenvectorUnitary.2
    have hsu : star U * U = 1 := (Unitary.mem_iff.mp hU_mem).1
    have hus : U * star U = 1 := (Unitary.mem_iff.mp hU_mem).2
    have htr_pauli (r : Option (Fin 3)) (hr : r ≠ none) :
        ∑ b : Bool, boolPauliOption r b b = 0 := by
      cases r with
      | none => exact (hr rfl).elim
      | some α => fin_cases α <;> simp [boolPauliOption, finiteQubitPauli]
    have htr_P₂ : P₂.trace = 0 := by
      rw [Matrix.trace, Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, P₂, twoQubitPauliMat, Matrix.of_apply]
      have hfact : (∑ a : Bool, ∑ b : Bool, boolPauliOption p a a * boolPauliOption q b b) =
          (∑ a : Bool, boolPauliOption p a a) * (∑ b : Bool, boolPauliOption q b b) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hfact]
      by_cases hp0 : p = none
      · rw [htr_pauli q (fun hq => hnot ⟨hp0, hq⟩), mul_zero]
      · rw [htr_pauli p hp0, zero_mul]
    have hsum_lam : ∑ x : Bool × Bool, lam x = 0 := by
      have htr_eq : P₂.trace = ∑ x : Bool × Bool, (lam x : ℂ) := by
        conv_lhs => rw [GaloisForLFunctions.HTGeometry.isHermitian_eq_conj_diagonal hH]
        rw [Matrix.trace_mul_comm, ← mul_assoc, hsu, one_mul, Matrix.trace_diagonal]
      rw [htr_P₂] at htr_eq
      exact_mod_cast htr_eq.symm
    have hlam_sq (x : Bool × Bool) : lam x = 1 ∨ lam x = -1 := by
      have hdiag_sq :
          Matrix.diagonal (fun y => (lam y : ℂ)) * Matrix.diagonal (fun y => (lam y : ℂ)) = 1 := by
        have h1 : star U * (P₂ * P₂) * U =
            Matrix.diagonal (fun y => (lam y : ℂ)) * Matrix.diagonal (fun y => (lam y : ℂ)) := by
          conv_lhs => rw [GaloisForLFunctions.HTGeometry.isHermitian_eq_conj_diagonal hH]
          calc star U * ((U * Matrix.diagonal (fun y => (lam y : ℂ)) * star U) *
                  (U * Matrix.diagonal (fun y => (lam y : ℂ)) * star U)) * U
              = (star U * U) * Matrix.diagonal (fun y => (lam y : ℂ)) *
                  ((star U * U) * Matrix.diagonal (fun y => (lam y : ℂ)) * (star U * U)) := by
                  simp only [mul_assoc]
            _ = Matrix.diagonal (fun y => (lam y : ℂ)) * Matrix.diagonal (fun y => (lam y : ℂ)) := by
                  simp only [hsu, one_mul, mul_one]
        rw [← h1, hP₂_sq, mul_one, hsu]
      have hentry := congrFun (congrFun hdiag_sq x) x
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hentry
      have hre : lam x * lam x = 1 := by exact_mod_cast hentry
      exact sq_eq_one_iff.mp (by rw [sq]; exact hre)
    have hrot_conj : twoQubitPauliRot p q c s_re =
        U * Matrix.diagonal (fun x => (c : ℂ) + Complex.I * (s_re : ℂ) * (lam x : ℂ)) * star U := by
      change (c : ℂ) • (1 : Matrix _ _ ℂ) + (Complex.I * (s_re : ℂ)) • P₂ = _
      conv_lhs =>
        rw [← hus, GaloisForLFunctions.HTGeometry.isHermitian_eq_conj_diagonal hH]
      change (c : ℂ) • (U * star U) +
        (Complex.I * (s_re : ℂ)) • (U * Matrix.diagonal (fun x => (lam x : ℂ)) * star U) = _
      ext x y
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hrot_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdet_U : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, hus, Matrix.det_one]
    have hrearr : U.det * (∏ i : Bool × Bool, ((c : ℂ) + Complex.I * (s_re : ℂ) * (lam i : ℂ))) *
        (star U).det = ∏ i : Bool × Bool, ((c : ℂ) + Complex.I * (s_re : ℂ) * (lam i : ℂ)) := by
      calc _ = (∏ i : Bool × Bool, ((c : ℂ) + Complex.I * (s_re : ℂ) * (lam i : ℂ))) *
              (U.det * (star U).det) := by ring
        _ = _ := by rw [hdet_U, mul_one]
    rw [hrearr, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    have hsum4 : lam (true, true) + lam (true, false) + lam (false, true) + lam (false, false) = 0 := by
      rw [Fintype.sum_prod_type] at hsum_lam
      simp only [Fintype.sum_bool] at hsum_lam
      linarith only [hsum_lam]
    have hpair : ((c : ℂ) + Complex.I * (s_re : ℂ)) * ((c : ℂ) - Complex.I * (s_re : ℂ)) = 1 := by
      linear_combination (-(s_re : ℂ) ^ 2) * Complex.I_sq + hcsC
    rcases hlam_sq (true, true) with h1 | h1 <;>
    rcases hlam_sq (true, false) with h2 | h2 <;>
    rcases hlam_sq (false, true) with h3 | h3 <;>
    rcases hlam_sq (false, false) with h4 | h4 <;>
    rw [h1, h2, h3, h4] at hsum4 ⊢ <;>
    try linarith only [hsum4]
    all_goals
      push_cast
      calc _ = (((c : ℂ) + Complex.I * (s_re : ℂ)) * ((c : ℂ) - Complex.I * (s_re : ℂ))) ^ 2 := by ring
        _ = 1 := by rw [hpair, one_pow]

private theorem singleOn_twoQubitPauliRot_eval {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    {p q : Option (Fin 3)} (hnot : ¬ (p = none ∧ q = none))
    {c s_re : ℝ} (hcs : c ^ 2 + s_re ^ 2 = 1) :
    let P : Fin N → Option (Fin 3) := fun i => if i = a then p else if i = b then q else none
    let G_su : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
      ⟨twoQubitPauliRot p q c s_re, twoQubitPauliRot_mem_specialUnitary hnot hcs⟩
    ((TwoQubitCircuit.singleOn a b hab G_su).eval : Register N) =
      (c : ℂ) • (1 : Register N) + (Complex.I * (s_re : ℂ)) • finitePauliMatrix P := by
  intro P G_su
  ext x y
  rw [TwoQubitCircuit.singleOn_eval]
  let I := {i : Fin N // i ≠ a ∧ i ≠ b}
  change twoQubitPauliRot p q c s_re (x a, x b) (y a, y b) *
    (1 : Matrix (I → Bool) (I → Bool) ℂ) (fun i => x i.1) (fun i => y i.1) = _
  simp only [twoQubitPauliRot, twoQubitPauliMat, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hpauli_xy : finitePauliMatrix P x y =
      boolPauliOption p (x a) (y a) * boolPauliOption q (x b) (y b) *
        (if ∀ i : Fin N, i ≠ a → i ≠ b → x i = y i then 1 else 0) := by
    unfold finitePauliMatrix boolPauliOptionEntry
    let pair : Finset (Fin N) := {a, b}
    rw [← Finset.prod_mul_prod_compl pair, Finset.prod_pair hab]
    simp only [P, if_pos rfl, if_neg hab.symm]
    congr 1
    by_cases hall : ∀ i : Fin N, i ≠ a → i ≠ b → x i = y i
    · rw [if_pos hall]
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [pair, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [if_neg hi.1, if_neg hi.2]
      simp only [boolPauliOption]
      rw [hall i hi.1 hi.2, Matrix.one_apply_eq]
    · rw [if_neg hall]; push Not at hall
      obtain ⟨i, hia, hib, hne⟩ := hall
      have hi_mem : i ∈ pairᶜ := by simp [pair, hia, hib]
      refine Finset.prod_eq_zero hi_mem ?_
      rw [if_neg hia, if_neg hib]
      simp only [boolPauliOption]
      exact Matrix.one_apply_ne hne
  rw [hpauli_xy]
  by_cases hall : ∀ i : Fin N, i ≠ a → i ≠ b → x i = y i
  · have hrest : (fun i : I => x i.1) = (fun i : I => y i.1) :=
      funext fun i => hall i.1 i.2.1 i.2.2
    rw [hrest, Matrix.one_apply_eq, mul_one, if_pos hall, mul_one]
    have hxy_iff : x = y ↔ (x a, x b) = (y a, y b) := by
      constructor
      · rintro rfl; rfl
      · intro hp
        funext i
        by_cases hia : i = a
        · subst hia; exact (Prod.mk.inj hp).1
        · by_cases hib : i = b
          · subst hib; exact (Prod.mk.inj hp).2
          · exact hall i hia hib
    by_cases hxy : x = y
    · subst hxy
      have h1a : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x a, x b) (x a, x b) = 1 :=
        Matrix.one_apply_eq (x a, x b)
      have h1b : (1 : Register N) x x = 1 := Matrix.one_apply_eq x
      rw [h1a, h1b]
    · have h1a : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x a, x b) (y a, y b) = 0 :=
        Matrix.one_apply_ne (mt hxy_iff.mpr hxy)
      have h1b : (1 : Register N) x y = 0 := Matrix.one_apply_ne hxy
      rw [h1a, h1b]
  · have hrest_ne : (fun i : I => x i.1) ≠ (fun i : I => y i.1) := by
      intro heq; apply hall; intro i h1 h2; exact congrFun heq ⟨i, h1, h2⟩
    have hx_ne_y : x ≠ y := by
      intro heq; apply hall; intro i _ _; exact congrFun heq i
    rw [Matrix.one_apply_ne hrest_ne, Matrix.one_apply_ne hx_ne_y, if_neg hall]
    ring

private def cyclicNextFin3 (α : Fin 3) : Fin 3 :=
  match α with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

private def cyclicThirdFin3 (α : Fin 3) : Fin 3 :=
  match α with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private theorem finitePauliMatrix_mul_apply_eq {N : ℕ}
    (Q₁ Q₂ : Fin N → Option (Fin 3)) (x z : Config N) :
    (finitePauliMatrix Q₁ * finitePauliMatrix Q₂) x z =
      ∏ i : Fin N, (boolPauliOption (Q₁ i) * boolPauliOption (Q₂ i)) (x i) (z i) := by
  rw [Matrix.mul_apply]
  unfold finitePauliMatrix boolPauliOptionEntry
  simp_rw [← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum fun (i : Fin N) (b : Bool) =>
    boolPauliOption (Q₁ i) (x i) b * boolPauliOption (Q₂ i) b (z i)).symm

private theorem finitePauliMatrix_sq_eq_one {N : ℕ} (Q : Fin N → Option (Fin 3)) :
    finitePauliMatrix Q * finitePauliMatrix Q = 1 := by
  ext x z
  rw [finitePauliMatrix_mul_apply_eq]
  simp_rw [boolPauliOption_mul_self_eq_one]
  by_cases hxz : x = z
  · subst hxz; simp
  · rw [Matrix.one_apply_ne hxz]
    have hex : ∃ i : Fin N, x i ≠ z i := by
      by_contra hall; push Not at hall; exact hxz (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private theorem exists_pauliRotation_twoQubitCircuit_of_card {N : ℕ} (hN : 2 ≤ N) :
    ∀ (w : ℕ) (P : Fin N → Option (Fin 3)),
      (Finset.univ.filter fun i : Fin N => P i ≠ none).card = w →
      ∀ {c s_re : ℝ}, c ^ 2 + s_re ^ 2 = 1 →
        ∃ (z : ℂ) (C : TwoQubitCircuit N),
          ‖z‖ = 1 ∧
          C.gateCount ≤ 2 * N - 3 ∧
          C.gateCount ≤ 2 * w - 3 + (if w = 0 then 0 else if w = 1 then 1 else 0) ∧
          (c : ℂ) • (1 : Register N) + (Complex.I * (s_re : ℂ)) • finitePauliMatrix P =
            z • (C.eval : Register N) := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro P hw c s_re hcs
    let supp := Finset.univ.filter fun i : Fin N => P i ≠ none
    have hcard_supp : supp.card = w := hw
    have hsupp_le : w ≤ N := by
      rw [← hcard_supp]
      exact (Finset.card_le_univ supp).trans_eq (Fintype.card_fin N)
    rcases Nat.lt_or_ge w 3 with hw_lt3 | hw_ge3
    · interval_cases w
      · have hP_none : ∀ i : Fin N, P i = none := by
          intro i
          by_contra hne
          have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have hP_one : finitePauliMatrix P = 1 := by
          ext x y
          unfold finitePauliMatrix boolPauliOptionEntry
          simp_rw [hP_none, boolPauliOption]
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [Matrix.one_apply_ne hxy]
            have hex : ∃ i : Fin N, x i ≠ y i := by
              by_contra hall; push Not at hall; exact hxy (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        let z : ℂ := (c : ℂ) + Complex.I * (s_re : ℂ)
        have hz_norm : ‖z‖ = 1 := by
          have hsq : ‖z‖ ^ 2 = 1 := by
            rw [← Complex.normSq_eq_norm_sq]
            have hre : z.re = c := by simp [z]
            have him : z.im = s_re := by simp [z]
            rw [Complex.normSq_apply, hre, him]; linarith only [hcs]
          nlinarith only [hsq, norm_nonneg z, sq_nonneg (‖z‖ - 1)]
        refine ⟨z, TwoQubitCircuit.one N, hz_norm, Nat.zero_le _, Nat.zero_le _, ?_⟩
        rw [hP_one, TwoQubitCircuit.one_eval, Submonoid.coe_one, ← add_smul]
      · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_supp
        have ha_mem : a ∈ supp := by rw [ha_eq]; exact Finset.mem_singleton_self a
        have ha_ne : P a ≠ none := (Finset.mem_filter.mp ha_mem).2
        let b : Fin N := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hab : a ≠ b := by
          dsimp [b]; split_ifs with ha0
          · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · intro h; have hv := congrArg Fin.val h; dsimp at hv; exact ha0 hv
        have hP_eq : P = fun i => if i = a then P a else if i = b then none else none := by
          funext i
          by_cases hia : i = a
          · simp [hia]
          · simp only [if_neg hia, ite_self]
            by_contra hne
            have hi_mem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
            rw [ha_eq, Finset.mem_singleton] at hi_mem
            exact hia hi_mem
        have hnot : ¬ (P a = none ∧ (none : Option (Fin 3)) = none) := fun h => ha_ne h.1
        let G_su : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
          ⟨twoQubitPauliRot (P a) none c s_re, twoQubitPauliRot_mem_specialUnitary hnot hcs⟩
        refine ⟨1, TwoQubitCircuit.singleOn a b hab G_su, norm_one, ?_, ?_, ?_⟩
        · change 1 ≤ 2 * N - 3; omega
        · change 1 ≤ 1; omega
        · rw [one_smul, singleOn_twoQubitPauliRot_eval a b hab hnot hcs, ← hP_eq]
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard_supp
        have ha_mem : a ∈ supp := by rw [hab_eq]; exact Finset.mem_insert_self a {b}
        have ha_ne : P a ≠ none := (Finset.mem_filter.mp ha_mem).2
        have hnot : ¬ (P a = none ∧ P b = none) := fun h => ha_ne h.1
        have hP_eq : P = fun i => if i = a then P a else if i = b then P b else none := by
          funext i
          by_cases hia : i = a
          · simp [hia]
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · simp only [if_neg hia, if_neg hib]
              by_contra hne
              have hi_mem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hi_mem
              rcases hi_mem with rfl | rfl <;> contradiction
        let G_su : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
          ⟨twoQubitPauliRot (P a) (P b) c s_re, twoQubitPauliRot_mem_specialUnitary hnot hcs⟩
        refine ⟨1, TwoQubitCircuit.singleOn a b hab G_su, norm_one, ?_, ?_, ?_⟩
        · change 1 ≤ 2 * N - 3; omega
        · change 1 ≤ 1; omega
        · rw [one_smul, singleOn_twoQubitPauliRot_eval a b hab hnot hcs, ← hP_eq]
    · have h1lt : 1 < supp.card := by omega
      obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp h1lt
      have ha_ne : P a ≠ none := (Finset.mem_filter.mp ha_mem).2
      have hb_ne : P b ≠ none := (Finset.mem_filter.mp hb_mem).2
      obtain ⟨α, hPa⟩ : ∃ α : Fin 3, P a = some α := Option.ne_none_iff_exists'.mp ha_ne
      obtain ⟨β, hPb⟩ : ∃ β : Fin 3, P b = some β := Option.ne_none_iff_exists'.mp hb_ne
      let γ := cyclicNextFin3 α
      let δ := cyclicThirdFin3 α
      let c₀ : ℝ := (Real.sqrt 2)⁻¹
      have hc₀_cs : c₀ ^ 2 + c₀ ^ 2 = 1 := by
        dsimp [c₀]; rw [inv_pow, Real.sq_sqrt two_pos.le]; ring
      have hc₀_neg : c₀ ^ 2 + (-c₀) ^ 2 = 1 := by rw [neg_sq]; exact hc₀_cs
      have hnot_γβ : ¬ ((some γ : Option (Fin 3)) = none ∧ (some β : Option (Fin 3)) = none) :=
        fun h => by cases h.1
      let V_su : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
        ⟨twoQubitPauliRot (some γ) (some β) c₀ c₀, twoQubitPauliRot_mem_specialUnitary hnot_γβ hc₀_cs⟩
      let V_inv_su : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
        ⟨twoQubitPauliRot (some γ) (some β) c₀ (-c₀), twoQubitPauliRot_mem_specialUnitary hnot_γβ hc₀_neg⟩
      let C_V := TwoQubitCircuit.singleOn a b hab V_su
      let C_Vinv := TwoQubitCircuit.singleOn a b hab V_inv_su
      let G_word : Fin N → Option (Fin 3) := fun i =>
        if i = a then some γ else if i = b then some β else none
      let P' : Fin N → Option (Fin 3) := fun i =>
        if i = a then some δ else if i = b then none else P i
      have hCV_eval : (C_V.eval : Register N) =
          (c₀ : ℂ) • (1 : Register N) + (Complex.I * (c₀ : ℂ)) • finitePauliMatrix G_word :=
        singleOn_twoQubitPauliRot_eval a b hab hnot_γβ hc₀_cs
      have hCVinv_eval : (C_Vinv.eval : Register N) =
          (c₀ : ℂ) • (1 : Register N) + (Complex.I * ((-c₀ : ℝ) : ℂ)) • finitePauliMatrix G_word :=
        singleOn_twoQubitPauliRot_eval a b hab hnot_γβ hc₀_neg
      have hG_sq : finitePauliMatrix G_word * finitePauliMatrix G_word = 1 :=
        finitePauliMatrix_sq_eq_one G_word
      have hc₀_sq_c : (c₀ : ℂ) * (c₀ : ℂ) = (1 / 2 : ℂ) := by
        have h1 : c₀ * c₀ = (1 / 2 : ℝ) := by
          dsimp [c₀]; rw [← sq, inv_pow, Real.sq_sqrt two_pos.le]; ring
        rw [← Complex.ofReal_mul, h1]; norm_num
      have hVinv_V : (C_Vinv.eval : Register N) * (C_V.eval : Register N) = 1 := by
        rw [hCVinv_eval, hCV_eval]
        push_cast
        rw [add_mul, mul_add, mul_add]
        simp only [smul_mul_smul_comm, one_mul, mul_one, hG_sq]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (2 * (1 : Register N) i j) * hc₀_sq_c -
          (((c₀ : ℂ) ^ 2) * (1 : Register N) i j) * Complex.I_sq
      have hGP' : finitePauliMatrix G_word * finitePauliMatrix P' =
          Complex.I • finitePauliMatrix P := by
        ext x z
        rw [finitePauliMatrix_mul_apply_eq, Matrix.smul_apply, smul_eq_mul]
        unfold finitePauliMatrix boolPauliOptionEntry
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        have ha_term : (boolPauliOption (G_word a) * boolPauliOption (P' a)) (x a) (z a) =
            Complex.I * boolPauliOption (P a) (x a) (z a) := by
          simp only [G_word, P', if_pos rfl, hPa, boolPauliOption]
          fin_cases α <;> cases (x a) <;> cases (z a) <;>
            simp [γ, δ, cyclicNextFin3, cyclicThirdFin3, finiteQubitPauli, Matrix.mul_apply,
              Complex.I_mul_I]
        have hb_term : (boolPauliOption (G_word b) * boolPauliOption (P' b)) (x b) (z b) =
            boolPauliOption (P b) (x b) (z b) := by
          simp [G_word, P', hab.symm, hPb, boolPauliOption]
        have hrest_eq : (∏ i ∈ (Finset.univ.erase a).erase b,
            (boolPauliOption (G_word i) * boolPauliOption (P' i)) (x i) (z i)) =
            ∏ i ∈ (Finset.univ.erase a).erase b, boolPauliOption (P i) (x i) (z i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [G_word, P', hia, hib, boolPauliOption]
        rw [ha_term, hb_term, hrest_eq]; ring
      have hP'G : finitePauliMatrix P' * finitePauliMatrix G_word =
          (-Complex.I) • finitePauliMatrix P := by
        ext x z
        rw [finitePauliMatrix_mul_apply_eq, Matrix.smul_apply, smul_eq_mul]
        unfold finitePauliMatrix boolPauliOptionEntry
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        have ha_term : (boolPauliOption (P' a) * boolPauliOption (G_word a)) (x a) (z a) =
            (-Complex.I) * boolPauliOption (P a) (x a) (z a) := by
          simp only [G_word, P', if_pos rfl, hPa, boolPauliOption]
          fin_cases α <;> cases (x a) <;> cases (z a) <;>
            simp [γ, δ, cyclicNextFin3, cyclicThirdFin3, finiteQubitPauli, Matrix.mul_apply,
              Complex.I_mul_I]
        have hb_term : (boolPauliOption (P' b) * boolPauliOption (G_word b)) (x b) (z b) =
            boolPauliOption (P b) (x b) (z b) := by
          simp [G_word, P', hab.symm, hPb, boolPauliOption]
        have hrest_eq : (∏ i ∈ (Finset.univ.erase a).erase b,
            (boolPauliOption (P' i) * boolPauliOption (G_word i)) (x i) (z i)) =
            ∏ i ∈ (Finset.univ.erase a).erase b, boolPauliOption (P i) (x i) (z i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [G_word, P', hia, hib, boolPauliOption]
        rw [ha_term, hb_term, hrest_eq]; ring
      have hGP'G : finitePauliMatrix G_word * finitePauliMatrix P' * finitePauliMatrix G_word =
          -finitePauliMatrix P' := by
        have hanti : finitePauliMatrix G_word * finitePauliMatrix P' =
            -(finitePauliMatrix P' * finitePauliMatrix G_word) := by
          rw [hGP', hP'G, neg_smul, neg_neg]
        rw [hanti, Matrix.neg_mul, mul_assoc, hG_sq, mul_one]
      have hconj_P : (C_Vinv.eval : Register N) * finitePauliMatrix P' * (C_V.eval : Register N) =
          finitePauliMatrix P := by
        rw [hCVinv_eval, hCV_eval]
        push_cast
        rw [add_mul, mul_add, add_mul, add_mul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
        rw [hGP'G, hGP', hP'G]
        ext x z
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination
          (2 * finitePauliMatrix P x z) * hc₀_sq_c +
          (((c₀ : ℂ) ^ 2) * (finitePauliMatrix P' x z - 2 * finitePauliMatrix P x z)) * Complex.I_sq
      have hsupp_P' : (Finset.univ.filter fun i : Fin N => P' i ≠ none) = supp.erase b := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, supp]
        by_cases hib : i = b
        · subst hib; simp [P', hab.symm]
        · by_cases hia : i = a
          · subst hia; simp [P', hab, ha_ne]
          · simp [P', hia, hib]
      have hw' : (Finset.univ.filter fun i : Fin N => P' i ≠ none).card = w - 1 := by
        rw [hsupp_P', Finset.card_erase_of_mem hb_mem, hw]
      obtain ⟨z', C', hz'_norm, _, hC'_w, hC'_eq⟩ :=
        ih (w - 1) (by omega) P' hw' hcs
      have hif0 : (if w - 1 = 0 then 0 else if w - 1 = 1 then 1 else 0) = 0 := by
        rw [if_neg (by omega : w - 1 ≠ 0), if_neg (by omega : w - 1 ≠ 1)]
      rw [hif0, add_zero] at hC'_w
      let C_tot : TwoQubitCircuit N := C_Vinv.mul (C'.mul C_V)
      have hgate_tot : C_tot.gateCount ≤ 2 * w - 3 := by
        dsimp only [C_tot]
        rw [TwoQubitCircuit.mul_gateCount, TwoQubitCircuit.mul_gateCount]
        have h1 : C_Vinv.gateCount = 1 := rfl
        have h2 : C_V.gateCount = 1 := rfl
        omega
      refine ⟨z', C_tot, hz'_norm, hgate_tot.trans (by omega), ?_, ?_⟩
      · have hifw : (if w = 0 then 0 else if w = 1 then 1 else 0) = 0 := by
          rw [if_neg (by omega : w ≠ 0), if_neg (by omega : w ≠ 1)]
        rw [hifw, add_zero]; exact hgate_tot
      · dsimp only [C_tot]
        rw [TwoQubitCircuit.mul_eval, TwoQubitCircuit.mul_eval, Submonoid.coe_mul, Submonoid.coe_mul]
        calc (c : ℂ) • (1 : Register N) + (Complex.I * (s_re : ℂ)) • finitePauliMatrix P
            = (C_Vinv.eval : Register N) *
                ((c : ℂ) • (1 : Register N) + (Complex.I * (s_re : ℂ)) • finitePauliMatrix P') *
                (C_V.eval : Register N) := by
              rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hVinv_V,
                Matrix.mul_smul, Matrix.smul_mul, hconj_P]
          _ = (C_Vinv.eval : Register N) * (z' • (C'.eval : Register N)) * (C_V.eval : Register N) := by
              rw [hC'_eq]
          _ = z' • ((C_Vinv.eval : Register N) * ((C'.eval : Register N) * (C_V.eval : Register N))) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

/-- Exact `(2 N - 3)`-gate synthesis of every `N`-qubit Pauli rotation (`N ≥ 2`): for every Pauli
string `P : Fin N → Option (Fin 3)` and every `(c, s_re) ∈ ℝ^2` with `c^2 + s_re^2 = 1`,
`c • 1 + i s_re • finitePauliMatrix P = z • C.eval` with `‖z‖ = 1` and `C.gateCount ≤ 2 * N - 3`. -/
theorem exists_pauliRotation_twoQubitCircuit {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → Option (Fin 3)) {c s_re : ℝ} (hcs : c ^ 2 + s_re ^ 2 = 1) :
    ∃ (z : ℂ) (C : TwoQubitCircuit N),
      ‖z‖ = 1 ∧
      C.gateCount ≤ 2 * N - 3 ∧
      (c : ℂ) • (1 : Register N) + (Complex.I * (s_re : ℂ)) • finitePauliMatrix P =
        z • (C.eval : Register N) := by
  obtain ⟨z, C, hz, hC, _, heq⟩ :=
    exists_pauliRotation_twoQubitCircuit_of_card hN _ P rfl hcs
  exact ⟨z, C, hz, hC, heq⟩

private def symPureTensor {N r : ℕ}
    (u : Fin r → (Config N × Config N → ℂ)) :
    EuclideanSpace ℂ (Fin r → Config N × Config N) :=
  ∑ σ : Equiv.Perm (Fin r),
    WithLp.toLp 2 (fun p : Fin r → Config N × Config N => ∏ a : Fin r, u (σ a) (p a))

private theorem symPureTensor_comp_perm {N r : ℕ}
    (u : Fin r → (Config N × Config N → ℂ)) (τ : Equiv.Perm (Fin r)) :
    symPureTensor (u ∘ τ) = symPureTensor u := by
  unfold symPureTensor
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ : Equiv.Perm (Fin r) =>
      WithLp.toLp 2 (fun p : Fin r → Config N × Config N => ∏ a : Fin r, u (σ a) (p a)))

private theorem symPureTensor_update_add {N r : ℕ} [DecidableEq (Fin r)]
    (u : Fin r → (Config N × Config N → ℂ)) (a₀ : Fin r)
    (v₁ v₂ : Config N × Config N → ℂ) :
    symPureTensor (Function.update u a₀ (v₁ + v₂)) =
      symPureTensor (Function.update u a₀ v₁) + symPureTensor (Function.update u a₀ v₂) := by
  unfold symPureTensor
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ext p
  simp only [WithLp.ofLp_add, Pi.add_apply]
  let b₀ : Fin r := σ.symm a₀
  have hσb₀ : σ b₀ = a₀ := σ.apply_symm_apply a₀
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
  have hrest_eq (v : Config N × Config N → ℂ) :
      (∏ a ∈ Finset.univ.erase b₀, Function.update u a₀ v (σ a) (p a)) =
        ∏ a ∈ Finset.univ.erase b₀, u (σ a) (p a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : σ a ≠ a₀ := fun h => (Finset.ne_of_mem_erase ha) (σ.injective (h.trans hσb₀.symm))
    rw [Function.update_of_ne hne]
  rw [hσb₀, Function.update_self, Function.update_self, Function.update_self,
    hrest_eq (v₁ + v₂), hrest_eq v₁, hrest_eq v₂, Pi.add_apply, add_mul]

private theorem symPureTensor_update_smul {N r : ℕ} [DecidableEq (Fin r)]
    (u : Fin r → (Config N × Config N → ℂ)) (a₀ : Fin r)
    (c : ℂ) (v : Config N × Config N → ℂ) :
    symPureTensor (Function.update u a₀ (c • v)) =
      c • symPureTensor (Function.update u a₀ v) := by
  unfold symPureTensor
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ext p
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  let b₀ : Fin r := σ.symm a₀
  have hσb₀ : σ b₀ = a₀ := σ.apply_symm_apply a₀
  have hrest_eq (w : Config N × Config N → ℂ) :
      (∏ a ∈ Finset.univ.erase b₀, Function.update u a₀ w (σ a) (p a)) =
        ∏ a ∈ Finset.univ.erase b₀, u (σ a) (p a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : σ a ≠ a₀ := fun h => (Finset.ne_of_mem_erase ha) (σ.injective (h.trans hσb₀.symm))
    rw [Function.update_of_ne hne]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
    hσb₀, Function.update_self, Function.update_self,
    hrest_eq (c • v), hrest_eq v, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def orderedMaskProd {N k : ℕ} (Q : Fin k → Register N) (b : Fin k → Bool) : Register N :=
  (List.ofFn fun j : Fin k => if b j then Q j else 1).prod

private theorem orderedMaskProd_all_false {N k : ℕ} (Q : Fin k → Register N) :
    orderedMaskProd Q (fun _ => false) = 1 := by
  unfold orderedMaskProd
  simp only [Bool.false_eq_true, ↓reduceIte]
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ, List.prod_cons, one_mul]; exact ih (Q ∘ Fin.succ)

private theorem orderedMaskProd_single_true {N k : ℕ} (Q : Fin k → Register N) (j₀ : Fin k) :
    orderedMaskProd Q (fun j => decide (j = j₀)) = Q j₀ := by
  induction k with
  | zero => exact Fin.elim0 j₀
  | succ k ih =>
      unfold orderedMaskProd
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ ?_ j₀
      · simp only [decide_true, ↓reduceIte]
        have htail : (fun j : Fin k => if decide (j.succ = 0) then Q j.succ else 1) =
            fun _ => (1 : Register N) := funext fun j => by simp [Fin.succ_ne_zero]
        rw [htail]
        have h1 := orderedMaskProd_all_false (Q ∘ Fin.succ)
        unfold orderedMaskProd at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [h1, mul_one]
      · intro j'
        have h0 : decide ((0 : Fin (k + 1)) = j'.succ) = false :=
          decide_eq_false (Fin.succ_ne_zero j').symm
        simp only [h0, Bool.false_eq_true, ↓reduceIte, one_mul]
        have hsucc : (fun j : Fin k => if decide (j.succ = j'.succ) then Q j.succ else 1) =
            fun j : Fin k => if decide (j = j') then Q j.succ else 1 :=
          funext fun j => by simp [Fin.succ_inj]
        rw [hsucc]
        exact ih (Q ∘ Fin.succ) j'

private theorem prod_one_add_smul_eq_sum_mask {N : ℕ} :
    ∀ (k : ℕ) (Q : Fin k → Register N) (z : Fin k → ℂ),
      (List.ofFn fun j : Fin k => (1 : Register N) + z j • Q j).prod =
        ∑ b : Fin k → Bool,
          (∏ j : Fin k, if b j then z j else 1) • orderedMaskProd Q b := by
  intro k
  induction k with
  | zero =>
      intro Q z
      simp [orderedMaskProd]
  | succ k ih =>
      intro Q z
      rw [List.ofFn_succ, List.prod_cons]
      change (1 + z 0 • Q 0) * (List.ofFn fun j : Fin k => 1 + (z ∘ Fin.succ) j • (Q ∘ Fin.succ) j).prod = _
      rw [ih (Q ∘ Fin.succ) (z ∘ Fin.succ)]
      let e_cons : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun b => (b 0, b ∘ Fin.succ)
          left_inv := fun ⟨b₀, bt⟩ => Prod.ext (by simp) (funext fun j => by simp)
          right_inv := fun b => funext fun j => Fin.cases rfl (fun _ => rfl) j }
      rw [← Equiv.sum_comp e_cons, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [add_comm (1 : Register N), add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun bt _ => ?_
        dsimp only [e_cons, orderedMaskProd]
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp only [Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, ↓reduceIte,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Function.comp_apply]
        congr 1
        exact mul_comm _ _
      · refine Finset.sum_congr rfl fun bt _ => ?_
        dsimp only [e_cons, orderedMaskProd]
        rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
        simp only [Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true,
          ↓reduceIte, one_mul]
        rfl

private theorem extend_inj_to_perm {k r : ℕ} (hk : k ≤ r) {f : Fin k → Fin r}
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin r), ∀ j : Fin k, σ ⟨j.val, j.isLt.trans_le hk⟩ = f j := by
  classical
  let S_dom : Finset (Fin r) := Finset.univ.filter fun a : Fin r => a.val < k
  let S_img : Finset (Fin r) := Finset.univ.image f
  have hcard_dom : S_dom.card = k := by
    let emb_dom : Fin k ↪ Fin r := ⟨fun j => ⟨j.val, j.isLt.trans_le hk⟩,
      fun i j h => Fin.ext (Fin.mk.inj h)⟩
    have heq : S_dom = Finset.univ.map emb_dom := by
      ext a
      simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb_dom,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ha => ⟨⟨a.val, ha⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_img : S_img.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : Fintype.card ↥(S_domᶜ) = Fintype.card ↥(S_imgᶜ) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
      hcard_dom, hcard_img]
  let e_compl : ↥(S_domᶜ) ≃ ↥(S_imgᶜ) := Fintype.equivOfCardEq hcard_compl
  let g : Fin r → Fin r := fun a =>
    if ha : a.val < k then f ⟨a.val, ha⟩
    else (e_compl ⟨a, Finset.mem_compl.mpr (by simp [S_dom, ha])⟩).1
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ heq
    dsimp only [g] at heq
    by_cases h1 : a₁.val < k <;> by_cases h2 : a₂.val < k <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    · exact Fin.ext (Fin.mk.inj (hf heq))
    · exfalso
      have hm : f ⟨a₁.val, h1⟩ ∈ S_img := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [heq] at hm
      exact (Finset.mem_compl.mp (e_compl _).2) hm
    · exfalso
      have hm : f ⟨a₂.val, h2⟩ ∈ S_img := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← heq] at hm
      exact (Finset.mem_compl.mp (e_compl _).2) hm
    · exact Subtype.mk.inj (e_compl.injective (Subtype.ext heq))
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  refine ⟨Equiv.ofBijective g hg_bij, fun j => ?_⟩
  change g ⟨j.val, j.isLt.trans_le hk⟩ = f j
  dsimp only [g]
  rw [dif_pos j.isLt]

private theorem circuitChoiSubspace_mono_gate {N r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    circuitChoiSubspace N r s₁ ≤ circuitChoiSubspace N r s₂ := by
  unfold circuitChoiSubspace replicaTargetSpan
  refine Submodule.span_mono ?_
  rintro _ ⟨C, rfl⟩
  exact ⟨⟨C.val, C.property.trans hs⟩, rfl⟩

private theorem lagrange_linear_coeff_orth (r : ℕ) :
    ∃ c : Fin (r + 1) → ℂ,
      ∀ d : ℕ, d ≤ r →
        (∑ m : Fin (r + 1), c m * ((m.val : ℂ) ^ d)) = if d = 1 then 1 else 0 := by
  classical
  let nodes : Fin (r + 1) → ℝ := fun m => (m.val : ℝ)
  have hinj : Set.InjOn nodes ↑(Finset.univ : Finset (Fin (r + 1))) :=
    fun m₁ _ m₂ _ h => Fin.ext (Nat.cast_injective h)
  let c_re : Fin (r + 1) → ℝ := fun m => (Lagrange.basis Finset.univ nodes m).coeff 1
  refine ⟨fun m => (c_re m : ℂ), fun d hd => ?_⟩
  have hdeg_lt : ((Polynomial.X : Polynomial ℝ) ^ d).degree <
      ((Finset.univ : Finset (Fin (r + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hd
  have hint := Lagrange.eq_interpolate hinj hdeg_lt
  have hinterp_sum : (Lagrange.interpolate Finset.univ nodes
      (fun m => Polynomial.eval (nodes m) ((Polynomial.X : Polynomial ℝ) ^ d))).coeff 1 =
      ∑ m : Fin (r + 1), (nodes m) ^ d * c_re m := by
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_C_mul, c_re]
  have hcoeff2 := congrArg (fun p : Polynomial ℝ => p.coeff 1) hint
  rw [Polynomial.coeff_X_pow, hinterp_sum] at hcoeff2
  have hreal_eq : (∑ m : Fin (r + 1), c_re m * ((m.val : ℝ) ^ d)) = if d = 1 then 1 else 0 := by
    have hcomm : (∑ m : Fin (r + 1), c_re m * ((m.val : ℝ) ^ d)) =
        ∑ m : Fin (r + 1), (nodes m) ^ d * c_re m :=
      Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [hcomm, ← hcoeff2]
    by_cases hd1 : 1 = d
    · subst hd1; simp
    · have hd1' : d ≠ 1 := Ne.symm hd1; simp [hd1, hd1']
  have hcast := congrArg (Complex.ofReal : ℝ → ℂ) hreal_eq
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

private theorem symPureTensor_mem_of_pauli_aux {N r k s : ℕ} (hkr : k ≤ r)
    (hpauli : ∀ P : Fin k → (Fin N → Option (Fin 3)),
      symPureTensor (fun a : Fin r =>
        if ha : a.val < k then matrixNormalizedChoi (finitePauliMatrix (P ⟨a.val, ha⟩))
        else matrixNormalizedChoi (1 : Register N)) ∈ circuitChoiSubspace N r s)
    (A : Fin k → Register N) :
    symPureTensor (fun a : Fin r =>
      if ha : a.val < k then matrixNormalizedChoi (A ⟨a.val, ha⟩)
      else matrixNormalizedChoi (1 : Register N)) ∈ circuitChoiSubspace N r s := by
  classical
  let B_pauli := GaloisForLFunctions.HTGeometry.finitePauliMatrixBasis (Fin N)
  have hexp_slot : ∀ (m : ℕ), m ≤ k →
      ∀ (P_tail : Fin k → (Fin N → Option (Fin 3))),
        symPureTensor (fun a : Fin r =>
          if ha : a.val < k then
            matrixNormalizedChoi
              (if a.val < m then A ⟨a.val, ha⟩ else finitePauliMatrix (P_tail ⟨a.val, ha⟩))
          else matrixNormalizedChoi (1 : Register N)) ∈ circuitChoiSubspace N r s := by
    intro m hm
    induction m with
    | zero =>
        intro P_tail
        simpa only [Nat.not_lt_zero, ↓reduceIte] using hpauli P_tail
    | succ m ihm =>
        intro P_tail
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hmr : m < r := hmk.trans_le hkr
        let a_m : Fin r := ⟨m, hmr⟩
        let u_base : Fin r → (Config N × Config N → ℂ) := fun a =>
          if ha : a.val < k then
            matrixNormalizedChoi
              (if a.val < m then A ⟨a.val, ha⟩ else finitePauliMatrix (P_tail ⟨a.val, ha⟩))
          else matrixNormalizedChoi (1 : Register N)
        have hA_decomp : A ⟨m, hmk⟩ =
            ∑ lbl : (Fin N → Option (Fin 3)),
              (B_pauli.repr (A ⟨m, hmk⟩) lbl) • finitePauliMatrix lbl := by
          conv_lhs => rw [← B_pauli.sum_repr (A ⟨m, hmk⟩)]
          simp only [B_pauli, GaloisForLFunctions.HTGeometry.finitePauliMatrixBasis_apply]
        have hchoi_lin (c : ℂ) (X : Register N) :
            matrixNormalizedChoi (c • X) = c • matrixNormalizedChoi X := by
          funext pq; simp [matrixNormalizedChoi, mul_div_assoc]
        have hchoi_sum {ι : Type} (st : Finset ι) (f : ι → Register N) :
            matrixNormalizedChoi (∑ i ∈ st, f i) = ∑ i ∈ st, matrixNormalizedChoi (f i) := by
          funext pq
          simp [matrixNormalizedChoi, Matrix.sum_apply, Finset.sum_div]
        have hupd_eq : (fun a : Fin r =>
            if ha : a.val < k then
              matrixNormalizedChoi
                (if a.val < m + 1 then A ⟨a.val, ha⟩ else finitePauliMatrix (P_tail ⟨a.val, ha⟩))
            else matrixNormalizedChoi (1 : Register N)) =
            Function.update u_base a_m (matrixNormalizedChoi (A ⟨m, hmk⟩)) := by
          funext a
          by_cases ham : a = a_m
          · subst ham; simp [a_m, hmk, Function.update_self]
          · have hne_val : a.val ≠ m := fun h => ham (Fin.ext h)
            rw [Function.update_of_ne ham]
            dsimp only [u_base]
            split_ifs with ha hlt1 hlt2
            · rfl
            · exfalso; omega
            · exfalso; omega
            · rfl
            · rfl
        rw [hupd_eq, hA_decomp, hchoi_sum]
        have hfin_sum : ∀ (S_lbl : Finset (Fin N → Option (Fin 3))),
            symPureTensor (Function.update u_base a_m
              (∑ lbl ∈ S_lbl,
                matrixNormalizedChoi ((B_pauli.repr (A ⟨m, hmk⟩) lbl) • finitePauliMatrix lbl))) ∈
              circuitChoiSubspace N r s := by
          intro S_lbl
          induction S_lbl using Finset.induction_on with
          | empty =>
              have h0 : symPureTensor (Function.update u_base a_m 0) = 0 := by
                simpa only [zero_smul] using
                  symPureTensor_update_smul u_base a_m 0 (u_base a_m)
              rw [Finset.sum_empty, h0]
              exact (circuitChoiSubspace N r s).zero_mem
          | @insert l₀ s₀ hnot ihs =>
              rw [Finset.sum_insert hnot, symPureTensor_update_add, hchoi_lin,
                symPureTensor_update_smul]
              refine (circuitChoiSubspace N r s).add_mem
                ((circuitChoiSubspace N r s).smul_mem _ ?_) ihs
              let P_next : Fin k → (Fin N → Option (Fin 3)) :=
                Function.update P_tail ⟨m, hmk⟩ l₀
              have hfn_eq : Function.update u_base a_m
                  (matrixNormalizedChoi (finitePauliMatrix l₀)) =
                  fun a : Fin r =>
                    if ha : a.val < k then
                      matrixNormalizedChoi
                        (if a.val < m then A ⟨a.val, ha⟩
                         else finitePauliMatrix (P_next ⟨a.val, ha⟩))
                    else matrixNormalizedChoi (1 : Register N) := by
                funext a
                by_cases ham : a = a_m
                · subst ham
                  simp [a_m, hmk, P_next, Function.update_self]
                · have hne_val : a.val ≠ m := fun h => ham (Fin.ext h)
                  rw [Function.update_of_ne ham]
                  dsimp only [u_base, P_next]
                  split_ifs with ha hlt
                  · rfl
                  · have hne_k : (⟨a.val, ha⟩ : Fin k) ≠ ⟨m, hmk⟩ :=
                      fun h => hne_val (Fin.mk.inj h)
                    rw [Function.update_of_ne hne_k]
                  · rfl
              rw [hfn_eq]
              exact ihm hmk.le P_next
        exact hfin_sum Finset.univ
  have hfinal := hexp_slot k le_rfl (fun _ => fun _ => none)
  convert hfinal using 2
  funext a
  by_cases ha : a.val < k
  · simp [ha]
  · simp [ha]

private theorem symPureTensor_mem_circuitChoiSubspace {N r : ℕ} (hN : 2 ≤ N) :
    ∀ (k : ℕ), k ≤ r →
      ∀ (A : Fin k → Register N),
        symPureTensor (fun a : Fin r =>
          if ha : a.val < k then matrixNormalizedChoi (A ⟨a.val, ha⟩)
          else matrixNormalizedChoi (1 : Register N)) ∈
          circuitChoiSubspace N r (k * (2 * N - 3)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkr A
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.not_lt_zero, ↓reduceDIte, zero_mul]
      let C₀ : {C : TwoQubitCircuit N // C.gateCount ≤ 0} :=
        ⟨TwoQubitCircuit.one N, Nat.zero_le 0⟩
      have hconst : symPureTensor (fun _ : Fin r => matrixNormalizedChoi (1 : Register N)) =
          (r.factorial : ℂ) •
            finitePureTensorPowerEuclidean r (matrixNormalizedChoi (C₀.val.eval : Register N)) := by
        unfold symPureTensor
        dsimp only [C₀]
        rw [TwoQubitCircuit.one_eval, Submonoid.coe_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
        rfl
      rw [hconst]
      refine (circuitChoiSubspace N r 0).smul_mem (r.factorial : ℂ) ?_
      exact Submodule.subset_span (Set.mem_range_self C₀)
    · refine symPureTensor_mem_of_pauli_aux hkr (fun P => ?_) A
      let Q : Fin k → Register N := fun j => finitePauliMatrix (P j)
      have hprod_mem : ∀ x : Fin k → ℝ,
          finitePureTensorPowerEuclidean r
            (matrixNormalizedChoi
              ((List.ofFn fun j : Fin k =>
                (1 : Register N) + (Complex.I * (x j : ℂ)) • Q j).prod)) ∈
            circuitChoiSubspace N r (k * (2 * N - 3)) := by
        intro x
        have hgate_each (j : Fin k) :
            ∃ (w_j : ℂ) (C_j : TwoQubitCircuit N),
              C_j.gateCount ≤ 2 * N - 3 ∧
              (1 : Register N) + (Complex.I * (x j : ℂ)) • Q j = w_j • (C_j.eval : Register N) := by
          let rad := Real.sqrt (1 + (x j) ^ 2)
          have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by positivity)
          let c_j := rad⁻¹
          let s_j := x j * rad⁻¹
          have hcs_j : c_j ^ 2 + s_j ^ 2 = 1 := by
            dsimp [c_j, s_j]
            rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
            field_simp [(by positivity : (1 + x j ^ 2 : ℝ) ≠ 0)]
          obtain ⟨z_j, C_j, _, hC_j, heq_j⟩ := exists_pauliRotation_twoQubitCircuit hN (P j) hcs_j
          refine ⟨(rad : ℂ) * z_j, C_j, hC_j, ?_⟩
          have hmul := congrArg (fun M : Register N => (rad : ℂ) • M) heq_j
          dsimp only [Q]
          rw [smul_add, smul_smul, smul_smul, smul_smul] at hmul
          have hc1 : (rad : ℂ) * (c_j : ℂ) = 1 := by
            dsimp [c_j]; push_cast; field_simp [hrad_pos.ne']
          have hs1 : (rad : ℂ) * (Complex.I * (s_j : ℂ)) = Complex.I * (x j : ℂ) := by
            dsimp [s_j]; push_cast
            have hrr : (rad : ℂ) * ((rad : ℂ)⁻¹) = 1 :=
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hrad_pos.ne')
            linear_combination Complex.I * (x j : ℂ) * hrr
          rwa [hc1, one_smul, hs1] at hmul
        choose w_j C_j hC_j heq_j using hgate_each
        have hlist_prod : ∀ (m : ℕ) (f_w : Fin m → ℂ) (f_C : Fin m → TwoQubitCircuit N),
            (∀ j, (f_C j).gateCount ≤ 2 * N - 3) →
            ∃ (W_tot : ℂ) (C_tot : TwoQubitCircuit N),
              C_tot.gateCount ≤ m * (2 * N - 3) ∧
              (List.ofFn fun j : Fin m => f_w j • ((f_C j).eval : Register N)).prod =
                W_tot • (C_tot.eval : Register N) := by
          intro m
          induction m with
          | zero =>
              intro _ _ _
              exact ⟨1, TwoQubitCircuit.one N, Nat.zero_le _, by simp [TwoQubitCircuit.one_eval]⟩
          | succ m ihm =>
              intro f_w f_C hfC
              obtain ⟨W_t, C_t, hCt_le, hCt_eq⟩ :=
                ihm (f_w ∘ Fin.succ) (f_C ∘ Fin.succ) (fun j => hfC j.succ)
              refine ⟨f_w 0 * W_t, (f_C 0).mul C_t, ?_, ?_⟩
              · rw [TwoQubitCircuit.mul_gateCount]
                have h0 := hfC 0
                have hmul_succ : (m + 1) * (2 * N - 3) = m * (2 * N - 3) + (2 * N - 3) :=
                  Nat.add_one_mul m (2 * N - 3)
                omega
              · rw [List.ofFn_succ, List.prod_cons]
                change f_w 0 • ((f_C 0).eval : Register N) *
                  (List.ofFn fun j : Fin m =>
                    (f_w ∘ Fin.succ) j • (((f_C ∘ Fin.succ) j).eval : Register N)).prod = _
                rw [hCt_eq, smul_mul_smul_comm, TwoQubitCircuit.mul_eval, Submonoid.coe_mul]
        obtain ⟨W_tot, C_tot, hC_tot_le, hC_tot_eq⟩ := hlist_prod k w_j C_j hC_j
        let C_sub : {C : TwoQubitCircuit N // C.gateCount ≤ k * (2 * N - 3)} :=
          ⟨C_tot, hC_tot_le⟩
        have hfn_eq : (fun j : Fin k => (1 : Register N) + (Complex.I * (x j : ℂ)) • Q j) =
            fun j : Fin k => w_j j • ((C_j j).eval : Register N) := funext heq_j
        rw [hfn_eq, hC_tot_eq, pureTensorPower_smul_aux]
        refine (circuitChoiSubspace N r _).smul_mem (W_tot ^ r) ?_
        exact Submodule.subset_span (Set.mem_range_self C_sub)
      obtain ⟨c_lag, hc_lag⟩ := lagrange_linear_coeff_orth r
      let Dom := Fin r → Config N × Config N
      let S_target := circuitChoiSubspace N r (k * (2 * N - 3))
      let V_comb : EuclideanSpace ℂ Dom :=
        ∑ m : Fin k → Fin (r + 1),
          (∏ j : Fin k, c_lag (m j)) •
            finitePureTensorPowerEuclidean r
              (matrixNormalizedChoi
                ((List.ofFn fun j : Fin k =>
                  (1 : Register N) + (Complex.I * ((m j).val : ℂ)) • Q j).prod))
      have hV_mem : V_comb ∈ S_target :=
        S_target.sum_mem fun m _ => S_target.smul_mem _ (hprod_mem (fun j => ((m j).val : ℝ)))
      have hV_expand : V_comb =
          (Complex.I ^ k) •
            ∑ f : Fin k → Fin r,
              WithLp.toLp 2 (fun p : Dom =>
                ∏ a : Fin r,
                  matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))) (p a)) := by
        have hpt_x (m : Fin k → Fin (r + 1)) :
            finitePureTensorPowerEuclidean r
              (matrixNormalizedChoi
                ((List.ofFn fun j : Fin k =>
                  (1 : Register N) + (Complex.I * ((m j).val : ℂ)) • Q j).prod)) =
              ∑ B : Fin r → Fin k → Bool,
                (∏ a : Fin r, ∏ j : Fin k,
                  if B a j then Complex.I * ((m j).val : ℂ) else 1) •
                  WithLp.toLp 2 (fun p : Dom =>
                    ∏ a : Fin r, matrixNormalizedChoi (orderedMaskProd Q (B a)) (p a)) := by
          rw [prod_one_add_smul_eq_sum_mask k Q (fun j => Complex.I * ((m j).val : ℂ))]
          ext p
          simp only [finitePureTensorPowerEuclidean, finitePureTensorPower, WithLp.ofLp_toLp,
            WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hchoi_sum (p₀ : Config N × Config N) :
              matrixNormalizedChoi
                (∑ b : Fin k → Bool,
                  (∏ j : Fin k, if b j then Complex.I * ((m j).val : ℂ) else 1) •
                    orderedMaskProd Q b) p₀ =
              ∑ b : Fin k → Bool,
                (∏ j : Fin k, if b j then Complex.I * ((m j).val : ℂ) else 1) *
                  matrixNormalizedChoi (orderedMaskProd Q b) p₀ := by
            simp only [matrixNormalizedChoi, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Finset.sum_div, mul_div_assoc]
          simp_rw [hchoi_sum]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.prod_mul_distrib]
        dsimp only [V_comb]
        simp_rw [hpt_x, Finset.smul_sum]
        rw [Finset.sum_comm]
        let degB (B : Fin r → Fin k → Bool) (j : Fin k) : ℕ :=
          (Finset.univ.filter fun a : Fin r => B a j = true).card
        have hcoeff_B (B : Fin r → Fin k → Bool) :
            (∑ m : Fin k → Fin (r + 1),
              (∏ j : Fin k, c_lag (m j)) *
                (∏ a : Fin r, ∏ j : Fin k,
                  if B a j then Complex.I * ((m j).val : ℂ) else 1)) =
            if ∀ j : Fin k, degB B j = 1 then Complex.I ^ k else 0 := by
          have hswap_prod (m : Fin k → Fin (r + 1)) :
              (∏ a : Fin r, ∏ j : Fin k,
                if B a j then Complex.I * ((m j).val : ℂ) else 1) =
              ∏ j : Fin k, (Complex.I ^ degB B j * (((m j).val : ℂ) ^ degB B j)) := by
            rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin r => B a j = true)]
            have h1 : (∏ a ∈ Finset.univ.filter (fun a => B a j = true),
                (if B a j then Complex.I * ((m j).val : ℂ) else 1)) =
                (Complex.I * ((m j).val : ℂ)) ^ degB B j := by
              refine (Finset.prod_congr rfl fun a ha => ?_).trans (Finset.prod_const _)
              rw [if_pos (Finset.mem_filter.mp ha).2]
            have h2 : (∏ a ∈ Finset.univ.filter (fun a => ¬ B a j = true),
                (if B a j then Complex.I * ((m j).val : ℂ) else 1)) = 1 :=
              Finset.prod_eq_one fun a ha => if_neg (Finset.mem_filter.mp ha).2
            rw [h1, h2, mul_one, mul_pow]
          simp_rw [hswap_prod, ← Finset.prod_mul_distrib]
          rw [(Fintype.prod_sum fun (j : Fin k) (m_j : Fin (r + 1)) =>
            c_lag m_j * (Complex.I ^ degB B j * ((m_j.val : ℂ) ^ degB B j))).symm]
          have hfactor (j : Fin k) :
              (∑ m_j : Fin (r + 1),
                c_lag m_j * (Complex.I ^ degB B j * ((m_j.val : ℂ) ^ degB B j))) =
              if degB B j = 1 then Complex.I else 0 := by
            have hpull : (∑ m_j : Fin (r + 1),
                c_lag m_j * (Complex.I ^ degB B j * ((m_j.val : ℂ) ^ degB B j))) =
                Complex.I ^ degB B j * ∑ m_j : Fin (r + 1), c_lag m_j * ((m_j.val : ℂ) ^ degB B j) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m_j _ => by ring
            have hd_le : degB B j ≤ r :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
            rw [hpull, hc_lag (degB B j) hd_le]
            by_cases hd1 : degB B j = 1
            · rw [if_pos hd1, if_pos hd1, hd1, pow_one, mul_one]
            · rw [if_neg hd1, if_neg hd1, mul_zero]
          simp_rw [hfactor]
          by_cases hall : ∀ j : Fin k, degB B j = 1
          · rw [if_pos hall]
            have h1 : (∏ j : Fin k, (if degB B j = 1 then Complex.I else 0)) =
                ∏ _j : Fin k, Complex.I :=
              Finset.prod_congr rfl fun j _ => if_pos (hall j)
            rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · rw [if_neg hall]; push Not at hall
            obtain ⟨j₀, hj₀⟩ := hall
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
        have hsum_B (B : Fin r → Fin k → Bool) :
            (∑ m : Fin k → Fin (r + 1),
              (∏ j : Fin k, c_lag (m j)) •
                ((∏ a : Fin r, ∏ j : Fin k,
                  if B a j then Complex.I * ((m j).val : ℂ) else 1) •
                  WithLp.toLp 2 (fun p : Dom =>
                    ∏ a : Fin r, matrixNormalizedChoi (orderedMaskProd Q (B a)) (p a)))) =
            (if ∀ j : Fin k, degB B j = 1 then Complex.I ^ k else 0) •
              WithLp.toLp 2 (fun p : Dom =>
                ∏ a : Fin r, matrixNormalizedChoi (orderedMaskProd Q (B a)) (p a)) := by
          simp_rw [smul_smul, ← Finset.sum_smul, hcoeff_B B]
        simp_rw [hsum_B]
        let B_fn (f : Fin k → Fin r) : Fin r → Fin k → Bool := fun a j => decide (f j = a)
        have hB_fn_deg (f : Fin k → Fin r) (j : Fin k) : degB (B_fn f) j = 1 := by
          dsimp [degB, B_fn]
          have heq_f : (Finset.univ.filter fun a : Fin r => decide (f j = a) = true) = {f j} := by
            ext a; simp [eq_comm]
          rw [heq_f, Finset.card_singleton]
        have hB_fn_inj : Function.Injective B_fn := by
          intro f₁ f₂ heq
          funext j
          have h1 : B_fn f₁ (f₁ j) j = true := by simp [B_fn]
          rw [heq] at h1
          have h2 : f₂ j = f₁ j := by simpa [B_fn] using h1
          exact h2.symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.image B_fn) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun f₁ _ f₂ _ h => hB_fn_inj h)]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [if_pos (hB_fn_deg f)]
        · intro B _ hB_not
          have hnot_deg : ¬ ∀ j : Fin k, degB B j = 1 := by
            intro hall; apply hB_not
            have hex_a (j : Fin k) : ∃ a : Fin r, B a j = true := by
              have hpos_j : 0 < (Finset.univ.filter fun a : Fin r => B a j = true).card := by
                change 0 < degB B j; rw [hall j]; exact zero_lt_one
              obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos_j
              exact ⟨a, (Finset.mem_filter.mp ha).2⟩
            choose f hf using hex_a
            refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
            funext a j
            dsimp [B_fn]
            by_cases hfa : f j = a
            · subst hfa; simp [hf j]
            · simp only [decide_eq_false hfa]
              by_contra htrue
              have hle1 : ({f j, a} : Finset (Fin r)) ⊆
                  Finset.univ.filter (fun b => B b j = true) := by
                intro b hb
                rcases Finset.mem_insert.mp hb with rfl | hb'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf j⟩
                · rw [Finset.mem_singleton.mp hb']
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false (Ne.symm htrue)⟩
              have hc2 : 2 ≤ degB B j := by
                have hc_pair : ({f j, a} : Finset (Fin r)).card = 2 := Finset.card_pair hfa
                exact hc_pair ▸ Finset.card_le_card hle1
              have hj1 := hall j
              omega
          rw [if_neg hnot_deg, zero_smul]
      have hIk_ne : (Complex.I ^ k : ℂ) ≠ 0 := pow_ne_zero k Complex.I_ne_zero
      have hsum_f_mem :
          (∑ f : Fin k → Fin r,
            WithLp.toLp 2 (fun p : Dom =>
              ∏ a : Fin r,
                matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))) (p a))) ∈
          S_target := by
        have h1 := S_target.smul_mem ((Complex.I ^ k)⁻¹) hV_mem
        rwa [hV_expand, smul_smul, inv_mul_cancel₀ hIk_ne, one_smul] at h1
      have hsym_sum_mem :
          (∑ f : Fin k → Fin r,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) ∈
          S_target := by
        have hsym_eq :
            (∑ f : Fin k → Fin r,
              symPureTensor (fun a : Fin r =>
                matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) =
            (r.factorial : ℂ) •
              ∑ f : Fin k → Fin r,
                WithLp.toLp 2 (fun p : Dom =>
                  ∏ a : Fin r,
                    matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))) (p a)) := by
          unfold symPureTensor
          rw [Finset.sum_comm]
          dsimp only
          have hper_σ (σ : Equiv.Perm (Fin r)) :
              (∑ f : Fin k → Fin r,
                WithLp.toLp 2 (fun p : Dom =>
                  ∏ a : Fin r,
                    matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = σ a))) (p a))) =
              ∑ f : Fin k → Fin r,
                WithLp.toLp 2 (fun p : Dom =>
                  ∏ a : Fin r,
                    matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))) (p a)) := by
            let eqv_f : (Fin k → Fin r) ≃ (Fin k → Fin r) :=
              { toFun := fun f => σ ∘ f
                invFun := fun f => σ.symm ∘ f
                left_inv := fun f => funext fun j => σ.symm_apply_apply (f j)
                right_inv := fun f => funext fun j => σ.apply_symm_apply (f j) }
            rw [← Equiv.sum_comp eqv_f]
            refine Finset.sum_congr rfl fun f _ => ?_
            have hmask (a : Fin r) :
                (fun j : Fin k => decide ((eqv_f f) j = σ a)) =
                  (fun j : Fin k => decide (f j = a)) := by
              funext j
              change decide (σ (f j) = σ a) = decide (f j = a)
              exact decide_eq_decide.mpr σ.injective.eq_iff
            congr 1
            funext p
            exact Finset.prod_congr rfl fun a _ => by rw [hmask a]
          rw [Finset.sum_congr rfl fun σ _ => hper_σ σ]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℂ]
        rw [hsym_eq]
        exact S_target.smul_mem _ hsum_f_mem
      -- Split ∑_f into injective f and non-injective f
      let S_inj : Finset (Fin k → Fin r) := Finset.univ.filter Function.Injective
      let S_noninj : Finset (Fin k → Fin r) := Finset.univ.filter (fun f => ¬ Function.Injective f)
      have hsplit_sum :
          (∑ f : Fin k → Fin r,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) =
          (∑ f ∈ S_inj,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) +
          (∑ f ∈ S_noninj,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective _).symm
      have hnoninj_mem :
          (∑ f ∈ S_noninj,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) ∈
          S_target := by
        refine S_target.sum_mem fun f hf => ?_
        have hnot_inj : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
        let img := Finset.univ.image f
        let m := img.card
        have hm_lt : m < k := by
          have hex : ∃ i j : Fin k, f i = f j ∧ i ≠ j := by
            by_contra hall; push Not at hall
            exact hnot_inj hall
          obtain ⟨i₀, j₀, hij_eq, hij_ne⟩ := hex
          have himg_eq : img = (Finset.univ.erase i₀).image f := by
            ext y
            simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            constructor
            · rintro ⟨x, rfl⟩
              by_cases hx : x = i₀
              · subst hx; exact ⟨j₀, hij_ne.symm, hij_eq.symm⟩
              · exact ⟨x, hx, rfl⟩
            · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
          dsimp only [m]
          rw [himg_eq]
          calc ((Finset.univ.erase i₀).image f).card
              ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
            _ < (Finset.univ : Finset (Fin k)).card :=
                Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)
            _ = k := by rw [Finset.card_univ, Fintype.card_fin]
        have hcard_img : Fintype.card ↥img = m := Fintype.card_coe img
        let e_img : Fin m ≃ ↥img := (finCongr hcard_img).symm.trans (Fintype.equivFin ↥img).symm
        let g_emb : Fin m → Fin r := fun idx => (e_img idx).1
        have hg_inj : Function.Injective g_emb :=
          fun i j h => e_img.injective (Subtype.ext h)
        obtain ⟨σ, hσ⟩ := extend_inj_to_perm (hm_lt.le.trans hkr) hg_inj
        let A_sub : Fin m → Register N := fun idx =>
          orderedMaskProd Q (fun j => decide (f j = g_emb idx))
        have hcomp_eq :
            (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = σ a)))) =
            (fun a : Fin r =>
              if ha : a.val < m then matrixNormalizedChoi (A_sub ⟨a.val, ha⟩)
              else matrixNormalizedChoi (1 : Register N)) := by
          funext a
          by_cases ha : a.val < m
          · rw [dif_pos ha, hσ ⟨a.val, ha⟩]
          · rw [dif_neg ha]
            have hnot_in : σ a ∉ img := by
              intro hin
              let idx : Fin m := e_img.symm ⟨σ a, hin⟩
              have h1 : σ ⟨idx.val, idx.isLt.trans_le (hm_lt.le.trans hkr)⟩ = σ a := by
                rw [hσ idx]
                dsimp [g_emb, idx]
                rw [e_img.apply_symm_apply]
              have heq_a := σ.injective h1
              exact ha (heq_a ▸ idx.isLt)
            have hmask_false : (fun j : Fin k => decide (f j = σ a)) = fun _ => false := by
              funext j
              exact decide_eq_false (fun h => hnot_in (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)))
            rw [hmask_false, orderedMaskProd_all_false]
        have hperm := symPureTensor_comp_perm
          (fun a : Fin r => matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a)))) σ
        rw [← hperm]
        change symPureTensor (fun a : Fin r =>
          matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = σ a)))) ∈ S_target
        rw [hcomp_eq]
        exact circuitChoiSubspace_mono_gate
          (Nat.mul_le_mul_right (2 * N - 3) hm_lt.le)
          (ih m hm_lt (hm_lt.le.trans hkr) A_sub)
      let target_vec := symPureTensor (fun a : Fin r =>
        if ha : a.val < k then matrixNormalizedChoi (Q ⟨a.val, ha⟩)
        else matrixNormalizedChoi (1 : Register N))
      have hinj_each : ∀ f ∈ S_inj,
          symPureTensor (fun a : Fin r =>
            matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a)))) =
          target_vec := by
        intro f hf
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        obtain ⟨σ, hσ⟩ := extend_inj_to_perm hkr hfinj
        have hperm := symPureTensor_comp_perm
          (fun a : Fin r => matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a)))) σ
        rw [← hperm]
        congr 1; funext a
        by_cases ha : a.val < k
        · rw [dif_pos ha, Function.comp_apply, hσ ⟨a.val, ha⟩]
          have hmask : (fun j : Fin k => decide (f j = f ⟨a.val, ha⟩)) =
              fun j : Fin k => decide (j = ⟨a.val, ha⟩) :=
            funext fun j => by simp [hfinj.eq_iff]
          rw [hmask, orderedMaskProd_single_true]
        · rw [dif_neg ha, Function.comp_apply]
          have hnot_in : ∀ j : Fin k, f j ≠ σ a := by
            intro j h
            have h1 : σ ⟨j.val, j.isLt.trans_le hkr⟩ = σ a := (hσ j).trans h
            exact ha (σ.injective h1 ▸ j.isLt)
          have hmask : (fun j : Fin k => decide (f j = σ a)) = fun _ => false :=
            funext fun j => decide_eq_false (hnot_in j)
          rw [hmask, orderedMaskProd_all_false]
      have hinj_sum :
          (∑ f ∈ S_inj,
            symPureTensor (fun a : Fin r =>
              matrixNormalizedChoi (orderedMaskProd Q (fun j => decide (f j = a))))) =
          (S_inj.card : ℂ) • target_vec := by
        rw [Finset.sum_congr rfl hinj_each, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
      have hcard_inj_pos : 0 < S_inj.card := by
        let f₀ : Fin k → Fin r := fun j => ⟨j.val, j.isLt.trans_le hkr⟩
        have hf₀ : Function.Injective f₀ := fun i j h => Fin.ext (Fin.mk.inj h)
        exact Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ f₀, hf₀⟩⟩
      have hinj_mem : (S_inj.card : ℂ) • target_vec ∈ S_target := by
        rw [hsplit_sum, hinj_sum] at hsym_sum_mem
        simpa only [add_sub_cancel_right] using S_target.sub_mem hsym_sum_mem hnoninj_mem
      have hne0 : (S_inj.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_inj_pos.ne'
      have hdiv := S_target.smul_mem ((S_inj.card : ℂ)⁻¹) hinj_mem
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hdiv

/-- Exact symmetric-Pauli Choi spanning theorem (`N ≥ 2`): whenever `r * (2 * N - 3) ≤ s`,
**every** matrix `M : Register N` satisfies `Φ_M^⊗r ∈ circuitChoiSubspace N r s`. -/
theorem pureTensorPower_mem_circuitChoiSubspace_of_le {N r s : ℕ} (hN : 2 ≤ N)
    (hrs : r * (2 * N - 3) ≤ s) (M : Register N) :
    finitePureTensorPowerEuclidean r (matrixNormalizedChoi M) ∈ circuitChoiSubspace N r s := by
  have hmem := symPureTensor_mem_circuitChoiSubspace (r := r) hN r le_rfl (fun _ => M)
  have hconst : symPureTensor (fun a : Fin r =>
      if ha : a.val < r then matrixNormalizedChoi M else matrixNormalizedChoi (1 : Register N)) =
      (r.factorial : ℂ) • finitePureTensorPowerEuclidean r (matrixNormalizedChoi M) := by
    have hfn : (fun a : Fin r =>
        if ha : a.val < r then matrixNormalizedChoi M else matrixNormalizedChoi (1 : Register N)) =
        fun _ : Fin r => matrixNormalizedChoi M :=
      funext fun a => dif_pos a.isLt
    rw [hfn]
    unfold symPureTensor
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  rw [hconst] at hmem
  have hfac_ne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos r).ne'
  have h1 := (circuitChoiSubspace N r (r * (2 * N - 3))).smul_mem ((r.factorial : ℂ)⁻¹) hmem
  rw [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul] at h1
  exact circuitChoiSubspace_mono_gate hrs h1

/-- Complete extinction of both `choiProjectorDist` and single homogeneous Choi annihilators below
the `r * (2 * N - 3) ≤ s` threshold (`N ≥ 2`). -/
theorem choiProjectorDist_eq_zero_of_mul_le {N r s : ℕ} (hN : 2 ≤ N)
    (hrs : r * (2 * N - 3) ≤ s) (M : Register N) :
    choiProjectorDist N r s M = 0 ∧
    ∀ W : EuclideanSpace ℂ (Fin r → Config N × Config N),
      (∀ (C : TwoQubitCircuit N), C.gateCount ≤ s → ∀ z : ℂ,
        evalHomogeneousChoiPoly W (z • (C.eval : Register N)) = 0) →
      evalHomogeneousChoiPoly W M = 0 := by
  have hmem := pureTensorPower_mem_circuitChoiSubspace_of_le hN hrs M
  refine ⟨?_, ?_⟩
  · dsimp only [choiProjectorDist]
    have hproj : ((circuitChoiSubspace N r s).orthogonalProjectionOnto
        (finitePureTensorPowerEuclidean r (matrixNormalizedChoi M)) :
        EuclideanSpace ℂ (Fin r → Config N × Config N)) =
        finitePureTensorPowerEuclidean r (matrixNormalizedChoi M) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hproj, sub_self, norm_zero]
  · intro W hvan
    unfold evalHomogeneousChoiPoly
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hmem
    rintro _ ⟨C, rfl⟩
    simpa only [evalHomogeneousChoiPoly, one_smul] using hvan C.val C.property 1

/-- Sharp logarithmic degree phase transition at `s = choose(2N, 2) + 1 = N * (2 * N - 1) + 1`
(`N ≥ 64`):
1. For **every** degree `r ≤ N + 1` (in particular `r = 2, 4`) and **every** `M : Register N`,
   `choiProjectorDist N r s M = 0` and every `s`-gate degree-`r` Choi annihilator vanishes identically.
2. At `r = 192 * N * Nat.log 2 N`, for every `H : selfAdjoint (Register N)` with `r`-replica gap
   `Γ > 0`, `choiProjectorDist N r s (exp(-i t H))` exceeds `√(1 - (199 / 200)^(2 r))` on `[0, 52 / Γ]`
   and forces `(1 - 2^-(125 N^2 - 1)) * T` occupation above `1 / 10` on every window `T ≥ 52 / Γ`. -/
theorem choiProjectorDist_past_matchgate_phase_transition {N : ℕ} (hN : 64 ≤ N) :
    let s := N * (2 * N - 1) + 1
    (∀ r ≤ N + 1, ∀ M : Register N,
      choiProjectorDist N r s M = 0 ∧
      ∀ W : EuclideanSpace ℂ (Fin r → Config N × Config N),
        (∀ (C : TwoQubitCircuit N), C.gateCount ≤ s → ∀ z : ℂ,
          evalHomogeneousChoiPoly W (z • (C.eval : Register N)) = 0) →
        evalHomogeneousChoiPoly W M = 0) ∧
    (let r := 192 * N * Nat.log 2 N
     ∀ (H : selfAdjoint (Register N)) {Γ : ℝ}, 0 < Γ →
       HasCollectiveEnergyGap H.2.isHermitian.eigenvalues r Γ →
       tenthPlateauOnset H s ≤ 52 / Γ ∧
       ∀ a T : ℝ, 52 / Γ ≤ T →
         (1 - ((2 : ℝ) ^ (125 * N ^ 2 - 1))⁻¹) * T ≤
           (volume {t ∈ Icc a (a + T) | 1 / 10 < orbitCircuitDistance H s t}).toReal) := by
  intro s
  refine ⟨fun r hr M => ?_, fun H Γ hΓ hgap => ?_⟩
  · have hrs : r * (2 * N - 3) ≤ s := by
      calc r * (2 * N - 3) ≤ (N + 1) * (2 * N - 3) := Nat.mul_le_mul_right _ hr
        _ ≤ N * (2 * N - 1) + 1 := by
            obtain ⟨d, rfl⟩ : ∃ d, N = d + 64 := ⟨N - 64, by omega⟩
            have h1 : (d + 64 + 1) * (2 * (d + 64) - 3) = 2 * d ^ 2 + 255 * d + 8125 := by
              change (d + 65) * (2 * d + 125) = _; ring
            have h2 : (d + 64) * (2 * (d + 64) - 1) + 1 = 2 * d ^ 2 + 255 * d + 8129 := by
              change (d + 64) * (2 * d + 127) + 1 = _; ring
            omega
    exact choiProjectorDist_eq_zero_of_mul_le (by omega) hrs M
  · obtain ⟨_, honset, hocc⟩ := projectorNorm_past_matchgate_onset_and_occupation hN H hΓ hgap
    exact ⟨honset, hocc⟩

end SymmetricPauliChoiSpanning

/-! ## Section 3: Degree-`(2, 2)` bipartite Rényi-`2` Choi purity barriers and multi-cut saturation -/

section BipartiteChoiPurity

/-- Degree-`(2, 2)` bipartite Rényi-`2` Choi purity `Tr((ℳ_S(M) ℳ_S(M)*)^2)` across `(S, Sᶜ)`. -/
def bipartiteChoiPurity {N : ℕ} (S : Finset (Fin N)) (M : Register N) : ℝ :=
  ∑ p₁ : CutPair S, ∑ p₂ : CutPair S,
    ‖∑ q : CutPair (Sᶜ : Finset (Fin N)),
      star (normalizedBipartiteChoi S M p₁ q) * normalizedBipartiteChoi S M p₂ q‖ ^ 2

private theorem sum_norm_sq_star_mul_comm {α β : Type*} [Fintype α] [Fintype β]
    (A : α → β → ℂ) :
    (∑ q₁ : β, ∑ q₂ : β, ‖∑ p : α, star (A p q₁) * A p q₂‖ ^ 2) =
    ∑ p₁ : α, ∑ p₂ : α, ‖∑ q : β, star (A p₁ q) * A p₂ q‖ ^ 2 := by
  have hsq_c (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  have hexpand_β :
      ((∑ q₁ : β, ∑ q₂ : β, ‖∑ p : α, star (A p q₁) * A p q₂‖ ^ 2 : ℝ) : ℂ) =
      ∑ q₁ : β, ∑ q₂ : β, ∑ p₁ : α, ∑ p₂ : α,
        A p₁ q₁ * star (A p₁ q₂) * (star (A p₂ q₁) * A p₂ q₂) := by
    simp only [Complex.ofReal_sum, hsq_c, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ => by ring
  have hexpand_α :
      ((∑ p₁ : α, ∑ p₂ : α, ‖∑ q : β, star (A p₁ q) * A p₂ q‖ ^ 2 : ℝ) : ℂ) =
      ∑ p₁ : α, ∑ p₂ : α, ∑ q₁ : β, ∑ q₂ : β,
        A p₁ q₁ * star (A p₁ q₂) * (star (A p₂ q₁) * A p₂ q₂) := by
    simp only [Complex.ofReal_sum, hsq_c, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q₂ _ => by ring
  apply Complex.ofReal_injective
  rw [hexpand_β, hexpand_α]
  have hstep1 :
      (∑ q₁ : β, ∑ q₂ : β, ∑ p₁ : α, ∑ p₂ : α,
        A p₁ q₁ * star (A p₁ q₂) * (star (A p₂ q₁) * A p₂ q₂)) =
      ∑ q₁ : β, ∑ p₁ : α, ∑ p₂ : α, ∑ q₂ : β,
        A p₁ q₁ * star (A p₁ q₂) * (star (A p₂ q₁) * A p₂ q₂) := by
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
  rw [hstep1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm

private def cutPairComplComplEquiv {N : ℕ} (S : Finset (Fin N)) :
    CutPair ((Sᶜ : Finset (Fin N))ᶜ) ≃ CutPair S where
  toFun p :=
    (fun i => p.1 ⟨i.1, Finset.mem_compl.mpr (mt Finset.mem_compl.mp (not_not.mpr i.2))⟩,
     fun i => p.2 ⟨i.1, Finset.mem_compl.mpr (mt Finset.mem_compl.mp (not_not.mpr i.2))⟩)
  invFun p :=
    (fun i => p.1 ⟨i.1, Classical.not_not.mp (mt Finset.mem_compl.mpr (Finset.mem_compl.mp i.2))⟩,
     fun i => p.2 ⟨i.1, Classical.not_not.mp (mt Finset.mem_compl.mpr (Finset.mem_compl.mp i.2))⟩)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private theorem normalizedBipartiteChoi_compl_eq {N : ℕ} (S : Finset (Fin N)) (M : Register N)
    (q : CutPair (Sᶜ : Finset (Fin N))) (p : CutPair ((Sᶜ : Finset (Fin N))ᶜ)) :
    normalizedBipartiteChoi Sᶜ M q p =
      normalizedBipartiteChoi S M (cutPairComplComplEquiv S p) q := by
  unfold normalizedBipartiteChoi
  congr 1
  congr 1
  · funext i
    by_cases hi : i ∈ S
    · have hni : i ∉ (Sᶜ : Finset (Fin N)) := by simpa only [Finset.mem_compl, not_not] using hi
      rw [mergeSplitConfig, dif_neg hni, mergeSplitConfig, dif_pos hi]
      rfl
    · have hci : i ∈ (Sᶜ : Finset (Fin N)) := Finset.mem_compl.mpr hi
      rw [mergeSplitConfig, dif_pos hci, mergeSplitConfig, dif_neg hi]
  · funext i
    by_cases hi : i ∈ S
    · have hni : i ∉ (Sᶜ : Finset (Fin N)) := by simpa only [Finset.mem_compl, not_not] using hi
      rw [mergeSplitConfig, dif_neg hni, mergeSplitConfig, dif_pos hi]
      rfl
    · have hci : i ∈ (Sᶜ : Finset (Fin N)) := Finset.mem_compl.mpr hi
      rw [mergeSplitConfig, dif_pos hci, mergeSplitConfig, dif_neg hi]

/-- Complement symmetry `bipartiteChoiPurity Sᶜ M = bipartiteChoiPurity S M`. -/
theorem bipartiteChoiPurity_compl_eq {N : ℕ} (S : Finset (Fin N)) (M : Register N) :
    bipartiteChoiPurity Sᶜ M = bipartiteChoiPurity S M := by
  have hinner_eq (q₁ q₂ : CutPair (Sᶜ : Finset (Fin N))) :
      (∑ p : CutPair ((Sᶜ : Finset (Fin N))ᶜ),
        star (normalizedBipartiteChoi Sᶜ M q₁ p) * normalizedBipartiteChoi Sᶜ M q₂ p) =
      ∑ p : CutPair S,
        star (normalizedBipartiteChoi S M p q₁) * normalizedBipartiteChoi S M p q₂ := by
    have h1 :
        (∑ p : CutPair ((Sᶜ : Finset (Fin N))ᶜ),
          star (normalizedBipartiteChoi Sᶜ M q₁ p) * normalizedBipartiteChoi Sᶜ M q₂ p) =
        ∑ p : CutPair ((Sᶜ : Finset (Fin N))ᶜ),
          star (normalizedBipartiteChoi S M (cutPairComplComplEquiv S p) q₁) *
            normalizedBipartiteChoi S M (cutPairComplComplEquiv S p) q₂ :=
      Finset.sum_congr rfl fun p _ => by
        rw [normalizedBipartiteChoi_compl_eq S M q₁ p, normalizedBipartiteChoi_compl_eq S M q₂ p]
    exact h1.trans (Equiv.sum_comp (cutPairComplComplEquiv S)
      (fun x : CutPair S =>
        star (normalizedBipartiteChoi S M x q₁) * normalizedBipartiteChoi S M x q₂))
  unfold bipartiteChoiPurity
  have houter :
      (∑ q₁ : CutPair (Sᶜ : Finset (Fin N)),
        ∑ q₂ : CutPair (Sᶜ : Finset (Fin N)),
          ‖∑ p : CutPair ((Sᶜ : Finset (Fin N))ᶜ),
            star (normalizedBipartiteChoi Sᶜ M q₁ p) * normalizedBipartiteChoi Sᶜ M q₂ p‖ ^ 2) =
      ∑ q₁ : CutPair (Sᶜ : Finset (Fin N)),
        ∑ q₂ : CutPair (Sᶜ : Finset (Fin N)),
          ‖∑ p : CutPair S,
            star (normalizedBipartiteChoi S M p q₁) * normalizedBipartiteChoi S M p q₂‖ ^ 2 :=
    Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hinner_eq q₁ q₂]
  exact houter.trans (sum_norm_sq_star_mul_comm (normalizedBipartiteChoi S M))

private theorem bipartiteChoi_frob_eq_aux {N : ℕ} (S : Finset (Fin N)) (M : Register N) :
    (∑ p : CutPair S, ∑ q : CutPair (Sᶜ : Finset (Fin N)), ‖normalizedBipartiteChoi S M p q‖ ^ 2) =
      ((2 : ℝ) ^ N)⁻¹ * ∑ x : Config N, ∑ y : Config N, ‖M x y‖ ^ 2 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hnorm_c : ‖(((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hpow_pos.le]
  have hterm (p : CutPair S) (q : CutPair (Sᶜ : Finset (Fin N))) :
      ‖normalizedBipartiteChoi S M p q‖ ^ 2 =
        ((2 : ℝ) ^ N)⁻¹ * ‖M (mergeSplitConfig S p.1 q.1) (mergeSplitConfig S p.2 q.2)‖ ^ 2 := by
    unfold normalizedBipartiteChoi
    rw [norm_mul, mul_pow, hnorm_c]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  let pairEqv : (CutPair S × CutPair (Sᶜ : Finset (Fin N))) ≃ (Config N × Config N) :=
    { toFun := fun pq => (mergeSplitConfig S pq.1.1 pq.2.1, mergeSplitConfig S pq.1.2 pq.2.2)
      invFun := fun xy =>
        (((fun i => xy.1 i.1), (fun i => xy.2 i.1)),
         ((fun i => xy.1 i.1), (fun i => xy.2 i.1)))
      left_inv := fun ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [mergeSplitConfig, hi]
        · apply Prod.ext <;> funext ⟨i, hi⟩ <;> simp [mergeSplitConfig, Finset.mem_compl.mp hi]
      right_inv := fun ⟨x, y⟩ => by
        ext i <;> dsimp [mergeSplitConfig] <;> split_ifs <;> rfl }
  rw [← Fintype.sum_prod_type (f := fun pq : CutPair S × CutPair (Sᶜ : Finset (Fin N)) =>
      ‖M (mergeSplitConfig S pq.1.1 pq.2.1) (mergeSplitConfig S pq.1.2 pq.2.2)‖ ^ 2),
    ← Fintype.sum_prod_type (f := fun xy : Config N × Config N => ‖M xy.1 xy.2‖ ^ 2)]
  exact Equiv.sum_comp pairEqv fun xy => ‖M xy.1 xy.2‖ ^ 2

private theorem bipartiteChoiPurity_ge_of_hasBipartiteOperatorRank {N R : ℕ} (hR : 1 ≤ R)
    (S : Finset (Fin N)) (U : UGroup N) {B_op : Register N}
    (hrank : HasBipartiteOperatorRank S R B_op)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (herr : ‖U.val - B_op‖ ≤ e) :
    (1 - e ^ 2) ^ 2 / (R : ℝ) ≤ bipartiteChoiPurity S U.val := by
  classical
  obtain ⟨X, Y, hX, hY, rfl⟩ := hrank
  let A := normalizedBipartiteChoi S U.val
  let B := normalizedBipartiteChoi S (∑ k : Fin R, X k * Y k)
  let cN : ℂ := ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹
  have hmul_supp (k : Fin R) (p : CutPair S) (q : CutPair (Sᶜ : Finset (Fin N))) :
      (X k * Y k) (mergeSplitConfig S p.1 q.1) (mergeSplitConfig S p.2 q.2) =
        X k (mergeSplitConfig S p.1 (fun _ => false)) (mergeSplitConfig S p.2 (fun _ => false)) *
          Y k (mergeSplitConfig S (fun _ => false) q.1) (mergeSplitConfig S (fun _ => false) q.2) := by
    rw [Matrix.mul_apply]
    let z₀ : Config N := mergeSplitConfig S p.2 q.1
    rw [Finset.sum_eq_single z₀]
    · congr 1
      · exact (hX k).2 _ _ _ _
          (fun i hi => by simp [mergeSplitConfig, hi])
          (fun i hi => by simp [z₀, mergeSplitConfig, hi])
          (fun i hi => by simp [z₀, mergeSplitConfig, hi])
          (fun i hi => by simp [mergeSplitConfig, hi])
      · exact (hY k).2 _ _ _ _
          (fun i hi => by have hni := Finset.mem_compl.mp hi; simp [z₀, mergeSplitConfig, hni])
          (fun i hi => by have hni := Finset.mem_compl.mp hi; simp [mergeSplitConfig, hni])
          (fun i hi => by
            have hiS : i ∈ S := Classical.not_not.mp (mt Finset.mem_compl.mpr hi)
            simp [z₀, mergeSplitConfig, hiS])
          (fun i hi => by
            have hiS : i ∈ S := Classical.not_not.mp (mt Finset.mem_compl.mpr hi)
            simp [mergeSplitConfig, hiS])
    · intro z _ hzne
      by_cases hXz : ∀ i ∉ S, (mergeSplitConfig S p.1 q.1) i = z i
      · have hYz : ∃ i ∉ (Sᶜ : Finset (Fin N)), z i ≠ (mergeSplitConfig S p.2 q.2) i := by
          by_contra hall; push Not at hall; apply hzne; funext i
          by_cases hiS : i ∈ S
          · simpa [z₀, mergeSplitConfig, hiS] using hall i (by simpa using hiS)
          · simpa [z₀, mergeSplitConfig, hiS] using (hXz i hiS).symm
        rw [(hY k).1 z _ hYz, mul_zero]
      · push Not at hXz; rw [(hX k).1 _ z hXz, zero_mul]
    · intro h; exact (h (Finset.mem_univ z₀)).elim
  let w_k (k : Fin R) : EuclideanSpace ℂ (CutPair S) :=
    WithLp.toLp 2 (fun p : CutPair S =>
      cN * X k (mergeSplitConfig S p.1 (fun _ => false)) (mergeSplitConfig S p.2 (fun _ => false)))
  let V_sub : Submodule ℂ (EuclideanSpace ℂ (CutPair S)) := Submodule.span ℂ (Set.range w_k)
  have hdim_V : Module.finrank ℂ V_sub ≤ R := by
    refine (finrank_span_le_card (Set.range w_k)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  let colA (q : CutPair (Sᶜ : Finset (Fin N))) : EuclideanSpace ℂ (CutPair S) :=
    WithLp.toLp 2 (fun p => A p q)
  let colB (q : CutPair (Sᶜ : Finset (Fin N))) : EuclideanSpace ℂ (CutPair S) :=
    WithLp.toLp 2 (fun p => B p q)
  have hcolB_mem (q : CutPair (Sᶜ : Finset (Fin N))) : colB q ∈ V_sub := by
    have heq : colB q = ∑ k : Fin R,
        (Y k (mergeSplitConfig S (fun _ => false) q.1)
          (mergeSplitConfig S (fun _ => false) q.2)) • w_k k := by
      ext p
      simp only [colB, B, normalizedBipartiteChoi, Matrix.sum_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, w_k, cN]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmul_supp k p q]
      ring
    rw [heq]
    exact V_sub.sum_mem fun k _ => V_sub.smul_mem _ (Submodule.subset_span (Set.mem_range_self k))
  have hA_frob : (∑ q : CutPair (Sᶜ : Finset (Fin N)), ‖colA q‖ ^ 2) = 1 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    change (∑ p, ∑ q, ‖normalizedBipartiteChoi S U.val p q‖ ^ 2) = 1
    rw [bipartiteChoi_frob_eq_aux S U.val]
    have hcol_U (x : Config N) : (∑ y : Config N, ‖U.val x y‖ ^ 2) = 1 := by
      have h1 := congrFun (congrFun (Unitary.mem_iff.mp U.2).2 x) x
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have h2 : ((∑ y : Config N, ‖U.val x y‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h1, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact_mod_cast h2
    simp_rw [hcol_U, Finset.sum_const, Finset.card_univ]
    have hc : (Fintype.card (Config N) : ℝ) = (2 : ℝ) ^ N := by simp [Config]
    rw [nsmul_eq_mul, mul_one, hc, inv_mul_cancel₀ (by positivity)]
  have hdiff_frob : (∑ q : CutPair (Sᶜ : Finset (Fin N)), ‖colA q - colB q‖ ^ 2) ≤ e ^ 2 := by
    have hsub_col (q : CutPair (Sᶜ : Finset (Fin N))) :
        ‖colA q - colB q‖ ^ 2 = ∑ p : CutPair S,
          ‖normalizedBipartiteChoi S (U.val - ∑ k : Fin R, X k * Y k) p q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [colA, colB, A, B, normalizedBipartiteChoi]
      rw [WithLp.ofLp_sub, Pi.sub_apply, ← mul_sub]
      rfl
    simp_rw [hsub_col]
    rw [Finset.sum_comm, bipartiteChoi_frob_eq_aux]
    let D_mat := U.val - ∑ k : Fin R, X k * Y k
    have hD_frob : (∑ x : Config N, ∑ y : Config N, ‖D_mat x y‖ ^ 2) ≤
        ((2 : ℝ) ^ N) * ‖D_mat‖ ^ 2 := by
      rw [Finset.sum_comm]
      have hcol (y : Config N) : (∑ x : Config N, ‖D_mat x y‖ ^ 2) ≤ ‖D_mat‖ ^ 2 := by
        let e_y : EuclideanSpace ℂ (Config N) := PiLp.single 2 y 1
        have he_n : ‖e_y‖ = 1 := by simp [e_y]
        have hact : ‖(WithLp.toLp 2 (D_mat *ᵥ e_y.ofLp) : EuclideanSpace ℂ (Config N))‖ ≤ ‖D_mat‖ := by
          have hle := Matrix.l2_opNorm_mulVec D_mat e_y
          rwa [he_n, mul_one] at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hact 2
        rw [EuclideanSpace.norm_sq_eq] at hsq
        refine le_trans ?_ hsq
        refine Finset.sum_le_sum fun x _ => ?_
        have hxy : (D_mat *ᵥ e_y.ofLp) x = D_mat x y := by simp [Matrix.mulVec, dotProduct, e_y]
        rw [WithLp.ofLp_toLp, hxy]
      calc (∑ y : Config N, ∑ x : Config N, ‖D_mat x y‖ ^ 2)
          ≤ ∑ _y : Config N, ‖D_mat‖ ^ 2 := Finset.sum_le_sum fun y _ => hcol y
        _ = ((2 : ℝ) ^ N) * ‖D_mat‖ ^ 2 := by simp [Fintype.card_fin, Fintype.card_bool]
    calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Config N, ∑ y : Config N, ‖D_mat x y‖ ^ 2
        ≤ ((2 : ℝ) ^ N)⁻¹ * (((2 : ℝ) ^ N) * ‖D_mat‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hD_frob (by positivity)
      _ = ‖D_mat‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr 2
  have hcol_pyth (q : CutPair (Sᶜ : Finset (Fin N))) :
      ‖colA q‖ ^ 2 - ‖colA q - colB q‖ ^ 2 ≤
        ‖(V_sub.orthogonalProjectionOnto (colA q) : EuclideanSpace ℂ (CutPair S))‖ ^ 2 := by
    let p_q := (V_sub.orthogonalProjectionOnto (colA q) : EuclideanSpace ℂ (CutPair S))
    let r_q := colA q - p_q
    have hp_mem : p_q ∈ V_sub := (V_sub.orthogonalProjectionOnto (colA q)).2
    have hr_orth : r_q ∈ V_subᗮ := Submodule.sub_starProjection_mem_orthogonal (colA q)
    have hpr0 : inner ℂ p_q r_q = 0 := (Submodule.mem_orthogonal V_sub r_q).mp hr_orth p_q hp_mem
    have hrp0 : inner ℂ r_q p_q = 0 := inner_eq_zero_symm.mp hpr0
    have hpyth_A : ‖colA q‖ ^ 2 = ‖p_q‖ ^ 2 + ‖r_q‖ ^ 2 := by
      have h1 : ((‖p_q + r_q‖ ^ 2 : ℝ) : ℂ) = inner ℂ (p_q + r_q) (p_q + r_q) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h2 : inner ℂ (p_q + r_q) (p_q + r_q) = ((‖p_q‖ ^ 2 : ℝ) : ℂ) + ((‖r_q‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_add_left, inner_add_right, inner_add_right, hpr0, hrp0, add_zero, zero_add,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      have hre := congrArg Complex.re (h1.trans h2)
      simp only [Complex.ofReal_re, Complex.add_re] at hre
      have hpr_eq : p_q + r_q = colA q := add_sub_cancel _ _
      rwa [hpr_eq] at hre
    have hr_le : ‖r_q‖ ^ 2 ≤ ‖colA q - colB q‖ ^ 2 := by
      let d_q := p_q - colB q
      have hd_mem : d_q ∈ V_sub := V_sub.sub_mem hp_mem (hcolB_mem q)
      have hdr0 : inner ℂ d_q r_q = 0 := (Submodule.mem_orthogonal V_sub r_q).mp hr_orth d_q hd_mem
      have hrd0 : inner ℂ r_q d_q = 0 := inner_eq_zero_symm.mp hdr0
      have hsum_dr : d_q + r_q = colA q - colB q := by dsimp [d_q, r_q]; abel
      have h1 : ((‖d_q + r_q‖ ^ 2 : ℝ) : ℂ) = inner ℂ (d_q + r_q) (d_q + r_q) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      have h2 : inner ℂ (d_q + r_q) (d_q + r_q) = ((‖d_q‖ ^ 2 : ℝ) : ℂ) + ((‖r_q‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_add_left, inner_add_right, inner_add_right, hdr0, hrd0, add_zero, zero_add,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      have hre := congrArg Complex.re (h1.trans h2)
      simp only [Complex.ofReal_re, Complex.add_re, hsum_dr] at hre
      linarith only [hre, sq_nonneg ‖d_q‖]
    linarith only [hpyth_A, hr_le]
  let bV := stdOrthonormalBasis ℂ V_sub
  let v_j : Fin (Module.finrank ℂ V_sub) → EuclideanSpace ℂ (CutPair S) := fun j => (bV j : _)
  have hproj_sum : 1 - e ^ 2 ≤
      ∑ j : Fin (Module.finrank ℂ V_sub),
        ∑ q : CutPair (Sᶜ : Finset (Fin N)), ‖inner ℂ (v_j j) (colA q)‖ ^ 2 := by
    have hper_q (q : CutPair (Sᶜ : Finset (Fin N))) :
        ‖(V_sub.orthogonalProjectionOnto (colA q) : EuclideanSpace ℂ (CutPair S))‖ ^ 2 =
          ∑ j : Fin (Module.finrank ℂ V_sub), ‖inner ℂ (v_j j) (colA q)‖ ^ 2 := by
      let pS : V_sub := V_sub.orthogonalProjectionOnto (colA q)
      have hp_norm : ‖(pS : EuclideanSpace ℂ (CutPair S))‖ ^ 2 = ‖bV.repr pS‖ ^ 2 := by
        rw [bV.repr.norm_map pS]; rfl
      rw [hp_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bV.repr_apply_apply]
      have hsub_orth := Submodule.sub_starProjection_mem_orthogonal (K := V_sub) (colA q)
      have h0 : inner ℂ (v_j j) (colA q - (pS : EuclideanSpace ℂ (CutPair S))) = 0 :=
        (Submodule.mem_orthogonal V_sub _).mp hsub_orth (v_j j) (bV j).2
      have heq_in : inner ℂ (bV j) pS = inner ℂ (v_j j) (colA q) := by
        change inner ℂ (v_j j) (pS : EuclideanSpace ℂ (CutPair S)) = _
        have h1 : inner ℂ (v_j j) (colA q) - inner ℂ (v_j j) (pS : EuclideanSpace ℂ (CutPair S)) = 0 := by
          rw [← inner_sub_right]; exact h0
        exact (sub_eq_zero.mp h1).symm
      rw [heq_in]
    rw [← Finset.sum_comm]
    simp_rw [← hper_q]
    have hsum_lb := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hcol_pyth q
    rw [Finset.sum_sub_distrib, hA_frob] at hsum_lb
    linarith only [hsum_lb, hdiff_frob]
  let α_j (j : Fin (Module.finrank ℂ V_sub)) : ℝ :=
    ∑ q : CutPair (Sᶜ : Finset (Fin N)), ‖inner ℂ (v_j j) (colA q)‖ ^ 2
  have hcs_j : (1 - e ^ 2) ^ 2 ≤
      (Module.finrank ℂ V_sub : ℝ) * ∑ j : Fin (Module.finrank ℂ V_sub), α_j j ^ 2 := by
    have h1e_nn : 0 ≤ 1 - e ^ 2 := by nlinarith only [he0, he1]
    have hsq1 : (1 - e ^ 2) ^ 2 ≤ (∑ j, 1 * α_j j) ^ 2 := by
      simp only [one_mul]
      exact pow_le_pow_left₀ h1e_nn hproj_sum 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) α_j
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    exact hsq1.trans hcs
  let M_gram : CutPair S → CutPair S → ℂ := fun p₁ p₂ =>
    ∑ q : CutPair (Sᶜ : Finset (Fin N)), star (A p₁ q) * A p₂ q
  have hv_orth : Orthonormal ℂ v_j := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp bV.orthonormal i j)
  let row_vec (p₁ : CutPair S) : EuclideanSpace ℂ (CutPair S) :=
    WithLp.toLp 2 (fun p₂ => M_gram p₁ p₂)
  have hα_j_le (j : Fin (Module.finrank ℂ V_sub)) :
      α_j j ^ 2 ≤ ∑ p₁ : CutPair S, ‖inner ℂ (v_j j) (row_vec p₁)‖ ^ 2 := by
    let g_vec : EuclideanSpace ℂ (CutPair S) :=
      WithLp.toLp 2 (fun p₁ => star (inner ℂ (v_j j) (row_vec p₁)))
    have hrow_in (p₁ : CutPair S) :
        inner ℂ (v_j j) (row_vec p₁) =
          ∑ q : CutPair (Sᶜ : Finset (Fin N)),
            star (A p₁ q) * inner ℂ (v_j j) (colA q) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ p₂ : CutPair S, M_gram p₁ p₂ * star ((v_j j).ofLp p₂)) = _
      dsimp only [M_gram]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = star (A p₁ q) * ∑ p₂ : CutPair S, A p₂ q * star ((v_j j).ofLp p₂)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p₂ _ => by ring
    have hα_eq : ((α_j j : ℝ) : ℂ) = inner ℂ (v_j j) g_vec := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ((α_j j : ℝ) : ℂ) =
        ∑ p₁ : CutPair S, star (inner ℂ (v_j j) (row_vec p₁)) * star ((v_j j).ofLp p₁)
      simp_rw [hrow_in, star_sum, star_mul, star_star, Finset.sum_mul]
      dsimp only [α_j]
      rw [Complex.ofReal_sum, ← Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      calc ((‖inner ℂ (v_j j) (colA q)‖ ^ 2 : ℝ) : ℂ)
          = star (inner ℂ (v_j j) (colA q)) * inner ℂ (v_j j) (colA q) := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
        _ = star (inner ℂ (v_j j) (colA q)) *
              ∑ p₁ : CutPair S, A p₁ q * star ((v_j j).ofLp p₁) := rfl
        _ = ∑ p₁ : CutPair S,
              (star (inner ℂ (v_j j) (colA q)) * A p₁ q) * star ((v_j j).ofLp p₁) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p₁ _ => by ring
    have hnorm_α : |α_j j| ≤ ‖g_vec‖ := by
      have h1 : ‖((α_j j : ℝ) : ℂ)‖ ≤ ‖v_j j‖ * ‖g_vec‖ := by
        rw [hα_eq]; exact norm_inner_le_norm _ _
      rw [Complex.norm_real, Real.norm_eq_abs, hv_orth.1 j, one_mul] at h1
      exact h1
    have hsq_g : α_j j ^ 2 ≤ ‖g_vec‖ ^ 2 := by
      rw [← sq_abs (α_j j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm_α 2
    refine hsq_g.trans_eq ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    change ‖star (inner ℂ (v_j j) (row_vec p₁))‖ ^ 2 = _
    rw [norm_star]
  have hbessel_sum :
      (∑ j : Fin (Module.finrank ℂ V_sub), α_j j ^ 2) ≤ bipartiteChoiPurity S U.val := by
    calc (∑ j : Fin (Module.finrank ℂ V_sub), α_j j ^ 2)
        ≤ ∑ j : Fin (Module.finrank ℂ V_sub),
            ∑ p₁ : CutPair S, ‖inner ℂ (v_j j) (row_vec p₁)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hα_j_le j
      _ = ∑ p₁ : CutPair S,
            ∑ j : Fin (Module.finrank ℂ V_sub), ‖inner ℂ (v_j j) (row_vec p₁)‖ ^ 2 :=
          Finset.sum_comm
      _ ≤ ∑ p₁ : CutPair S, ‖row_vec p₁‖ ^ 2 :=
          Finset.sum_le_sum fun p₁ _ => hv_orth.sum_inner_products_le (s := Finset.univ) (row_vec p₁)
      _ = bipartiteChoiPurity S U.val := by
          unfold bipartiteChoiPurity
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  rw [div_le_iff₀ hR_pos, mul_comm (bipartiteChoiPurity S U.val)]
  calc (1 - e ^ 2) ^ 2
      ≤ (Module.finrank ℂ V_sub : ℝ) * ∑ j : Fin (Module.finrank ℂ V_sub), α_j j ^ 2 := hcs_j
    _ ≤ (R : ℝ) * ∑ j : Fin (Module.finrank ℂ V_sub), α_j j ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdim_V)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (R : ℝ) * bipartiteChoiPurity S U.val :=
        mul_le_mul_of_nonneg_left hbessel_sum hR_pos.le

/-- Dimension-free Eckart–Young / Rényi-`2` circuit purity barrier: for every `U ∈ U(2^N)`,
every `C : TwoQubitCircuit N` with `crossCutGateCount S C ≤ k`, every `z ∈ ℂ`, and every
`e ∈ [0, 1]` with `‖U.val - z • C.eval‖ ≤ e`, `(1 - e^2)^2 / 4^k ≤ bipartiteChoiPurity S U.val`. -/
theorem bipartiteChoiPurity_ge_of_crossCutGateCount {N k : ℕ} (S : Finset (Fin N))
    (U : UGroup N) (C : TwoQubitCircuit N) (hcross : crossCutGateCount S C ≤ k)
    (z : ℂ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (herr : ‖U.val - z • (C.eval : Register N)‖ ≤ e) :
    (1 - e ^ 2) ^ 2 / ((4 : ℝ) ^ k) ≤ bipartiteChoiPurity S U.val := by
  have hsmul_rk : HasBipartiteOperatorRank S (4 ^ k) (z • (C.eval : Register N)) := by
    obtain ⟨X, Y, hX, hY, hM⟩ :=
      HasBipartiteOperatorRank.mono (Nat.pow_le_pow_right (by decide) hcross)
        (hasBipartiteOperatorRank_of_crossCutGateCount S C)
    refine ⟨fun r => z • X r, Y, fun r => ?_, hY, ?_⟩
    · refine ⟨fun x y hdiff => by simp [(hX r).1 x y hdiff],
        fun x y x' y' hx hy ho ho' => by simp [(hX r).2 x y x' y' hx hy ho ho']⟩
    · rw [hM, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => (Matrix.smul_mul z (X r) (Y r)).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    bipartiteChoiPurity_ge_of_hasBipartiteOperatorRank (Nat.one_le_pow k 4 (by decide))
      S U hsmul_rk he0 he1 herr

/-- Universal Rényi-`2` Choi purity floor: **every** unitary `U ∈ U(2^N)` satisfies
`4^(-min |S| |Sᶜ|) ≤ bipartiteChoiPurity S U.val` across **every** cut `S ⊆ Fin N`. -/
theorem universal_bipartiteChoiPurity_ge {N : ℕ} (S : Finset (Fin N)) (U : UGroup N) :
    ((4 : ℝ) ^ min S.card Sᶜ.card)⁻¹ ≤ bipartiteChoiPurity S U.val := by
  have h := bipartiteChoiPurity_ge_of_hasBipartiteOperatorRank
    (Nat.one_le_pow _ 4 (by decide)) S U (universal_bipartiteOperatorRank_ceiling S U.val)
    le_rfl zero_le_one (by rw [sub_self, norm_zero])
  simpa only [zero_pow two_ne_zero, sub_zero, one_pow, Nat.cast_pow, Nat.cast_ofNat, one_div] using h

private theorem card_cuts_crossing_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (Finset.univ.filter fun S : Finset (Fin N) => gateCrossesCut S a b = true).card =
      2 ^ (N - 1) := by
  classical
  have hN2 : 2 ≤ N := by
    by_contra hlt
    interval_cases N
    · exact Fin.elim0 a
    · exact hab (Subsingleton.elim a b)
  let Rest := (Finset.univ.erase a).erase b
  have hcard_rest : Rest.card = N - 2 := by
    dsimp [Rest]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  let e_cross : (Bool × Finset.powerset Rest) ≃
      {S : Finset (Fin N) // gateCrossesCut S a b = true} :=
    { toFun := fun p =>
        ⟨insert (if p.1 then a else b) p.2.1, by
          have ha_not : a ∉ p.2.1 := fun hm =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp p.2.2 hm)).2).1 rfl
          have hb_not : b ∉ p.2.1 := fun hm =>
            (Finset.mem_erase.mp (Finset.mem_powerset.mp p.2.2 hm)).1 rfl
          cases p.1 <;> simp [gateCrossesCut, hab, hab.symm, ha_not, hb_not]⟩
      invFun := fun S =>
        (decide (a ∈ S.1),
         ⟨(S.1.erase a).erase b, Finset.mem_powerset.mpr fun i hi => by
           have hib : i ≠ b := (Finset.mem_erase.mp hi).1
           have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
           exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩⟩)
      left_inv := fun ⟨ sgn, ⟨T, hT⟩ ⟩ => by
        have ha_not : a ∉ T := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hm)).2).1 rfl
        have hb_not : b ∉ T := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hm)).1 rfl
        cases sgn
        · ext1
          · simp [hab, ha_not]
          · ext1; ext i; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hib, _, rfl | hiT⟩
              · exact (hib rfl).elim
              · exact hiT
            · intro hiT
              exact ⟨fun h => hb_not (h ▸ hiT), fun h => ha_not (h ▸ hiT), Or.inr hiT⟩
        · ext1
          · simp
          · ext1; ext i; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨_, hia, rfl | hiT⟩
              · exact (hia rfl).elim
              · exact hiT
            · intro hiT
              exact ⟨fun h => hb_not (h ▸ hiT), fun h => ha_not (h ▸ hiT), Or.inr hiT⟩
      right_inv := fun ⟨S, hS⟩ => by
        unfold gateCrossesCut at hS
        apply Subtype.ext; ext i
        by_cases haS : a ∈ S
        · have hbS : b ∉ S := by simp [haS] at hS; exact hS
          simp only [haS, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          by_cases hia : i = a
          · subst hia; simp [haS]
          · by_cases hib : i = b
            · subst hib; simp [hia, hbS]
            · simp [hia, hib]
        · have hbS : b ∈ S := by simp [haS] at hS; exact hS
          simp only [haS, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hib : i = b
          · subst hib; simp [hbS]
          · by_cases hia : i = a
            · subst hia; simp [hib, haS]
            · simp [hia, hib] }
  rw [← Fintype.card_subtype (fun S : Finset (Fin N) => gateCrossesCut S a b = true),
    ← Fintype.card_congr e_cross, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Finset.card_powerset, hcard_rest]
  have hexp : N - 1 = (N - 2) + 1 := by omega
  rw [hexp, pow_succ, mul_comm]

/-- Exact all-cut gate double-counting identity (`N ≥ 2`): summing `crossCutGateCount S C` over all
`2^N` cuts `S ⊆ Fin N` equals `2^(N - 1) * C.gateCount`. -/
theorem sum_allCuts_crossCutGateCount_eq {N : ℕ} (hN : 2 ≤ N) (C : TwoQubitCircuit N) :
    (∑ S : Finset (Fin N), crossCutGateCount S C) = 2 ^ (N - 1) * C.gateCount := by
  classical
  have _ := hN
  unfold crossCutGateCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hper_r (r : Fin C.gateCount) :
      (∑ S : Finset (Fin N),
        if gateCrossesCut S (C.architecture.sites r).1 (C.architecture.sites r).2 = true
        then 1 else 0) = 2 ^ (N - 1) := by
    rw [← Finset.card_filter]
    exact card_cuts_crossing_pair (C.architecture.distinct r)
  simp_rw [hper_r]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private theorem card_balancedCuts_crossing_pair {N q : ℕ} (hq1 : 1 ≤ q)
    {a b : Fin N} (hab : a ≠ b) :
    (Finset.univ.filter fun S : Finset (Fin N) =>
      S.card = q ∧ gateCrossesCut S a b = true).card = 2 * (N - 2).choose (q - 1) := by
  classical
  have hN2 : 2 ≤ N := by
    by_contra hlt
    interval_cases N
    · exact Fin.elim0 a
    · exact hab (Subsingleton.elim a b)
  let Rest := (Finset.univ.erase a).erase b
  have hcard_rest : Rest.card = N - 2 := by
    dsimp [Rest]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  let Pow := Finset.powersetCard (q - 1) Rest
  let e_bal : (Bool × ↥Pow) ≃
      {S : Finset (Fin N) // S.card = q ∧ gateCrossesCut S a b = true} :=
    { toFun := fun p =>
        ⟨insert (if p.1 then a else b) p.2.1, by
          obtain ⟨hsub, hcard_T⟩ := Finset.mem_powersetCard.mp p.2.2
          have ha_not : a ∉ p.2.1 := fun hm =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hm)).2).1 rfl
          have hb_not : b ∉ p.2.1 := fun hm =>
            (Finset.mem_erase.mp (hsub hm)).1 rfl
          refine ⟨?_, ?_⟩
          · cases p.1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.card_insert_of_notMem hb_not, hcard_T]; omega
            · simp only [↓reduceIte]
              rw [Finset.card_insert_of_notMem ha_not, hcard_T]; omega
          · cases p.1 <;> simp [gateCrossesCut, hab, hab.symm, ha_not, hb_not]⟩
      invFun := fun S =>
        (decide (a ∈ S.1),
         ⟨(S.1.erase a).erase b, Finset.mem_powersetCard.mpr ⟨fun i hi => by
           have hib : i ≠ b := (Finset.mem_erase.mp hi).1
           have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
           exact Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, Finset.mem_univ i⟩⟩, by
           have hcross := S.2.2
           unfold gateCrossesCut at hcross
           by_cases haS : a ∈ S.1
           · have hbS : b ∉ S.1 := by simp [haS] at hcross; exact hcross
             have hb_er : b ∉ S.1.erase a := fun hm => hbS (Finset.mem_of_mem_erase hm)
             rw [Finset.erase_eq_of_notMem hb_er, Finset.card_erase_of_mem haS, S.2.1]
           · have hbS : b ∈ S.1 := by simp [haS] at hcross; exact hcross
             rw [Finset.erase_eq_of_notMem haS, Finset.card_erase_of_mem hbS, S.2.1]⟩⟩)
      left_inv := fun ⟨sgn, ⟨T, hT⟩⟩ => by
        obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp hT
        have ha_not : a ∉ T := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hm)).2).1 rfl
        have hb_not : b ∉ T := fun hm =>
          (Finset.mem_erase.mp (hsub hm)).1 rfl
        cases sgn
        · ext1
          · simp [hab, ha_not]
          · ext1; ext i; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hib, _, rfl | hiT⟩
              · exact (hib rfl).elim
              · exact hiT
            · intro hiT
              exact ⟨fun h => hb_not (h ▸ hiT), fun h => ha_not (h ▸ hiT), Or.inr hiT⟩
        · ext1
          · simp
          · ext1; ext i; simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨_, hia, rfl | hiT⟩
              · exact (hia rfl).elim
              · exact hiT
            · intro hiT
              exact ⟨fun h => hb_not (h ▸ hiT), fun h => ha_not (h ▸ hiT), Or.inr hiT⟩
      right_inv := fun ⟨S, _, hS⟩ => by
        unfold gateCrossesCut at hS
        apply Subtype.ext; ext i
        by_cases haS : a ∈ S
        · have hbS : b ∉ S := by simp [haS] at hS; exact hS
          simp only [haS, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          by_cases hia : i = a
          · subst hia; simp [haS]
          · by_cases hib : i = b
            · subst hib; simp [hia, hbS]
            · simp [hia, hib]
        · have hbS : b ∈ S := by simp [haS] at hS; exact hS
          simp only [haS, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hib : i = b
          · subst hib; simp [hbS]
          · by_cases hia : i = a
            · subst hia; simp [hib, haS]
            · simp [hia, hib] }
  rw [← Fintype.card_subtype (fun S : Finset (Fin N) =>
      S.card = q ∧ gateCrossesCut S a b = true),
    ← Fintype.card_congr e_bal, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    Finset.card_powersetCard, hcard_rest]

/-- Exact `q`-balanced-cut gate double-counting identity (`1 ≤ q`):
`∑_{S : |S| = q} crossCutGateCount S C = 2 * (N - 2).choose (q - 1) * C.gateCount`. -/
theorem sum_balancedCuts_crossCutGateCount_eq {N q : ℕ} (hq1 : 1 ≤ q) (C : TwoQubitCircuit N) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = q), crossCutGateCount S C) =
      2 * (N - 2).choose (q - 1) * C.gateCount := by
  classical
  unfold crossCutGateCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hper_r (r : Fin C.gateCount) :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = q),
        if gateCrossesCut S (C.architecture.sites r).1 (C.architecture.sites r).2 = true
        then 1 else 0) = 2 * (N - 2).choose (q - 1) := by
    rw [← Finset.card_filter, Finset.filter_filter]
    exact card_balancedCuts_crossing_pair hq1 (C.architecture.distinct r)
  simp_rw [hper_r]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Multi-cut Rényi-`2` all-to-all gate-count lower bound (`1 ≤ q < N`): if `U ∈ U(2^N)` satisfies
`bipartiteChoiPurity S U.val < (1 - e^2)^2 / 4^k` across all cuts `|S| = q` (`e ∈ [0, 1]`), then
every `e`-approximating circuit `C : TwoQubitCircuit N` obeys
`(k + 1) * N.choose q ≤ 2 * (N - 2).choose (q - 1) * C.gateCount`. -/
theorem gateCount_ge_of_balancedCuts_purity_lt {N q k : ℕ} (_hq1 : 1 ≤ q)
    (U : UGroup N) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hpur : ∀ S : Finset (Fin N), S.card = q →
      bipartiteChoiPurity S U.val < (1 - e ^ 2) ^ 2 / ((4 : ℝ) ^ k))
    (C : TwoQubitCircuit N) (z : ℂ)
    (herr : ‖U.val - z • (C.eval : Register N)‖ ≤ e) :
    (k + 1) * N.choose q ≤ 2 * (N - 2).choose (q - 1) * C.gateCount := by
  classical
  let Bal := Finset.univ.filter (fun S : Finset (Fin N) => S.card = q)
  have hcard_bal : Bal.card = N.choose q := by
    have heq : Bal = Finset.powersetCard q (Finset.univ : Finset (Fin N)) := by
      ext S; simp [Bal, Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hper_S (S : Finset (Fin N)) (hS : S ∈ Bal) : k + 1 ≤ crossCutGateCount S C := by
    have hSq : S.card = q := (Finset.mem_filter.mp hS).2
    by_contra hlt
    have hle : crossCutGateCount S C ≤ k := by omega
    have hge := bipartiteChoiPurity_ge_of_crossCutGateCount S U C hle z he0 he1 herr
    exact (not_lt_of_ge hge) (hpur S hSq)
  calc (k + 1) * N.choose q
      = Bal.card * (k + 1) := by rw [hcard_bal, mul_comm]
    _ = ∑ _S ∈ Bal, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ S ∈ Bal, crossCutGateCount S C := Finset.sum_le_sum hper_S
    _ = 2 * (N - 2).choose (q - 1) * C.gateCount :=
        sum_balancedCuts_crossCutGateCount_eq _hq1 C

private def phaseSwapMatrix : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  let ω : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then ω else 0

private theorem phaseSwapMatrix_mem_specialUnitary :
    phaseSwapMatrix ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ := by
  let c₀ : ℝ := (Real.sqrt 2)⁻¹
  let ω : ℂ := (c₀ : ℂ) * (1 + Complex.I)
  have hc₀_sq : (c₀ : ℂ) * (c₀ : ℂ) = (1 / 2 : ℂ) := by
    have h1 : c₀ * c₀ = (1 / 2 : ℝ) := by
      dsimp [c₀]; rw [← sq, inv_pow, Real.sq_sqrt two_pos.le]; ring
    rw [← Complex.ofReal_mul, h1]; norm_num
  have hω_unit : (starRingEnd ℂ) ω * ω = 1 := by
    dsimp [ω]
    rw [map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
    linear_combination 2 * hc₀_sq - ((c₀ : ℂ) ^ 2) * Complex.I_sq
  have hω_pow4 : ω ^ 4 = -1 := by
    have hω_sq : ω ^ 2 = Complex.I := by
      dsimp [ω]
      linear_combination 2 * Complex.I * hc₀_sq + ((c₀ : ℂ) ^ 2) * Complex.I_sq
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hω_sq]
      _ = -1 := Complex.I_sq
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Matrix.conjTranspose_apply, phaseSwapMatrix, Matrix.one_apply]
    change _ = if (a₁, b₁) = (a₂, b₂) then (1 : ℂ) else 0
    have hω_exp : ((Real.sqrt 2 : ℂ))⁻¹ * (1 + -Complex.I) *
        (((Real.sqrt 2 : ℂ))⁻¹ * (1 + Complex.I)) = 1 := by
      dsimp [ω, c₀] at hω_unit
      push_cast at hω_unit
      simpa only [map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I] using hω_unit
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      simp [hω_exp]
  · let M4 : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.reindex fin4EquivBoolPairProj.symm fin4EquivBoolPairProj.symm phaseSwapMatrix
    rw [← Matrix.det_reindex_self fin4EquivBoolPairProj.symm phaseSwapMatrix]
    change M4.det = 1
    have hdet : M4.det = -(ω ^ 4) := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.submatrix_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.det_fin_three,
        M4, fin4EquivBoolPairProj, phaseSwapMatrix,
        Matrix.reindex_apply, Equiv.symm_symm, Fin.succAbove]
      norm_num; dsimp [ω, c₀]; push_cast; ring
    rw [hdet, hω_pow4, neg_neg]

private def phaseSwapSU : Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
  ⟨phaseSwapMatrix, phaseSwapMatrix_mem_specialUnitary⟩

private theorem prod_disjoint_phaseSwap_apply {N q : ℕ}
    (a b : Fin q → Fin N)
    (hab : ∀ k, a k ≠ b k)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ k l, a k ≠ b l) :
    let ω : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)
    ∃ C : TwoQubitCircuit N, C.gateCount = q ∧
      ∀ x y : Config N,
        (C.eval : Register N) x y =
          if (∀ k, x (a k) = y (b k) ∧ x (b k) = y (a k)) ∧
             (∀ i, (∀ k, i ≠ a k) → (∀ k, i ≠ b k) → x i = y i)
          then ω ^ q else 0 := by
  intro ω
  induction q with
  | zero =>
      refine ⟨TwoQubitCircuit.one N, by simp [TwoQubitCircuit.one], fun x y => ?_⟩
      simp only [TwoQubitCircuit.one_eval, Submonoid.coe_one, pow_zero, Matrix.one_apply,
        IsEmpty.forall_iff, true_and, forall_const]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [if_neg hxy, if_neg]
        intro hall; exact hxy (funext hall)
  | succ q ih =>
      obtain ⟨C_tail, hlen_tail, heval_tail⟩ := ih
        (fun k => a k.succ) (fun k => b k.succ) (fun k => hab k.succ)
        (fun _ _ h => Fin.succ_injective _ (ha_inj h))
        (fun _ _ h => Fin.succ_injective _ (hb_inj h))
        (fun k l => hdisj k.succ l.succ)
      let C₀ := TwoQubitCircuit.singleOn (a 0) (b 0) (hab 0) phaseSwapSU
      let C : TwoQubitCircuit N := C₀.mul C_tail
      have hgate_C : C.gateCount = q + 1 := by
        dsimp [C]; rw [TwoQubitCircuit.mul_gateCount]; have : C₀.gateCount = 1 := rfl; omega
      have heval_C : (C.eval : Register N) = (C₀.eval : Register N) * (C_tail.eval : Register N) := by
        dsimp [C]; rw [TwoQubitCircuit.mul_eval, Submonoid.coe_mul]
      have hC₀_entry (u v : Config N) :
          (C₀.eval : Register N) u v =
            if (u (a 0) = v (b 0) ∧ u (b 0) = v (a 0)) ∧
               (∀ i, i ≠ a 0 → i ≠ b 0 → u i = v i)
            then ω else 0 := by
        dsimp only [C₀]
        rw [TwoQubitCircuit.singleOn_eval]
        let I := {i : Fin N // i ≠ a 0 ∧ i ≠ b 0}
        change phaseSwapMatrix (u (a 0), u (b 0)) (v (a 0), v (b 0)) *
          (1 : Matrix (I → Bool) (I → Bool) ℂ) (fun i => u i.1) (fun i => v i.1) = _
        unfold phaseSwapMatrix
        by_cases h1 : u (a 0) = v (b 0) ∧ u (b 0) = v (a 0)
        · by_cases h2 : ∀ i, i ≠ a 0 → i ≠ b 0 → u i = v i
          · have hr : (fun i : I => u i.1) = (fun i : I => v i.1) :=
              funext fun i => h2 i.1 i.2.1 i.2.2
            rw [if_pos h1, hr, Matrix.one_apply_eq, mul_one, if_pos ⟨h1, h2⟩]
          · have hr : (fun i : I => u i.1) ≠ (fun i : I => v i.1) :=
              fun heq => h2 fun i ha hb => congrFun heq ⟨i, ha, hb⟩
            rw [if_pos h1, Matrix.one_apply_ne hr, mul_zero, if_neg (fun hc => h2 hc.2)]
        · rw [if_neg h1, zero_mul, if_neg (fun hc => h1 hc.1)]
      refine ⟨C, hgate_C, fun x y => ?_⟩
      rw [heval_C, Matrix.mul_apply]
      let z₁ : Config N := Function.update (Function.update x (a 0) (x (b 0))) (b 0) (x (a 0))
      have hz₁_a0 : z₁ (a 0) = x (b 0) := by
        dsimp [z₁]; rw [Function.update_of_ne (hab 0), Function.update_self]
      have hz₁_b0 : z₁ (b 0) = x (a 0) := by dsimp [z₁]; rw [Function.update_self]
      have hz₁_rest : ∀ i, i ≠ a 0 → i ≠ b 0 → x i = z₁ i := fun i h1 h2 => by
        dsimp [z₁]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
      rw [Finset.sum_eq_single z₁]
      · rw [hC₀_entry x z₁, if_pos ⟨⟨hz₁_b0.symm, hz₁_a0.symm⟩, hz₁_rest⟩, heval_tail z₁ y]
        have hak_ne_a0 (k : Fin q) : a k.succ ≠ a 0 := fun h => Fin.succ_ne_zero k (ha_inj h)
        have hak_ne_b0 (k : Fin q) : a k.succ ≠ b 0 := hdisj k.succ 0
        have hbk_ne_a0 (k : Fin q) : b k.succ ≠ a 0 := (hdisj 0 k.succ).symm
        have hbk_ne_b0 (k : Fin q) : b k.succ ≠ b 0 := fun h => Fin.succ_ne_zero k (hb_inj h)
        have hiff :
            ((∀ k : Fin q, z₁ (a k.succ) = y (b k.succ) ∧ z₁ (b k.succ) = y (a k.succ)) ∧
             (∀ i, (∀ k : Fin q, i ≠ a k.succ) → (∀ k : Fin q, i ≠ b k.succ) → z₁ i = y i)) ↔
            ((∀ k : Fin (q + 1), x (a k) = y (b k) ∧ x (b k) = y (a k)) ∧
             (∀ i, (∀ k : Fin (q + 1), i ≠ a k) → (∀ k : Fin (q + 1), i ≠ b k) → x i = y i)) := by
          constructor
          · rintro ⟨ht_sw, ht_id⟩
            refine ⟨fun k => ?_, fun i ha hb => ?_⟩
            · refine Fin.cases ?_ (fun k' => ?_) k
              · have h1 := ht_id (a 0) (fun k' => (hak_ne_a0 k').symm) (fun k' => (hbk_ne_a0 k').symm)
                have h2 := ht_id (b 0) (fun k' => (hak_ne_b0 k').symm) (fun k' => (hbk_ne_b0 k').symm)
                rw [hz₁_a0] at h1; rw [hz₁_b0] at h2; exact ⟨h2, h1⟩
              · rw [hz₁_rest _ (hak_ne_a0 k') (hak_ne_b0 k'),
                  hz₁_rest _ (hbk_ne_a0 k') (hbk_ne_b0 k')]
                exact ht_sw k'
            · rw [hz₁_rest i (ha 0) (hb 0)]
              exact ht_id i (fun k' => ha k'.succ) (fun k' => hb k'.succ)
          · rintro ⟨hall_sw, hall_id⟩
            refine ⟨fun k' => ?_, fun i ha' hb' => ?_⟩
            · rw [← hz₁_rest _ (hak_ne_a0 k') (hak_ne_b0 k'),
                ← hz₁_rest _ (hbk_ne_a0 k') (hbk_ne_b0 k')]
              exact hall_sw k'.succ
            · by_cases hia0 : i = a 0
              · subst hia0; rw [hz₁_a0]; exact (hall_sw 0).2
              · by_cases hib0 : i = b 0
                · subst hib0; rw [hz₁_b0]; exact (hall_sw 0).1
                · rw [← hz₁_rest i hia0 hib0]
                  exact hall_id i (Fin.cases hia0 ha') (Fin.cases hib0 hb')
        by_cases hc : (∀ k : Fin (q + 1), x (a k) = y (b k) ∧ x (b k) = y (a k)) ∧
            (∀ i, (∀ k : Fin (q + 1), i ≠ a k) → (∀ k : Fin (q + 1), i ≠ b k) → x i = y i)
        · rw [if_pos (hiff.mpr hc), if_pos hc, pow_succ']
        · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
      · intro z _ hzne
        rw [hC₀_entry x z]
        split_ifs with hc
        · exfalso; apply hzne; funext i
          by_cases hia0 : i = a 0
          · subst hia0; rw [hz₁_a0, hc.1.2]
          · by_cases hib0 : i = b 0
            · subst hib0; rw [hz₁_b0, hc.1.1]
            · rw [← hc.2 i hia0 hib0, hz₁_rest i hia0 hib0]
        · exact zero_mul _
      · intro h; exact (h (Finset.mem_univ z₁)).elim

private def revFin {N : ℕ} (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val, by omega⟩

private theorem revFin_involutive {N : ℕ} (i : Fin N) : revFin (revFin i) = i := by
  ext; dsimp [revFin]; omega

private theorem bipartiteChoiPurity_revPerm_of_disjoint {N : ℕ} {M : Register N} {z₀ : ℂ}
    (hz₀ : ‖z₀‖ = 1)
    (hM : ∀ x y : Config N, M x y = if (∀ i : Fin N, y i = x (revFin i)) then z₀ else 0)
    {S : Finset (Fin N)} (hdisj : ∀ i ∈ S, revFin i ∉ S) :
    bipartiteChoiPurity S M = ((4 : ℝ) ^ S.card)⁻¹ := by
  classical
  have hS_le : 2 * S.card ≤ N := by
    let revS := S.image revFin
    have hdisj_set : Disjoint S revS := by
      rw [Finset.disjoint_left]
      intro i hiS hirev
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hirev
      exact hdisj j hjS hiS
    have hcard_rev : revS.card = S.card :=
      Finset.card_image_of_injective S (Function.Involutive.injective revFin_involutive)
    have hunion := Finset.card_union_of_disjoint hdisj_set
    have hle := (Finset.card_le_univ (S ∪ revS)).trans_eq (Fintype.card_fin N)
    omega
  have hz₀_conj : star z₀ * z₀ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz₀, Complex.ofReal_one, one_pow]
  let cN_sq : ℂ := (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹
  have hcN_mul : star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = cN_sq := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
    congr 1
    have hsq_re : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N :=
      Real.mul_self_sqrt (by positivity)
    rw [← Complex.ofReal_mul, hsq_re]
  let Mid : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i ∉ S ∧ revFin i ∉ S)
  have hcard_Mid : Mid.card = N - 2 * S.card := by
    let revS := S.image revFin
    have hdisj_set : Disjoint S revS := by
      rw [Finset.disjoint_left]
      intro i hiS hirev
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hirev
      exact hdisj j hjS hiS
    have hcard_rev : revS.card = S.card :=
      Finset.card_image_of_injective S (Function.Involutive.injective revFin_involutive)
    have hMid_eq : Mid = (S ∪ revS)ᶜ := by
      ext i
      simp only [Mid, revS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_union, Finset.mem_image, not_or]
      refine and_congr_right fun _ => ⟨fun h ⟨j, hjS, hj_eq⟩ => ?_,
        fun h hm => h ⟨revFin i, hm, revFin_involutive i⟩⟩
      apply h
      rw [← hj_eq, revFin_involutive]
      exact hjS
    rw [hMid_eq, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_set,
      hcard_rev, two_mul]
  have hrow_inner (p₁ p₂ : CutPair S) :
      (∑ q : CutPair (Sᶜ : Finset (Fin N)),
        star (normalizedBipartiteChoi S M p₁ q) * normalizedBipartiteChoi S M p₂ q) =
      if p₁ = p₂ then (((2 : ℝ) ^ (N - 2 * S.card) / (2 : ℝ) ^ N : ℝ) : ℂ) else 0 := by
    have hterm (q : CutPair (Sᶜ : Finset (Fin N))) :
        star (normalizedBipartiteChoi S M p₁ q) * normalizedBipartiteChoi S M p₂ q =
        if (∀ i : Fin N, mergeSplitConfig S p₁.2 q.2 i = mergeSplitConfig S p₁.1 q.1 (revFin i)) ∧
           (∀ i : Fin N, mergeSplitConfig S p₂.2 q.2 i = mergeSplitConfig S p₂.1 q.1 (revFin i))
        then cN_sq else 0 := by
      unfold normalizedBipartiteChoi
      rw [hM, hM, star_mul]
      by_cases h1 : ∀ i : Fin N, mergeSplitConfig S p₁.2 q.2 i = mergeSplitConfig S p₁.1 q.1 (revFin i)
      · by_cases h2 : ∀ i : Fin N, mergeSplitConfig S p₂.2 q.2 i = mergeSplitConfig S p₂.1 q.1 (revFin i)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
          calc _ = (star z₀ * z₀) *
                  (star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                    (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) := by ring
            _ = cN_sq := by rw [hz₀_conj, hcN_mul, one_mul]
        · rw [if_pos h1, if_neg h2, mul_zero, mul_zero, if_neg (fun hc => h2 hc.2)]
      · rw [if_neg h1, star_zero, zero_mul, zero_mul, if_neg (fun hc => h1 hc.1)]
    simp_rw [hterm]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [if_pos rfl]
      simp only [and_self]
      let ValidQ := Finset.univ.filter fun q : CutPair (Sᶜ : Finset (Fin N)) =>
        ∀ i : Fin N, mergeSplitConfig S p₁.2 q.2 i = mergeSplitConfig S p₁.1 q.1 (revFin i)
      have hsum_card :
          (∑ q : CutPair (Sᶜ : Finset (Fin N)),
            if (∀ i : Fin N, mergeSplitConfig S p₁.2 q.2 i = mergeSplitConfig S p₁.1 q.1 (revFin i))
            then cN_sq else 0) = (ValidQ.card : ℂ) * cN_sq := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_card]
      -- Bijection between ValidQ and (Mid → Bool) given by restricting q.1 to Mid
      let q_of_mid (f : Mid → Bool) : CutPair (Sᶜ : Finset (Fin N)) :=
        (fun j => if hrS : revFin j.1 ∈ S then p₁.2 ⟨revFin j.1, hrS⟩
                  else f ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp j.2, hrS⟩⟩,
         fun j => if hrS : revFin j.1 ∈ S then p₁.1 ⟨revFin j.1, hrS⟩
                  else f ⟨revFin j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrS,
                    by rw [revFin_involutive]; exact Finset.mem_compl.mp j.2⟩⟩)
      have hq_mem (f : Mid → Bool) : q_of_mid f ∈ ValidQ := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        by_cases hiS : i ∈ S
        · have hr_not : revFin i ∉ S := hdisj i hiS
          simp only [mergeSplitConfig, dif_pos hiS, dif_neg hr_not, q_of_mid]
          have hrev_in : revFin (revFin i) ∈ S := by rwa [revFin_involutive]
          rw [dif_pos hrev_in]
          exact congrArg p₁.2 (Subtype.ext (revFin_involutive i).symm)
        · simp only [mergeSplitConfig, dif_neg hiS, q_of_mid]
          by_cases hrS : revFin i ∈ S
          · simp [hrS]
          · simp only [dif_neg hrS]
            have hrev_not : revFin (revFin i) ∉ S := by rwa [revFin_involutive]
            rw [dif_neg hrev_not]
      let eqv_Q : (Mid → Bool) ≃ ↥ValidQ :=
        { toFun := fun f => ⟨q_of_mid f, hq_mem f⟩
          invFun := fun q => fun m => q.1.1 ⟨m.1, Finset.mem_compl.mpr (Finset.mem_filter.mp m.2).2.1⟩
          left_inv := fun f => funext fun m => by
            have hm := (Finset.mem_filter.mp m.2).2
            dsimp [q_of_mid]
            rw [dif_neg hm.2]
          right_inv := fun ⟨⟨v₁, v₂⟩, hq⟩ => by
            have hcond := (Finset.mem_filter.mp hq).2
            apply Subtype.ext; apply Prod.ext
            · funext ⟨i, hiSc⟩
              dsimp [q_of_mid]
              by_cases hrS : revFin i ∈ S
              · rw [dif_pos hrS]
                have hc := hcond (revFin i)
                simp only [mergeSplitConfig, dif_pos hrS, revFin_involutive,
                  dif_neg (Finset.mem_compl.mp hiSc)] at hc
                exact hc
              · rw [dif_neg hrS]
            · funext ⟨i, hiSc⟩
              have hi_not : i ∉ S := Finset.mem_compl.mp hiSc
              have hc := hcond i
              simp only [mergeSplitConfig, dif_neg hi_not] at hc
              have hc' : v₂ ⟨i, hiSc⟩ = mergeSplitConfig S p₁.1 v₁ (revFin i) := hc
              dsimp only [q_of_mid]
              rw [hc']
              by_cases hrS : revFin i ∈ S <;> simp [mergeSplitConfig, hrS] }
      have hcard_V : ValidQ.card = 2 ^ (N - 2 * S.card) := by
        rw [← Fintype.card_coe, ← Fintype.card_congr eqv_Q, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, hcard_Mid]
      rw [hcard_V]
      dsimp [cN_sq]; push_cast; ring
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hp
      apply Prod.ext <;> funext ⟨i, hiS⟩
      · have hr_not : revFin i ∉ S := hdisj i hiS
        have c1 := h1 (revFin i)
        have c2 := h2 (revFin i)
        simp only [mergeSplitConfig, dif_neg hr_not, revFin_involutive, dif_pos hiS] at c1 c2
        exact c1.symm.trans c2
      · have hr_not : revFin i ∉ S := hdisj i hiS
        have c1 := h1 i
        have c2 := h2 i
        simp only [mergeSplitConfig, dif_pos hiS, dif_neg hr_not] at c1 c2
        exact c1.trans c2.symm
  unfold bipartiteChoiPurity
  simp_rw [hrow_inner]
  have hinner_sum (p₁ : CutPair S) :
      (∑ p₂ : CutPair S,
        ‖if p₁ = p₂ then (((2 : ℝ) ^ (N - 2 * S.card) / (2 : ℝ) ^ N : ℝ) : ℂ) else 0‖ ^ 2) =
      (((2 : ℝ) ^ (N - 2 * S.card) / (2 : ℝ) ^ N) ^ 2) := by
    rw [Finset.sum_eq_single p₁]
    · rw [if_pos rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · intro p₂ _ hp₂; rw [if_neg (Ne.symm hp₂), norm_zero, zero_pow two_ne_zero]
    · intro h; exact (h (Finset.mem_univ p₁)).elim
  simp_rw [hinner_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_cp : (Fintype.card (CutPair S) : ℝ) = (4 : ℝ) ^ S.card := by
    have hc : Fintype.card (CutPair S) = 2 ^ S.card * 2 ^ S.card := by
      simp [CutPair]
    rw [hc]; push_cast
    calc (2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card = ((2 : ℝ) * 2) ^ S.card := (mul_pow 2 2 S.card).symm
      _ = (4 : ℝ) ^ S.card := by norm_num
  rw [hcard_cp]
  have hratio_eq : (2 : ℝ) ^ (N - 2 * S.card) / (2 : ℝ) ^ N = ((4 : ℝ) ^ S.card)⁻¹ := by
    have h4 : (4 : ℝ) ^ S.card = (2 : ℝ) ^ (2 * S.card) := by
      rw [pow_mul]; norm_num
    have hpow_N : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 2 * S.card) * (4 : ℝ) ^ S.card := by
      rw [h4, ← pow_add, Nat.sub_add_cancel hS_le]
    rw [hpow_N]
    field_simp
  rw [hratio_eq, sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Simultaneous `1`D prefix-cut Rényi-`2` saturation by a single `⌊N / 2⌋`-gate circuit:
there exists `C_rev : TwoQubitCircuit N` with `C_rev.gateCount = N / 2` achieving the universal
Hilbert-space minimum `bipartiteChoiPurity S_m C_rev.eval = 4^(-min m (N - m))` simultaneously
across **all** `N + 1` contiguous `1`D prefix cuts `S_m = {i : i < m}` (`0 ≤ m ≤ N`). -/
theorem exists_reversalCircuit_saturates_all_prefixCuts (N : ℕ) :
    ∃ C_rev : TwoQubitCircuit N,
      C_rev.gateCount = N / 2 ∧
      ∀ m ≤ N,
        let S_m : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < m)
        bipartiteChoiPurity S_m (C_rev.eval : Register N) =
          ((4 : ℝ) ^ min m (N - m))⁻¹ := by
  let q := N / 2
  let a : Fin q → Fin N := fun k => ⟨k.val, by omega⟩
  let b : Fin q → Fin N := fun k => ⟨N - 1 - k.val, by omega⟩
  have hab (k : Fin q) : a k ≠ b k := by
    intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have ha_inj : Function.Injective a := fun i j h => Fin.ext (Fin.mk.inj h)
  have hb_inj : Function.Injective b := fun i j h => by
    have hv := congrArg Fin.val h; dsimp [b] at hv; exact Fin.ext (by omega)
  have hdisj (k l : Fin q) : a k ≠ b l := by
    intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  obtain ⟨C_rev, hgate, heval⟩ := prod_disjoint_phaseSwap_apply a b hab ha_inj hb_inj hdisj
  let ω : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)
  have hω_norm : ‖ω ^ q‖ = 1 := by
    rw [norm_pow]
    have hω1 : ‖ω‖ ^ 2 = 1 := by
      dsimp [ω]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt two_pos.le, ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq (1 + Complex.I) = 2 := by
        rw [Complex.normSq_apply]; norm_num
      rw [hns]; norm_num
    have hω_eq : ‖ω‖ = 1 := by nlinarith only [hω1, norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
    rw [hω_eq, one_pow]
  have heval_rev (x y : Config N) :
      (C_rev.eval : Register N) x y =
        if (∀ i : Fin N, y i = x (revFin i)) then ω ^ q else 0 := by
    rw [heval x y]
    congr 1; apply propext
    constructor
    · rintro ⟨hsw, hid⟩ i
      rcases lt_or_ge i.val q with hi_lo | hi_hi
      · have h := (hsw ⟨i.val, hi_lo⟩).2
        simpa [a, b, revFin] using h.symm
      · rcases lt_or_ge (N - 1 - i.val) q with hr_lo | hr_hi
        · have h := (hsw ⟨N - 1 - i.val, hr_lo⟩).1
          have hbk : b ⟨N - 1 - i.val, hr_lo⟩ = i := by ext; dsimp [b]; omega
          rw [hbk] at h
          simpa [a, revFin] using h.symm
        · have hmid : revFin i = i := by ext; dsimp [revFin]; omega
          rw [hmid]
          exact (hid i (fun k hk => by have := congrArg Fin.val hk; dsimp [a] at this; omega)
            (fun k hk => by have := congrArg Fin.val hk; dsimp [b] at this; omega)).symm
    · intro hall
      refine ⟨fun k => ?_, fun i hna hnb => ?_⟩
      · have h1 := hall (b k)
        have h2 := hall (a k)
        have hra : revFin (b k) = a k := by ext; dsimp [a, b, revFin]; omega
        have hrb : revFin (a k) = b k := rfl
        rw [hra] at h1; rw [hrb] at h2
        exact ⟨h1.symm, h2.symm⟩
      · have hi_ge : q ≤ i.val := by
          by_contra hlt
          exact hna ⟨i.val, not_le.mp hlt⟩ (Fin.ext rfl)
        have hr_ge : q ≤ N - 1 - i.val := by
          by_contra hlt
          apply hnb ⟨N - 1 - i.val, not_le.mp hlt⟩
          ext; dsimp [b]; omega
        have hmid : revFin i = i := by ext; dsimp [revFin]; omega
        have h1 := hall i
        rw [hmid] at h1
        exact h1.symm
  refine ⟨C_rev, hgate, fun m hm => ?_⟩
  intro S_m
  have hcard_Sm : S_m.card = m := by
    let emb : Fin m ↪ Fin N := ⟨fun j => ⟨j.val, j.isLt.trans_le hm⟩,
      fun i j h => Fin.ext (Fin.mk.inj h)⟩
    have heq : S_m = Finset.univ.map emb := by
      ext i
      simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rcases le_total m (N - m) with hle | hge
  · rw [min_eq_left hle, ← hcard_Sm]
    refine bipartiteChoiPurity_revPerm_of_disjoint hω_norm heval_rev fun i hiS hrS => ?_
    have hi_lt : i.val < m := (Finset.mem_filter.mp hiS).2
    have hr_lt : (revFin i).val < m := (Finset.mem_filter.mp hrS).2
    dsimp [revFin] at hr_lt; omega
  · rw [min_eq_right hge, ← bipartiteChoiPurity_compl_eq]
    have hcard_compl : (S_mᶜ : Finset (Fin N)).card = N - m := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_Sm]
    rw [← hcard_compl]
    refine bipartiteChoiPurity_revPerm_of_disjoint hω_norm heval_rev fun i hiSc hrSc => ?_
    have hi_ge : m ≤ i.val := not_lt.mp (fun h => (Finset.mem_compl.mp hiSc)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    have hr_ge : m ≤ (revFin i).val := not_lt.mp (fun h => (Finset.mem_compl.mp hrSc)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    dsimp [revFin] at hr_ge; omega

/-- Simultaneous all-`2^N`-cut crossing saturation strictly below `choose(2N, 2)`:
for every `N : ℕ`, there exists `C_all : TwoQubitCircuit N` with `C_all.gateCount = N.choose 2`
(`< N * (2 * N - 1)` for all `N ≥ 1`) satisfying `crossCutGateCount S C_all = S.card * Sᶜ.card`
across **every** cut `S ⊆ Fin N`. -/
theorem exists_completePairCircuit_crosses_all_cuts (N : ℕ) :
    ∃ C_all : TwoQubitCircuit N,
      C_all.gateCount = N.choose 2 ∧
      (1 ≤ N → C_all.gateCount < N * (2 * N - 1)) ∧
      ∀ S : Finset (Fin N), crossCutGateCount S C_all = S.card * Sᶜ.card := by
  classical
  let Pairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p : Fin N × Fin N => p.1.val < p.2.val)
  have hcard_Pairs : Pairs.card = N.choose 2 := by
    let e_p : ↥Pairs ≃ ↥(Finset.powersetCard 2 (Finset.univ : Finset (Fin N))) :=
      { toFun := fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, Finset.card_pair (Fin.ne_of_lt (Finset.mem_filter.mp p.2).2)⟩⟩
        invFun := fun T =>
          let h2 := (Finset.mem_powersetCard.mp T.2).2
          ⟨(T.1.orderEmbOfFin h2 0, T.1.orderEmbOfFin h2 1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (T.1.orderEmbOfFin h2).strictMono (by decide)⟩⟩
        left_inv := fun ⟨⟨a, b⟩, hp⟩ => by
          have hab : a < b := (Finset.mem_filter.mp hp).2
          apply Subtype.ext; dsimp only
          let T₀ : Finset (Fin N) := {a, b}
          have h2 : T₀.card = 2 := Finset.card_pair hab.ne
          have hmem0 : T₀.orderEmbOfFin h2 0 ∈ T₀ := Finset.orderEmbOfFin_mem T₀ h2 0
          have hmem1 : T₀.orderEmbOfFin h2 1 ∈ T₀ := Finset.orderEmbOfFin_mem T₀ h2 1
          have hlt01 : T₀.orderEmbOfFin h2 0 < T₀.orderEmbOfFin h2 1 :=
            (T₀.orderEmbOfFin h2).strictMono (by decide)
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
          rcases hmem0 with h0 | h0 <;> rcases hmem1 with h1 | h1
          · rw [h0, h1] at hlt01; exact (lt_irrefl a hlt01).elim
          · exact Prod.ext h0 h1
          · rw [h0, h1] at hlt01; exact (lt_asymm hab hlt01).elim
          · rw [h0, h1] at hlt01; exact (lt_irrefl b hlt01).elim
        right_inv := fun ⟨T, hT⟩ => by
          have h2 := (Finset.mem_powersetCard.mp hT).2
          apply Subtype.ext; dsimp only
          have hsub : {T.orderEmbOfFin h2 0, T.orderEmbOfFin h2 1} ⊆ T := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.orderEmbOfFin_mem T h2 0
            · rw [Finset.mem_singleton.mp hx']; exact Finset.orderEmbOfFin_mem T h2 1
          have hc_eq : ({T.orderEmbOfFin h2 0, T.orderEmbOfFin h2 1} : Finset (Fin N)).card = T.card := by
            rw [Finset.card_pair ((T.orderEmbOfFin h2).strictMono (by decide)).ne, h2]
          exact Finset.eq_of_subset_of_card_le hsub hc_eq.ge }
    rw [← Fintype.card_coe, Fintype.card_congr e_p, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let m := Pairs.card
  let e_idx : Fin m ≃ ↥Pairs := (finCongr (Fintype.card_coe Pairs)).symm.trans (Fintype.equivFin ↥Pairs).symm
  let arch : TwoQubitArchitecture N m :=
    { sites := fun r => (e_idx r).1
      distinct := fun r => Fin.ne_of_lt (Finset.mem_filter.mp (e_idx r).2).2 }
  let C_all : TwoQubitCircuit N :=
    { gateCount := m
      architecture := arch
      gates := fun _ => 1 }
  have hgate : C_all.gateCount = N.choose 2 := hcard_Pairs
  refine ⟨C_all, hgate, fun hN1 => ?_, fun S => ?_⟩
  · rw [hgate, Nat.choose_two_right]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have hdiv : (k + 1) * (k + 1 - 1) / 2 ≤ (k + 1) * k := Nat.div_le_self _ 2
    have hlt : (k + 1) * k < (k + 1) * (2 * (k + 1) - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_le_of_lt hdiv hlt
  · unfold crossCutGateCount
    let CrossIdx := Finset.univ.filter fun r : Fin m =>
      gateCrossesCut S (e_idx r).1.1 (e_idx r).1.2 = true
    change CrossIdx.card = S.card * Sᶜ.card
    let e_cut : ↥CrossIdx ≃ (↥S × ↥(Sᶜ : Finset (Fin N))) :=
      { toFun := fun r =>
          let p := (e_idx r.1).1
          let hcr : gateCrossesCut S p.1 p.2 = true := (Finset.mem_filter.mp r.2).2
          if hp1 : p.1 ∈ S then
            (⟨p.1, hp1⟩, ⟨p.2, Finset.mem_compl.mpr (by unfold gateCrossesCut at hcr; simp [hp1] at hcr; exact hcr)⟩)
          else
            (⟨p.2, by unfold gateCrossesCut at hcr; simp [hp1] at hcr; exact hcr⟩,
             ⟨p.1, Finset.mem_compl.mpr hp1⟩)
        invFun := fun ab =>
          let p : Fin N × Fin N := if ab.1.1.val < ab.2.1.val then (ab.1.1, ab.2.1) else (ab.2.1, ab.1.1)
          have hp_lt : p.1.val < p.2.val := by
            dsimp [p]
            split_ifs with hlt
            · exact hlt
            · dsimp only
              have hne : ab.1.1 ≠ ab.2.1 := fun h =>
                (Finset.mem_compl.mp ab.2.2) (h ▸ ab.1.2)
              have hne_v : ab.1.1.val ≠ ab.2.1.val := fun h => hne (Fin.ext h)
              omega
          let r₀ := e_idx.symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_lt⟩⟩
          ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, by
            rw [e_idx.apply_symm_apply]
            dsimp [p, gateCrossesCut]
            split_ifs with hlt <;> simp [ab.1.2, Finset.mem_compl.mp ab.2.2]⟩⟩
        left_inv := fun ⟨r, hr⟩ => by
          apply Subtype.ext; dsimp only
          have hp_lt : (e_idx r).1.1.val < (e_idx r).1.2.val :=
            (Finset.mem_filter.mp (e_idx r).2).2
          by_cases hp1 : (e_idx r).1.1 ∈ S
          · simp only [dif_pos hp1, if_pos hp_lt, Prod.mk.eta, Subtype.coe_eta, e_idx.symm_apply_apply]
          · have hnot : ¬ (e_idx r).1.2.val < (e_idx r).1.1.val := not_lt.mpr hp_lt.le
            simp only [dif_neg hp1, if_neg hnot, Prod.mk.eta, Subtype.coe_eta, e_idx.symm_apply_apply]
        right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
          have hv_not : v ∉ S := Finset.mem_compl.mp hv
          dsimp only
          by_cases hlt : u.val < v.val
          · simp [hlt, e_idx.apply_symm_apply, hu]
          · simp [hlt, e_idx.apply_symm_apply, hv_not] }
    rw [← Fintype.card_coe, Fintype.card_congr e_cut, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe]

end BipartiteChoiPurity

#print axioms orthProj_norm_ge_and_compl_le_of_mem
#print axioms choiProjectorDist_sq_eq_and_le_one
#print axioms choiProjectorDist_le_sqrt_one_sub_chordal
#print axioms tenthPlateauOnset_le_of_choiProjectorDist_gt_chordal
#print axioms exists_unitary_dist_tenth_choiProjectorDist_eq_and_chord_gt_one
#print axioms angular_expSum_meanSquare_le
#print axioms intervalIntegral_orthProj_choi_le
#print axioms projectorNorm_past_matchgate_onset_and_occupation
#print axioms collectiveEnergyGap_le_pigeonhole
#print axioms gaussian_prefix_past_matchgate_ae
#print axioms exists_pauliRotation_twoQubitCircuit
#print axioms pureTensorPower_mem_circuitChoiSubspace_of_le
#print axioms choiProjectorDist_eq_zero_of_mul_le
#print axioms choiProjectorDist_past_matchgate_phase_transition
#print axioms bipartiteChoiPurity_compl_eq
#print axioms bipartiteChoiPurity_ge_of_crossCutGateCount
#print axioms universal_bipartiteChoiPurity_ge
#print axioms sum_allCuts_crossCutGateCount_eq
#print axioms sum_balancedCuts_crossCutGateCount_eq
#print axioms gateCount_ge_of_balancedCuts_purity_lt
#print axioms exists_reversalCircuit_saturates_all_prefixCuts
#print axioms exists_completePairCircuit_crosses_all_cuts

end
end GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau

