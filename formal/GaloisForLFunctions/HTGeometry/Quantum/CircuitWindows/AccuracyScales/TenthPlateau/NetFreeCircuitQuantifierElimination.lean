import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.SemialgebraicCircuitComplexity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.FiniteCertificates.MatrixLevels
import GaloisForLFunctions.HTGeometry.HaferkampSpecialUnitaryPhase

/-! # Net-free quantifier elimination, unconstrained Cayley gate charts, and budget dichotomy at `1 / 10`

This module eliminates both discrete `ε`-net cardinality `K` and curved gate-manifold equality
constraints from semi-algebraic circuit-approximation bands along `1`D polynomial matrix curves:

1. **Two-chart global unconstrained Cayley gate parameterization (`continuousCircuit_approx_iff_two_unconstrained_cayley_charts`):**
   - Replaces the `32 * j + 2` constrained `S^1 × (SU(4))^j` variables and `18 * j + 1` polynomial
     manifold equations of `continuousCircuit_approx_iff_exists_mvPolynomial_system` by a two-chart
     (`b : Bool`) global rational parameterization over `ℝ^(16 * j + 1)` (`CayleyGateParam j`,
     `1` real phase parameter plus `16` skew-Hermitian coordinates per gate) with **zero** equality
     constraints and `2^N` pure nonnegativity inequalities of `t`-degree `≤ 2^(N + 1) * L` and
     `ξ`-degree `≤ 2^(N + 2) * (2 * j + 1)`.
   - Global surjectivity with `2` charts (rather than `2^j`) is achieved by `5`-point eigenvalue
     avoidance (`fiveCirclePt : Fin 5 → ℂ` vs. `natDegree(charpoly G_r) = 4 < 5`), absorbing all `j`
     per-gate phase shifts into the outer `S^1` scalar covered by the two antipodal stereographic
     charts `±((1 - u^2) + 2 i u) / (1 + u^2)`.
2. **Net-free `1`D quantifier-eliminated band stratification (`continuous_band_frontier_convex_partition`,
   `netFree_polyCurve_band_convex_cover_and_gaussian_bound`):**
   - Any continuous `f : ℝ → ℝ` whose strict superlevel frontiers `frontier {e₀ < f}` and
     `frontier {e₁ < f}` (`e₀ ≤ e₁`) have cardinalities `≤ M₀` and `≤ M₁` admits a partition of
     `{t | f t ∈ Ioc e₀ e₁} \ frontier {e₁ < f}` into at most `M₀ + M₁ + 1` pairwise-disjoint open
     convex intervals and of `{t | f t ∈ Ioc e₀ e₁}` into at most `M₀ + 2 * M₁ + 1` pairwise-disjoint
     convex sets, with `gaussianReal 0 1` measure `≤ (M₀ + M₁ + 1) * δ / (√(2 π) * c)` under right
     Dini slope `≥ c > 0`.
   - Specializing the universal projected epigraph certificate `distance_epigraph_certified` along
     any degree-`≤ L` polynomial matrix curve `evalPolyMatrix P_re P_im t` bounds both frontiers by
     `netFreeEpigraphDegreeConstant N s * L`, completely independent of `δ`, `e₀`, `P_re`, `P_im`,
     and with **zero** `ε`-nets.
3. **`1`-gate `ε`-net blowup vs. quantifier-elimination budget dichotomy (`oneGate_epsNet_metric_blowup`,
   `semialgebraic_charpoly_budget_threshold_dichotomy`):**
   - Any `ε`-net (`ε > 0`) for `phaseCircuitMatrixImageAtMost N 1` (`N ≥ 2`) requires at least
     `(⌊1 / (3 * ε)⌋ + 1)^3 > 1 / (27 * ε^3)` centers, so at quadratic micro-collar width
     `δ = 2^(-b * N^2)` (`b ≥ 1`, `N ≥ 3`) and `ε = δ / 2`, `K ≥ 2^(3 * b * N^2 - 6)` and
     `K * δ ≥ 2^(2 * b * N^2 - 6)` already diverge at `j = 1` gate.
   - By contrast, the semi-algebraic quantifier-elimination degree scale
     `B_SA(N, j, C) = (2^(N + 1) * (j + 1))^(C * j)` satisfies `B_SA * 2^(-b * N^2) ≤ 2^(-(b * N^2) / 2)`
     for all `j ≤ (b * N) / (4 * C)` (`j + 1 ≤ 2^(N - 1)`), diverges (`≥ 2^(b * N)`) for all
     `j ≥ (b * N + C - 1) / C`, while `gaussian_subhilbert_criticalHeight_tenth_band_prob_zero` clears
     the `1`D Pauli chain identically (`= 0`) up to `j ≤ 2^N / (7 * (N + 1))`. -/

open Set Filter MeasureTheory ProbabilityTheory Real Topology Matrix NormedSpace
open scoped Matrix.Norms.L2Operator ENNReal NNReal ComplexConjugate BigOperators ComplexOrder
namespace GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
open SharpOccupation SharpOccupation.FiniteRecords MaximumIntervals
open WeakBonds PrescribedTimes SpanningDensity.FixedHorizon
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw GaloisForLFunctions.RHTower
noncomputable section

private abbrev Config (N : ℕ) := Fin N → Bool

/-! ## Section 1: Two-chart global unconstrained Cayley gate parameterization -/

/-- Unconstrained real coordinate index for a `4 × 4` skew-Hermitian matrix `K ∈ u(4)`
(`4` imaginary diagonal entries plus `6` complex strictly upper-triangular entries; `card = 16`). -/
abbrev SkewHerm4Param := Fin 4 ⊕ (UpperTriFin4 × Bool)

/-- Unconstrained real coordinate index for `1` stereographic `S^1` parameter plus `j`
skew-Hermitian `u(4)` gate generators (`Fintype.card = 16 * j + 1`). -/
abbrev CayleyGateParam (j : ℕ) := Unit ⊕ (Fin j × SkewHerm4Param)

/-- Specialization of `MvPolynomial (Unit ⊕ CayleyGateParam j) ℝ` at a fixed scalar `t : ℝ`
into unconstrained gate-only polynomials `MvPolynomial (CayleyGateParam j) ℝ`. -/
def specializeCayleyTimeMvPoly {j : ℕ} (t : ℝ) :
    MvPolynomial (Unit ⊕ CayleyGateParam j) ℝ →+* MvPolynomial (CayleyGateParam j) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ => MvPolynomial.C t) MvPolynomial.X)

private def fin4EquivBoolPairQE : Fin 4 ≃ Bool × Bool where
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

private def mvPolyComplexReQE {σ : Type*} (q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d).re

private theorem mvPolyComplexReQE_props {σ : Type*} (q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (mvPolyComplexReQE q) =
      (MvPolynomial.eval (fun v => (x v : ℂ)) q).re ∧
    (mvPolyComplexReQE q).totalDegree ≤ q.totalDegree ∧
    ∀ v : σ, (mvPolyComplexReQE q).degreeOf v ≤ q.degreeOf v := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · unfold mvPolyComplexReQE
    rw [map_sum, MvPolynomial.eval_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial]
    have hprod_real : (∏ v ∈ d.support, (x v : ℂ) ^ d v) =
        ((∏ v ∈ d.support, x v ^ d v : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  · unfold mvPolyComplexReQE
    refine (MvPolynomial.totalDegree_finsetSum q.support _).trans (Finset.sup_le fun d hd => ?_)
    exact (MvPolynomial.totalDegree_monomial_le d _).trans (MvPolynomial.le_totalDegree hd)
  · unfold mvPolyComplexReQE
    refine (MvPolynomial.degreeOf_sum_le v q.support _).trans (Finset.sup_le fun d hd => ?_)
    rw [MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm_eq : m = d := by
      by_cases hr : (q.coeff d).re = 0
      · simp [hr] at hm
      · rwa [MvPolynomial.support_monomial, if_neg hr, Finset.mem_singleton] at hm
    subst hm_eq
    exact MvPolynomial.le_degreeOf_of_mem_support v hd

private theorem mvTotalDegree_negQE {σ R : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree = p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_neg]

private theorem det_mvPoly_totalDegree_leQE {σ ι : Type*} [Fintype ι] [DecidableEq ι]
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
      mvTotalDegree_negQE]
    exact hprod

private theorem adjugate_mvPoly_totalDegree_leQE {σ : Type*}
    (M : Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial σ ℂ))
    (hM : ∀ p q : Bool × Bool, (M p q).totalDegree ≤ 1)
    (p q : Bool × Bool) :
    (Matrix.adjugate M p q).totalDegree ≤ 3 := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ_p _ => ?_)
  let M' := M.updateRow q (Pi.single p 1)
  have hprod : (∏ l : Bool × Bool, M' (σ_p l) l).totalDegree ≤ 3 := by
    let l₀ : Bool × Bool := σ_p.symm q
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀)]
    have hl₀_deg : (M' (σ_p l₀) l₀).totalDegree = 0 := by
      have hσ : σ_p l₀ = q := σ_p.apply_symm_apply q
      dsimp only [M']
      rw [hσ, Matrix.updateRow_self]
      by_cases hp : l₀ = p
      · subst hp; simp
      · simp [Pi.single_eq_of_ne hp]
    have herase_deg : (∏ l ∈ Finset.univ.erase l₀, M' (σ_p l) l).totalDegree ≤ 3 := by
      have hcard3 : (Finset.univ.erase l₀).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ]
        decide
      calc (∏ l ∈ Finset.univ.erase l₀, M' (σ_p l) l).totalDegree
          ≤ ∑ l ∈ Finset.univ.erase l₀, (M' (σ_p l) l).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _l ∈ Finset.univ.erase l₀, 1 := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hne_l₀ : l ≠ l₀ := Finset.ne_of_mem_erase hl
            have hσ_ne : σ_p l ≠ q := fun heq =>
              hne_l₀ (by dsimp [l₀]; rw [← heq, σ_p.symm_apply_apply])
            dsimp only [M']
            rw [Matrix.updateRow_ne hσ_ne]
            exact hM (σ_p l) l
        _ = 3 := by rw [Finset.sum_const, hcard3]; rfl
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ_p) with hs | hs
  · rw [hs, Units.val_one, Int.cast_one, one_mul]; exact hprod
  · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      mvTotalDegree_negQE]
    exact hprod

private theorem charpoly_deg_finsetSum_leQE {α_s A : Type*} [AddCommMonoid A]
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

private theorem charpoly_abstract_coeff_boundQE {ι A : Type*} [Fintype ι] [DecidableEq ι]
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
        refine charpoly_deg_finsetSum_leQE deg hdeg0 hdeg_add _ _ _ fun uv _ => ?_
        exact (hdeg_mul _ _).trans
          (by have := hf a (Finset.mem_insert_self a s) uv.1; have := ih_s uv.2; omega)
  have hsign_coeff (u : ℤˣ) (P : Polynomial A) :
      deg ((((u : ℤ) : Polynomial A) * P).coeff m) ≤ deg (P.coeff m) := by
    rcases Int.units_eq_one_or u with hs | hs
    · rw [hs, Units.val_one, Int.cast_one, one_mul]
    · rw [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        Polynomial.coeff_neg, hdeg_neg]
  rw [Matrix.charpoly, Matrix.det_apply', Polynomial.finsetSum_coeff]
  refine charpoly_deg_finsetSum_leQE deg hdeg0 hdeg_add _ _ _ fun σ _ => ?_
  refine (hsign_coeff (Equiv.Perm.sign σ) (∏ i : ι, M.charmatrix (σ i) i)).trans ?_
  simpa only [Finset.card_univ] using
    hprod Finset.univ (fun i => M.charmatrix (σ i) i) (fun i _ => hentry (σ i) i) m

private theorem charpoly_mvPoly_coeff_totalDegree_leQE {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℂ)) (d_tot : ℕ)
    (htot : ∀ i j : ι, (M i j).totalDegree ≤ d_tot) (m : ℕ) :
    ((M.charpoly).coeff m).totalDegree ≤ Fintype.card ι * d_tot :=
  charpoly_abstract_coeff_boundQE M MvPolynomial.totalDegree MvPolynomial.totalDegree_zero
    MvPolynomial.totalDegree_one mvTotalDegree_negQE MvPolynomial.totalDegree_add
    MvPolynomial.totalDegree_mul d_tot htot m

private theorem charpoly_mvPoly_coeff_degreeOf_leQE {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ ℂ)) (d_var : ℕ) (v : σ)
    (hvar : ∀ i j : ι, (M i j).degreeOf v ≤ d_var) (m : ℕ) :
    ((M.charpoly).coeff m).degreeOf v ≤ Fintype.card ι * d_var :=
  charpoly_abstract_coeff_boundQE M (MvPolynomial.degreeOf v) (MvPolynomial.degreeOf_zero v)
    (MvPolynomial.degreeOf_one v) (MvPolynomial.degreeOf_neg v) (MvPolynomial.degreeOf_add_le v)
    (MvPolynomial.degreeOf_mul_le v) d_var hvar m

private def specCayleyTimeComplexHom {j : ℕ} (t₀ : ℝ) :
    MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ →+* MvPolynomial (CayleyGateParam j) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun _ => MvPolynomial.C (t₀ : ℂ)) MvPolynomial.X)

private theorem specCayleyTimeMvPoly_comm_re {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :
    specializeCayleyTimeMvPoly t₀ (mvPolyComplexReQE q) =
      mvPolyComplexReQE (specCayleyTimeComplexHom t₀ q) := by
  classical
  let JVar := Unit ⊕ CayleyGateParam j
  ext d
  conv_lhs =>
    unfold mvPolyComplexReQE
    rw [map_sum]
  have hmon (m : JVar →₀ ℕ) (z : ℂ) :
      specializeCayleyTimeMvPoly t₀ (MvPolynomial.monomial m z.re) =
        mvPolyComplexReQE (specCayleyTimeComplexHom t₀ (MvPolynomial.monomial m z)) := by
    have hprod_R : specializeCayleyTimeMvPoly t₀ (MvPolynomial.monomial m z.re) =
        MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
          (z.re * t₀ ^ m (.inl ())) := by
      unfold specializeCayleyTimeMvPoly
      rw [MvPolynomial.eval₂Hom_monomial]
      have hfinsupp : (m.prod fun u k =>
          (Sum.elim (fun _ : Unit => MvPolynomial.C t₀) MvPolynomial.X u :
            MvPolynomial (CayleyGateParam j) ℝ) ^ k) =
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
                (MvPolynomial.X v : MvPolynomial (CayleyGateParam j) ℝ) ^ (m (.inr v)) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [Finsupp.comapDomain_apply]
          rw [hmon_one]
          let emb_r : CayleyGateParam j ↪ JVar := ⟨Sum.inr, Sum.inr_injective⟩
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
    have hprod_C : specCayleyTimeComplexHom t₀ (MvPolynomial.monomial m z) =
        MvPolynomial.monomial (m.comapDomain Sum.inr (Sum.inr_injective.injOn))
          (z * (t₀ : ℂ) ^ m (.inl ())) := by
      unfold specCayleyTimeComplexHom
      rw [MvPolynomial.eval₂Hom_monomial]
      have hfinsupp : (m.prod fun u k =>
          (Sum.elim (fun _ : Unit => MvPolynomial.C (t₀ : ℂ)) MvPolynomial.X u :
            MvPolynomial (CayleyGateParam j) ℂ) ^ k) =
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
                (MvPolynomial.X v : MvPolynomial (CayleyGateParam j) ℂ) ^ (m (.inr v)) := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [Finsupp.comapDomain_apply]
          rw [hmon_one]
          let emb_r : CayleyGateParam j ↪ JVar := ⟨Sum.inr, Sum.inr_injective⟩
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
    unfold mvPolyComplexReQE
    by_cases hw0 : z * (t₀ : ℂ) ^ m (.inl ()) = 0
    · rw [hw0] at hre_z ⊢
      simp [← hre_z]
    · rw [MvPolynomial.support_monomial, if_neg hw0, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, if_pos rfl, hre_z]
  have hre_add (p₁ p₂ : MvPolynomial (CayleyGateParam j) ℂ) :
      (mvPolyComplexReQE (p₁ + p₂)).coeff d =
        (mvPolyComplexReQE p₁).coeff d + (mvPolyComplexReQE p₂).coeff d := by
    have hc (p : MvPolynomial (CayleyGateParam j) ℂ) :
        (mvPolyComplexReQE p).coeff d = (p.coeff d).re := by
      unfold mvPolyComplexReQE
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
  have hre_sum {α_i : Type} (s : Finset α_i) (f : α_i → MvPolynomial (CayleyGateParam j) ℂ) :
      (mvPolyComplexReQE (∑ a ∈ s, f a)).coeff d =
        ∑ a ∈ s, (mvPolyComplexReQE (f a)).coeff d := by
    classical
    induction s using Finset.induction_on with
    | empty => unfold mvPolyComplexReQE; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hre_add, ih]
  have hq_eq : q = ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m) := q.as_sum
  conv_rhs => rw [hq_eq, map_sum]
  rw [MvPolynomial.coeff_sum, hre_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [hmon m (q.coeff m)]

private theorem specCayleyTimeComplexHom_rename {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (CayleyGateParam j) ℂ) :
    specCayleyTimeComplexHom t₀ (MvPolynomial.rename Sum.inr q) = q := by
  induction q using MvPolynomial.induction_on with
  | C z => simp [specCayleyTimeComplexHom]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X p v ih =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih]
      simp [specCayleyTimeComplexHom]

private theorem specCayleyTimeComplexHom_conj {j : ℕ} (t₀ : ℝ)
    (q : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :
    specCayleyTimeComplexHom t₀ (MvPolynomial.map (starRingEnd ℂ) q) =
      MvPolynomial.map (starRingEnd ℂ) (specCayleyTimeComplexHom t₀ q) := by
  induction q using MvPolynomial.induction_on with
  | C z => simp [specCayleyTimeComplexHom]
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p u ih =>
      rw [map_mul, MvPolynomial.map_X, map_mul, ih, map_mul, map_mul]
      congr 1
      rcases u with ⟨⟩ | v <;> simp [specCayleyTimeComplexHom]

private theorem list_prod_matrix_mapQE {ι R₁ R₂ : Type*} [Fintype ι] [DecidableEq ι]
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

private theorem map_adjugateQE {ι R₁ R₂ : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R₁] [CommRing R₂] (f : R₁ →+* R₂) (M : Matrix ι ι R₁) :
    (Matrix.adjugate M).map f = Matrix.adjugate (M.map f) := by
  ext i j
  rw [Matrix.map_apply, Matrix.adjugate_apply, Matrix.adjugate_apply, RingHom.map_det,
    RingHom.mapMatrix_apply]
  congr 1
  ext k l
  by_cases hk : k = j
  · subst hk
    rw [Matrix.map_apply, Matrix.updateRow_self, Matrix.updateRow_self]
    by_cases hi : l = i
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  · rw [Matrix.map_apply, Matrix.updateRow_ne hk, Matrix.updateRow_ne hk, Matrix.map_apply]

private theorem det_one_add_ne_zero_of_skewHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) : (1 + K).det ≠ 0 := by
  let S : Matrix ι ι ℂ := Kᴴ * K
  have hS_herm : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self K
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
    have hpsd : (K * U)ᴴ * (K * U) = Matrix.diagonal (fun j => (lam j : ℂ)) := by
      calc (K * U)ᴴ * (K * U) = Uᴴ * (Kᴴ * K) * U := by
            rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]
        _ = Matrix.diagonal (fun j => (lam j : ℂ)) := hconj_S
    have hd := (Matrix.posSemidef_conjTranspose_mul_self (K * U)).diag_nonneg (i := i)
    rw [hpsd, Matrix.diagonal_apply_eq] at hd
    simpa only [Complex.ofReal_re] using (Complex.nonneg_iff.mp hd).1
  have h1S_spec : 1 + S = U * Matrix.diagonal (fun i => ((1 + lam i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [← hU_us, hS_spec]
    ext a b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, ← Finset.sum_add_distrib, Complex.ofReal_add,
      Complex.ofReal_one]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hdet_1S : (1 + S).det ≠ 0 := by
    rw [h1S_spec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hdet_U : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hU_us, Matrix.det_one]
    have hreord : U.det * (∏ i : ι, ((1 + lam i : ℝ) : ℂ)) * (star U).det =
        (U.det * (star U).det) * ∏ i : ι, ((1 + lam i : ℝ) : ℂ) := by ring
    rw [hreord, hdet_U, one_mul]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    exact Complex.ofReal_ne_zero.mpr (by linarith only [hlam_nn i])
  have hprod_eq : (1 + K)ᴴ * (1 + K) = 1 + S := by
    dsimp only [S]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    calc (1 + Kᴴ) * (1 + K)
        = (1 - K) * (1 + K) := by rw [hK]; abel_nf
      _ = 1 - K * K := by noncomm_ring
      _ = 1 + (-K) * K := by noncomm_ring
      _ = 1 + Kᴴ * K := by rw [hK]
  intro hdet0
  apply hdet_1S
  rw [← hprod_eq, Matrix.det_mul, hdet0, mul_zero]

private theorem cayley_adjugate_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℂ} (hK : Kᴴ = -K) :
    ((1 + K).det)⁻¹ • ((1 - K) * Matrix.adjugate (1 + K)) ∈ Matrix.unitaryGroup ι ℂ := by
  let d := (1 + K).det
  have hd : d ≠ 0 := det_one_add_ne_zero_of_skewHerm hK
  let adj := Matrix.adjugate (1 + K)
  have hmul_adj : (1 + K) * adj = d • 1 := Matrix.mul_adjugate (1 + K)
  have hadj_mul : adj * (1 + K) = d • 1 := Matrix.adjugate_mul (1 + K)
  have h1K_comm : (1 + K) * (1 - K) = (1 - K) * (1 + K) := by noncomm_ring
  have hN_comm : (1 - K) * adj = adj * (1 - K) := by
    have hL : (1 + K) * ((1 - K) * adj) = (1 + K) * (adj * (1 - K)) := by
      calc (1 + K) * ((1 - K) * adj)
          = ((1 - K) * (1 + K)) * adj := by rw [← mul_assoc, h1K_comm]
        _ = (1 - K) * (d • 1) := by rw [mul_assoc, hmul_adj]
        _ = (d • 1) * (1 - K) := by simp
        _ = (1 + K) * (adj * (1 - K)) := by rw [← hmul_adj, mul_assoc]
    calc (1 - K) * adj
        = d⁻¹ • ((adj * (1 + K)) * ((1 - K) * adj)) := by
            rw [hadj_mul, Matrix.smul_mul, one_mul, inv_smul_smul₀ hd]
      _ = d⁻¹ • (adj * ((1 + K) * ((1 - K) * adj))) := by rw [mul_assoc adj]
      _ = d⁻¹ • (adj * ((1 + K) * (adj * (1 - K)))) := by rw [hL]
      _ = d⁻¹ • ((adj * (1 + K)) * (adj * (1 - K))) := by rw [← mul_assoc adj]
      _ = adj * (1 - K) := by rw [hadj_mul, Matrix.smul_mul, one_mul, inv_smul_smul₀ hd]
  have hstar_1pK : (1 + K)ᴴ = 1 - K := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hK, sub_eq_add_neg]
  have hstar_1mK : (1 - K)ᴴ = 1 + K := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hK, sub_neg_eq_add]
  have hadj_star_mul : adjᴴ * (1 - K) = star d • 1 := by
    have hc := congrArg Matrix.conjTranspose hmul_adj
    rwa [Matrix.conjTranspose_mul, hstar_1pK, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one] at hc
  rw [Matrix.mem_unitaryGroup_iff']
  change (d⁻¹ • ((1 - K) * adj))ᴴ * (d⁻¹ • ((1 - K) * adj)) = 1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hstar_1mK,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hprod : (adjᴴ * (1 + K)) * ((1 - K) * adj) = (d * star d) • (1 : Matrix ι ι ℂ) := by
    calc (adjᴴ * (1 + K)) * ((1 - K) * adj)
        = adjᴴ * ((1 + K) * (adj * (1 - K))) := by rw [hN_comm]; simp only [mul_assoc]
      _ = adjᴴ * (((1 + K) * adj) * (1 - K)) := by simp only [mul_assoc]
      _ = adjᴴ * ((d • 1) * (1 - K)) := by rw [hmul_adj]
      _ = d • (adjᴴ * (1 - K)) := by simp
      _ = (d * star d) • 1 := by rw [hadj_star_mul, smul_smul]
  rw [hprod, smul_smul]
  have hscalar : star d⁻¹ * d⁻¹ * (d * star d) = 1 := by
    rw [star_inv₀]
    have hsd : star d ≠ 0 := star_ne_zero.mpr hd
    calc (star d)⁻¹ * d⁻¹ * (d * star d)
        = ((star d)⁻¹ * star d) * (d⁻¹ * d) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsd, inv_mul_cancel₀ hd, mul_one]
  rw [hscalar, one_smul]

private def fiveCirclePt : Fin 5 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => Complex.I
  | ⟨3, _⟩ => -Complex.I
  | ⟨4, _⟩ => ⟨3 / 5, 4 / 5⟩

private theorem fiveCirclePt_norm_and_neg_inj :
    (∀ m : Fin 5, ‖fiveCirclePt m‖ = 1) ∧
    Function.Injective (fun m : Fin 5 => -fiveCirclePt m) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq => ?_⟩
  · rcases i with _ | _ | _ | _ | _ | i
    · exact norm_one
    · change ‖(-1 : ℂ)‖ = 1; simp
    · exact Complex.norm_I
    · change ‖(-Complex.I : ℂ)‖ = 1; simp
    · change ‖(⟨3 / 5, 4 / 5⟩ : ℂ)‖ = 1
      rw [Complex.norm_def]
      have hns : Complex.normSq (⟨3 / 5, 4 / 5⟩ : ℂ) = 1 := by
        simp [Complex.normSq_apply]; norm_num
      rw [hns, Real.sqrt_one]
    · omega
  · have htag : ∀ m : Fin 5,
        5 * (fiveCirclePt m).re + 10 * (fiveCirclePt m).im =
          if m.val = 0 then 5 else if m.val = 1 then -5 else if m.val = 2 then 10
          else if m.val = 3 then -10 else 11 := by
      rintro ⟨i, hi⟩
      rcases i with _ | _ | _ | _ | _ | i
      · dsimp [fiveCirclePt]; norm_num
      · dsimp [fiveCirclePt]; norm_num
      · dsimp [fiveCirclePt]; norm_num
      · dsimp [fiveCirclePt]; norm_num
      · dsimp [fiveCirclePt]; norm_num
      · omega
    have heq' := neg_inj.mp heq
    have hval_eq :
        5 * (fiveCirclePt ⟨i₁, hi₁⟩).re + 10 * (fiveCirclePt ⟨i₁, hi₁⟩).im =
          5 * (fiveCirclePt ⟨i₂, hi₂⟩).re + 10 * (fiveCirclePt ⟨i₂, hi₂⟩).im := by
      rw [heq']
    rw [htag ⟨i₁, hi₁⟩, htag ⟨i₂, hi₂⟩] at hval_eq
    dsimp only at hval_eq
    apply Fin.ext
    dsimp only
    split_ifs at hval_eq <;> norm_num at hval_eq <;> omega

private theorem exists_fivePoint_cayley_of_unitary
    (G : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    ∃ (m : Fin 5) (K : Matrix (Bool × Bool) (Bool × Bool) ℂ),
      Kᴴ = -K ∧
      G = fiveCirclePt m • (((1 + K).det)⁻¹ • ((1 - K) * Matrix.adjugate (1 + K))) := by
  classical
  obtain ⟨hpt_norm, hneg_inj⟩ := fiveCirclePt_norm_and_neg_inj
  have heval_char (μ : ℂ) : G.charpoly.eval μ = (μ • (1 : Matrix _ _ ℂ) - G).det := by
    change Polynomial.evalRingHom μ G.charmatrix.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext p q
    rw [Matrix.map_apply, Matrix.charmatrix_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
  have hex_m : ∃ m : Fin 5, (1 + (fiveCirclePt m)⁻¹ • G).det ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hmem_roots (m : Fin 5) : -fiveCirclePt m ∈ G.charpoly.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots G.charpoly_monic.ne_zero,
        Polynomial.IsRoot.def, heval_char]
      have hω_ne : fiveCirclePt m ≠ 0 := by
        intro h0; have := hpt_norm m; rw [h0, norm_zero] at this; norm_num at this
      have hrel : (-fiveCirclePt m) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) - G =
          (-fiveCirclePt m) • (1 + (fiveCirclePt m)⁻¹ • G) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (G p q) * (mul_inv_cancel₀ hω_ne)
      rw [hrel, Matrix.det_smul, hall0 m, mul_zero]
    have hsub : Finset.univ.image (fun m : Fin 5 => -fiveCirclePt m) ⊆ G.charpoly.roots.toFinset := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      exact hmem_roots m
    have hcard_img : (Finset.univ.image (fun m : Fin 5 => -fiveCirclePt m)).card = 5 := by
      rw [Finset.card_image_of_injective _ hneg_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_roots : G.charpoly.roots.toFinset.card ≤ 4 := by
      calc G.charpoly.roots.toFinset.card
          ≤ Multiset.card G.charpoly.roots := Multiset.toFinset_card_le _
        _ ≤ G.charpoly.natDegree := Polynomial.card_roots' G.charpoly
        _ = Fintype.card (Bool × Bool) := Matrix.charpoly_natDegree_eq_dim G
        _ = 4 := by decide
    have hle := (Finset.card_le_card hsub).trans hcard_roots
    omega
  obtain ⟨m, hdet_ne⟩ := hex_m
  let ω := fiveCirclePt m
  have hω_norm : ‖ω‖ = 1 := hpt_norm m
  have hω_ne : ω ≠ 0 := by intro h0; rw [h0, norm_zero] at hω_norm; norm_num at hω_norm
  have hω_inv_norm : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω_norm, inv_one]
  have hstar_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      one_pow, Complex.ofReal_one]
  let U : Matrix (Bool × Bool) (Bool × Bool) ℂ := ω⁻¹ • G
  have hG_eq : G = ω • U := by dsimp only [U]; rw [smul_inv_smul₀ hω_ne]
  have hU_su : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hGu : Gᴴ * G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG
    rw [hGu, hstar_mul_unit hω_inv_norm, one_smul]
  have hU_us : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hGu : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG
    have hωu : ω⁻¹ * star ω⁻¹ = 1 := by rw [mul_comm]; exact hstar_mul_unit hω_inv_norm
    rw [hGu, hωu, one_smul]
  let d_U := (1 + U).det
  have hd_U : d_U ≠ 0 := hdet_ne
  let inv_mat : Matrix (Bool × Bool) (Bool × Bool) ℂ := d_U⁻¹ • Matrix.adjugate (1 + U)
  have hmul_inv : (1 + U) * inv_mat = 1 := by
    dsimp only [inv_mat]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hd_U, one_smul]
  have hinv_mul : inv_mat * (1 + U) = 1 := by
    dsimp only [inv_mat]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hd_U, one_smul]
  have hU_comm_inv : U * inv_mat = inv_mat * U := by
    have h1 : (1 + U) * (U * inv_mat) = (1 + U) * (inv_mat * U) := by
      calc (1 + U) * (U * inv_mat)
          = (U * (1 + U)) * inv_mat := by noncomm_ring
        _ = U * ((1 + U) * inv_mat) := by rw [mul_assoc]
        _ = U := by rw [hmul_inv, mul_one]
        _ = ((1 + U) * inv_mat) * U := by rw [hmul_inv, one_mul]
        _ = (1 + U) * (inv_mat * U) := by rw [mul_assoc]
    calc U * inv_mat
        = (inv_mat * (1 + U)) * (U * inv_mat) := by rw [hinv_mul, one_mul]
      _ = inv_mat * ((1 + U) * (U * inv_mat)) := by rw [mul_assoc inv_mat]
      _ = inv_mat * ((1 + U) * (inv_mat * U)) := by rw [h1]
      _ = (inv_mat * (1 + U)) * (inv_mat * U) := by rw [← mul_assoc inv_mat]
      _ = inv_mat * U := by rw [hinv_mul, one_mul]
  let K : Matrix (Bool × Bool) (Bool × Bool) ℂ := (1 - U) * inv_mat
  have hK_comm : K = inv_mat * (1 - U) := by
    dsimp only [K]
    rw [sub_mul, one_mul, mul_sub, mul_one, hU_comm_inv]
  have hinv_star : inv_matᴴ = U * inv_mat := by
    have h1 : (1 + Uᴴ) * (U * inv_mat) = 1 := by
      calc (1 + Uᴴ) * (U * inv_mat)
          = ((1 + Uᴴ) * U) * inv_mat := by rw [← mul_assoc]
        _ = (U + Uᴴ * U) * inv_mat := by rw [add_mul, one_mul]
        _ = (1 + U) * inv_mat := by rw [hU_su, add_comm]
        _ = 1 := hmul_inv
    have h2 : inv_matᴴ * (1 + Uᴴ) = 1 := by
      have hc := congrArg Matrix.conjTranspose hmul_inv
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hc
    calc inv_matᴴ = inv_matᴴ * ((1 + Uᴴ) * (U * inv_mat)) := by rw [h1, mul_one]
      _ = (inv_matᴴ * (1 + Uᴴ)) * (U * inv_mat) := by rw [← mul_assoc]
      _ = U * inv_mat := by rw [h2, one_mul]
  have hK_skew : Kᴴ = -K := by
    dsimp only [K]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hinv_star, hU_comm_inv]
    calc (inv_mat * U) * (1 - Uᴴ)
        = inv_mat * (U * (1 - Uᴴ)) := by rw [mul_assoc]
      _ = inv_mat * (U - 1) := by rw [mul_sub, mul_one, hU_us]
      _ = -(inv_mat * (1 - U)) := by noncomm_ring
      _ = -((1 - U) * inv_mat) := by rw [← hK_comm]
  have h1pK : 1 + K = (2 : ℂ) • inv_mat := by
    dsimp only [K]
    calc 1 + (1 - U) * inv_mat
        = (1 + U) * inv_mat + (1 - U) * inv_mat := by rw [hmul_inv]
      _ = ((1 + U) + (1 - U)) * inv_mat := by rw [← add_mul]
      _ = (2 : ℂ) • inv_mat := by
          have h2 : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) + U + (1 - U) = (2 : ℂ) • 1 := by
            ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h2, Matrix.smul_mul, one_mul]
  have h1mK : 1 - K = (2 : ℂ) • (U * inv_mat) := by
    dsimp only [K]
    calc 1 - (1 - U) * inv_mat
        = (1 + U) * inv_mat - (1 - U) * inv_mat := by rw [hmul_inv]
      _ = ((1 + U) - (1 - U)) * inv_mat := by rw [← sub_mul]
      _ = (2 : ℂ) • (U * inv_mat) := by
          have h2 : (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) + U - (1 - U) = (2 : ℂ) • U := by
            ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h2, Matrix.smul_mul]
  have hCay_eq : ((1 + K).det)⁻¹ • ((1 - K) * Matrix.adjugate (1 + K)) = U := by
    let U_c := ((1 + K).det)⁻¹ • ((1 - K) * Matrix.adjugate (1 + K))
    have hd_K : (1 + K).det ≠ 0 := det_one_add_ne_zero_of_skewHerm hK_skew
    have hUc_mul : U_c * (1 + K) = 1 - K := by
      dsimp only [U_c]
      rw [Matrix.smul_mul, mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, mul_one,
        smul_smul, inv_mul_cancel₀ hd_K, one_smul]
    have hU_mul : U * (1 + K) = 1 - K := by
      rw [h1pK, Matrix.mul_smul, h1mK]
    have hrinv : (1 + K) * ((2 : ℂ)⁻¹ • (1 + U)) = 1 := by
      rw [h1pK, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, hinv_mul]
    calc U_c = (U_c * (1 + K)) * ((2 : ℂ)⁻¹ • (1 + U)) := by rw [mul_assoc, hrinv, mul_one]
      _ = (U * (1 + K)) * ((2 : ℂ)⁻¹ • (1 + U)) := by rw [hUc_mul, hU_mul]
      _ = U := by rw [mul_assoc, hrinv, mul_one]
  exact ⟨m, K, hK_skew, by rw [hCay_eq, hG_eq]⟩

private theorem circle_two_stereographic_charts {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (b : Bool) (u : ℝ),
      z = (if b then (-1 : ℂ) else 1) *
        ((((1 - u ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (u : ℂ)) * (((1 + u ^ 2 : ℝ) : ℂ)⁻¹)) := by
  have hstereo (w : ℂ) (hw : ‖w‖ = 1) (hre : 0 ≤ w.re) :
      ∃ u : ℝ,
        w = (((1 - u ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (u : ℂ)) * (((1 + u ^ 2 : ℝ) : ℂ)⁻¹) := by
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hw
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg w), one_pow] at h
      simpa only [Complex.normSq_apply, sq] using h
    let u : ℝ := w.im / (1 + w.re)
    have hden : 0 < 1 + w.re := by linarith only [hre]
    have h1pu : 1 + u ^ 2 = 2 / (1 + w.re) := by
      dsimp only [u]
      field_simp [hden.ne']
      linear_combination hsq
    have h1mu : (1 - u ^ 2) / (1 + u ^ 2) = w.re := by
      rw [h1pu]
      dsimp only [u]
      field_simp [hden.ne']
      linear_combination -hsq
    have h2u : (2 * u) / (1 + u ^ 2) = w.im := by
      rw [h1pu]
      dsimp only [u]
      field_simp [hden.ne']
    refine ⟨u, ?_⟩
    apply Complex.ext
    · rw [← Complex.ofReal_inv, Complex.mul_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.add_im, Complex.mul_im]
      linarith only [show (1 - u ^ 2) * (1 + u ^ 2)⁻¹ = w.re by
        rwa [div_eq_mul_inv] at h1mu]
    · rw [← Complex.ofReal_inv, Complex.mul_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.add_im, Complex.mul_im]
      linarith only [show (2 * u) * (1 + u ^ 2)⁻¹ = w.im by
        rwa [div_eq_mul_inv] at h2u]
  by_cases hre : 0 ≤ z.re
  · obtain ⟨u, hu⟩ := hstereo z hz hre
    exact ⟨false, u, by simpa using hu⟩
  · push Not at hre
    obtain ⟨u, hu⟩ := hstereo (-z) (by rw [norm_neg]; exact hz)
      (by rw [Complex.neg_re]; linarith only [hre])
    refine ⟨true, u, ?_⟩
    rw [if_pos rfl, neg_one_mul]
    linear_combination -hu

private def cayleyK_mv (j : ℕ) (r : Fin j) :
    Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (CayleyGateParam j) ℂ) :=
  Matrix.of fun p q =>
    let a := fin4EquivBoolPairQE.symm p
    let b_idx := fin4EquivBoolPairQE.symm q
    if hab : a < b_idx then
      MvPolynomial.X (.inr (r, .inr (⟨(a, b_idx), hab⟩, false))) +
        MvPolynomial.C Complex.I * MvPolynomial.X (.inr (r, .inr (⟨(a, b_idx), hab⟩, true)))
    else if hba : b_idx < a then
      -MvPolynomial.X (.inr (r, .inr (⟨(b_idx, a), hba⟩, false))) +
        MvPolynomial.C Complex.I * MvPolynomial.X (.inr (r, .inr (⟨(b_idx, a), hba⟩, true)))
    else
      MvPolynomial.C Complex.I * MvPolynomial.X (.inr (r, .inl a))

private def cayleyOneAddK_mv (j : ℕ) (r : Fin j) :
    Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (CayleyGateParam j) ℂ) :=
  1 + cayleyK_mv j r

private def cayleyNgate_mv (j : ℕ) (r : Fin j) :
    Matrix (Bool × Bool) (Bool × Bool) (MvPolynomial (CayleyGateParam j) ℂ) :=
  (1 - cayleyK_mv j r) * Matrix.adjugate (cayleyOneAddK_mv j r)

private def cayleyU_mv (j : ℕ) : MvPolynomial (CayleyGateParam j) ℂ :=
  MvPolynomial.X (.inl ())

private def cayleyDgate_mv (j : ℕ) : MvPolynomial (CayleyGateParam j) ℂ :=
  (1 + cayleyU_mv j ^ 2) * ∏ r : Fin j, (cayleyOneAddK_mv j r).det

private def cayleyPhiNum_mv (j : ℕ) (b : Bool) : MvPolynomial (CayleyGateParam j) ℂ :=
  MvPolynomial.C (if b then (-1 : ℂ) else 1) *
    ((1 - cayleyU_mv j ^ 2) + MvPolynomial.C (2 * Complex.I) * cayleyU_mv j)

private def cayleyLiftTimePoly (j : ℕ) (p : Polynomial ℝ) :
    MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ :=
  Polynomial.aeval (MvPolynomial.X (.inl ()) : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ)
    (p.map Complex.ofRealHom)

private def cayleyCurve_mv {N : ℕ} (j : ℕ)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ)) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  Matrix.of fun x y =>
    cayleyLiftTimePoly j (P_re x y) + MvPolynomial.C Complex.I * cayleyLiftTimePoly j (P_im x y)

private def cayleyGateLift_mv {N j : ℕ} (arch : TwoQubitArchitecture N j) (r : Fin j) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  Matrix.of fun x y =>
    if ∀ q : Fin N, q ≠ (arch.sites r).1 → q ≠ (arch.sites r).2 → x q = y q then
      MvPolynomial.rename Sum.inr
        (cayleyNgate_mv j r (x (arch.sites r).1, x (arch.sites r).2)
          (y (arch.sites r).1, y (arch.sites r).2))
    else 0

private def cayleyProd_mv {N j : ℕ} (arch : TwoQubitArchitecture N j) (b : Bool) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  (MvPolynomial.rename (Sum.inr : CayleyGateParam j → Unit ⊕ CayleyGateParam j)
    (cayleyPhiNum_mv j b)) •
    ((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod

private def cayleyDen_mv (j : ℕ) : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ :=
  MvPolynomial.rename Sum.inr (cayleyDgate_mv j)

private def cayleyDenConj_mv (j : ℕ) : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ :=
  MvPolynomial.map (starRingEnd ℂ) (cayleyDen_mv j)

private def cayleyDiff_mv {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ)) (b : Bool) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  cayleyDen_mv j • cayleyCurve_mv j P_re P_im - cayleyProd_mv arch b

private def cayleyDiffStar_mv {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ)) (b : Bool) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  Matrix.of fun x y => MvPolynomial.map (starRingEnd ℂ) (cayleyDiff_mv arch P_re P_im b y x)

private def cayleyGram_mv {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ)) (e : ℝ) (b : Bool) :
    Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :=
  (cayleyDenConj_mv j * cayleyDen_mv j * MvPolynomial.C ((e ^ 2 : ℝ) : ℂ)) •
    (1 : Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ)) -
    cayleyDiffStar_mv arch P_re P_im b * cayleyDiff_mv arch P_re P_im b

private def cayleyIneqSys {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ)) (e : ℝ)
    (b : Bool) (k : Fin (2 ^ N)) : MvPolynomial (Unit ⊕ CayleyGateParam j) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1)) *
    mvPolyComplexReQE (((cayleyGram_mv arch P_re P_im e b).charpoly).coeff (2 ^ N - (k.val + 1)))

private theorem list_prod_mvTotalDegree_leQE {N : ℕ} {σ_v : Type*} (d_step : ℕ)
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

private theorem list_prod_mvTimeDeg_eq_zeroQE {N j : ℕ}
    (L_mat : List (Matrix (Config N) (Config N) (MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ)))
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

private theorem cayleyGate_mv_degree_bounds (j : ℕ) :
    (∀ (r : Fin j) (p q : Bool × Bool), (cayleyNgate_mv j r p q).totalDegree ≤ 4) ∧
    (cayleyDgate_mv j).totalDegree ≤ 4 * j + 2 ∧
    ∀ b : Bool, (cayleyPhiNum_mv j b).totalDegree ≤ 2 := by
  have hK_tot (r : Fin j) (p q : Bool × Bool) : (cayleyK_mv j r p q).totalDegree ≤ 1 := by
    unfold cayleyK_mv
    dsimp only [Matrix.of_apply]
    split_ifs
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [mvTotalDegree_negQE]; simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h1pK_tot (r : Fin j) (p q : Bool × Bool) : (cayleyOneAddK_mv j r p q).totalDegree ≤ 1 := by
    unfold cayleyOneAddK_mv
    rw [Matrix.add_apply]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hK_tot r p q))
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply_ne hpq]
  have h1mK_tot (r : Fin j) (p q : Bool × Bool) : ((1 - cayleyK_mv j r) p q).totalDegree ≤ 1 := by
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · by_cases hpq : p = q
      · subst hpq; simp
      · simp [Matrix.one_apply_ne hpq]
    · rw [mvTotalDegree_negQE]; exact hK_tot r p q
  have hNgate_tot (r : Fin j) (p q : Bool × Bool) : (cayleyNgate_mv j r p q).totalDegree ≤ 4 := by
    unfold cayleyNgate_mv
    rw [Matrix.mul_apply]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
    have h1 := h1mK_tot r p z
    have h2 := adjugate_mvPoly_totalDegree_leQE (cayleyOneAddK_mv j r) (h1pK_tot r) z q
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hu2_tot : (cayleyU_mv j ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow (cayleyU_mv j) 2).trans (by unfold cayleyU_mv; simp)
  have hDgate_tot : (cayleyDgate_mv j).totalDegree ≤ 4 * j + 2 := by
    unfold cayleyDgate_mv
    have h1 : (1 + cayleyU_mv j ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) hu2_tot)
    have h2 : (∏ r : Fin j, (cayleyOneAddK_mv j r).det).totalDegree ≤ 4 * j := by
      calc (∏ r : Fin j, (cayleyOneAddK_mv j r).det).totalDegree
          ≤ ∑ r : Fin j, ((cayleyOneAddK_mv j r).det).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _r : Fin j, 4 := Finset.sum_le_sum fun r _ => by
            simpa using det_mvPoly_totalDegree_leQE (cayleyOneAddK_mv j r) 1 (h1pK_tot r)
        _ = 4 * j := by simp [mul_comm]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine ⟨hNgate_tot, hDgate_tot, fun b => ?_⟩
  unfold cayleyPhiNum_mv
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [mvTotalDegree_negQE]; exact hu2_tot
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    unfold cayleyU_mv
    rw [MvPolynomial.totalDegree_X]
    decide

private theorem cayleyIneqSys_degree_bounds {N j L : ℕ}
    (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (hL : ∀ x y : Config N, (P_re x y).natDegree ≤ L ∧ (P_im x y).natDegree ≤ L)
    (e : ℝ) (b : Bool) (k : Fin (2 ^ N)) :
    (cayleyIneqSys arch P_re P_im e b k).degreeOf (.inl ()) ≤ 2 ^ (N + 1) * L ∧
    ∀ t₀ : ℝ,
      (specializeCayleyTimeMvPoly t₀ (cayleyIneqSys arch P_re P_im e b k)).totalDegree ≤
        2 ^ (N + 2) * (2 * j + 1) := by
  classical
  obtain ⟨hNgate_tot, hDgate_tot, hphi_tot⟩ := cayleyGate_mv_degree_bounds j
  have hDN_eq : Fintype.card (Config N) = 2 ^ N := by simp [Config]
  have hmap_conj_tot {σ_v : Type} (q : MvPolynomial σ_v ℂ) :
      (MvPolynomial.map (starRingEnd ℂ) q).totalDegree ≤ q.totalDegree :=
    MvPolynomial.totalDegree_le_of_support_subset
      (MvPolynomial.support_map_subset (starRingEnd ℂ) q)
  have hmap_conj_deg {σ_v : Type} (v : σ_v) (q : MvPolynomial σ_v ℂ) :
      (MvPolynomial.map (starRingEnd ℂ) q).degreeOf v ≤ q.degreeOf v := by
    rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
    exact Finset.sup_mono (MvPolynomial.support_map_subset (starRingEnd ℂ) q)
  have hlift_tdeg (p : Polynomial ℝ) :
      (cayleyLiftTimePoly j p).degreeOf (.inl ()) ≤ p.natDegree := by
    unfold cayleyLiftTimePoly
    rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
    have hn_lt : n < (p.map Complex.ofRealHom).natDegree + 1 := Finset.mem_range.mp hn
    have hn_le : n ≤ p.natDegree :=
      (Nat.lt_succ_iff.mp hn_lt).trans Polynomial.natDegree_map_le
    rw [Algebra.smul_def ((p.map Complex.ofRealHom).coeff n)
      ((MvPolynomial.X (.inl ()) : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) ^ n),
      MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (by simp [hn_le])
  have hrename_inr_tdeg (q : MvPolynomial (CayleyGateParam j) ℂ) :
      (MvPolynomial.rename Sum.inr q :
        MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ).degreeOf (.inl ()) = 0 := by
    induction q using MvPolynomial.induction_on with
    | C z => simp
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero
          ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ih₁.le ih₂.le))
    | mul_X p v ih =>
        rw [map_mul, MvPolynomial.rename_X, MvPolynomial.degreeOf_mul_X_of_ne _ (by simp), ih]
  have hNprod_tdeg (x y : Config N) :
      (cayleyProd_mv arch b x y).degreeOf (.inl ()) = 0 := by
    unfold cayleyProd_mv
    rw [Matrix.smul_apply, smul_eq_mul]
    have hc0 := hrename_inr_tdeg (cayleyPhiNum_mv j b)
    have hp0 : (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod x y).degreeOf
        (.inl ()) = 0 := by
      refine list_prod_mvTimeDeg_eq_zeroQE _ (fun B hB u_cfg v_cfg => ?_) x y
      rw [List.mem_reverse, List.mem_ofFn] at hB
      obtain ⟨r, rfl⟩ := hB
      unfold cayleyGateLift_mv
      dsimp only [Matrix.of_apply]
      split_ifs
      · exact hrename_inr_tdeg _
      · simp
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega))
  have hD_tdeg : (cayleyDen_mv j).degreeOf (.inl ()) = 0 :=
    hrename_inr_tdeg (cayleyDgate_mv j)
  have hDiff_tdeg (x y : Config N) :
      (cayleyDiff_mv arch P_re P_im b x y).degreeOf (.inl ()) ≤ L := by
    unfold cayleyDiff_mv
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [Matrix.smul_apply, smul_eq_mul]
      have hA_xy : (cayleyCurve_mv j P_re P_im x y).degreeOf (.inl ()) ≤ L := by
        unfold cayleyCurve_mv
        dsimp only [Matrix.of_apply]
        refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
        · exact (hlift_tdeg _).trans (hL x y).1
        · exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ((hlift_tdeg _).trans (hL x y).2)
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)
    · rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg, ← MvPolynomial.degreeOf_eq_sup,
        hNprod_tdeg x y]
      exact Nat.zero_le L
  have hM_tdeg (x y : Config N) :
      (cayleyGram_mv arch P_re P_im e b x y).degreeOf (.inl ()) ≤ 2 * L := by
    unfold cayleyGram_mv
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · rw [Matrix.smul_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy
        rw [Matrix.one_apply_eq, mul_one]
        have hDc : (cayleyDenConj_mv j).degreeOf (.inl ()) = 0 :=
          Nat.eq_zero_of_le_zero
            ((hmap_conj_deg (Sum.inl () : Unit ⊕ CayleyGateParam j)
              (cayleyDen_mv j)).trans_eq hD_tdeg)
        have hDD : (cayleyDenConj_mv j * cayleyDen_mv j).degreeOf (.inl ()) = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega))
        have hDDC : (cayleyDenConj_mv j * cayleyDen_mv j *
            (MvPolynomial.C ((e ^ 2 : ℝ) : ℂ) :
              MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ)).degreeOf
            (Sum.inl () : Unit ⊕ CayleyGateParam j) = 0 :=
          Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans
            (by rw [hDD, MvPolynomial.degreeOf_C]))
        rw [hDDC]; exact Nat.zero_le _
      · simp [Matrix.one_apply_ne hxy]
    · rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_neg, ← MvPolynomial.degreeOf_eq_sup,
        Matrix.mul_apply]
      refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun z _ => ?_)
      have h1 : (cayleyDiffStar_mv arch P_re P_im b x z).degreeOf (.inl ()) ≤ L := by
        unfold cayleyDiffStar_mv
        dsimp only [Matrix.of_apply]
        exact (hmap_conj_deg (Sum.inl () : Unit ⊕ CayleyGateParam j) _).trans (hDiff_tdeg z x)
      have h2 := hDiff_tdeg z y
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)
  refine ⟨?_, fun t₀ => ?_⟩
  · have hchar_t := charpoly_mvPoly_coeff_degreeOf_leQE (cayleyGram_mv arch P_re P_im e b)
      (2 * L) (Sum.inl ()) hM_tdeg (2 ^ N - (k.val + 1))
    rw [hDN_eq] at hchar_t
    have hrew : 2 ^ N * (2 * L) = 2 ^ (N + 1) * L := by rw [pow_succ]; ring
    unfold cayleyIneqSys
    refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
    exact ((mvPolyComplexReQE_props _ (fun _ => 0)).2.2 (Sum.inl ())).trans
      (hchar_t.trans_eq hrew)
  · have hlift_spec (p : Polynomial ℝ) :
        specCayleyTimeComplexHom (j := j) t₀ (cayleyLiftTimePoly j p) =
          MvPolynomial.C (((p.eval t₀ : ℝ) : ℂ)) := by
      unfold cayleyLiftTimePoly
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
          rw [Polynomial.map_add, map_add, map_add, ih₁, ih₂, Polynomial.eval_add,
            Complex.ofReal_add, MvPolynomial.C_add]
      | monomial n a =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
            RingHom.map_mul, RingHom.map_pow]
          unfold specCayleyTimeComplexHom
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            Sum.elim_inl, ← MvPolynomial.C_pow, ← MvPolynomial.C_mul, Polynomial.eval_monomial,
            Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
    have hA_spec_tot (x y : Config N) :
        (((cayleyCurve_mv j P_re P_im).map (specCayleyTimeComplexHom t₀)) x y).totalDegree = 0 := by
      unfold cayleyCurve_mv
      rw [Matrix.map_apply, Matrix.of_apply, map_add, map_mul, hlift_spec, hlift_spec]
      have hI : specCayleyTimeComplexHom (j := j) t₀ (MvPolynomial.C Complex.I) =
          MvPolynomial.C Complex.I := by
        simp [specCayleyTimeComplexHom]
      rw [hI, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
      exact MvPolynomial.totalDegree_C _
    have hD_spec : specCayleyTimeComplexHom t₀ (cayleyDen_mv j) = cayleyDgate_mv j :=
      specCayleyTimeComplexHom_rename t₀ (cayleyDgate_mv j)
    have hDc_spec : specCayleyTimeComplexHom t₀ (cayleyDenConj_mv j) =
        MvPolynomial.map (starRingEnd ℂ) (cayleyDgate_mv j) := by
      unfold cayleyDenConj_mv
      rw [specCayleyTimeComplexHom_conj t₀, hD_spec]
    have hNprod_spec_tot (x y : Config N) :
        (((cayleyProd_mv arch b).map (specCayleyTimeComplexHom t₀)) x y).totalDegree ≤
          4 * j + 2 := by
      unfold cayleyProd_mv
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        specCayleyTimeComplexHom_rename t₀ (cayleyPhiNum_mv j b)]
      have hprod_eq :
          (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod).map
            (specCayleyTimeComplexHom t₀) =
          (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).map
            (fun B => B.map (specCayleyTimeComplexHom t₀))).prod :=
        list_prod_matrix_mapQE (specCayleyTimeComplexHom t₀) _
      have hp_t :
          ((((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod).map
            (specCayleyTimeComplexHom t₀) x y).totalDegree ≤ 4 * j := by
        rw [hprod_eq]
        have hlen :
            (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).map
              (fun B => B.map (specCayleyTimeComplexHom t₀))).length = j := by simp
        have hb := list_prod_mvTotalDegree_leQE 4
          (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).map
            (fun B => B.map (specCayleyTimeComplexHom t₀)))
          (fun B hB u_cfg v_cfg => by
            rw [List.mem_map] at hB
            obtain ⟨B₀, hB₀, rfl⟩ := hB
            rw [List.mem_reverse, List.mem_ofFn] at hB₀
            obtain ⟨r, rfl⟩ := hB₀
            unfold cayleyGateLift_mv
            rw [Matrix.map_apply, Matrix.of_apply]
            split_ifs
            · rw [specCayleyTimeComplexHom_rename t₀]
              exact hNgate_tot r _ _
            · simp) x y
        rw [hlen, mul_comm] at hb
        exact hb
      have hphi := hphi_tot b
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by change (cayleyPhiNum_mv j b).totalDegree +
          ((((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod).map
            (specCayleyTimeComplexHom t₀) x y).totalDegree ≤ 4 * j + 2; omega)
    have hDiff_spec_tot (x y : Config N) :
        (((cayleyDiff_mv arch P_re P_im b).map (specCayleyTimeComplexHom t₀)) x y).totalDegree ≤
          4 * j + 2 := by
      unfold cayleyDiff_mv
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [Matrix.smul_apply, smul_eq_mul, map_mul, hD_spec]
        have hAx := hA_spec_tot x y
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by change (cayleyDgate_mv j).totalDegree +
              (((cayleyCurve_mv j P_re P_im).map (specCayleyTimeComplexHom t₀)) x y).totalDegree ≤
              4 * j + 2
              rw [hAx]; omega)
      · rw [mvTotalDegree_negQE]
        exact hNprod_spec_tot x y
    have hM_spec_tot (x y : Config N) :
        (((cayleyGram_mv arch P_re P_im e b).map (specCayleyTimeComplexHom t₀)) x y).totalDegree ≤
          4 * (2 * j + 1) := by
      unfold cayleyGram_mv
      rw [Matrix.map_apply, Matrix.sub_apply, map_sub, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [Matrix.smul_apply, smul_eq_mul, map_mul]
        by_cases hxy : x = y
        · subst hxy
          rw [Matrix.one_apply_eq, map_one, mul_one, map_mul, map_mul, hDc_spec, hD_spec]
          have hC_zero :
              (specCayleyTimeComplexHom (j := j) t₀ (MvPolynomial.C ((e ^ 2 : ℝ) : ℂ))).totalDegree =
                0 := by
            unfold specCayleyTimeComplexHom
            rw [MvPolynomial.eval₂Hom_C, MvPolynomial.totalDegree_C]
          have hDc_deg : (MvPolynomial.map (starRingEnd ℂ) (cayleyDgate_mv j)).totalDegree ≤
              4 * j + 2 :=
            (hmap_conj_tot (cayleyDgate_mv j)).trans hDgate_tot
          have hDD_deg :
              (MvPolynomial.map (starRingEnd ℂ) (cayleyDgate_mv j) *
                cayleyDgate_mv j).totalDegree ≤ 4 * (2 * j + 1) :=
            (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · simp [Matrix.one_apply_ne hxy]
      · rw [mvTotalDegree_negQE, Matrix.mul_apply, map_sum]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun z _ => ?_)
        rw [map_mul]
        have h1 :
            (specCayleyTimeComplexHom t₀
              (cayleyDiffStar_mv arch P_re P_im b x z)).totalDegree ≤ 4 * j + 2 := by
          unfold cayleyDiffStar_mv
          dsimp only [Matrix.of_apply]
          rw [specCayleyTimeComplexHom_conj t₀]
          exact (hmap_conj_tot _).trans (hDiff_spec_tot z x)
        have h2 :
            (specCayleyTimeComplexHom t₀
              (cayleyDiff_mv arch P_re P_im b z y)).totalDegree ≤ 4 * j + 2 :=
          hDiff_spec_tot z y
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hchar_tot := charpoly_mvPoly_coeff_totalDegree_leQE
      ((cayleyGram_mv arch P_re P_im e b).map (specCayleyTimeComplexHom t₀))
      (4 * (2 * j + 1)) hM_spec_tot (2 ^ N - (k.val + 1))
    rw [hDN_eq] at hchar_tot
    have hrew : 2 ^ N * (4 * (2 * j + 1)) = 2 ^ (N + 2) * (2 * j + 1) := by
      rw [pow_add]; ring
    unfold cayleyIneqSys
    rw [map_mul, specCayleyTimeMvPoly_comm_re]
    have hC_spec : specializeCayleyTimeMvPoly (j := j) t₀
        (MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1))) =
        (MvPolynomial.C ((-1 : ℝ) ^ (k.val + 1)) : MvPolynomial (CayleyGateParam j) ℝ) := by
      simp [specializeCayleyTimeMvPoly]
    rw [hC_spec, ← Polynomial.coeff_map, ← Matrix.charpoly_map]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (mvPolyComplexReQE_props _ (fun _ => 0)).2.1.trans (hchar_tot.trans_eq hrew)
private def decodeSkewHerm {j : ℕ} (ξ : CayleyGateParam j → ℝ) (r : Fin j) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q =>
    let a := fin4EquivBoolPairQE.symm p
    let b_idx := fin4EquivBoolPairQE.symm q
    if hab : a < b_idx then
      ⟨ξ (.inr (r, .inr (⟨(a, b_idx), hab⟩, false))),
       ξ (.inr (r, .inr (⟨(a, b_idx), hab⟩, true)))⟩
    else if hba : b_idx < a then
      ⟨-ξ (.inr (r, .inr (⟨(b_idx, a), hba⟩, false))),
       ξ (.inr (r, .inr (⟨(b_idx, a), hba⟩, true)))⟩
    else
      ⟨0, ξ (.inr (r, .inl a))⟩

private theorem cayleyK_mv_eval_and_skew {j : ℕ} (ξ : CayleyGateParam j → ℝ) (r : Fin j) :
    (cayleyK_mv j r).map (MvPolynomial.eval (fun v => (ξ v : ℂ))) = decodeSkewHerm ξ r ∧
    (decodeSkewHerm ξ r)ᴴ = -decodeSkewHerm ξ r := by
  refine ⟨?_, ?_⟩
  · ext p q
    unfold cayleyK_mv decodeSkewHerm
    dsimp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      apply Complex.ext <;> simp
    · simp only [map_add, map_neg, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      apply Complex.ext <;> simp
    · simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
      apply Complex.ext <;> simp
  · ext p q
    unfold decodeSkewHerm
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply]
    let a := fin4EquivBoolPairQE.symm p
    let b_idx := fin4EquivBoolPairQE.symm q
    rcases lt_trichotomy a b_idx with hab | hab | hba
    · have hnot_ba : ¬ (b_idx < a) := not_lt_of_gt hab
      simp only [a, b_idx, dif_pos hab, dif_neg hnot_ba]
      apply Complex.ext <;> simp
    · have hpq : p = q := fin4EquivBoolPairQE.symm.injective hab
      subst hpq
      simp only [lt_irrefl, ↓reduceDIte]
      apply Complex.ext <;> simp
    · have hnot_ab : ¬ (a < b_idx) := not_lt_of_gt hba
      simp only [a, b_idx, dif_pos hba, dif_neg hnot_ab]
      apply Complex.ext <;> simp

private def liftRawGate {N j : ℕ} (arch : TwoQubitArchitecture N j) (r : Fin j)
    (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) : Register N :=
  Matrix.of fun x y =>
    if ∀ q : Fin N, q ≠ (arch.sites r).1 → q ≠ (arch.sites r).2 → x q = y q then
      M (x (arch.sites r).1, x (arch.sites r).2) (y (arch.sites r).1, y (arch.sites r).2)
    else 0

private theorem list_smul_reverse_prodQE {N m_len : ℕ} (α_sc : Fin m_len → ℂ)
    (B_mat : Fin m_len → Register N) :
    ((List.ofFn fun r : Fin m_len => α_sc r • B_mat r).reverse).prod =
      (∏ r : Fin m_len, α_sc r) • ((List.ofFn fun r : Fin m_len => B_mat r).reverse).prod := by
  induction m_len with
  | zero => simp
  | succ m' ih =>
      rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
        List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
        Fin.prod_univ_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

private theorem liftRawGate_smul_and_contraction {N j : ℕ} (arch : TwoQubitArchitecture N j) :
    (∀ (r : Fin j) (z : ℂ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ),
      liftRawGate arch r (z • M) = z • liftRawGate arch r M) ∧
    ∀ gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ,
      (arch.contraction gates : Register N) =
        ((List.ofFn fun r : Fin j =>
          liftRawGate arch r (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ)).reverse).prod := by
  have hsmul (r : Fin j) (z : ℂ) (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
      liftRawGate arch r (z • M) = z • liftRawGate arch r M := by
    ext x y
    unfold liftRawGate
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hgate (r : Fin j) (G : Matrix.specialUnitaryGroup (Bool × Bool) ℂ) :
      liftRawGate arch r (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) =
        (arch.gateLift r G : Register N) := by
    ext x y
    unfold liftRawGate
    rw [Matrix.of_apply]
    unfold GaloisForLFunctions.HTGeometry.TwoQubitArchitecture.gateLift
      GaloisForLFunctions.HTGeometry.twoQubitLift
    rw [GaloisForLFunctions.HTGeometry.unitaryGroupReindex_coe]
    change _ = (Quantum.tensorGate
      (GaloisForLFunctions.HTGeometry.specialUnitaryAsUnitary G) 1).val
        ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig
          (arch.sites r).1 (arch.sites r).2 (arch.distinct r)).symm.symm x)
        ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig
          (arch.sites r).1 (arch.sites r).2 (arch.distinct r)).symm.symm y)
    rw [Quantum.tensorGate_val, Equiv.symm_symm]
    let a := (arch.sites r).1
    let b_s := (arch.sites r).2
    change _ = (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) (x a, x b_s) (y a, y b_s) *
      (1 : Matrix ({q : Fin N // q ≠ a ∧ q ≠ b_s} → Bool)
        ({q : Fin N // q ≠ a ∧ q ≠ b_s} → Bool) ℂ) (fun q => x q.1) (fun q => y q.1)
    rw [Matrix.one_apply]
    by_cases hall : ∀ q : Fin N, q ≠ a → q ≠ b_s → x q = y q
    · rw [if_pos hall]
      have hrest : (fun q : {q : Fin N // q ≠ a ∧ q ≠ b_s} => x q.1) = fun q => y q.1 :=
        funext fun q => hall q.1 q.2.1 q.2.2
      rw [if_pos hrest, mul_one]
    · rw [if_neg hall]
      have hrest : (fun q : {q : Fin N // q ≠ a ∧ q ≠ b_s} => x q.1) ≠ fun q => y q.1 := by
        intro heq; apply hall; intro q hqa hqb; exact congrFun heq ⟨q, hqa, hqb⟩
      rw [if_neg hrest, mul_zero]
  refine ⟨hsmul, fun gates => ?_⟩
  have hcoe_prod : ∀ L_u : List (Matrix.unitaryGroup (Config N) ℂ),
      ((L_u.prod : Matrix.unitaryGroup (Config N) ℂ) : Register N) =
        (L_u.map (fun U : Matrix.unitaryGroup (Config N) ℂ => (U : Register N))).prod := by
    intro L_u
    induction L_u with
    | nil => rfl
    | cons U tail ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
  rw [GaloisForLFunctions.HTGeometry.TwoQubitArchitecture.contraction, hcoe_prod,
    List.map_reverse, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.reverse
  apply congrArg List.ofFn
  funext r
  exact (hgate r (gates r)).symm

private def stereoChartPhase (b : Bool) (u : ℝ) : ℂ :=
  (if b then (-1 : ℂ) else 1) *
    ((((1 - u ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (u : ℂ)) * (((1 + u ^ 2 : ℝ) : ℂ)⁻¹))

private def cayleyGateUnitMat {j : ℕ} (ξ : CayleyGateParam j → ℝ) (r : Fin j) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((1 + decodeSkewHerm ξ r).det)⁻¹ •
    ((1 - decodeSkewHerm ξ r) * Matrix.adjugate (1 + decodeSkewHerm ξ r))

private def cayleyChartMatrix {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (b : Bool) (ξ : CayleyGateParam j → ℝ) : Register N :=
  stereoChartPhase b (ξ (.inl ())) •
    ((List.ofFn fun r : Fin j => liftRawGate arch r (cayleyGateUnitMat ξ r)).reverse).prod

private def cayleyDenVal {j : ℕ} (ξ : CayleyGateParam j → ℝ) : ℂ :=
  ((1 + (ξ (.inl ())) ^ 2 : ℝ) : ℂ) * ∏ r : Fin j, (1 + decodeSkewHerm ξ r).det

private def cayleyScaledDiff {N j : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (t : ℝ) (b : Bool) (ξ : CayleyGateParam j → ℝ) : Register N :=
  cayleyDenVal ξ • (evalPolyMatrix P_re P_im t - cayleyChartMatrix arch b ξ)

private def evalCayleyJoint {j : ℕ} (t : ℝ) (ξ : CayleyGateParam j → ℝ)
    (w : Unit ⊕ CayleyGateParam j) : ℂ :=
  Complex.ofReal (Sum.elim (fun _ : Unit => t) ξ w)

private def evalCayleyGateC {j : ℕ} (ξ : CayleyGateParam j → ℝ) (v : CayleyGateParam j) : ℂ :=
  (ξ v : ℂ)

private theorem cayleyGram_mv_eval {N j : ℕ}
    (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (e t : ℝ) (b : Bool) (ξ : CayleyGateParam j → ℝ) :
    (cayleyGram_mv arch P_re P_im e b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
      (((‖cayleyDenVal ξ‖ * e) ^ 2 : ℝ) : ℂ) • (1 : Register N) -
        (cayleyScaledDiff arch P_re P_im t b ξ)ᴴ * cayleyScaledDiff arch P_re P_im t b ξ := by
  have hev_inr (q : MvPolynomial (CayleyGateParam j) ℂ) :
      MvPolynomial.eval (evalCayleyJoint t ξ) (MvPolynomial.rename Sum.inr q) =
        MvPolynomial.eval (evalCayleyGateC ξ) q := by
    rw [MvPolynomial.eval_rename]; rfl
  have hev_lift (p : Polynomial ℝ) :
      MvPolynomial.eval (evalCayleyJoint t ξ) (cayleyLiftTimePoly j p) = ((p.eval t : ℝ) : ℂ) := by
    unfold cayleyLiftTimePoly
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        rw [Polynomial.map_add, map_add, map_add, ih₁, ih₂, Polynomial.eval_add,
          Complex.ofReal_add]
    | monomial n a =>
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.eval_monomial,
          Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow]
        rfl
  have hA_ev :
      (cayleyCurve_mv j P_re P_im).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        evalPolyMatrix P_re P_im t := by
    ext x y
    unfold cayleyCurve_mv evalPolyMatrix
    simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_mul, MvPolynomial.eval_C, hev_lift]
    apply Complex.ext <;> simp
  have h1pK_ev (r : Fin j) :
      (cayleyOneAddK_mv j r).map (MvPolynomial.eval (evalCayleyGateC ξ)) =
        1 + decodeSkewHerm ξ r := by
    ext p q
    unfold cayleyOneAddK_mv
    rw [Matrix.map_apply, Matrix.add_apply, map_add, Matrix.add_apply,
      ← (cayleyK_mv_eval_and_skew ξ r).1, Matrix.map_apply]
    unfold evalCayleyGateC
    congr 1
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply_ne hpq]
  have h1mK_ev (r : Fin j) :
      (1 - cayleyK_mv j r).map (MvPolynomial.eval (evalCayleyGateC ξ)) =
        1 - decodeSkewHerm ξ r := by
    ext p q
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.sub_apply,
      ← (cayleyK_mv_eval_and_skew ξ r).1, Matrix.map_apply]
    unfold evalCayleyGateC
    congr 1
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [Matrix.one_apply_ne hpq]
  have hNgate_ev (r : Fin j) :
      (cayleyNgate_mv j r).map (MvPolynomial.eval (evalCayleyGateC ξ)) =
        (1 - decodeSkewHerm ξ r) * Matrix.adjugate (1 + decodeSkewHerm ξ r) := by
    have hmul_m :
        ((1 - cayleyK_mv j r) * Matrix.adjugate (cayleyOneAddK_mv j r)).map
          (MvPolynomial.eval (evalCayleyGateC ξ)) =
        (1 - cayleyK_mv j r).map (MvPolynomial.eval (evalCayleyGateC ξ)) *
          (Matrix.adjugate (cayleyOneAddK_mv j r)).map (MvPolynomial.eval (evalCayleyGateC ξ)) := by
      ext p q; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    unfold cayleyNgate_mv
    rw [hmul_m, h1mK_ev r, map_adjugateQE, h1pK_ev r]
  have hD_ev : MvPolynomial.eval (evalCayleyJoint t ξ) (cayleyDen_mv j) = cayleyDenVal ξ := by
    unfold cayleyDen_mv cayleyDgate_mv cayleyU_mv cayleyDenVal
    rw [hev_inr, map_mul, map_add, map_one, map_pow, MvPolynomial.eval_X, map_prod]
    congr 1
    · simp [evalCayleyGateC]
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h1pK_ev r]
  have hphi_ev :
      MvPolynomial.eval (evalCayleyJoint t ξ) (MvPolynomial.rename Sum.inr (cayleyPhiNum_mv j b)) =
        ((1 + (ξ (.inl ())) ^ 2 : ℝ) : ℂ) * stereoChartPhase b (ξ (.inl ())) := by
    rw [hev_inr]
    unfold cayleyPhiNum_mv cayleyU_mv stereoChartPhase evalCayleyGateC
    rw [map_mul, MvPolynomial.eval_C, map_add, map_sub, map_one, map_pow, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hden : ((1 + (ξ (.inl ())) ^ 2 : ℝ) : ℂ) * (((1 + (ξ (.inl ())) ^ 2 : ℝ) : ℂ)⁻¹) = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
    push_cast at hden ⊢
    linear_combination
      -(if b then (-1 : ℂ) else 1) *
        ((1 - (ξ (.inl ()) : ℂ) ^ 2) + 2 * Complex.I * (ξ (.inl ()) : ℂ)) * hden
  have hcayLift_ev (r : Fin j) :
      (cayleyGateLift_mv arch r).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        (1 + decodeSkewHerm ξ r).det • liftRawGate arch r (cayleyGateUnitMat ξ r) := by
    ext x y
    unfold cayleyGateLift_mv liftRawGate cayleyGateUnitMat
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hall : ∀ q : Fin N, q ≠ (arch.sites r).1 → q ≠ (arch.sites r).2 → x q = y q
    · rw [if_pos hall, if_pos hall, hev_inr]
      have hd_r : (1 + decodeSkewHerm ξ r).det ≠ 0 :=
        det_one_add_ne_zero_of_skewHerm (cayleyK_mv_eval_and_skew ξ r).2
      have hNg := congrFun (congrFun (hNgate_ev r)
        (x (arch.sites r).1, x (arch.sites r).2)) (y (arch.sites r).1, y (arch.sites r).2)
      rw [Matrix.map_apply] at hNg
      rw [hNg, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hd_r]
    · rw [if_neg hall, if_neg hall, map_zero, mul_zero]
  have hNprod_ev :
      (cayleyProd_mv arch b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        cayleyDenVal ξ • cayleyChartMatrix arch b ξ := by
    have hprod_ev :
        (((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod).map
          (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        (∏ r : Fin j, (1 + decodeSkewHerm ξ r).det) •
          ((List.ofFn fun r : Fin j => liftRawGate arch r (cayleyGateUnitMat ξ r)).reverse).prod := by
      rw [list_prod_matrix_mapQE, List.map_reverse, List.map_ofFn]
      have hfn :
          ((fun B => B.map (MvPolynomial.eval (evalCayleyJoint t ξ))) ∘
            fun r => cayleyGateLift_mv arch r) =
          fun r => (1 + decodeSkewHerm ξ r).det • liftRawGate arch r (cayleyGateUnitMat ξ r) :=
        funext hcayLift_ev
      rw [hfn, list_smul_reverse_prodQE]
    ext x y
    unfold cayleyProd_mv cayleyChartMatrix cayleyDenVal
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.map_mul (MvPolynomial.eval (evalCayleyJoint t ξ)), hphi_ev]
    change (((1 + (ξ (.inl ())) ^ 2 : ℝ) : ℂ) * stereoChartPhase b (ξ (.inl ()))) *
      ((((List.ofFn fun r : Fin j => cayleyGateLift_mv arch r).reverse).prod).map
        (MvPolynomial.eval (evalCayleyJoint t ξ))) x y = _
    rw [hprod_ev, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hconj_ev (q : MvPolynomial (Unit ⊕ CayleyGateParam j) ℂ) :
      MvPolynomial.eval (evalCayleyJoint t ξ) (MvPolynomial.map (starRingEnd ℂ) q) =
        star (MvPolynomial.eval (evalCayleyJoint t ξ) q) := by
    induction q using MvPolynomial.induction_on with
    | C z => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, star_add, ih₁, ih₂]
    | mul_X p w ih =>
        rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, star_mul', ih]
        congr 1; simp [evalCayleyJoint]
  have hDiff_ev :
      (cayleyDiff_mv arch P_re P_im b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        cayleyScaledDiff arch P_re P_im t b ξ := by
    ext x y
    unfold cayleyDiff_mv cayleyScaledDiff
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply, smul_eq_mul,
      map_mul, hD_ev]
    change cayleyDenVal ξ *
      ((cayleyCurve_mv j P_re P_im).map (MvPolynomial.eval (evalCayleyJoint t ξ))) x y -
      ((cayleyProd_mv arch b).map (MvPolynomial.eval (evalCayleyJoint t ξ))) x y = _
    rw [hA_ev, hNprod_ev, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, smul_eq_mul, mul_sub]
  have hDiffs_ev :
      (cayleyDiffStar_mv arch P_re P_im b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) =
        (cayleyScaledDiff arch P_re P_im t b ξ)ᴴ := by
    ext x y
    unfold cayleyDiffStar_mv
    rw [Matrix.map_apply, Matrix.of_apply, hconj_ev]
    change star
      (((cayleyDiff_mv arch P_re P_im b).map (MvPolynomial.eval (evalCayleyJoint t ξ))) y x) = _
    rw [hDiff_ev, Matrix.conjTranspose_apply]
  have hmul_ev :
      (cayleyDiffStar_mv arch P_re P_im b * cayleyDiff_mv arch P_re P_im b).map
        (MvPolynomial.eval (evalCayleyJoint t ξ)) =
      (cayleyDiffStar_mv arch P_re P_im b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) *
        (cayleyDiff_mv arch P_re P_im b).map (MvPolynomial.eval (evalCayleyJoint t ξ)) := by
    ext x y; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hDD_norm :
      star (cayleyDenVal ξ) * cayleyDenVal ξ * ((e ^ 2 : ℝ) : ℂ) =
        (((‖cayleyDenVal ξ‖ * e) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm (conj (cayleyDenVal ξ)) (cayleyDenVal ξ), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  ext x y
  unfold cayleyGram_mv cayleyDenConj_mv
  rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
  change _ - ((cayleyDiffStar_mv arch P_re P_im b * cayleyDiff_mv arch P_re P_im b).map
    (MvPolynomial.eval (evalCayleyJoint t ξ))) x y = _
  rw [hmul_ev, hDiffs_ev, hDiff_ev, Matrix.sub_apply]
  congr 1
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    map_mul, map_mul, hconj_ev, hD_ev, MvPolynomial.eval_C, hDD_norm]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [Matrix.one_apply_ne hxy]

private theorem cayleyIneqSys_eval_nonneg_iff {N j : ℕ}
    (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    {e : ℝ} (he : 0 ≤ e) (t : ℝ) (b : Bool) (ξ : CayleyGateParam j → ℝ) :
    (∀ k : Fin (2 ^ N),
      0 ≤ MvPolynomial.eval (Sum.elim (fun _ => t) ξ) (cayleyIneqSys arch P_re P_im e b k)) ↔
    ‖evalPolyMatrix P_re P_im t - cayleyChartMatrix arch b ξ‖ ≤ e := by
  have hDN_eq : Fintype.card (Config N) = 2 ^ N := by simp [Config]
  have hD_ne : cayleyDenVal ξ ≠ 0 := by
    unfold cayleyDenVal
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Finset.prod_ne_zero_iff.mpr fun r _ => ?_)
    exact det_one_add_ne_zero_of_skewHerm (cayleyK_mv_eval_and_skew ξ r).2
  have hD_pos : 0 < ‖cayleyDenVal ξ‖ := norm_pos_iff.mpr hD_ne
  have hscaled_iff :
      ‖cayleyScaledDiff arch P_re P_im t b ξ‖ ≤ ‖cayleyDenVal ξ‖ * e ↔
        ‖evalPolyMatrix P_re P_im t - cayleyChartMatrix arch b ξ‖ ≤ e := by
    unfold cayleyScaledDiff
    rw [norm_smul, mul_le_mul_iff_right₀ hD_pos]
  rw [← hscaled_iff,
    (opNorm_le_iff_charpoly_altCoeffs_nonneg
      (cayleyScaledDiff arch P_re P_im t b ξ) (mul_nonneg hD_pos.le he)).2,
    hDN_eq]
  have hM_ev := cayleyGram_mv_eval arch P_re P_im e t b ξ
  have hper_k (k : Fin (2 ^ N)) :
      MvPolynomial.eval (Sum.elim (fun _ : Unit => t) ξ) (cayleyIneqSys arch P_re P_im e b k) =
        (-1 : ℝ) ^ (k.val + 1) *
          ((((‖cayleyDenVal ξ‖ * e : ℝ) : ℂ) ^ 2 • (1 : Register N) -
            (cayleyScaledDiff arch P_re P_im t b ξ)ᴴ *
              cayleyScaledDiff arch P_re P_im t b ξ).charpoly.coeff
            (2 ^ N - (k.val + 1))).re := by
    unfold cayleyIneqSys
    rw [map_mul, MvPolynomial.eval_C, (mvPolyComplexReQE_props _ _).1]
    congr 1
    congr 1
    have hev_fn :
        (fun v : Unit ⊕ CayleyGateParam j => (((Sum.elim (fun _ : Unit => t) ξ) v : ℝ) : ℂ)) =
          evalCayleyJoint t ξ := rfl
    rw [hev_fn, ← Polynomial.coeff_map, ← Matrix.charpoly_map, hM_ev, Complex.ofReal_pow]
  constructor
  · intro hall m hm
    obtain ⟨hm1, hmD⟩ := Finset.mem_Icc.mp hm
    have hq := hall ⟨m - 1, by omega⟩
    have hk1 : (⟨m - 1, by omega⟩ : Fin (2 ^ N)).val + 1 = m := by dsimp; omega
    rw [hper_k ⟨m - 1, by omega⟩, hk1] at hq
    exact hq
  · intro hall k
    rw [hper_k k]
    exact hall (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Global two-chart **unconstrained** polynomial inequality characterization of continuous
`S^1 × (SU(4))^j` circuit approximation along any degree-`≤ L` polynomial matrix curve on
`Register N`: using `CayleyGateParam j` (`16 * j + 1` real variables and **zero** equality
constraints), approximation within `e ≥ 0` holds iff at least one of the two charts `b : Bool`
admits an unconstrained witness `ξ : CayleyGateParam j → ℝ` satisfying `2^N` polynomial
inequalities of `t`-degree `≤ 2^(N + 1) * L` and `ξ`-degree `≤ 2^(N + 2) * (2 * j + 1)`. -/
theorem continuousCircuit_approx_iff_two_unconstrained_cayley_charts
    {N j L : ℕ} (arch : TwoQubitArchitecture N j)
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (hL : ∀ x y : Config N, (P_re x y).natDegree ≤ L ∧ (P_im x y).natDegree ≤ L)
    {e : ℝ} (he : 0 ≤ e) :
    Fintype.card (CayleyGateParam j) = 16 * j + 1 ∧
    ∃ ineq_sys : Bool → Fin (2 ^ N) → MvPolynomial (Unit ⊕ CayleyGateParam j) ℝ,
      (∀ (b : Bool) (k : Fin (2 ^ N)),
        (ineq_sys b k).degreeOf (.inl ()) ≤ 2 ^ (N + 1) * L ∧
        ∀ t₀ : ℝ,
          (specializeCayleyTimeMvPoly t₀ (ineq_sys b k)).totalDegree ≤
            2 ^ (N + 2) * (2 * j + 1)) ∧
      ∀ t : ℝ,
        (∃ c : ℂ, ‖c‖ = 1 ∧ ∃ gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ,
          ‖evalPolyMatrix P_re P_im t - c • (arch.contraction gates : Register N)‖ ≤ e) ↔
        ∃ (b : Bool) (ξ : CayleyGateParam j → ℝ),
          ∀ k : Fin (2 ^ N),
            0 ≤ MvPolynomial.eval (Sum.elim (fun _ => t) ξ) (ineq_sys b k) := by
  have hcard_upper : Fintype.card UpperTriFin4 = 6 := by decide
  have hcard_skew : Fintype.card SkewHerm4Param = 16 := by
    simp only [SkewHerm4Param, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, hcard_upper]
  have hcard_var : Fintype.card (CayleyGateParam j) = 16 * j + 1 := by
    simp only [CayleyGateParam, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod,
      Fintype.card_fin, hcard_skew]
    ring
  obtain ⟨hliftRaw_smul, hcontraction_eq_prod⟩ := liftRawGate_smul_and_contraction arch
  refine ⟨hcard_var, cayleyIneqSys arch P_re P_im e,
    cayleyIneqSys_degree_bounds arch P_re P_im hL e, fun t => ?_⟩
  constructor
  · -- Forward direction: SU(4) gates -> 5-point Cayley + 2-chart stereographic S^1
    rintro ⟨c, hc, gates, hnorm⟩
    choose m_idx K_mat hK_skew hG_cay using fun r : Fin j =>
      exists_fivePoint_cayley_of_unitary (gates r) (gates r).2.1
    have hc_tilde_norm : ‖c * ∏ r : Fin j, fiveCirclePt (m_idx r)‖ = 1 := by
      rw [norm_mul, hc, one_mul, norm_prod]
      exact Finset.prod_eq_one fun r _ => fiveCirclePt_norm_and_neg_inj.1 (m_idx r)
    obtain ⟨b, u, hu_chart⟩ := circle_two_stereographic_charts hc_tilde_norm
    let ξ : CayleyGateParam j → ℝ := fun v =>
      match v with
      | .inl () => u
      | .inr (r, .inl a) => (K_mat r (fin4EquivBoolPairQE a) (fin4EquivBoolPairQE a)).im
      | .inr (r, .inr (ab, false)) =>
          (K_mat r (fin4EquivBoolPairQE ab.1.1) (fin4EquivBoolPairQE ab.1.2)).re
      | .inr (r, .inr (ab, true)) =>
          (K_mat r (fin4EquivBoolPairQE ab.1.1) (fin4EquivBoolPairQE ab.1.2)).im
    have hdecode_eq (r : Fin j) : decodeSkewHerm ξ r = K_mat r := by
      ext p q
      unfold decodeSkewHerm
      rw [Matrix.of_apply]
      let a := fin4EquivBoolPairQE.symm p
      let b_idx := fin4EquivBoolPairQE.symm q
      have hpa : fin4EquivBoolPairQE a = p := fin4EquivBoolPairQE.apply_symm_apply p
      have hqb : fin4EquivBoolPairQE b_idx = q := fin4EquivBoolPairQE.apply_symm_apply q
      rcases lt_trichotomy a b_idx with hab | hab | hba
      · simp only [a, b_idx, dif_pos hab, ξ, hpa, hqb]
      · have hpq : p = q := by rw [← hpa, ← hqb, hab]
        subst hpq
        simp only [a, lt_irrefl, ↓reduceDIte, ξ, hpa]
        have hskew_pp : conj (K_mat r p p) = -K_mat r p p := by
          simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] using
            congrFun (congrFun (hK_skew r) p) p
        have hre0 : (K_mat r p p).re = 0 := by
          have hr := congrArg Complex.re hskew_pp
          simp only [Complex.conj_re, Complex.neg_re] at hr
          linarith
        exact Complex.ext hre0.symm rfl
      · have hnot_ab : ¬ (a < b_idx) := not_lt_of_gt hba
        simp only [a, b_idx, dif_neg hnot_ab, dif_pos hba, ξ, hpa, hqb]
        have hskew_pq : conj (K_mat r q p) = -K_mat r p q := by
          simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] using
            congrFun (congrFun (hK_skew r) p) q
        have hre_pq : -(K_mat r q p).re = (K_mat r p q).re := by
          have hr := congrArg Complex.re hskew_pq
          simp only [Complex.conj_re, Complex.neg_re] at hr
          linarith
        have him_pq : (K_mat r q p).im = (K_mat r p q).im := by
          have hi := congrArg Complex.im hskew_pq
          simp only [Complex.conj_im, Complex.neg_im] at hi
          linarith
        exact Complex.ext hre_pq him_pq
    refine ⟨b, ξ, (cayleyIneqSys_eval_nonneg_iff arch P_re P_im he t b ξ).mpr ?_⟩
    have hprod_eq : c • (arch.contraction gates : Register N) = cayleyChartMatrix arch b ξ := by
      unfold cayleyChartMatrix cayleyGateUnitMat stereoChartPhase
      rw [hcontraction_eq_prod]
      have hfn :
          (fun r : Fin j => liftRawGate arch r (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ)) =
          fun r : Fin j => fiveCirclePt (m_idx r) •
            liftRawGate arch r (((1 + decodeSkewHerm ξ r).det)⁻¹ •
              ((1 - decodeSkewHerm ξ r) * Matrix.adjugate (1 + decodeSkewHerm ξ r))) := by
        funext r
        rw [hG_cay r, hliftRaw_smul, hdecode_eq r]
      rw [hfn, list_smul_reverse_prodQE, smul_smul]
      dsimp only [ξ]
      rw [← hu_chart]
    rwa [← hprod_eq]
  · -- Backward direction: unconstrained (b, ξ) -> U(4) Cayley gates -> phase-normalized SU(4) gates
    rintro ⟨b, ξ, hineq⟩
    have hnorm_cay := (cayleyIneqSys_eval_nonneg_iff arch P_re P_im he t b ξ).mp hineq
    let U_r (r : Fin j) : Matrix.unitaryGroup (Bool × Bool) ℂ :=
      ⟨cayleyGateUnitMat ξ r, cayley_adjugate_mem_unitaryGroup (cayleyK_mv_eval_and_skew ξ r).2⟩
    choose z_su hz_unit hsu_mem using fun r : Fin j =>
      GaloisForLFunctions.HTGeometry.exists_scalar_smul_mem_specialUnitary_twoQubit (U_r r)
    have hz_norm (r : Fin j) : ‖z_su r‖ = 1 := by
      have h := hz_unit r
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      have hr : ‖z_su r‖ ^ 2 = 1 := by exact_mod_cast h
      nlinarith only [hr, norm_nonneg (z_su r), sq_nonneg (‖z_su r‖ - 1)]
    have hz_ne (r : Fin j) : z_su r ≠ 0 := by
      intro h0; have := hz_norm r; rw [h0, norm_zero] at this; norm_num at this
    let gates : Fin j → Matrix.specialUnitaryGroup (Bool × Bool) ℂ :=
      fun r => ⟨z_su r • (U_r r : Matrix (Bool × Bool) (Bool × Bool) ℂ), hsu_mem r⟩
    have hphi_norm : ‖stereoChartPhase b (ξ (.inl ()))‖ = 1 := by
      unfold stereoChartPhase
      let u := ξ (.inl ())
      have hns_num : Complex.normSq (((1 - u ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (u : ℂ)) =
          (1 + u ^ 2) ^ 2 := by
        simp [Complex.normSq_apply, sq]; ring
      have hnum_norm : ‖((1 - u ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (u : ℂ)‖ = 1 + u ^ 2 := by
        rw [Complex.norm_def, hns_num, Real.sqrt_sq (by positivity)]
      have hden_norm : ‖(((1 + u ^ 2 : ℝ) : ℂ)⁻¹)‖ = (1 + u ^ 2)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsign_norm : ‖(if b then (-1 : ℂ) else 1)‖ = 1 := by cases b <;> simp
      rw [norm_mul, hsign_norm, one_mul, norm_mul, hnum_norm, hden_norm,
        mul_inv_cancel₀ (by positivity)]
    let c : ℂ := stereoChartPhase b (ξ (.inl ())) * ∏ r : Fin j, (z_su r)⁻¹
    have hc_norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_mul, hphi_norm, one_mul, norm_prod]
      exact Finset.prod_eq_one fun r _ => by rw [norm_inv, hz_norm r, inv_one]
    refine ⟨c, hc_norm, gates, ?_⟩
    have hprod_eq : c • (arch.contraction gates : Register N) = cayleyChartMatrix arch b ξ := by
      unfold cayleyChartMatrix
      rw [hcontraction_eq_prod]
      have hfn :
          (fun r : Fin j => liftRawGate arch r (gates r : Matrix (Bool × Bool) (Bool × Bool) ℂ)) =
          fun r : Fin j => z_su r • liftRawGate arch r (cayleyGateUnitMat ξ r) :=
        funext fun r => hliftRaw_smul r (z_su r) (cayleyGateUnitMat ξ r)
      rw [hfn, list_smul_reverse_prodQE, smul_smul]
      congr 1
      dsimp only [c]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      have hp1 : (∏ r : Fin j, (z_su r)⁻¹ * z_su r) = 1 :=
        Finset.prod_eq_one fun r _ => inv_mul_cancel₀ (hz_ne r)
      rw [hp1, mul_one]
    rw [hprod_eq]
    exact hnorm_cay

/-! ## Section 2: Net-free `1`D quantifier-eliminated band stratification -/

private theorem finset_compl_open_convex_partition (Z : Finset ℝ) (B : ℕ) (hZ : Z.card ≤ B) :
    ∃ openCell : Fin (B + 1) → Set ℝ,
      (⋃ k : Fin (B + 1), openCell k) = (Z : Set ℝ)ᶜ ∧
      Pairwise (fun k₁ k₂ => Disjoint (openCell k₁) (openCell k₂)) ∧
      ∀ k : Fin (B + 1), IsOpen (openCell k) ∧ Convex ℝ (openCell k) ∧
        Disjoint (openCell k) (Z : Set ℝ) := by
  classical
  let p := Z.card
  by_cases hp0 : p = 0
  · have hZ_emp : Z = ∅ := Finset.card_eq_zero.mp hp0
    let openCell : Fin (B + 1) → Set ℝ := fun k => if k.val = 0 then Set.univ else ∅
    refine ⟨openCell, ?_, ?_, ?_⟩
    · ext t
      simp only [Set.mem_iUnion, hZ_emp, Finset.coe_empty, Set.compl_empty, Set.mem_univ, iff_true]
      exact ⟨⟨0, Nat.succ_pos B⟩, by simp [openCell]⟩
    · intro k₁ k₂ hne
      dsimp only [openCell]
      split_ifs with h1 h2
      · exact (hne (Fin.ext (h1.trans h2.symm))).elim
      · simp
      · simp
      · simp
    · intro k
      dsimp only [openCell]
      split_ifs
      · exact ⟨isOpen_univ, convex_univ, by simp [hZ_emp]⟩
      · exact ⟨isOpen_empty, convex_empty, by simp⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
    let r : Fin p ↪o ℝ := Z.orderEmbOfFin rfl
    let openCell : Fin (B + 1) → Set ℝ := fun k =>
      if hk_le : k.val ≤ p then
        if hk0 : k.val = 0 then Iio (r ⟨0, hp_pos⟩)
        else if hkp : k.val < p then Ioo (r ⟨k.val - 1, by omega⟩) (r ⟨k.val, hkp⟩)
        else Ioi (r ⟨p - 1, by omega⟩)
      else ∅
    let cnt (t : ℝ) : ℕ := (Finset.univ.filter (fun j : Fin p => r j ≤ t)).card
    have hcnt_le (t : ℝ) : cnt t ≤ p := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin p)) (fun j => r j ≤ t))
    have hZ_iff (t : ℝ) : t ∈ Z ↔ ∃ j : Fin p, r j = t := by
      constructor
      · intro ht
        have hmem : t ∈ Finset.map r.toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ]
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact Finset.orderEmbOfFin_mem Z rfl j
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
    have hcell_notZ_and_id {k : Fin (B + 1)} {t : ℝ} (ht : t ∈ openCell k) :
        t ∉ Z ∧ k.val = cnt t := by
      dsimp only [openCell] at ht
      split_ifs at ht with hk_le hk0 hkp
      · have hnotZ : t ∉ Z := by
          rw [hZ_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Iio] at ht
          have h0_le : r ⟨0, hp_pos⟩ ≤ r j :=
            r.map_rel_iff.mpr (show (⟨0, hp_pos⟩ : Fin p) ≤ j from Nat.zero_le j.val)
          linarith only [ht, h0_le]
        have hc0 : cnt t = 0 := hcnt_Iic 0 (Nat.zero_le p) fun j => by
          rw [Set.mem_Iio] at ht
          simp only [Nat.not_lt_zero, iff_false, not_le]
          exact lt_of_lt_of_le ht
            (r.map_rel_iff.mpr (show (⟨0, hp_pos⟩ : Fin p) ≤ j from Nat.zero_le j.val))
        exact ⟨hnotZ, hk0.trans hc0.symm⟩
      · have hnotZ : t ∉ Z := by
          rw [hZ_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Ioo] at ht
          by_cases hjk : j.val ≤ k.val - 1
          · have hle : r j ≤ r ⟨k.val - 1, by omega⟩ := r.map_rel_iff.mpr hjk
            linarith only [ht.1, hle]
          · have hge : r ⟨k.val, hkp⟩ ≤ r j := r.map_rel_iff.mpr (show k.val ≤ j.val by omega)
            linarith only [ht.2, hge]
        have hck : cnt t = k.val := hcnt_Iic k.val hkp.le fun j => by
          rw [Set.mem_Ioo] at ht
          constructor
          · intro hle
            by_contra hge
            have hge' : r ⟨k.val, hkp⟩ ≤ r j := r.map_rel_iff.mpr (show k.val ≤ j.val by omega)
            linarith only [ht.2, hle, hge']
          · intro hlt
            have hle' : r j ≤ r ⟨k.val - 1, by omega⟩ :=
              r.map_rel_iff.mpr (show j.val ≤ k.val - 1 by omega)
            exact hle'.trans ht.1.le
        exact ⟨hnotZ, hck.symm⟩
      · have hk_eq_p : k.val = p := by omega
        have hnotZ : t ∉ Z := by
          rw [hZ_iff]; rintro ⟨j, rfl⟩
          rw [Set.mem_Ioi] at ht
          have hle : r j ≤ r ⟨p - 1, by omega⟩ := r.map_rel_iff.mpr (show j.val ≤ p - 1 by omega)
          linarith only [ht, hle]
        have hcp : cnt t = p := hcnt_Iic p le_rfl fun j => by
          rw [Set.mem_Ioi] at ht
          simp only [j.isLt, iff_true]
          exact (r.map_rel_iff.mpr (show j.val ≤ p - 1 by omega)).trans ht.le
        exact ⟨hnotZ, hk_eq_p.trans hcp.symm⟩
      · exact ht.elim
    refine ⟨openCell, ?_, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun k t ht => ?_
        exact (hcell_notZ_and_id ht).1
      · intro t ht_compl
        have htZ : t ∉ Z := ht_compl
        let k := cnt t
        have hk_le : k ≤ p := hcnt_le t
        refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
        dsimp only [openCell]
        rw [dif_pos hk_le]
        split_ifs with hk0 hkp
        · rw [Set.mem_Iio]
          by_contra hge; push Not at hge
          have hmem_flt : (⟨0, hp_pos⟩ : Fin p) ∈ Finset.univ.filter (fun j : Fin p => r j ≤ t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hpos_k : 0 < k := Finset.card_pos.mpr ⟨_, hmem_flt⟩
          omega
        · have hdown : ∀ i j : Fin p, i ≤ j → r j ≤ t → r i ≤ t :=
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
            htZ ((hZ_iff t).mpr ⟨⟨k - 1, by omega⟩, heq⟩)
          exact ⟨lt_of_le_of_ne hle_km1 hne_km1, not_le.mp hnot_k⟩
        · have hkp_eq : k = p := by omega
          have huniv : Finset.univ.filter (fun j : Fin p => r j ≤ t) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (by simp [Fintype.card_fin, ← hkp_eq]; rfl)
          have hmem_last : (⟨p - 1, by omega⟩ : Fin p) ∈ Finset.univ.filter (fun j => r j ≤ t) := by
            rw [huniv]; exact Finset.mem_univ _
          have hle_last : r ⟨p - 1, by omega⟩ ≤ t := (Finset.mem_filter.mp hmem_last).2
          have hne_last : r ⟨p - 1, by omega⟩ ≠ t := fun heq =>
            htZ ((hZ_iff t).mpr ⟨⟨p - 1, by omega⟩, heq⟩)
          exact lt_of_le_of_ne hle_last hne_last
    · intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro t ht₁ ht₂
      exact hne (Fin.ext ((hcell_notZ_and_id ht₁).2.trans (hcell_notZ_and_id ht₂).2.symm))
    · intro k
      refine ⟨?_, ?_, Set.disjoint_left.mpr fun t ht => (hcell_notZ_and_id ht).1⟩
      · dsimp only [openCell]; split_ifs
        · exact isOpen_Iio
        · exact isOpen_Ioo
        · exact isOpen_Ioi
        · exact isOpen_empty
      · dsimp only [openCell]; split_ifs
        · exact convex_Iio _
        · exact convex_Ioo _ _
        · exact convex_Ioi _
        · exact convex_empty

private theorem gaussianReal_le_density_volQE (S : Set ℝ) :
    (gaussianReal 0 1) S ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * volume S := by
  rw [gaussianReal_apply 0 (by norm_num) S, ← setLIntegral_const]
  refine setLIntegral_mono_ae (by fun_prop) ?_
  filter_upwards with t _
  rw [gaussianPDF]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg t]))

/-- Topological two-frontier `1`D band convex-partition and Gaussian anti-concentration theorem:
if `f : ℝ → ℝ` is continuous and the strict superlevel frontiers `frontier {e₀ < f}` and
`frontier {e₁ < f}` (`e₀ ≤ e₁`) are finite of cardinalities `≤ M₀` and `≤ M₁`, then:
1. `{t | f t ∈ Ioc e₀ e₁} \ frontier {e₁ < f}` partitions into `≤ M₀ + M₁ + 1` pairwise-disjoint
   open convex intervals;
2. `{t | f t ∈ Ioc e₀ e₁}` partitions into `≤ M₀ + 2 * M₁ + 1` pairwise-disjoint convex sets;
3. For `e₁ = e₀ + δ` (`0 ≤ δ`), if `±f` has right Dini slope `≥ c > 0` on each open piece whenever
   `f ∈ Ioo (e₀ - η_pad) (e₀ + δ + η_pad)` (`0 < η_pad`), then
   `(gaussianReal 0 1).real {t | f t ∈ Ioc e₀ (e₀ + δ)} ≤ (M₀ + M₁ + 1) * δ / (√(2 π) * c)`. -/
theorem continuous_band_frontier_convex_partition
    {f : ℝ → ℝ} (hf : Continuous f) {e₀ e₁ : ℝ} (_he : e₀ ≤ e₁)
    {M₀ M₁ : ℕ}
    (hfin₀ : (frontier {t : ℝ | e₀ < f t}).Finite)
    (hfin₁ : (frontier {t : ℝ | e₁ < f t}).Finite)
    (hcard₀ : hfin₀.toFinset.card ≤ M₀)
    (hcard₁ : hfin₁.toFinset.card ≤ M₁) :
    (∃ openPiece : Fin (M₀ + M₁ + 1) → Set ℝ,
      (⋃ q : Fin (M₀ + M₁ + 1), openPiece q) =
        {t : ℝ | f t ∈ Ioc e₀ e₁} \ frontier {t : ℝ | e₁ < f t} ∧
      Pairwise (fun q₁ q₂ => Disjoint (openPiece q₁) (openPiece q₂)) ∧
      ∀ q : Fin (M₀ + M₁ + 1), IsOpen (openPiece q) ∧ Convex ℝ (openPiece q)) ∧
    (∃ piece : Fin (M₀ + 2 * M₁ + 1) → Set ℝ,
      (⋃ m : Fin (M₀ + 2 * M₁ + 1), piece m) = {t : ℝ | f t ∈ Ioc e₀ e₁} ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin (M₀ + 2 * M₁ + 1), Convex ℝ (piece m)) ∧
    ∀ {c η_pad : ℝ}, 0 < c → 0 < η_pad →
      (∀ I : Set ℝ, IsOpen I → Convex ℝ I →
        I ⊆ {t : ℝ | f t ∈ Ioc e₀ e₁} \ frontier {t : ℝ | e₁ < f t} →
        ∃ sgn : Bool, ∀ t₁ ∈ I, f t₁ ∈ Ioo (e₀ - η_pad) (e₁ + η_pad) →
          ∀ t₂ ∈ I, t₁ < t₂ → ∀ ε > 0,
            ∃ h ∈ Ioc (0 : ℝ) (t₂ - t₁),
              (c - ε) * h ≤ (if sgn then 1 else -1) * (f (t₁ + h) - f t₁)) →
      (gaussianReal 0 1).real {t : ℝ | f t ∈ Ioc e₀ e₁} ≤
        (M₀ + M₁ + 1 : ℝ) * (e₁ - e₀) / (Real.sqrt (2 * Real.pi) * c) := by
  classical
  let U₀ : Set ℝ := {t : ℝ | e₀ < f t}
  let U₁ : Set ℝ := {t : ℝ | e₁ < f t}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const hf
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const hf
  let Z : Finset ℝ := hfin₀.toFinset ∪ hfin₁.toFinset
  have hZ_card : Z.card ≤ M₀ + M₁ :=
    (Finset.card_union_le _ _).trans (add_le_add hcard₀ hcard₁)
  obtain ⟨openCell, hcov_Z, hdisj_Z, hprops_Z⟩ :=
    finset_compl_open_convex_partition Z (M₀ + M₁) hZ_card
  -- On any convex set C disjoint from frontier {a < f}, membership in {a < f} is constant
  have hconst_superlevel {a : ℝ} {C : Set ℝ} (hconv : Convex ℝ C)
      (hU_open : IsOpen {t : ℝ | a < f t})
      (hno_front : Disjoint C (frontier {t : ℝ | a < f t}))
      {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ C) (ht₂ : t₂ ∈ C) (ha₁ : a < f t₁) : a < f t₂ := by
    by_contra hle₂
    push Not at hle₂
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · let K := Icc t₁ t₂ ∩ {s : ℝ | f s ≤ a}
      have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_le hf continuous_const)
      have hK_ne : K.Nonempty := ⟨t₂, ⟨hlt.le, le_rfl⟩, hle₂⟩
      have hK_bdd : BddBelow K := ⟨t₁, fun s hs => hs.1.1⟩
      let z := sInf K
      have hz_mem : z ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
      have ht₁_lt_z : t₁ < z := lt_of_le_of_ne hz_mem.1.1 fun heq => by
        have hle_t₁ : f t₁ ≤ a := heq.symm ▸ (show f z ≤ a from hz_mem.2)
        linarith only [ha₁, hle_t₁]
      have hz_in_C : z ∈ C := hconv.ordConnected.out ht₁ ht₂ hz_mem.1
      have hz_clos : z ∈ closure {t : ℝ | a < f t} := by
        rw [Metric.mem_closure_iff]
        intro r hr
        let u := max t₁ (z - r / 2)
        have hu_lt_z : u < z := max_lt ht₁_lt_z (by linarith only [hr])
        have hu_ge_t₁ : t₁ ≤ u := le_max_left _ _
        have hu_notK : u ∉ K := fun huK => (csInf_le hK_bdd huK).not_gt hu_lt_z
        have hu_gt_a : a < f u := by
          by_contra hle_u; push Not at hle_u
          exact hu_notK ⟨⟨hu_ge_t₁, hu_lt_z.le.trans hz_mem.1.2⟩, hle_u⟩
        refine ⟨u, hu_gt_a, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_lt_z)]
        have hle_z : z - r / 2 ≤ u := le_max_right _ _
        linarith only [hle_z, hr]
      have hz_not_int : z ∉ interior {t : ℝ | a < f t} := by
        rw [hU_open.interior_eq]; exact not_lt.mpr (show f z ≤ a from hz_mem.2)
      exact Set.disjoint_left.mp hno_front hz_in_C ⟨hz_clos, hz_not_int⟩
    · linarith only [ha₁, hle₂]
    · let K := Icc t₂ t₁ ∩ {s : ℝ | f s ≤ a}
      have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_le hf continuous_const)
      have hK_ne : K.Nonempty := ⟨t₂, ⟨le_rfl, hgt.le⟩, hle₂⟩
      have hK_bdd : BddAbove K := ⟨t₁, fun s hs => hs.1.2⟩
      let z := sSup K
      have hz_mem : z ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
      have hz_lt_t₁ : z < t₁ := lt_of_le_of_ne hz_mem.1.2 fun heq => by
        have hle_t₁ : f t₁ ≤ a := heq ▸ (show f z ≤ a from hz_mem.2)
        linarith only [ha₁, hle_t₁]
      have hz_in_C : z ∈ C := hconv.ordConnected.out ht₂ ht₁ hz_mem.1
      have hz_clos : z ∈ closure {t : ℝ | a < f t} := by
        rw [Metric.mem_closure_iff]
        intro r hr
        let u := min t₁ (z + r / 2)
        have hz_lt_u : z < u := lt_min hz_lt_t₁ (by linarith only [hr])
        have hu_le_t₁ : u ≤ t₁ := min_le_left _ _
        have hu_notK : u ∉ K := fun huK => (le_csSup hK_bdd huK).not_gt hz_lt_u
        have hu_gt_a : a < f u := by
          by_contra hle_u; push Not at hle_u
          exact hu_notK ⟨⟨hz_mem.1.1.trans hz_lt_u.le, hu_le_t₁⟩, hle_u⟩
        refine ⟨u, hu_gt_a, ?_⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt_u)]
        have hle_u : u ≤ z + r / 2 := min_le_right _ _
        linarith only [hle_u, hr]
      have hz_not_int : z ∉ interior {t : ℝ | a < f t} := by
        rw [hU_open.interior_eq]; exact not_lt.mpr (show f z ≤ a from hz_mem.2)
      exact Set.disjoint_left.mp hno_front hz_in_C ⟨hz_clos, hz_not_int⟩
  let Band : Set ℝ := {t : ℝ | f t ∈ Ioc e₀ e₁}
  let BandOpen : Set ℝ := Band \ frontier U₁
  have hBandOpen_sub_compl : BandOpen ⊆ (Z : Set ℝ)ᶜ := by
    intro t ⟨htB, ht_nf₁⟩ htZ
    have ht_union : t ∈ hfin₀.toFinset ∪ hfin₁.toFinset := htZ
    rcases Finset.mem_union.mp ht_union with ht₀ | ht₁
    · have hfr₀ : t ∈ frontier U₀ := (Set.Finite.mem_toFinset hfin₀).mp ht₀
      have hnot_U₀ : t ∉ U₀ := by rw [← hU₀_open.interior_eq]; exact hfr₀.2
      exact hnot_U₀ htB.1
    · exact ht_nf₁ ((Set.Finite.mem_toFinset hfin₁).mp ht₁)
  let openPiece : Fin (M₀ + M₁ + 1) → Set ℝ := fun q =>
    if (openCell q ∩ BandOpen).Nonempty then openCell q else ∅
  have hcell_sub_BandOpen (q : Fin (M₀ + M₁ + 1)) (hne : (openCell q ∩ BandOpen).Nonempty) :
      openCell q ⊆ BandOpen := by
    obtain ⟨t₀, ht₀_c, ht₀_B, _⟩ := hne
    obtain ⟨_, hconv_q, hdisj_q⟩ := hprops_Z q
    have hdisj₀ : Disjoint (openCell q) (frontier U₀) :=
      hdisj_q.mono_right fun z hz =>
        Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset hfin₀).mpr hz))
    have hdisj₁ : Disjoint (openCell q) (frontier U₁) :=
      hdisj_q.mono_right fun z hz =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfin₁).mpr hz))
    intro t ht_c
    refine ⟨⟨hconst_superlevel hconv_q hU₀_open hdisj₀ ht₀_c ht_c ht₀_B.1, ?_⟩,
      Set.disjoint_left.mp hdisj₁ ht_c⟩
    by_contra hgt₁
    push Not at hgt₁
    exact ht₀_B.2.not_gt (hconst_superlevel hconv_q hU₁_open hdisj₁ ht_c ht₀_c hgt₁)
  have hopenPiece_cov : (⋃ q : Fin (M₀ + M₁ + 1), openPiece q) = BandOpen := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun q => ?_
      dsimp only [openPiece]
      split_ifs with hne
      · exact hcell_sub_BandOpen q hne
      · exact Set.empty_subset _
    · intro t htBO
      have ht_compl : t ∈ ⋃ q, openCell q := by rw [hcov_Z]; exact hBandOpen_sub_compl htBO
      obtain ⟨q, htq⟩ := Set.mem_iUnion.mp ht_compl
      refine Set.mem_iUnion.mpr ⟨q, ?_⟩
      dsimp only [openPiece]
      rw [if_pos ⟨t, htq, htBO⟩]
      exact htq
  have hopenPiece_disj : Pairwise (fun q₁ q₂ => Disjoint (openPiece q₁) (openPiece q₂)) := by
    intro q₁ q₂ hne
    refine (hdisj_Z hne).mono ?_ ?_ <;> (dsimp only [openPiece]; split_ifs <;> simp)
  have hopenPiece_props (q : Fin (M₀ + M₁ + 1)) :
      IsOpen (openPiece q) ∧ Convex ℝ (openPiece q) := by
    dsimp only [openPiece]
    split_ifs
    · exact ⟨(hprops_Z q).1, (hprops_Z q).2.1⟩
    · exact ⟨isOpen_empty, convex_empty⟩
  -- Build full convex partition of Band into ≤ M₀ + 2 * M₁ + 1 pieces by appending frontier U₁ ∩ Band singletons
  let F₁_band : Finset ℝ := hfin₁.toFinset.filter (fun z => f z ∈ Ioc e₀ e₁)
  have hF₁_card : F₁_band.card ≤ M₁ := (Finset.card_filter_le _ _).trans hcard₁
  let r₁ : Fin F₁_band.card ↪o ℝ := F₁_band.orderEmbOfFin rfl
  let piece : Fin (M₀ + 2 * M₁ + 1) → Set ℝ := fun m =>
    if hm_open : m.val < M₀ + M₁ + 1 then
      openPiece ⟨m.val, hm_open⟩
    else if hm_sing : m.val - (M₀ + M₁ + 1) < F₁_band.card then
      {r₁ ⟨m.val - (M₀ + M₁ + 1), hm_sing⟩}
    else ∅
  have hpiece_cov : (⋃ m : Fin (M₀ + 2 * M₁ + 1), piece m) = Band := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun m => ?_
      dsimp only [piece]
      split_ifs with hm_open hm_sing
      · exact (Set.subset_iUnion openPiece ⟨m.val, hm_open⟩).trans
          (hopenPiece_cov.subset.trans Set.sdiff_subset)
      · rw [Set.singleton_subset_iff]
        have hmem := Finset.orderEmbOfFin_mem F₁_band rfl ⟨m.val - (M₀ + M₁ + 1), hm_sing⟩
        exact (Finset.mem_filter.mp hmem).2
      · exact Set.empty_subset _
    · intro t htB
      by_cases ht_fr : t ∈ frontier U₁
      · have ht_F₁ : t ∈ F₁_band :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin₁).mpr ht_fr, htB⟩
        have hmem_map : t ∈ Finset.map r₁.toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ]
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hmem_map
        let idx : ℕ := (M₀ + M₁ + 1) + j.val
        have hidx_lt : idx < M₀ + 2 * M₁ + 1 := by
          have hj_lt := j.isLt; dsimp [idx]; omega
        refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
        dsimp only [piece]
        have hn_open : ¬ (idx < M₀ + M₁ + 1) := by dsimp [idx]; omega
        have hsub_eq : idx - (M₀ + M₁ + 1) = j.val := by dsimp [idx]; omega
        rw [dif_neg hn_open, dif_pos (by rw [hsub_eq]; exact j.isLt)]
        simp only [Set.mem_singleton_iff]
        exact congrArg (fun k : Fin F₁_band.card => r₁ k) (Fin.ext hsub_eq.symm)
      · have htBO : t ∈ BandOpen := ⟨htB, ht_fr⟩
        rw [← hopenPiece_cov] at htBO
        obtain ⟨q, htq⟩ := Set.mem_iUnion.mp htBO
        refine Set.mem_iUnion.mpr ⟨⟨q.val, by omega⟩, ?_⟩
        dsimp only [piece]
        rw [dif_pos q.isLt]
        exact htq
  have hpiece_disj : Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) := by
    intro m₁ m₂ hne
    dsimp only [piece]
    split_ifs with ho₁ ho₂ hs₂ hs₁ ho₂ hs₂
    · exact hopenPiece_disj (fun hq => hne (Fin.ext (Fin.mk.inj hq)))
    · rw [Set.disjoint_singleton_right]
      intro hmem
      have htBO : r₁ ⟨m₂.val - (M₀ + M₁ + 1), hs₂⟩ ∈ BandOpen :=
        hopenPiece_cov ▸ Set.mem_iUnion.mpr ⟨⟨m₁.val, ho₁⟩, hmem⟩
      have hF₁ := Finset.orderEmbOfFin_mem F₁_band rfl ⟨m₂.val - (M₀ + M₁ + 1), hs₂⟩
      exact htBO.2 ((Set.Finite.mem_toFinset hfin₁).mp (Finset.mem_filter.mp hF₁).1)
    · exact disjoint_empty _
    · rw [Set.disjoint_singleton_left]
      intro hmem
      have htBO : r₁ ⟨m₁.val - (M₀ + M₁ + 1), hs₁⟩ ∈ BandOpen :=
        hopenPiece_cov ▸ Set.mem_iUnion.mpr ⟨⟨m₂.val, ho₂⟩, hmem⟩
      have hF₁ := Finset.orderEmbOfFin_mem F₁_band rfl ⟨m₁.val - (M₀ + M₁ + 1), hs₁⟩
      exact htBO.2 ((Set.Finite.mem_toFinset hfin₁).mp (Finset.mem_filter.mp hF₁).1)
    · rw [Set.disjoint_singleton]
      intro heq
      have hj_eq := Fin.mk.inj (r₁.injective heq)
      exact hne (Fin.ext (by omega))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hpiece_conv (m : Fin (M₀ + 2 * M₁ + 1)) : Convex ℝ (piece m) := by
    dsimp only [piece]
    split_ifs with ho hs
    · exact (hopenPiece_props ⟨m.val, ho⟩).2
    · exact convex_singleton _
    · exact convex_empty
  refine ⟨⟨openPiece, hopenPiece_cov, hopenPiece_disj, hopenPiece_props⟩,
    ⟨piece, hpiece_cov, hpiece_disj, hpiece_conv⟩,
    fun {c η_pad} hc hη_pad hdini_all => ?_⟩
  -- 3. Gaussian 1D band measure bound via null measure of hfin₁ and Dini diameter on each openPiece q
  have hbox_piece (q : Fin (M₀ + M₁ + 1)) :
      ∃ a_q : ℝ, openPiece q ⊆ Icc a_q (a_q + (e₁ - e₀) / c) := by
    by_cases hq_emp : openPiece q = ∅
    · exact ⟨0, by rw [hq_emp]; exact empty_subset _⟩
    · obtain ⟨t₀, ht₀⟩ := nonempty_iff_ne_empty.mpr hq_emp
      have hsub_BO : openPiece q ⊆ BandOpen :=
        (Set.subset_iUnion openPiece q).trans hopenPiece_cov.subset
      obtain ⟨sgn, hdini_q⟩ := hdini_all (openPiece q) (hopenPiece_props q).1
        (hopenPiece_props q).2 hsub_BO
      have hdiam : ∀ t₁ ∈ openPiece q, ∀ t₂ ∈ openPiece q, t₁ ≤ t₂ → t₂ - t₁ ≤ (e₁ - e₀) / c := by
        intro t₁ ht₁ t₂ ht₂ h12
        have hB₁ : f t₁ ∈ Icc e₀ e₁ := ⟨(hsub_BO ht₁).1.1.le, (hsub_BO ht₁).1.2⟩
        have hB₂ : f t₂ ∈ Icc e₀ e₁ := ⟨(hsub_BO ht₂).1.1.le, (hsub_BO ht₂).1.2⟩
        by_cases hsgn : sgn = true
        · have hd_pos : ∀ t ∈ openPiece q, f t ∈ Ioo (e₀ - η_pad) (e₁ + η_pad) →
              ∀ b ∈ openPiece q, t < b → ∀ ε > 0,
                ∃ h ∈ Ioc (0 : ℝ) (b - t), (c - ε) * h ≤ f (t + h) - f t := by
            intro t ht hft b hb htb ε hε
            obtain ⟨h, hh_mem, hh_step⟩ := hdini_q t ht hft b hb htb ε hε
            rw [if_pos hsgn, one_mul] at hh_step
            exact ⟨h, hh_mem, hh_step⟩
          exact levelBand_dini_diam_le (hopenPiece_props q).2 hf.continuousOn hc _he hη_pad
            hd_pos ht₁ ht₂ h12 hB₁ hB₂
        · let g_neg : ℝ → ℝ := fun t => -f t
          have hd_neg : ∀ t ∈ openPiece q, g_neg t ∈ Ioo (-e₁ - η_pad) (-e₀ + η_pad) →
              ∀ b ∈ openPiece q, t < b → ∀ ε > 0,
                ∃ h ∈ Ioc (0 : ℝ) (b - t), (c - ε) * h ≤ g_neg (t + h) - g_neg t := by
            intro t ht hgt b hb htb ε hε
            have hft : f t ∈ Ioo (e₀ - η_pad) (e₁ + η_pad) :=
              ⟨by dsimp [g_neg] at hgt; linarith only [hgt.2],
               by dsimp [g_neg] at hgt; linarith only [hgt.1]⟩
            obtain ⟨h, hh_mem, hh_step⟩ := hdini_q t ht hft b hb htb ε hε
            rw [if_neg hsgn] at hh_step
            exact ⟨h, hh_mem, by dsimp [g_neg]; linarith only [hh_step]⟩
          have hbound := levelBand_dini_diam_le (hopenPiece_props q).2 hf.neg.continuousOn hc
            (by linarith only [_he]) hη_pad hd_neg ht₁ ht₂ h12
            ⟨by dsimp [g_neg]; linarith only [hB₁.2], by dsimp [g_neg]; linarith only [hB₁.1]⟩
            ⟨by dsimp [g_neg]; linarith only [hB₂.2], by dsimp [g_neg]; linarith only [hB₂.1]⟩
          have hlen : -e₀ - -e₁ = e₁ - e₀ := by ring
          rwa [hlen] at hbound
      have hbdd : BddBelow (openPiece q) := ⟨t₀ - (e₁ - e₀) / c, fun t ht => by
        rcases le_total t t₀ with hle | hge
        · linarith only [hdiam t ht t₀ ht₀ hle]
        · linarith only [hge, div_nonneg (sub_nonneg.mpr _he) hc.le]⟩
      let a_q := sInf (openPiece q)
      refine ⟨a_q, fun t ht => ⟨csInf_le hbdd ht, ?_⟩⟩
      have hlb : t - (e₁ - e₀) / c ≤ a_q := le_csInf ⟨t₀, ht₀⟩ fun u hu => by
        rcases le_total t u with htu | hut
        · linarith only [htu, div_nonneg (sub_nonneg.mpr _he) hc.le]
        · linarith only [hdiam u hu t ht hut]
      linarith only [hlb]
  choose a_box ha_box using hbox_piece
  have hBand_sub : Band ⊆ (⋃ q : Fin (M₀ + M₁ + 1), Icc (a_box q) (a_box q + (e₁ - e₀) / c)) ∪
      frontier U₁ := by
    intro t htB
    by_cases ht_fr : t ∈ frontier U₁
    · exact Or.inr ht_fr
    · have htBO : t ∈ ⋃ q, openPiece q := by rw [hopenPiece_cov]; exact ⟨htB, ht_fr⟩
      obtain ⟨q, htq⟩ := Set.mem_iUnion.mp htBO
      exact Or.inl (Set.mem_iUnion.mpr ⟨q, ha_box q htq⟩)
  have hfr_vol0 : volume (frontier U₁) = 0 := hfin₁.measure_zero volume
  have hfr_gauss0 : (gaussianReal 0 1) (frontier U₁) = 0 :=
    le_antisymm ((gaussianReal_le_density_volQE _).trans (by rw [hfr_vol0, mul_zero])) bot_le
  have hg_enn : (gaussianReal 0 1) Band ≤
      ENNReal.ofReal ((M₀ + M₁ + 1 : ℝ) * (e₁ - e₀) / (Real.sqrt (2 * Real.pi) * c)) := by
    calc (gaussianReal 0 1) Band
        ≤ (gaussianReal 0 1)
            ((⋃ q : Fin (M₀ + M₁ + 1), Icc (a_box q) (a_box q + (e₁ - e₀) / c)) ∪
              frontier U₁) := measure_mono hBand_sub
      _ ≤ (gaussianReal 0 1)
            (⋃ q : Fin (M₀ + M₁ + 1), Icc (a_box q) (a_box q + (e₁ - e₀) / c)) +
            (gaussianReal 0 1) (frontier U₁) := measure_union_le _ _
      _ = (gaussianReal 0 1)
            (⋃ q : Fin (M₀ + M₁ + 1), Icc (a_box q) (a_box q + (e₁ - e₀) / c)) := by
            rw [hfr_gauss0, add_zero]
      _ ≤ ∑ q : Fin (M₀ + M₁ + 1),
            (gaussianReal 0 1) (Icc (a_box q) (a_box q + (e₁ - e₀) / c)) :=
            measure_iUnion_fintype_le _ _
      _ ≤ ∑ _q : Fin (M₀ + M₁ + 1),
            ENNReal.ofReal ((e₁ - e₀) / (Real.sqrt (2 * Real.pi) * c)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            refine (gaussianReal_le_density_volQE _).trans ?_
            rw [Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      _ = ENNReal.ofReal ((M₀ + M₁ + 1 : ℝ) * (e₁ - e₀) / (Real.sqrt (2 * Real.pi) * c)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (M₀ + M₁ + 1 : ℕ)), mul_div_assoc]
            push_cast; rfl
  rw [Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr _he)) (by positivity)) hg_enn

private theorem continuous_entryEval_id {N : ℕ}
    (p : PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ) :
    Continuous fun M : PhaseBoundary.Square (PhaseBoundary.Bits N) =>
      PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ) M p := by
  have coord (idx : PhaseBoundary.Bits N × PhaseBoundary.Bits N × Bool) :
      Continuous fun M : PhaseBoundary.Square (PhaseBoundary.Bits N) =>
        PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ) M (MvPolynomial.X idx) := by
    obtain ⟨i, j, b⟩ := idx
    have hij : Continuous
        (fun M : PhaseBoundary.Square (PhaseBoundary.Bits N) => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    cases b
    · simpa only [PhaseBoundary.FiniteCertificates.entryEval, MvPolynomial.eval₂Hom_X',
        Bool.false_eq_true, if_false, Function.comp_def] using Complex.continuous_re.comp hij
    · simpa only [PhaseBoundary.FiniteCertificates.entryEval, MvPolynomial.eval₂Hom_X',
        if_true, Function.comp_def] using Complex.continuous_im.comp hij
  induction p using MvPolynomial.induction_on with
  | C r =>
      simpa only [PhaseBoundary.FiniteCertificates.entryEval, MvPolynomial.eval₂Hom_C,
        RingHom.id_apply] using (continuous_const (y := r))
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | mul_X p idx hp => simpa only [map_mul, Pi.mul_def] using hp.mul (coord idx)

private theorem idMatrixRepQE (N : ℕ) :
    PhaseBoundary.MatrixRep
      (PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ))
      (id : PhaseBoundary.Square (PhaseBoundary.Bits N) →
        PhaseBoundary.Square (PhaseBoundary.Bits N)) :=
  fun i j =>
    ⟨⟨MvPolynomial.X (i, j, false), fun _ => MvPolynomial.eval₂Hom_X' ..⟩,
     ⟨MvPolynomial.X (i, j, true), fun _ => MvPolynomial.eval₂Hom_X' ..⟩⟩

private def universalEpigraphCertFinset (N s : ℕ) :
    Finset (Polynomial (PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ)) :=
  Classical.choose
    (PhaseBoundary.FiniteCertificates.distance_epigraph_certified
      (PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ))
      continuous_entryEval_id id (idMatrixRepQE N) s)

/-- Universal net-free quantifier-elimination degree constant depending **only** on `(N, s)`:
sum over `p ∈ universalEpigraphCertFinset N s` of the maximum `totalDegree` of the matrix-entry
coefficients of `p`. -/
def netFreeEpigraphDegreeConstant (N s : ℕ) : ℕ :=
  ∑ p ∈ universalEpigraphCertFinset N s,
    (Finset.range (p.natDegree + 1)).sup fun m => (p.coeff m).totalDegree

/-- Net-free quantifier-eliminated `1`D band convex-cover and Gaussian anti-concentration theorem
along any degree-`≤ L` polynomial matrix curve `evalPolyMatrix P_re P_im t` (`0 ≤ e₀`, `0 ≤ δ`):
1. Both strict superlevel frontiers `frontier {e₀ < d}` and `frontier {e₀ + δ < d}` of
   `d(t) = Metric.infDist (evalPolyMatrix P_re P_im t) (phaseCircuitMatrixImageAtMost N s)` are
   finite of cardinality `≤ netFreeEpigraphDegreeConstant N s * L` (zero `ε`-net cardinality `K`,
   zero dependence on `δ`, `e₀`, `P_re`, or `P_im`!);
2. `{t | d t ∈ Ioc e₀ (e₀ + δ)}` partitions into at most `3 * netFreeEpigraphDegreeConstant N s * L + 1`
   pairwise-disjoint convex sets, and `{t | d t ∈ Ioc e₀ (e₀ + δ)} \ frontier {e₀ + δ < d}`
   partitions into at most `2 * netFreeEpigraphDegreeConstant N s * L + 1` open convex intervals;
3. Under right Dini slope `≥ c > 0` on open pieces inside the padded band,
   `(gaussianReal 0 1).real {t | d t ∈ Ioc e₀ (e₀ + δ)} ≤
     (2 * netFreeEpigraphDegreeConstant N s * L + 1) * δ / (√(2 π) * c)`. -/
theorem netFree_polyCurve_band_convex_cover_and_gaussian_bound
    {N s L : ℕ}
    (P_re P_im : Matrix (Config N) (Config N) (Polynomial ℝ))
    (hL : ∀ x y : Config N, (P_re x y).natDegree ≤ L ∧ (P_im x y).natDegree ≤ L)
    {e₀ δ : ℝ} (he₀ : 0 ≤ e₀) (hδ : 0 ≤ δ) :
    let d : ℝ → ℝ := fun t =>
      Metric.infDist (evalPolyMatrix P_re P_im t)
        (GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N s)
    let M_QE : ℕ := netFreeEpigraphDegreeConstant N s * L
    (∃ (hfin₀ : (frontier {t : ℝ | e₀ < d t}).Finite)
       (hfin₁ : (frontier {t : ℝ | e₀ + δ < d t}).Finite),
      hfin₀.toFinset.card ≤ M_QE ∧ hfin₁.toFinset.card ≤ M_QE) ∧
    (∃ piece : Fin (3 * M_QE + 1) → Set ℝ,
      (⋃ m : Fin (3 * M_QE + 1), piece m) = {t : ℝ | d t ∈ Ioc e₀ (e₀ + δ)} ∧
      Pairwise (fun m₁ m₂ => Disjoint (piece m₁) (piece m₂)) ∧
      ∀ m : Fin (3 * M_QE + 1), Convex ℝ (piece m)) ∧
    ∀ {c η_pad : ℝ}, 0 < c → 0 < η_pad →
      (∀ I : Set ℝ, IsOpen I → Convex ℝ I →
        I ⊆ {t : ℝ | d t ∈ Ioc e₀ (e₀ + δ)} \ frontier {t : ℝ | e₀ + δ < d t} →
        ∃ sgn : Bool, ∀ t₁ ∈ I, d t₁ ∈ Ioo (e₀ - η_pad) (e₀ + δ + η_pad) →
          ∀ t₂ ∈ I, t₁ < t₂ → ∀ ε > 0,
            ∃ h ∈ Ioc (0 : ℝ) (t₂ - t₁),
              (c - ε) * h ≤ (if sgn then 1 else -1) * (d (t₁ + h) - d t₁)) →
      (gaussianReal 0 1).real {t : ℝ | d t ∈ Ioc e₀ (e₀ + δ)} ≤
        (2 * M_QE + 1 : ℝ) * δ / (Real.sqrt (2 * Real.pi) * c) := by
  classical
  intro d M_QE
  have hA_cont : Continuous (fun t : ℝ => evalPolyMatrix P_re P_im t) :=
    continuous_matrix fun x y => by
      have heq : (fun t : ℝ => evalPolyMatrix P_re P_im t x y) =
          fun t : ℝ =>
            Complex.ofReal ((P_re x y).eval t) +
              Complex.ofReal ((P_im x y).eval t) * Complex.I := by
        funext t
        dsimp only [evalPolyMatrix, Matrix.of_apply]
        apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp (Polynomial.continuous (P_re x y))).add
        ((Complex.continuous_ofReal.comp (Polynomial.continuous (P_im x y))).mul
          (continuous_const (y := Complex.I)))
  have hd_cont : Continuous d := (Metric.continuous_infDist_pt _).comp hA_cont
  -- Specialize EntryPolynomial N ℝ along evalPolyMatrix P_re P_im
  let curvePolyHom : PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun idx =>
      if idx.2.2 then P_im idx.1 idx.2.1 else P_re idx.1 idx.2.1)
  have hcurve_eval (q : PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ) (t : ℝ) :
      (curvePolyHom q).eval t =
        PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ)
          (evalPolyMatrix P_re P_im t) q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [curvePolyHom, PhaseBoundary.FiniteCertificates.entryEval]
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
    | mul_X q₁ idx ih =>
        rw [map_mul, Polynomial.eval_mul, map_mul, ih]
        congr 1
        rcases idx with ⟨i, j, b⟩
        cases b <;> simp [curvePolyHom, PhaseBoundary.FiniteCertificates.entryEval, evalPolyMatrix]
  have hcurve_deg (q : PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ) :
      (curvePolyHom q).natDegree ≤ q.totalDegree * L := by
    conv_lhs => rw [q.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    dsimp only [curvePolyHom]
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod_deg : (m.prod fun idx k =>
        (if idx.2.2 then P_im idx.1 idx.2.1 else P_re idx.1 idx.2.1) ^ k).natDegree ≤
        (m.sum fun _ k => k) * L := by
      rw [Finsupp.prod, Finsupp.sum]
      calc (∏ idx ∈ m.support,
              (if idx.2.2 then P_im idx.1 idx.2.1 else P_re idx.1 idx.2.1) ^ m idx).natDegree
          ≤ ∑ idx ∈ m.support,
              ((if idx.2.2 then P_im idx.1 idx.2.1 else P_re idx.1 idx.2.1) ^ m idx).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ idx ∈ m.support, m idx * L := by
            refine Finset.sum_le_sum fun idx _ => ?_
            refine (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (m idx) ?_)
            split_ifs
            · exact (hL idx.1 idx.2.1).2
            · exact (hL idx.1 idx.2.1).1
        _ = (∑ idx ∈ m.support, m idx) * L := (Finset.sum_mul _ _ L).symm
    have hle_tot : (m.sum fun _ k => k) ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (hprod_deg.trans (Nat.mul_le_mul_right L hle_tot))
  -- Prove the universal frontier bound for any nonnegative height e
  have hfrontier_bound {e : ℝ} (he : 0 ≤ e) :
      ∃ hfin : (frontier {t : ℝ | e < d t}).Finite, hfin.toFinset.card ≤ M_QE := by
    have hcert := Classical.choose_spec
      (PhaseBoundary.FiniteCertificates.distance_epigraph_certified
        (PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ))
        continuous_entryEval_id id (idMatrixRepQE N) s)
    let T_cert := universalEpigraphCertFinset N s
    let specPoly (p : Polynomial (PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ)) :
        Polynomial ℝ :=
      ∑ m ∈ Finset.range (p.natDegree + 1), Polynomial.C (e ^ m) * curvePolyHom (p.coeff m)
    have hspec_eval (p : Polynomial (PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ))
        (t : ℝ) :
        (specPoly p).eval t =
          PhaseBoundary.appendEval
            (PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ))
            (evalPolyMatrix P_re P_im t, e) p := by
      change (specPoly p).eval t =
        p.eval₂ (PhaseBoundary.FiniteCertificates.entryEval (RingHom.id ℝ)
          (evalPolyMatrix P_re P_im t)) e
      dsimp only [specPoly]
      rw [Polynomial.eval_finsetSum, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, hcurve_eval, mul_comm]
    have hspec_deg (p : Polynomial (PhaseBoundary.FiniteCertificates.EntryPolynomial N ℝ)) :
        (specPoly p).natDegree ≤
          ((Finset.range (p.natDegree + 1)).sup fun m => (p.coeff m).totalDegree) * L := by
      dsimp only [specPoly]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      have hle_sup : (p.coeff m).totalDegree ≤
          (Finset.range (p.natDegree + 1)).sup fun k => (p.coeff k).totalDegree :=
        Finset.le_sup (f := fun k => (p.coeff k).totalDegree) hm
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((hcurve_deg (p.coeff m)).trans (Nat.mul_le_mul_right L hle_sup))
    let rootUnion : Finset ℝ :=
      T_cert.biUnion fun p => if specPoly p = 0 then ∅ else (specPoly p).roots.toFinset
    have hsub_roots : frontier {t : ℝ | e < d t} ⊆ (rootUnion : Set ℝ) := by
      intro t₀ ht₀
      have hU_open : IsOpen {t : ℝ | e < d t} := isOpen_lt continuous_const hd_cont
      have ht₀_not : t₀ ∉ {t : ℝ | e < d t} := by
        rw [← hU_open.interior_eq]; exact ht₀.2
      have hd_le : d t₀ ≤ |e| := by
        rw [abs_of_nonneg he]; exact not_lt.mp ht₀_not
      obtain ⟨p, hp_mem, hp_zero, hp_loc⟩ := hcert (evalPolyMatrix P_re P_im t₀, e) hd_le
      have hγ_cont : ContinuousAt (fun t : ℝ => (evalPolyMatrix P_re P_im t, e)) t₀ :=
        (hA_cont.prodMk continuous_const).continuousAt
      have hloc_t : ∀ᶠ t in 𝓝 t₀, (specPoly p).eval t = 0 → d t ≤ e := by
        filter_upwards [hγ_cont.eventually hp_loc] with t ht h0
        have hle_abs := ht ((hspec_eval p t).symm.trans h0)
        rwa [abs_of_nonneg he] at hle_abs
      have hp_ne0 : specPoly p ≠ 0 := by
        intro hp0
        have hnot_near : ∀ᶠ t in 𝓝 t₀, t ∉ {t : ℝ | e < d t} := by
          filter_upwards [hloc_t] with t ht
          have hev0 : (specPoly p).eval t = 0 := by rw [hp0, Polynomial.eval_zero]
          exact not_lt.mpr (ht hev0)
        obtain ⟨t₁, ht₁_not, ht₁_U⟩ := mem_closure_iff_nhds.mp ht₀.1 _ hnot_near
        exact ht₁_not ht₁_U
      have ht₀_root : (specPoly p).eval t₀ = 0 := (hspec_eval p t₀).trans hp_zero
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp_mem, by
        rw [if_neg hp_ne0, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne0]
        exact ht₀_root⟩)
    have hfin : (frontier {t : ℝ | e < d t}).Finite := rootUnion.finite_toSet.subset hsub_roots
    have htoFin_sub : hfin.toFinset ⊆ rootUnion := fun t ht =>
      hsub_roots ((Set.Finite.mem_toFinset hfin).mp ht)
    have hcard_le : hfin.toFinset.card ≤ M_QE := by
      calc hfin.toFinset.card
          ≤ rootUnion.card := Finset.card_le_card htoFin_sub
        _ ≤ ∑ p ∈ T_cert,
              (if specPoly p = 0 then (∅ : Finset ℝ) else (specPoly p).roots.toFinset).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ T_cert,
              ((Finset.range (p.natDegree + 1)).sup fun m => (p.coeff m).totalDegree) * L := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hp0
            · simp
            · exact ((Multiset.toFinset_card_le _).trans
                (Polynomial.card_roots' (specPoly p))).trans (hspec_deg p)
        _ = M_QE := (Finset.sum_mul _ _ L).symm
    exact ⟨hfin, hcard_le⟩
  obtain ⟨hfin₀, hcard₀⟩ := hfrontier_bound he₀
  obtain ⟨hfin₁, hcard₁⟩ := hfrontier_bound (add_nonneg he₀ hδ)
  have hpart := continuous_band_frontier_convex_partition hd_cont
    (by linarith only [hδ] : e₀ ≤ e₀ + δ) hfin₀ hfin₁ hcard₀ hcard₁
  obtain ⟨_, ⟨piece_raw, hcov_raw, hdisj_raw, hconv_raw⟩, hgauss_raw⟩ := hpart
  have h3M : M_QE + 2 * M_QE + 1 = 3 * M_QE + 1 := by ring
  have h2M : (M_QE + M_QE + 1 : ℝ) = (2 * M_QE + 1 : ℝ) := by ring
  have hdiff : e₀ + δ - e₀ = δ := by ring
  refine ⟨⟨hfin₀, hfin₁, hcard₀, hcard₁⟩, ?_, fun {c η_pad} hc hη_pad hdini => ?_⟩
  · refine ⟨piece_raw ∘ finCongr h3M.symm, ?_, ?_, fun m => hconv_raw (finCongr h3M.symm m)⟩
    · rw [← hcov_raw]
      ext t
      simp only [Set.mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨m, hm⟩ => ⟨finCongr h3M.symm m, hm⟩,
        fun ⟨m', hm'⟩ => ⟨(finCongr h3M.symm).symm m', by simpa using hm'⟩⟩
    · intro m₁ m₂ hne
      exact hdisj_raw ((finCongr h3M.symm).injective.ne hne)
  · have hg := hgauss_raw hc hη_pad hdini
    rwa [h2M, hdiff] at hg

/-! ## Section 3: `1`-gate `ε`-net blowup vs. quantifier-elimination budget dichotomy -/

/-- Explicit `1`-gate `ε`-net packing lower bound on `phaseCircuitMatrixImageAtMost N 1` (`N ≥ 2`):
for every `ε > 0`, any family `Y : Fin K → Register N` covering `phaseCircuitMatrixImageAtMost N 1`
within operator norm `ε` satisfies `(⌊1 / (3 * ε)⌋ + 1)^3 ≤ K`. Consequently, at micro-collar width
`δ = ((2 : ℝ) ^ (b * N ^ 2))⁻¹` (`b ≥ 1`, `N ≥ 3`) and `ε = δ / 2`, `2 ^ (3 * b * N ^ 2 - 6) ≤ K`
and `(2 : ℝ) ^ (2 * b * N ^ 2 - 6) ≤ (K : ℝ) * δ` already at `j = 1` gate. -/
theorem oneGate_epsNet_metric_blowup {N : ℕ} (hN : 2 ≤ N) :
    (∀ {ε : ℝ} (_hε : 0 < ε) {K : ℕ} (Y : Fin K → Register N),
      (∀ W ∈ GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N 1,
        ∃ a : Fin K, ‖W - Y a‖ ≤ ε) →
      (Nat.floor (1 / (3 * ε)) + 1) ^ 3 ≤ K) ∧
    ∀ {b : ℕ} (_hb : 1 ≤ b) (_hN3 : 3 ≤ N) {K : ℕ} (Y : Fin K → Register N),
      let δ : ℝ := ((2 : ℝ) ^ (b * N ^ 2))⁻¹
      (∀ W ∈ GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N 1,
        ∃ a : Fin K, ‖W - Y a‖ ≤ δ / 2) →
      2 ^ (3 * b * N ^ 2 - 6) ≤ K ∧ (2 : ℝ) ^ (2 * b * N ^ 2 - 6) ≤ (K : ℝ) * δ := by
  classical
  have hpack : ∀ {ε : ℝ} (hε : 0 < ε) {K : ℕ} (Y : Fin K → Register N),
      (∀ W ∈ GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N 1,
        ∃ a : Fin K, ‖W - Y a‖ ≤ ε) →
      (Nat.floor (1 / (3 * ε)) + 1) ^ 3 ≤ K := by
    intro ε hε K Y hcov
    let M : ℕ := Nat.floor (1 / (3 * ε)) + 1
    let z_cay (u : ℝ) : ℂ :=
      ((1 : ℂ) + Complex.I * (u : ℂ)) * (((1 : ℂ) - Complex.I * (u : ℂ))⁻¹)
    have hz_den_ne (u : ℝ) : (1 : ℂ) - Complex.I * (u : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hz_norm (u : ℝ) : ‖z_cay u‖ = 1 := by
      dsimp only [z_cay]
      have hns1 : Complex.normSq ((1 : ℂ) + Complex.I * (u : ℂ)) = 1 + u ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have hns2 : Complex.normSq ((1 : ℂ) - Complex.I * (u : ℂ)) = 1 + u ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [norm_mul, norm_inv, Complex.norm_def, Complex.norm_def, hns1, hns2,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
    have hz_sep {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
        |u - v| ≤ ‖z_cay u - z_cay v‖ := by
      have hdiff : z_cay u - z_cay v =
          (2 * Complex.I * ((u - v : ℝ) : ℂ)) *
            ((((1 : ℂ) - Complex.I * (u : ℂ)) * ((1 : ℂ) - Complex.I * (v : ℂ)))⁻¹) := by
        dsimp only [z_cay]
        have hdu := hz_den_ne u
        have hdv := hz_den_ne v
        have hmul_ne : ((1 : ℂ) - Complex.I * (u : ℂ)) * ((1 : ℂ) - Complex.I * (v : ℂ)) ≠ 0 :=
          mul_ne_zero hdu hdv
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
        field_simp [hdu, hdv, hmul_ne]
        push_cast
        ring
      have hnum_n : ‖2 * Complex.I * ((u - v : ℝ) : ℂ)‖ = 2 * |u - v| := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      have hden_le2 : ‖((1 : ℂ) - Complex.I * (u : ℂ)) * ((1 : ℂ) - Complex.I * (v : ℂ))‖ ≤ 2 := by
        have h1 : ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ ≤ Real.sqrt 2 := by
          rw [Complex.norm_def]
          have hns : Complex.normSq ((1 : ℂ) - Complex.I * (u : ℂ)) = 1 + u ^ 2 := by
            simp [Complex.normSq_apply, sq]
          rw [hns]
          exact Real.sqrt_le_sqrt (by nlinarith only [hu.1, hu.2])
        have h2 : ‖(1 : ℂ) - Complex.I * (v : ℂ)‖ ≤ Real.sqrt 2 := by
          rw [Complex.norm_def]
          have hns : Complex.normSq ((1 : ℂ) - Complex.I * (v : ℂ)) = 1 + v ^ 2 := by
            simp [Complex.normSq_apply, sq]
          rw [hns]
          exact Real.sqrt_le_sqrt (by nlinarith only [hv.1, hv.2])
        rw [norm_mul]
        calc ‖(1 : ℂ) - Complex.I * ↑u‖ * ‖(1 : ℂ) - Complex.I * ↑v‖
            ≤ Real.sqrt 2 * Real.sqrt 2 :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg 2)
          _ = 2 := Real.mul_self_sqrt (by norm_num)
      have hden_pos :
          0 < ‖((1 : ℂ) - Complex.I * (u : ℂ)) * ((1 : ℂ) - Complex.I * (v : ℂ))‖ :=
        norm_pos_iff.mpr (mul_ne_zero (hz_den_ne u) (hz_den_ne v))
      rw [hdiff, norm_mul, norm_inv, hnum_n, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
      nlinarith only [abs_nonneg (u - v), hden_le2]
    -- Build the M^3 diagonal SU(4) gates on wires (0, 1)
    let a₀ : Fin N := ⟨0, by omega⟩
    let b₁ : Fin N := ⟨1, by omega⟩
    have hab : a₀ ≠ b₁ := by intro h; exact absurd (congrArg Fin.val h) (by simp [a₀, b₁])
    let gridPt (m : Fin M) : ℝ := 3 * ε * (m.val : ℝ)
    have hgrid_Icc (m : Fin M) : gridPt m ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [gridPt]; positivity, ?_⟩
      have hm_le : m.val ≤ Nat.floor (1 / (3 * ε)) := by
        have := m.isLt; dsimp [M] at this; omega
      have hfl_le : (Nat.floor (1 / (3 * ε)) : ℝ) ≤ 1 / (3 * ε) :=
        Nat.floor_le (by positivity)
      have hm_r : (m.val : ℝ) ≤ 1 / (3 * ε) := (Nat.cast_le.mpr hm_le).trans hfl_le
      dsimp only [gridPt]
      have hmul := mul_le_mul_of_nonneg_left hm_r (by positivity : 0 ≤ 3 * ε)
      rwa [one_div, mul_inv_cancel₀ (by positivity : 3 * ε ≠ 0)] at hmul
    let diagEntry (m : Fin M × Fin M × Fin M) : Bool × Bool → ℂ
      | (false, false) => z_cay (gridPt m.1)
      | (false, true) => z_cay (gridPt m.2.1)
      | (true, false) => z_cay (gridPt m.2.2)
      | (true, true) => (z_cay (gridPt m.1) * z_cay (gridPt m.2.1) * z_cay (gridPt m.2.2))⁻¹
    have hdiag_norm (m : Fin M × Fin M × Fin M) (pq : Bool × Bool) :
        ‖diagEntry m pq‖ = 1 := by
      rcases pq with ⟨p, q⟩
      cases p <;> cases q
      · exact hz_norm _
      · exact hz_norm _
      · exact hz_norm _
      · dsimp only [diagEntry]
        rw [norm_inv, norm_mul, norm_mul, hz_norm, hz_norm, hz_norm, mul_one, mul_one, inv_one]
    let diagGate (m : Fin M × Fin M × Fin M) : Matrix.specialUnitaryGroup (Bool × Bool) ℂ := by
      refine ⟨Matrix.diagonal (diagEntry m), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
        ext p q
        rw [Matrix.mul_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [Finset.sum_eq_single p]
          · rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
              hdiag_norm m p, one_pow, Complex.ofReal_one]
          · intro r _ hrp
            rw [Matrix.diagonal_apply_ne _ hrp, mul_zero]
          · intro h; exact (h (Finset.mem_univ p)).elim
        · rw [Matrix.one_apply_ne hpq]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hrp : r = p
          · subst hrp; rw [Matrix.diagonal_apply_ne _ hpq, mul_zero]
          · rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hrp, star_zero, zero_mul]
      · rw [Matrix.det_diagonal]
        have hprod4 : (∏ pq : Bool × Bool, diagEntry m pq) =
            diagEntry m (false, false) * diagEntry m (false, true) *
              diagEntry m (true, false) * diagEntry m (true, true) := by
          rw [Fintype.prod_prod_type]
          simp only [Fintype.prod_bool]
          ring
        rw [hprod4]
        dsimp only [diagEntry]
        refine mul_inv_cancel₀ ?_
        have hne (u : ℝ) : z_cay u ≠ 0 := by
          intro h0; have := hz_norm u; rw [h0, norm_zero] at this; norm_num at this
        exact mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)
    let W_pack (m : Fin M × Fin M × Fin M) : Register N :=
      (1 : ℂ) • ((TwoQubitCircuit.singleOn a₀ b₁ hab (diagGate m)).eval : Register N)
    have hW_mem (m : Fin M × Fin M × Fin M) :
        W_pack m ∈ GaloisForLFunctions.HTGeometry.phaseCircuitMatrixImageAtMost N 1 :=
      GaloisForLFunctions.HTGeometry.mem_phaseCircuitMatrixImageAtMost_iff.mpr
        ⟨1, norm_one, TwoQubitCircuit.singleOn a₀ b₁ hab (diagGate m), le_rfl, rfl⟩
    -- Evaluate W_pack m on the computational basis state matching pq on (a₀, b₁) and false elsewhere
    let basisCfg (pq : Bool × Bool) : Config N :=
      fun i => if i = a₀ then pq.1 else if i = b₁ then pq.2 else false
    have hW_diag_entry (m : Fin M × Fin M × Fin M) (pq : Bool × Bool) :
        W_pack m (basisCfg pq) (basisCfg pq) = diagEntry m pq := by
      dsimp only [W_pack]
      rw [one_smul, TwoQubitCircuit.singleOn_eval]
      unfold GaloisForLFunctions.HTGeometry.twoQubitLift
      rw [GaloisForLFunctions.HTGeometry.unitaryGroupReindex_coe]
      change (Quantum.tensorGate
        (GaloisForLFunctions.HTGeometry.specialUnitaryAsUnitary (diagGate m)) 1).val
          ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig a₀ b₁ hab).symm.symm (basisCfg pq))
          ((GaloisForLFunctions.HTGeometry.splitTwoQubitConfig a₀ b₁ hab).symm.symm (basisCfg pq)) = _
      rw [Quantum.tensorGate_val, Equiv.symm_symm]
      have hx_a : basisCfg pq a₀ = pq.1 := if_pos rfl
      have hx_b : basisCfg pq b₁ = pq.2 := by simp [basisCfg, hab.symm]
      change (diagGate m : Matrix (Bool × Bool) (Bool × Bool) ℂ)
          (basisCfg pq a₀, basisCfg pq b₁) (basisCfg pq a₀, basisCfg pq b₁) *
        (1 : Matrix ({q : Fin N // q ≠ a₀ ∧ q ≠ b₁} → Bool)
          ({q : Fin N // q ≠ a₀ ∧ q ≠ b₁} → Bool) ℂ)
          (fun q => basisCfg pq q.1) (fun q => basisCfg pq q.1) = _
      rw [hx_a, hx_b, Matrix.one_apply_eq, mul_one]
      exact Matrix.diagonal_apply_eq (diagEntry m) pq
    have hentry_le_opNorm (A_mat : Register N) (x₀ : Config N) : ‖A_mat x₀ x₀‖ ≤ ‖A_mat‖ := by
      let e_x : EuclideanSpace ℂ (Config N) := EuclideanSpace.single x₀ 1
      have he_n : ‖e_x‖ = 1 := by simp [e_x]
      have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) A_mat) e_x
      rw [Matrix.l2_opNorm_toEuclideanCLM, he_n, mul_one] at hle
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [EuclideanSpace.norm_sq_eq] at hsq_le
      have hsingle : ‖(Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) A_mat e_x).ofLp x₀‖ ^ 2 ≤
          ∑ z : Config N, ‖(Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) A_mat e_x).ofLp z‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun z => ‖(Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) A_mat e_x).ofLp z‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀)
      have happ : (Matrix.toEuclideanCLM (n := Config N) (𝕜 := ℂ) A_mat e_x).ofLp x₀ = A_mat x₀ x₀ := by
        rw [Matrix.ofLp_toEuclideanCLM]; simp [e_x]
      rw [happ] at hsingle
      have hcomb := hsingle.trans hsq_le
      rw [← Real.sqrt_sq (norm_nonneg (A_mat x₀ x₀)), ← Real.sqrt_sq (norm_nonneg A_mat)]
      exact Real.sqrt_le_sqrt hcomb
    choose idx_map hidx_dist using fun m => hcov (W_pack m) (hW_mem m)
    have hinj : Function.Injective idx_map := by
      intro m m' heq
      have htri : ‖W_pack m - W_pack m'‖ ≤ 2 * ε := by
        calc ‖W_pack m - W_pack m'‖
            = ‖(W_pack m - Y (idx_map m)) - (W_pack m' - Y (idx_map m'))‖ := by
                rw [heq]; congr 1; abel
          _ ≤ ‖W_pack m - Y (idx_map m)‖ + ‖W_pack m' - Y (idx_map m')‖ := norm_sub_le _ _
          _ ≤ ε + ε := add_le_add (hidx_dist m) (hidx_dist m')
          _ = 2 * ε := by ring
      have hcoord_eq {k k' : Fin M}
          (pq : Bool × Bool)
          (hd₁ : diagEntry m pq = z_cay (gridPt k))
          (hd₂ : diagEntry m' pq = z_cay (gridPt k')) : k = k' := by
        by_contra hne
        have hent : ‖z_cay (gridPt k) - z_cay (gridPt k')‖ ≤ 2 * ε := by
          have h1 := hentry_le_opNorm (W_pack m - W_pack m') (basisCfg pq)
          rw [Matrix.sub_apply, hW_diag_entry m pq, hW_diag_entry m' pq, hd₁, hd₂] at h1
          exact h1.trans htri
        have hsep := hz_sep (hgrid_Icc k) (hgrid_Icc k')
        have hge3 : 3 * ε ≤ |gridPt k - gridPt k'| := by
          have hne_val : (k.val : ℤ) - (k'.val : ℤ) ≠ 0 := by
            intro h0; apply hne; exact Fin.ext (by omega)
          have habs1 : (1 : ℝ) ≤ |(k.val : ℝ) - (k'.val : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |(k.val : ℤ) - (k'.val : ℤ)| := Int.one_le_abs hne_val
            exact_mod_cast h1
          have hrew : |gridPt k - gridPt k'| = 3 * ε * |(k.val : ℝ) - (k'.val : ℝ)| := by
            dsimp only [gridPt]
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 3 * ε)]
          rw [hrew]
          nlinarith only [hε, habs1]
        linarith only [hε, hent, hsep, hge3]
      have h1 : m.1 = m'.1 := hcoord_eq (false, false) rfl rfl
      have h2 : m.2.1 = m'.2.1 := hcoord_eq (false, true) rfl rfl
      have h3 : m.2.2 = m'.2.2 := hcoord_eq (true, false) rfl rfl
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hcard := Fintype.card_le_of_injective idx_map hinj
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_three] using hcard
  refine ⟨hpack, fun {b} hb hN3 {K} Y hcov => ?_⟩
  let δ : ℝ := ((2 : ℝ) ^ (b * N ^ 2))⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hK_floor := hpack (half_pos hδ_pos) Y hcov
  have hpow_ge2 : 2 ≤ b * N ^ 2 := by nlinarith only [hb, hN3]
  have hM_ge : 2 ^ (b * N ^ 2 - 2) ≤ Nat.floor (1 / (3 * (δ / 2))) + 1 := by
    have hquot : (2 : ℝ) ^ (b * N ^ 2 - 2) ≤ 1 / (3 * (δ / 2)) := by
      have hsplit : (2 : ℝ) ^ (b * N ^ 2) = (2 : ℝ) ^ (b * N ^ 2 - 2) * 4 := by
        have hexp : b * N ^ 2 = (b * N ^ 2 - 2) + 2 := by omega
        rw [hexp, pow_add]; norm_num
      have hval : 1 / (3 * (δ / 2)) = (8 / 3 : ℝ) * (2 : ℝ) ^ (b * N ^ 2 - 2) := by
        dsimp only [δ]
        rw [hsplit]
        have hp_ne : (2 : ℝ) ^ (b * N ^ 2 - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp [hp_ne]
        ring
      rw [hval]
      linarith only [pow_pos (by norm_num : (0 : ℝ) < 2) (b * N ^ 2 - 2)]
    have hnat : 2 ^ (b * N ^ 2 - 2) ≤ Nat.floor (1 / (3 * (δ / 2))) :=
      Nat.le_floor (by exact_mod_cast hquot)
    omega
  have hK_lb : 2 ^ (3 * b * N ^ 2 - 6) ≤ K := by
    have hp3 : (2 ^ (b * N ^ 2 - 2)) ^ 3 ≤ (Nat.floor (1 / (3 * (δ / 2))) + 1) ^ 3 :=
      Nat.pow_le_pow_left hM_ge 3
    have hexp3 : (2 ^ (b * N ^ 2 - 2)) ^ 3 = 2 ^ (3 * b * N ^ 2 - 6) := by
      rw [← pow_mul]
      congr 1
      have h3 : 3 * (b * N ^ 2) = 3 * b * N ^ 2 := by ring
      omega
    rw [hexp3] at hp3
    exact hp3.trans hK_floor
  refine ⟨hK_lb, ?_⟩
  have hK_real : (2 : ℝ) ^ (3 * b * N ^ 2 - 6) ≤ (K : ℝ) := by exact_mod_cast hK_lb
  have hrew_prod : (2 : ℝ) ^ (3 * b * N ^ 2 - 6) * δ = (2 : ℝ) ^ (2 * b * N ^ 2 - 6) := by
    dsimp only [δ]
    have hexp_split : 3 * b * N ^ 2 - 6 = (2 * b * N ^ 2 - 6) + b * N ^ 2 := by
      have h9 : 9 ≤ b * N ^ 2 := by nlinarith only [hb, hN3]
      have h3 : 3 * (b * N ^ 2) = 3 * b * N ^ 2 := by ring
      have h2 : 2 * (b * N ^ 2) = 2 * b * N ^ 2 := by ring
      omega
    rw [hexp_split, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ two_ne_zero)]
  rw [← hrew_prod]
  exact mul_le_mul_of_nonneg_right hK_real hδ_pos.le

/-- Exact budget-threshold dichotomy for cylindrical semi-algebraic quantifier elimination at
quadratic micro-collar precision `δ = ((2 : ℝ) ^ (b * N ^ 2))⁻¹`:
for `B_SA(N, j, C) = ((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℝ)` (`1 ≤ b`, `1 ≤ C`, `2 ≤ N`):
1. **Linear-in-`N` convergence regime (`j ≤ (b * N) / (4 * C)` and `j + 1 ≤ 2 ^ (N - 1)`):**
   `B_SA(N, j, C) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹ ≤ ((2 : ℝ) ^ ((b * N ^ 2) / 2))⁻¹`.
2. **Superlinear divergence regime (`(b * N + C - 1) / C ≤ j`):**
   `(2 : ℝ) ^ (b * N) ≤ B_SA(N, j, C) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹`.
3. **Sub-Hilbert physical Pauli-chain clearance:** for all sufficiently large `k` (`N = k + 3`)
   and all `δ ≤ 1 / 250`, `prefixGenerator (k + 1) x` has product-Gaussian probability `= 0` of
   entering `Ioc (1 / 10) (1 / 10 + δ)` at any budget `j ≤ 2 ^ (k + 3) / (7 * (k + 4))`. -/
theorem semialgebraic_charpoly_budget_threshold_dichotomy :
    (∀ {N b C j : ℕ}, 2 ≤ N → 1 ≤ b → 1 ≤ C →
      j ≤ (b * N) / (4 * C) → j + 1 ≤ 2 ^ (N - 1) →
      (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹ ≤
        ((2 : ℝ) ^ ((b * N ^ 2) / 2))⁻¹) ∧
    (∀ {N b C j : ℕ}, 1 ≤ N → 1 ≤ b → 1 ≤ C →
      (b * N + C - 1) / C ≤ j →
      (2 : ℝ) ^ (b * N) ≤
        (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹) ∧
    (∀ᶠ k : ℕ in atTop, ∀ {δ : ℝ}, δ ≤ 1 / 250 →
      (Measure.pi fun _ : PrefixIndex (k + 1) => gaussianReal 0 1)
        {x : PrefixIndex (k + 1) → ℝ |
          ∃ j ≤ 2 ^ (k + 3) / (7 * (k + 4)),
            criticalHeight (prefixGenerator (k + 1) x) j ∈ Ioc (1 / 10) (1 / 10 + δ)} = 0) := by
  refine ⟨fun {N b C j} hN hb hC hj_le hj_pow => ?_,
    fun {N b C j} hN hb hC hj_ge => ?_,
    gaussian_subhilbert_criticalHeight_tenth_band_prob_zero⟩
  · -- Part 1: Convergence for j ≤ (b * N) / (4 * C)
    have hbase_le : 2 ^ (N + 1) * (j + 1) ≤ 2 ^ (2 * N) := by
      calc 2 ^ (N + 1) * (j + 1)
          ≤ 2 ^ (N + 1) * 2 ^ (N - 1) := Nat.mul_le_mul_left _ hj_pow
        _ = 2 ^ ((N + 1) + (N - 1)) := (pow_add 2 (N + 1) (N - 1)).symm
        _ = 2 ^ (2 * N) := by congr 1; omega
    have h4Cj : 4 * C * j ≤ b * N := by
      have h := Nat.mul_div_le (b * N) (4 * C)
      have hm := Nat.mul_le_mul_left (4 * C) hj_le
      omega
    have hexp_le : 2 * N * (C * j) ≤ (b * N ^ 2) / 2 := by
      have hmul : 2 * (2 * N * (C * j)) ≤ b * N ^ 2 := by
        calc 2 * (2 * N * (C * j))
            = (4 * C * j) * N := by ring
          _ ≤ (b * N) * N := Nat.mul_le_mul_right N h4Cj
          _ = b * N ^ 2 := by ring
      omega
    have hpow_nat : (2 ^ (N + 1) * (j + 1)) ^ (C * j) ≤ 2 ^ (b * N ^ 2 - (b * N ^ 2) / 2) := by
      have hhalf_le : (b * N ^ 2) / 2 ≤ b * N ^ 2 - (b * N ^ 2) / 2 := by omega
      calc (2 ^ (N + 1) * (j + 1)) ^ (C * j)
          ≤ (2 ^ (2 * N)) ^ (C * j) := Nat.pow_le_pow_left hbase_le (C * j)
        _ = 2 ^ (2 * N * (C * j)) := (pow_mul 2 (2 * N) (C * j)).symm
        _ ≤ 2 ^ (b * N ^ 2 - (b * N ^ 2) / 2) :=
            Nat.pow_le_pow_right (by decide) (hexp_le.trans hhalf_le)
    have hpow_real : (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (b * N ^ 2 - (b * N ^ 2) / 2) := by
      exact_mod_cast hpow_nat
    calc (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹
        ≤ (2 : ℝ) ^ (b * N ^ 2 - (b * N ^ 2) / 2) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_real (by positivity)
      _ = ((2 : ℝ) ^ ((b * N ^ 2) / 2))⁻¹ := by
          have hpow_inv :
              ((2 : ℝ) ^ (b * N ^ 2))⁻¹ =
                ((2 : ℝ) ^ (b * N ^ 2 - (b * N ^ 2) / 2))⁻¹ *
                  ((2 : ℝ) ^ ((b * N ^ 2) / 2))⁻¹ := by
            have hsplit : b * N ^ 2 = (b * N ^ 2 - (b * N ^ 2) / 2) + (b * N ^ 2) / 2 := by omega
            conv_lhs => rw [hsplit]
            rw [pow_add, _root_.mul_inv_rev, mul_comm]
          rw [hpow_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  · -- Part 2: Divergence for j ≥ (b * N + C - 1) / C
    have hCj_ge : b * N ≤ C * j := by
      have hdiv := Nat.div_mul_le_self (b * N + C - 1) C
      have hmod := Nat.div_add_mod (b * N + C - 1) C
      have hlt := Nat.mod_lt (b * N + C - 1) hC
      have hm := Nat.mul_le_mul_left C hj_ge
      omega
    have hbase_ge : 2 ^ (N + 1) ≤ 2 ^ (N + 1) * (j + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
    have hexp_ge : b * N ^ 2 + b * N ≤ (N + 1) * (C * j) := by
      calc b * N ^ 2 + b * N
          = (N + 1) * (b * N) := by ring
        _ ≤ (N + 1) * (C * j) := Nat.mul_le_mul_left (N + 1) hCj_ge
    have hpow_nat : 2 ^ (b * N ^ 2 + b * N) ≤ (2 ^ (N + 1) * (j + 1)) ^ (C * j) := by
      calc 2 ^ (b * N ^ 2 + b * N)
          ≤ 2 ^ ((N + 1) * (C * j)) := Nat.pow_le_pow_right (by decide) hexp_ge
        _ = (2 ^ (N + 1)) ^ (C * j) := pow_mul 2 (N + 1) (C * j)
        _ ≤ (2 ^ (N + 1) * (j + 1)) ^ (C * j) := Nat.pow_le_pow_left hbase_ge (C * j)
    have hpow_real : (2 : ℝ) ^ (b * N ^ 2 + b * N) ≤
        (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) := by
      exact_mod_cast hpow_nat
    calc (2 : ℝ) ^ (b * N)
        = (2 : ℝ) ^ (b * N ^ 2 + b * N) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹ := by
          rw [pow_add, mul_comm ((2 : ℝ) ^ (b * N ^ 2)),
            mul_inv_cancel_right₀ (pow_ne_zero _ two_ne_zero)]
      _ ≤ (((2 ^ (N + 1) * (j + 1)) ^ (C * j) : ℕ) : ℝ) * ((2 : ℝ) ^ (b * N ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hpow_real (by positivity)

#print axioms continuousCircuit_approx_iff_two_unconstrained_cayley_charts
#print axioms continuous_band_frontier_convex_partition
#print axioms netFree_polyCurve_band_convex_cover_and_gaussian_bound
#print axioms oneGate_epsNet_metric_blowup
#print axioms semialgebraic_charpoly_budget_threshold_dichotomy

end
end GaloisForLFunctions.HTGeometry.AccuracyScales.TenthPlateau
