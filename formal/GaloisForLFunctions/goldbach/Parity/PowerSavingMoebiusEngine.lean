import GaloisForLFunctions.FamilyContinuationTheory.UniformSubpolynomialBoundsForDirichletTwists
import GaloisForLFunctions.RHTower.CoprimeMobiusSumsZeroFree
import GaloisForLFunctions.RHTower.MobiusMertensAbscissaLittlewood
import GaloisForLFunctions.RHTower.TwistedMobiusPerronShift

/-!
# Analytic engine for conductor-uniform Möbius twists, coprime progressions, and Bombieri–Vinogradov

Given a common zero-free abscissa `Θ ∈ [1 / 2, 1]` for `ζ(s)` and all nonprincipal Dirichlet
`L`-functions:

1. `exists_uniform_norm_sum_primitive_twisted_moebius_le_of_zeroFree`: combining conductor-uniform
   subpolynomial lower bounds (`exists_uniform_lower_bound_subpolynomial`) with the shifted smooth
   Perron formula yields a single constant `C(ε) > 0` independent of conductor `r`, primitive
   nonprincipal character `ψ mod r`, and cutoff `M` such that
   `‖∑_{1 ≤ n ≤ M} μ(n) ψ(n)‖ ≤ C(ε) r^ε (M + 1)^(Θ + ε)`.
2. `mobiusAF_eq_smoothAF_mul_moebius` and `sum_coprime_moebius_mul_eq_sum_smooth`: the coprime
   Möbius function satisfies the exact Dirichlet-convolution lift `μ_E = 1_{E-smooth} * μ`,
   expressing every coprime multiplicative Möbius partial sum as an `E`-smooth average of untwisted
   or primitive-twisted Möbius partial sums.
3. `exists_sum_smooth_inv_sqrt_le` and `exists_uniform_norm_sum_coprime_twisted_moebius_le_of_zeroFree`:
   bounding `∑_{d ≤ M, d Q-smooth} d^{-1/2} ≤ C'(η) Q^η` via finite Euler-product factorization lifts
   the primitive bound uniformly to all characters `χ mod q` (principal, nonprincipal, primitive, or
   imprimitive) and all auxiliary coprimality moduli `R ≥ 1`:
   `‖∑_{1 ≤ n ≤ M, (n, R) = 1} μ(n) χ(n)‖ ≤ C(ε) (q R)^ε (M + 1)^(Θ + ε)`.
4. `exists_uniform_abs_sum_coprime_moebius_progression_le_of_zeroFree` and
   `exists_maximal_moebius_bv_le_of_zeroFree`: because `1 / ζ(s)` has no pole at `s = 1`, even the
   principal character cancels at exponent `Θ`, so character orthogonality modulo `m` cancels the
   `1 / φ(m)` normalization and yields pointwise power-saving coprime Möbius bounds in every reduced
   residue class and maximal Bombieri–Vinogradov bounds across `1 ≤ m ≤ Q`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Complex Finset Filter MeasureTheory ArithmeticFunction
open GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.FamilyContinuationTheory
open scoped BigOperators Topology ArithmeticFunction.Moebius LSeries.notation

noncomputable section
set_option autoImplicit false

local instance (E : Set ℕ) : DecidablePred (RHTower.CoprimeMobius.IsSmooth E) :=
  fun _ => Classical.propDecidable _

/-! ## Conductor-uniform Littlewood law for primitive nonprincipal twisted Möbius sums -/

/-- Universal nonvanishing hypothesis right of `Θ` for all nonprincipal Dirichlet `L`-functions. -/
def DirichletZeroFreeRightOf (Θ : ℝ) : Prop :=
  ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r) {s : ℂ},
    Θ < s.re → ψ ≠ 1 → DirichletCharacter.LFunction ψ s ≠ 0

theorem zeroAbscissa_le_of_zeroFree {Θ : ℝ} (hzf : DirichletZeroFreeRightOf Θ)
    {r : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive) :
    RHTower.zeroAbscissa ψ ≤ Θ :=
  csSup_le (RHTower.zeroReSet_nonempty hψ hprim) fun _x ⟨ρ, hzero, hre⟩ =>
    hre ▸ le_of_not_gt fun hgt => hzf r ψ hgt hψ hzero

/-- Conductor-uniform reciprocal `L`-function shift data on `verticalStrip (Θ + δ) 2`. -/
theorem exists_uniform_inv_LFunction_shift_data {Θ : ℝ} (hzf : DirichletZeroFreeRightOf Θ)
    {δ a : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r),
      ψ ≠ 1 → ψ.IsPrimitive →
        DifferentiableOn ℂ (fun s : ℂ => (DirichletCharacter.LFunction ψ s)⁻¹)
          (verticalStrip (Θ + δ) 2) ∧
        ∀ s ∈ verticalStrip (Θ + δ) 2,
          ‖(DirichletCharacter.LFunction ψ s)⁻¹‖ ≤
            (K₀ * (r : ℝ) ^ a) * (2 + |s.im|) ^ a := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_uniform_lower_bound_subpolynomial hδ hδ1 ha
  refine ⟨κ⁻¹, inv_pos.mpr hκ0, fun r _ ψ hψ hprim => ?_⟩
  have hΘψ : RHTower.zeroAbscissa ψ ≤ Θ := zeroAbscissa_le_of_zeroFree hzf hψ hprim
  have hne : ∀ s ∈ verticalStrip (Θ + δ) 2, DirichletCharacter.LFunction ψ s ≠ 0 := by
    intro s hs
    exact hzf r ψ (lt_of_lt_of_le (by linarith only [hδ]) hs.1) hψ
  refine ⟨fun s hs => (((DirichletCharacter.differentiable_LFunction hψ) s).inv
    (hne s hs)).differentiableWithinAt, fun s hs => ?_⟩
  have hlow := hκ r ψ hψ hprim s (by linarith only [hΘψ, hs.1])
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  have hy_pos : (0 : ℝ) < 2 + |s.im| := by linarith only [abs_nonneg s.im]
  have hprod_pos : 0 < κ * ((r : ℝ) * (2 + |s.im|)) ^ (-a) :=
    mul_pos hκ0 (Real.rpow_pos_of_pos (mul_pos hr_pos hy_pos) _)
  have hL_pos : 0 < ‖DirichletCharacter.LFunction ψ s‖ := lt_of_lt_of_le hprod_pos hlow
  rw [norm_inv]
  refine ((inv_le_inv₀ hL_pos hprod_pos).mpr hlow).trans_eq ?_
  rw [mul_inv, Real.mul_rpow hr_pos.le hy_pos.le, mul_inv,
    Real.rpow_neg hr_pos.le, Real.rpow_neg hy_pos.le, inv_inv, inv_inv]
  ring

/-- Shifted smooth Perron identity at the conductor-independent abscissa `Θ + δ`. -/
theorem primitive_twistedMobius_perron_shift_of_zeroFree {Θ : ℝ}
    (hΘ : (1 : ℝ) / 2 ≤ Θ) (hΘ1 : Θ ≤ 1) (hzf : DirichletZeroFreeRightOf Θ)
    {r : ℕ} [NeZero r] {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) (hprim : ψ.IsPrimitive)
    {δ a Nw H : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ha : 0 < a) (hN : 0 < Nw) (hH : 0 < H) :
    (2 * Real.pi : ℝ) • (∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight Nw H (n : ℝ) : ℝ) : ℂ)) =
      ∫ y : ℝ, (DirichletCharacter.LFunction ψ
            (((Θ + δ : ℝ) : ℂ) + (y : ℝ) * I))⁻¹ *
          mellin (fun x : ℝ => ((smoothWeight Nw H x : ℝ) : ℂ))
            (((Θ + δ : ℝ) : ℂ) + (y : ℝ) * I) := by
  obtain ⟨K₀, hK₀, hdata⟩ := exists_uniform_inv_LFunction_shift_data hzf hδ hδ1 ha
  obtain ⟨hFdiff, hFbd⟩ := hdata r ψ hψ hprim
  have hc0 : 0 < Θ + δ := by linarith only [hΘ, hδ]
  have hc2 : Θ + δ ≤ 2 := by linarith only [hΘ1, hδ1]
  have hKb : 0 ≤ K₀ * (r : ℝ) ^ a :=
    mul_nonneg hK₀.le (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  have hperron := tsum_mul_smoothWeight_eq_integral (a := ↗ψ * ↗μ)
    (RHTower.norm_twistedMobiusCoeff_le_one ψ) (by simp) hN hH (by norm_num : (1 : ℝ) < 2)
  rw [hperron]
  have hline : ∀ y : ℝ,
      (∑' n : ℕ, (↗ψ * ↗μ) n * (n : ℂ) ^ (-((2 : ℂ) + (y : ℝ) * I))) *
          mellin (fun x : ℝ => ((smoothWeight Nw H x : ℝ) : ℂ)) ((2 : ℂ) + (y : ℝ) * I) =
        (DirichletCharacter.LFunction ψ ((2 : ℂ) + (y : ℝ) * I))⁻¹ *
          mellin (fun x : ℝ => ((smoothWeight Nw H x : ℝ) : ℂ)) ((2 : ℂ) + (y : ℝ) * I) := by
    intro y
    rw [RHTower.tsum_twistedMobius_cpow_eq_inv ψ (by simp : (1 : ℝ) < ((2 : ℂ) + (y : ℝ) * I).re)]
  rw [integral_congr_ae (Eventually.of_forall hline)]
  exact integral_mul_mellin_smoothWeight_shift hN hH hc0 hc2 hFdiff hKb ha.le hFbd

private lemma sum_Icc_twisted_moebius_eq_partialSumSeq {r : ℕ} (ψ : DirichletCharacter ℂ r)
    (M : ℕ) :
    ∑ n ∈ Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n =
      RHTower.partialSumSeq (↗ψ * ↗μ) M := by
  rw [RHTower.partialSumSeq]
  have hsub : Icc 1 M ⊆ range (M + 1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun n _ => ?_
    simp [mul_comm]
  · intro n hn hnot
    have hn0 : n = 0 := by
      rw [mem_range] at hn
      rw [mem_Icc, not_and_or] at hnot
      omega
    subst hn0
    simp

private lemma sum_Icc_moebius_eq_mobiusMertensPartialSum (M : ℕ) :
    ∑ n ∈ Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) =
      RHTower.mobiusMertensPartialSum M := by
  rw [RHTower.mobiusMertensPartialSum]
  have hsub : Icc 1 M ⊆ range (M + 1) := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun n _ => ?_
    simp [RHTower.mobiusComplexCoefficient]
  · intro n hn hnot
    have hn0 : n = 0 := by
      rw [mem_range] at hn
      rw [mem_Icc, not_and_or] at hnot
      omega
    subst hn0
    simp [RHTower.mobiusComplexCoefficient]

/-- **Conductor-uniform Littlewood bound for primitive nonprincipal twisted Möbius sums.** -/
theorem exists_uniform_norm_sum_primitive_twisted_moebius_le_of_zeroFree {Θ : ℝ}
    (hΘ : (1 : ℝ) / 2 ≤ Θ) (hΘ1 : Θ ≤ 1) (hzf : DirichletZeroFreeRightOf Θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r),
      ψ ≠ 1 → ψ.IsPrimitive → ∀ M : ℕ,
        ‖∑ n ∈ Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n‖ ≤
          C * (r : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) := by
  by_cases hlarge : 1 ≤ Θ + ε
  · refine ⟨1, zero_lt_one, fun r _ ψ _ _ M => ?_⟩
    rw [sum_Icc_twisted_moebius_eq_partialSumSeq]
    have hlin := RHTower.norm_partialSumSeq_le (RHTower.norm_twistedMobiusCoeff_le_one ψ) M
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)) hε.le
    have hbase : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    calc
      ‖RHTower.partialSumSeq (↗ψ * ↗μ) M‖ ≤ (M : ℝ) + 1 := hlin
      _ = 1 * 1 * ((M : ℝ) + 1) ^ (1 : ℝ) := by rw [one_mul, one_mul, Real.rpow_one]
      _ ≤ 1 * (r : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr1 zero_le_one)
            (Real.rpow_le_rpow_of_exponent_le hbase hlarge)
            (by positivity) (by positivity)
  have hrlt : Θ + ε < 1 := lt_of_not_ge hlarge
  let δ : ℝ := ε / 8
  let a : ℝ := ε / 8
  let q : ℝ := ε / 4
  let c : ℝ := Θ + δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have haq : a < q := by dsimp [a, q]; linarith
  have hq0 : 0 ≤ q := (lt_trans ha haq).le
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c, δ]; linarith
  have hcr : c + q ≤ Θ + ε := by dsimp [c, δ, q]; linarith
  obtain ⟨C₀, C₁, hC₀, hC₁, hmass⟩ :=
    exists_integral_norm_mul_mellin_smoothWeight_fractional_bound
  obtain ⟨K₀, hK₀, hdata⟩ := exists_uniform_inv_LFunction_shift_data hzf hδ hδ1 ha
  let P : ℝ := C₀ ^ (1 - q) * C₁ ^ q
  let E₀ : ℝ := 2 * (K₀ * 3 ^ a) * (1 / c + P * (1 / (q - a))) * 2 ^ (c + q)
  let Cout : ℝ := E₀ / (2 * Real.pi) + 2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hqa : 0 < q - a := sub_pos.mpr haq
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  have hCout : 0 < Cout := by dsimp [Cout]; positivity
  refine ⟨Cout, hCout, fun r _ ψ hψ hprim M => ?_⟩
  rw [sum_Icc_twisted_moebius_eq_partialSumSeq]
  have hr1_base : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hra_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ a := Real.one_le_rpow hr1_base ha.le
  have hra_le : (r : ℝ) ^ a ≤ (r : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hr1_base (by dsimp [a]; linarith only [hε])
  rcases M.eq_zero_or_pos with rfl | hM
  · have hzero : ‖RHTower.partialSumSeq (↗ψ * ↗μ) 0‖ ≤ 1 := by
      simpa using RHTower.norm_partialSumSeq_le (RHTower.norm_twistedMobiusCoeff_le_one ψ) 0
    have h1_le : (1 : ℝ) ≤ Cout * (r : ℝ) ^ ε * ((0 : ℕ) + 1 : ℝ) ^ (Θ + ε) := by
      have hrε1 : (1 : ℝ) ≤ (r : ℝ) ^ ε := Real.one_le_rpow hr1_base hε.le
      have hC1 : (1 : ℝ) ≤ Cout := by
        dsimp [Cout]
        have : 0 ≤ E₀ / (2 * Real.pi) := by positivity
        linarith
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      nlinarith only [hC1, hrε1]
    exact hzero.trans h1_le
  obtain ⟨hFdiff, hFbd⟩ := hdata r ψ hψ hprim
  let Kb : ℝ := K₀ * (r : ℝ) ^ a
  let E : ℝ := E₀ * (r : ℝ) ^ a
  have hKb : 0 ≤ Kb := by dsimp [Kb]; positivity
  let B : ℝ := (M : ℝ) + 1
  let r_exp : ℝ := Θ + ε
  let H : ℝ := B ^ r_exp
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) M]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hr_pos : 0 < r_exp := by dsimp [r_exp]; linarith
  have hr1 : r_exp < 1 := by simpa [r_exp] using hrlt
  have hH1 : 1 ≤ H := by dsimp [H]; exact Real.one_le_rpow hB hr_pos.le
  have hH : 0 < H := zero_lt_one.trans_le hH1
  have hHle : H ≤ B := by
    dsimp [H]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hr1.le
  have hX : (M : ℝ) + H ≤ 2 * B := by dsimp [B]; linarith
  have hR : ((M : ℝ) + H) / H ≤ 2 * B := (div_le_self (by positivity) hH1).trans hX
  let F : ℂ → ℂ := fun s => (DirichletCharacter.LFunction ψ s)⁻¹
  have hFline : ∀ y : ℝ, ‖F ((c : ℂ) + (y : ℝ) * I)‖ ≤ Kb * (2 + |y|) ^ a := by
    intro y
    simpa [F, Kb, c] using hFbd (((c : ℝ) : ℂ) + (y : ℝ) * I) (line_mem_verticalStrip le_rfl hc2 y)
  have hprod : Integrable (fun y : ℝ => F ((c : ℂ) + (y : ℝ) * I) *
      mellin (fun x : ℝ => ((smoothWeight (M : ℝ) H x : ℝ) : ℂ)) ((c : ℂ) + (y : ℝ) * I)) :=
    integrable_mul_mellin_smoothWeight_line hMreal hH hc hFdiff.continuousOn hKb ha.le hFbd
      le_rfl hc2
  have hperron := primitive_twistedMobius_perron_shift_of_zeroFree hΘ hΘ1 hzf hψ hprim
    hδ hδ1 ha hMreal hH
  have hmassLine := hmass (M : ℝ) H c a q Kb hMreal hH hc ha.le haq hq1 hKb F hFline hprod
  have hpowXc : ((M : ℝ) + H) ^ c ≤ 2 ^ (c + q) * B ^ r_exp := by
    calc
      ((M : ℝ) + H) ^ c ≤ (2 * B) ^ c := Real.rpow_le_rpow (by positivity) hX hc.le
      _ = 2 ^ c * B ^ c := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 2 ^ (c + q) * B ^ r_exp :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hq0]))
          (Real.rpow_le_rpow_of_exponent_le hB (by dsimp [r_exp, c, δ]; linarith))
          (by positivity) (by positivity)
  have hpowRX : (((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c ≤ 2 ^ (c + q) * B ^ r_exp := by
    calc
      (((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c
        ≤ (2 * B) ^ q * (2 * B) ^ c :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) hR hq0)
            (Real.rpow_le_rpow (by positivity) hX hc.le) (by positivity) (by positivity)
      _ = (2 * B) ^ (c + q) := by rw [← Real.rpow_add (by positivity)]; ring_nf
      _ = 2 ^ (c + q) * B ^ (c + q) := Real.mul_rpow (by norm_num) hB0.le
      _ ≤ 2 ^ (c + q) * B ^ r_exp :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB (by simpa [r_exp] using hcr)) (by positivity)
  have hmassPower :
      ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℝ) * I) *
          mellin (fun x : ℝ => ((smoothWeight (M : ℝ) H x : ℝ) : ℂ))
            ((c : ℂ) + (y : ℝ) * I)‖ ≤ E * B ^ r_exp := by
    refine hmassLine.trans ?_
    have h1 : 2 * (Kb * 3 ^ a * (((M : ℝ) + H) ^ c / c)) ≤
        (2 * (Kb * 3 ^ a) * (1 / c) * 2 ^ (c + q)) * B ^ r_exp := by
      calc
        2 * (Kb * 3 ^ a * (((M : ℝ) + H) ^ c / c))
          = 2 * (Kb * 3 ^ a) * (1 / c) * ((M : ℝ) + H) ^ c := by ring
        _ ≤ 2 * (Kb * 3 ^ a) * (1 / c) * (2 ^ (c + q) * B ^ r_exp) :=
            mul_le_mul_of_nonneg_left hpowXc (by positivity)
        _ = (2 * (Kb * 3 ^ a) * (1 / c) * 2 ^ (c + q)) * B ^ r_exp := by ring
    have h2 : 2 * (Kb * 3 ^ a * ((C₀ ^ (1 - q) * C₁ ^ q) *
          (((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c)) * (1 / (q - a)) ≤
        (2 * (Kb * 3 ^ a) * (P * (1 / (q - a))) * 2 ^ (c + q)) * B ^ r_exp := by
      change 2 * (Kb * 3 ^ a * (P * (((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c)) *
          (1 / (q - a)) ≤ _
      calc
        2 * (Kb * 3 ^ a * (P * (((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c)) * (1 / (q - a))
          = 2 * (Kb * 3 ^ a) * (P * (1 / (q - a))) *
              ((((M : ℝ) + H) / H) ^ q * ((M : ℝ) + H) ^ c) := by ring
        _ ≤ 2 * (Kb * 3 ^ a) * (P * (1 / (q - a))) * (2 ^ (c + q) * B ^ r_exp) :=
            mul_le_mul_of_nonneg_left hpowRX (by positivity)
        _ = (2 * (Kb * 3 ^ a) * (P * (1 / (q - a))) * 2 ^ (c + q)) * B ^ r_exp := by ring
    refine (add_le_add h1 h2).trans_eq ?_
    dsimp [E, E₀, Kb]
    ring
  have hnormeq := congrArg norm hperron
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpi] at hnormeq
  have hintegralNorm :
      (2 * Real.pi) * ‖∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight (M : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ ≤
        E * B ^ r_exp := by
    rw [hnormeq]
    exact (norm_integral_le_integral_norm _).trans hmassPower
  have hsmooth :
      ‖∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight (M : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ ≤
        (E / (2 * Real.pi)) * B ^ r_exp := by
    rw [mul_comm] at hintegralNorm
    exact ((le_div_iff₀ hpi).mpr hintegralNorm).trans_eq (by ring)
  have hcmp := RHTower.Sieve.norm_tsum_smoothWeight_sub_sum_le_of_norm_le_one
    (RHTower.norm_twistedMobiusCoeff_le_one ψ) hMreal hH
  rw [Nat.floor_natCast] at hcmp
  have hsharp : ‖RHTower.partialSumSeq (↗ψ * ↗μ) M‖ ≤
      ‖∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight (M : ℝ) H (n : ℝ) : ℝ) : ℂ)‖ + (H + 1) := by
    rw [RHTower.partialSumSeq]
    have htri := norm_sub_le
      (∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight (M : ℝ) H (n : ℝ) : ℝ) : ℂ))
      ((∑' n : ℕ, (↗ψ * ↗μ) n * ((smoothWeight (M : ℝ) H (n : ℝ) : ℝ) : ℂ)) -
        ∑ n ∈ range (M + 1), (↗ψ * ↗μ) n)
    rw [sub_sub_cancel] at htri
    linarith only [htri, hcmp]
  have honePow : 1 ≤ B ^ r_exp := Real.one_le_rpow hB hr_pos.le
  calc
    ‖RHTower.partialSumSeq (↗ψ * ↗μ) M‖
      ≤ (E / (2 * Real.pi)) * B ^ r_exp + (B ^ r_exp + 1) := by
          dsimp [H] at hsharp
          linarith only [hsharp, hsmooth]
    _ ≤ ((E₀ / (2 * Real.pi)) * (r : ℝ) ^ a + 2 * (r : ℝ) ^ a) * B ^ r_exp := by
        have hE_eq : E / (2 * Real.pi) = (E₀ / (2 * Real.pi)) * (r : ℝ) ^ a := by
          dsimp [E]; ring
        rw [hE_eq]
        have hBpos : 0 ≤ B ^ r_exp := by positivity
        nlinarith only [honePow, hra_ge1, hBpos]
    _ = Cout * (r : ℝ) ^ a * B ^ r_exp := by dsimp [Cout]; ring
    _ ≤ Cout * (r : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hra_le hCout.le) (by positivity)

/-! ## Exact smooth-divisor coprimality lift `mobiusAF E = smoothAF E * moebius` -/

theorem mobiusAF_mul_zeta (E : Set ℕ) :
    RHTower.CoprimeMobius.mobiusAF E * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
      RHTower.CoprimeMobius.smoothAF E := by
  ext n
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  exact RHTower.CoprimeMobius.sum_divisors_mobiusAF E n

/-- **Exact Dirichlet-convolution lift of the `E`-coprime Möbius function:**
`μ_E = 1_{E-smooth} * μ` in `ArithmeticFunction ℤ`. -/
theorem mobiusAF_eq_smoothAF_mul_moebius (E : Set ℕ) :
    RHTower.CoprimeMobius.mobiusAF E =
      RHTower.CoprimeMobius.smoothAF E * ArithmeticFunction.moebius := by
  rw [← mobiusAF_mul_zeta E, mul_assoc, ArithmeticFunction.coe_zeta_mul_moebius, mul_one]

/-- **Exact `E`-smooth decomposition of completely multiplicative coprime Möbius partial sums.** -/
theorem sum_mobiusAF_mul_eq_sum_smooth (E : Set ℕ) {f : ℕ → ℂ}
    (hf : ∀ a b : ℕ, f (a * b) = f a * f b) (M : ℕ) :
    ∑ n ∈ Icc 1 M, ((RHTower.CoprimeMobius.mobiusAF E n : ℤ) : ℂ) * f n =
      ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth E),
        f d * ∑ m ∈ Icc 1 (M / d), ((ArithmeticFunction.moebius m : ℤ) : ℂ) * f m := by
  have hexp : ∀ n ∈ Icc 1 M,
      ((RHTower.CoprimeMobius.mobiusAF E n : ℤ) : ℂ) * f n =
        ∑ p ∈ n.divisorsAntidiagonal,
          (((RHTower.CoprimeMobius.smoothAF E p.1 : ℤ) : ℂ) * f p.1) *
            (((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * f p.2) := by
    intro n _
    rw [mobiusAF_eq_smoothAF_mul_moebius E, ArithmeticFunction.mul_apply, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← Nat.mem_divisorsAntidiagonal.mp hp |>.1, hf p.1 p.2, Int.cast_mul]
    ring
  rw [sum_congr rfl hexp, ← sum_sigma']
  have hbij :
      ∑ x ∈ (Icc 1 M).sigma (fun n => n.divisorsAntidiagonal),
          (((RHTower.CoprimeMobius.smoothAF E x.2.1 : ℤ) : ℂ) * f x.2.1) *
            (((ArithmeticFunction.moebius x.2.2 : ℤ) : ℂ) * f x.2.2) =
        ∑ y ∈ (Icc 1 M).sigma (fun d => Icc 1 (M / d)),
          (((RHTower.CoprimeMobius.smoothAF E y.1 : ℤ) : ℂ) * f y.1) *
            (((ArithmeticFunction.moebius y.2 : ℤ) : ℂ) * f y.2) := by
    refine sum_bij (fun x _ => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hn, hp⟩ := mem_sigma.mp hx
      obtain ⟨hn1, hnM⟩ := mem_Icc.mp hn
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      have hdpos : 0 < x.2.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hprod; omega
      have hmpos : 0 < x.2.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hprod; omega
      have hdM : x.2.1 ≤ M := (Nat.le_mul_of_pos_right x.2.1 hmpos).trans (hprod.le.trans hnM)
      have hmM : x.2.2 ≤ M / x.2.1 :=
        (Nat.le_div_iff_mul_le hdpos).mpr ((mul_comm x.2.2 x.2.1).trans_le (hprod.le.trans hnM))
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdpos, hdM⟩, mem_Icc.mpr ⟨hmpos, hmM⟩⟩
    · intro x₁ _ x₂ _ heq
      have h1 : x₁.2.1 = x₂.2.1 := congrArg Sigma.fst heq
      have h2 : x₁.2.2 = x₂.2.2 := by
        have := Sigma.mk.inj_iff.mp heq
        exact eq_of_heq this.2
      have hp : x₁.2 = x₂.2 := Prod.ext h1 h2
      have hn1 := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ‹_›).2).1
      have hn2 := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ‹_›).2).1
      refine Sigma.ext ?_ (heq_of_eq hp)
      rw [← hn1, ← hn2, h1, h2]
    · intro y hy
      obtain ⟨hd, hm⟩ := mem_sigma.mp hy
      obtain ⟨hd1, _⟩ := mem_Icc.mp hd
      obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
      have hdm1 : 1 ≤ y.1 * y.2 := Nat.mul_pos hd1 hm1
      have hdmM : y.1 * y.2 ≤ M :=
        (mul_comm y.1 y.2).trans_le ((Nat.le_div_iff_mul_le hd1).mp hmM)
      refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩,
        mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdm1, hdmM⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, by omega⟩⟩, rfl⟩
  rw [hbij, sum_sigma', sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, RHTower.CoprimeMobius.smoothAF_apply]
  split_ifs <;> simp

private lemma isFree_primeFactors_iff_coprime {Q n : ℕ} (hQ : 1 ≤ Q) (hn : 1 ≤ n) :
    RHTower.CoprimeMobius.IsFree (Q.primeFactors : Set ℕ) n ↔ Nat.Coprime n Q := by
  constructor
  · rintro ⟨_, hfree⟩
    by_contra hnot
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnot
    have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_left n Q)
    have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right n Q)
    exact hfree p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
      (Nat.mem_primeFactors.mpr ⟨hp, hpQ, by omega⟩)
  · intro hcop
    refine ⟨by omega, fun p hpn hpQ => ?_⟩
    obtain ⟨hp, hdn, _⟩ := Nat.mem_primeFactors.mp hpn
    obtain ⟨_, hdQ, _⟩ := Nat.mem_primeFactors.mp hpQ
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdn hdQ)

theorem sum_coprime_moebius_mul_eq_sum_smooth {Q : ℕ} (hQ : 1 ≤ Q) {f : ℕ → ℂ}
    (hf : ∀ a b : ℕ, f (a * b) = f a * f b) (M : ℕ) :
    ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n Q),
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * f n =
      ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth (Q.primeFactors : Set ℕ)),
        f d * ∑ m ∈ Icc 1 (M / d), ((ArithmeticFunction.moebius m : ℤ) : ℂ) * f m := by
  rw [← sum_mobiusAF_mul_eq_sum_smooth (Q.primeFactors : Set ℕ) hf M, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  rw [RHTower.CoprimeMobius.mobiusAF, ArithmeticFunction.pmul_apply,
    RHTower.CoprimeMobius.freeAF_apply]
  by_cases hcop : Nat.Coprime n Q
  · rw [if_pos hcop, if_pos ((isFree_primeFactors_iff_coprime hQ hn1).mpr hcop), mul_one]
  · rw [if_neg hcop, if_neg (fun hf' => hcop ((isFree_primeFactors_iff_coprime hQ hn1).mp hf')),
      mul_zero, Int.cast_zero, zero_mul]

/-! ## Subpolynomial bound on `Q`-smooth inverse-square-root sums via Euler factorization -/

private lemma prod_primeFactors_le {Q : ℕ} (hQ : 1 ≤ Q) :
    ∏ p ∈ Q.primeFactors, p ≤ Q := by
  have hdvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ Q) → (∏ p ∈ s, p) ∣ Q := by
    intro s
    refine Finset.induction_on s (by simp) fun p t hpt ih hst => ?_
    rw [prod_insert hpt]
    have hp := hst p (mem_insert_self p t)
    have ht := ih fun q hq => hst q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp.1 (hst q (mem_insert_of_mem hq)).1).mpr fun heq => hpt (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 ht
  exact Nat.le_of_dvd hQ (hdvd Q.primeFactors fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩)

private lemma prime_inv_sqrt_le_three_quarters {p : ℕ} (hp : p.Prime) :
    ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h43 : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith only [hp2])]
    linarith only [hp2]
  exact ((inv_le_inv₀ (by linarith only [h43]) (by norm_num)).mpr h43).trans_eq (by norm_num)

/-- Subpolynomial bound `∑_{d ≤ M, d Q-smooth} d^{-1/2} ≤ C(η) Q^η` for all `Q ≥ 1`, `M ∈ ℕ`. -/
theorem exists_sum_smooth_inv_sqrt_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Q : ℕ}, 1 ≤ Q → ∀ M : ℕ,
      ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth (Q.primeFactors : Set ℕ)),
        ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ C * (Q : ℝ) ^ η := by
  have hlim_inv : Tendsto (fun x : ℝ => (1 - (x ^ (1 / 2 : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => (x ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    simpa using (tendsto_const_nhds.sub h0).inv₀ (by norm_num)
  have hev : ∀ᶠ x : ℝ in atTop, (1 - (x ^ (1 / 2 : ℝ))⁻¹)⁻¹ ≤ x ^ η := by
    filter_upwards [hlim_inv.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      (tendsto_rpow_atTop hη).eventually_ge_atTop 2] with x hx1 hx2
    linarith only [hx1, hx2]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨(4 : ℝ) ^ K₀, one_le_pow₀ (by norm_num), fun {Q} hQ M => ?_⟩
  let g : ℕ → ℝ := fun d => ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹
  have hg1 : g 1 = 1 := by simp [g]
  have hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := fun {m n} _ => by
    simp only [g, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_inv]
  have hg_pow : ∀ (p k : ℕ), g (p ^ k) = (g p) ^ k := fun p k => by
    simp only [g, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      mul_comm (k : ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, inv_pow]
  have hg_sum : ∀ {p : ℕ}, p.Prime → Summable fun k : ℕ => ‖g (p ^ k)‖ := by
    intro p hp
    have hlt : g p < 1 := lt_of_le_of_lt (prime_inv_sqrt_le_three_quarters hp) (by norm_num)
    have hfun : (fun k : ℕ => ‖g (p ^ k)‖) = fun k : ℕ => (g p) ^ k := by
      ext k
      rw [hg_pow, Real.norm_of_nonneg (by positivity)]
    rw [hfun]
    exact summable_geometric_of_lt_one (by positivity) hlt
  have hhas := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := g) hg1 hg_mul (fun hp => hg_sum hp) Q.primeFactors).2
  have hsub : ∀ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth (Q.primeFactors : Set ℕ)),
      d ∈ Nat.factoredNumbers Q.primeFactors := by
    intro d hd
    obtain ⟨_, hsm⟩ := mem_filter.mp hd
    refine Nat.mem_factoredNumbers.mpr ⟨hsm.1, fun p hp => ?_⟩
    exact hsm.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have hsum_le : ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth (Q.primeFactors : Set ℕ)),
      g d ≤ ∏ p ∈ Q.primeFactors with p.Prime, ∑' k : ℕ, g (p ^ k) := by
    rw [← sum_subtype_of_mem g hsub]
    exact sum_le_hasSum _ (fun i _ => by dsimp [g]; positivity) hhas
  have hfilt_eq : Q.primeFactors.filter Nat.Prime = Q.primeFactors :=
    filter_true_of_mem fun p hp => (Nat.mem_primeFactors.mp hp).1
  rw [hfilt_eq] at hsum_le
  have hprod_le : (∏ p ∈ Q.primeFactors, ∑' k : ℕ, g (p ^ k)) ≤
      (4 : ℝ) ^ K₀ * (Q : ℝ) ^ η := by
    have hfac : ∀ p ∈ Q.primeFactors, ∑' k : ℕ, g (p ^ k) = (1 - g p)⁻¹ := by
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      simp_rw [hg_pow]
      exact tsum_geometric_of_lt_one (by dsimp [g]; positivity)
        (lt_of_le_of_lt (prime_inv_sqrt_le_three_quarters hpp) (by norm_num))
    rw [prod_congr rfl hfac, ← prod_filter_mul_prod_filter_not Q.primeFactors (· < K₀)]
    have hsmall : (∏ p ∈ Q.primeFactors.filter (· < K₀), (1 - g p)⁻¹) ≤ (4 : ℝ) ^ K₀ := by
      have h4 : ∀ p ∈ Q.primeFactors.filter (· < K₀), (1 - g p)⁻¹ ≤ 4 := by
        intro p hp
        have hpp := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
        have hgp := prime_inv_sqrt_le_three_quarters hpp
        rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hgp])]
        linarith only [hgp]
      have hsubK : Q.primeFactors.filter (· < K₀) ⊆ range K₀ :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      calc
        (∏ p ∈ Q.primeFactors.filter (· < K₀), (1 - g p)⁻¹)
          ≤ ∏ _p ∈ Q.primeFactors.filter (· < K₀), (4 : ℝ) :=
            prod_le_prod (fun p hp => by
              have hgp := prime_inv_sqrt_le_three_quarters
                (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
              exact inv_nonneg.mpr (by linarith only [hgp])) h4
        _ = (4 : ℝ) ^ (Q.primeFactors.filter (· < K₀)).card := prod_const 4
        _ ≤ (4 : ℝ) ^ K₀ := by
            have hcard : (Q.primeFactors.filter (· < K₀)).card ≤ K₀ :=
              (card_le_card hsubK).trans (by simp)
            exact pow_le_pow_right₀ (by norm_num) hcard
    have hlarge : (∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (1 - g p)⁻¹) ≤
        (Q : ℝ) ^ η := by
      have hge : ∀ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (1 - g p)⁻¹ ≤ (p : ℝ) ^ η :=
        fun p hp => hK₀ p (not_lt.mp (mem_filter.mp hp).2)
      have hprod_p : (∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (p : ℝ)) ≤ Q := by
        have hsub_pf : Q.primeFactors.filter (fun p => ¬ p < K₀) ⊆ Q.primeFactors :=
          filter_subset _ _
        have h1 : (∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), p) ≤
            ∏ p ∈ Q.primeFactors, p :=
          prod_le_prod_of_subset_of_one_le' hsub_pf fun p hp _ =>
            (Nat.mem_primeFactors.mp hp).1.pos
        exact_mod_cast h1.trans (prod_primeFactors_le hQ)
      calc
        (∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (1 - g p)⁻¹)
          ≤ ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (p : ℝ) ^ η :=
            prod_le_prod (fun p hp => by
              have hgp := prime_inv_sqrt_le_three_quarters
                (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
              exact inv_nonneg.mpr (by linarith only [hgp])) hge
        _ = (∏ p ∈ Q.primeFactors.filter (fun p => ¬ p < K₀), (p : ℝ)) ^ η :=
            (Real.finset_prod_rpow _ _ (fun p _ => Nat.cast_nonneg p) η).symm
        _ ≤ (Q : ℝ) ^ η :=
            Real.rpow_le_rpow (prod_nonneg fun p _ => Nat.cast_nonneg p) hprod_p hη.le
    exact mul_le_mul hsmall hlarge
      (prod_nonneg fun p hp => by
        have hgp := prime_inv_sqrt_le_three_quarters
          (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
        exact inv_nonneg.mpr (by linarith only [hgp]))
      (by positivity)
  exact hsum_le.trans hprod_le

/-! ## Universal coprime character twist bound for all `χ mod q` -/

private lemma primitiveCharacter_ne_one_of_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, h, map_one]

private lemma div_add_one_rpow_le {M d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : (1 / 2 : ℝ) ≤ α)
    (hα1 : α ≤ 2) :
    (((M / d : ℕ) : ℝ) + 1) ^ α ≤ 4 * ((M : ℝ) + 1) ^ α * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiv_le : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / d := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self M d
  by_cases hdM : d ≤ M
  · have hdM' : (d : ℝ) ≤ M := by exact_mod_cast hdM
    have hstep : ((M / d : ℕ) : ℝ) + 1 ≤ 2 * ((M : ℝ) + 1) / d := by
      have : (M : ℝ) / d + 1 ≤ 2 * ((M : ℝ) + 1) / d := by
        rw [div_add_one hd_pos.ne', div_le_div_iff_of_pos_right hd_pos]
        linarith only [hdM']
      linarith only [hdiv_le, this]
    calc
      (((M / d : ℕ) : ℝ) + 1) ^ α
        ≤ (2 * ((M : ℝ) + 1) / d) ^ α := Real.rpow_le_rpow (by positivity) hstep (by linarith)
      _ = (2 : ℝ) ^ α * ((M : ℝ) + 1) ^ α * ((d : ℝ) ^ α)⁻¹ := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hd_pos.le]
      _ ≤ 4 * ((M : ℝ) + 1) ^ α * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          have h24 : (2 : ℝ) ^ α ≤ 4 := by
            calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
              _ = 4 := by norm_num
          have hd_inv : ((d : ℝ) ^ α)⁻¹ ≤ ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
            (inv_le_inv₀ (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hd_pos _)).mpr
              (Real.rpow_le_rpow_of_exponent_le hd_ge1 hα)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right h24 (by positivity))
            hd_inv (by positivity) (by positivity)
  · have hdiv0 : M / d = 0 := Nat.div_eq_of_lt (not_le.mp hdM)
    have hM_lt_d : (M : ℝ) < d := by exact_mod_cast not_le.mp hdM
    have hd_le : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 hα
    have h1_le : (1 : ℝ) ≤ 4 * ((M : ℝ) + 1) ^ α * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      have hd_le2 : (d : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
        have hMd1 : d ≤ M + 1 := by omega
        have : (d : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hMd1
        linarith only [this]
      have hpow : (d : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * ((M : ℝ) + 1) ^ α := by
        calc
          (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ α := hd_le
          _ ≤ (2 * ((M : ℝ) + 1)) ^ α :=
              Real.rpow_le_rpow hd_pos.le hd_le2 (by linarith only [hα])
          _ = (2 : ℝ) ^ α * ((M : ℝ) + 1) ^ α :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 4 * ((M : ℝ) + 1) ^ α :=
              mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (by norm_num))
                (by positivity)
      rwa [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hd_pos _)]
    simpa [hdiv0] using h1_le

/-- **Universal coprime Möbius character twist bound** across all moduli `q ≥ 1`, all characters
`χ mod q` (principal, nonprincipal, primitive, or imprimitive), and all coprimality moduli `R ≥ 1`. -/
theorem exists_uniform_norm_sum_coprime_twisted_moebius_le_of_zeroFree {Θ : ℝ}
    (hΘ : (1 : ℝ) / 2 ≤ Θ) (hΘ1 : Θ ≤ 1)
    (hzf_zeta : ∀ s : ℂ, Θ < s.re → riemannZeta s ≠ 0)
    (hzf_dir : DirichletZeroFreeRightOf Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {R : ℕ}, 1 ≤ R →
      ∀ M : ℕ,
        ‖∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
          C * ((q * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) := by
  let ε₀ : ℝ := min (ε / 2) (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Cζ, hCζ0, hζ⟩ := RHTower.mobiusMertens_subpower_of_zeroFree hΘ hΘ1 hzf_zeta ε₀ hε₀
  obtain ⟨Cχ, hCχ, hprim_bd⟩ :=
    exists_uniform_norm_sum_primitive_twisted_moebius_le_of_zeroFree hΘ hΘ1 hzf_dir hε₀
  obtain ⟨Cs, hCs, hsm⟩ := exists_sum_smooth_inv_sqrt_le hε₀
  let Ctot : ℝ := 4 * Cs * (Cζ + Cχ + 1)
  have hCtot : 0 < Ctot := by dsimp [Ctot]; positivity
  refine ⟨Ctot, hCtot, fun q _ χ {R} hR M => ?_⟩
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR1 : 1 ≤ q * R := Nat.mul_pos hq1 hR
  have hqRr1 : (1 : ℝ) ≤ (q * R : ℕ) := by exact_mod_cast hqR1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hα_lo : (1 / 2 : ℝ) ≤ Θ + ε₀ := by linarith only [hΘ, hε₀]
  have hα_hi : Θ + ε₀ ≤ 2 := by linarith only [hΘ1, hε₀_half]
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hrew : ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (1 : DirichletCharacter ℂ q) n =
        ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n (q * R)),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (1 : ℂ) := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [Nat.coprime_mul_iff_right]
      by_cases hnq : Nat.Coprime n q
      · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnq
        rw [MulChar.one_apply hu]
        by_cases hnR : Nat.Coprime n R <;> simp [hnq, hnR]
      · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hnq ((ZMod.isUnit_iff_coprime n q).mp hu)
        rw [MulChar.map_nonunit _ hnu]
        simp [hnq]
    rw [hrew, sum_coprime_moebius_mul_eq_sum_smooth hqR1 (fun _ _ => (one_mul 1).symm) M]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
          ‖(1 : ℂ) * ∑ m ∈ Icc 1 (M / d), ((ArithmeticFunction.moebius m : ℤ) : ℂ) * 1‖
        ≤ ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
            (4 * (Cζ + Cχ + 1) * ((M : ℝ) + 1) ^ (Θ + ε₀)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          simp only [one_mul, mul_one, sum_Icc_moebius_eq_mobiusMertensPartialSum]
          calc
            ‖RHTower.mobiusMertensPartialSum (M / d)‖
              ≤ Cζ * (((M / d : ℕ) : ℝ) + 1) ^ (Θ + ε₀) := hζ (M / d)
            _ ≤ (Cζ + Cχ + 1) * (((M / d : ℕ) : ℝ) + 1) ^ (Θ + ε₀) :=
                mul_le_mul_of_nonneg_right (by linarith only [hCχ]) (by positivity)
            _ ≤ (Cζ + Cχ + 1) * (4 * ((M : ℝ) + 1) ^ (Θ + ε₀) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left (div_add_one_rpow_le hd1 hα_lo hα_hi) (by positivity)
            _ = (4 * (Cζ + Cχ + 1) * ((M : ℝ) + 1) ^ (Θ + ε₀)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                ring
      _ = (4 * (Cζ + Cχ + 1) * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
            ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
              ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← mul_sum]
      _ ≤ (4 * (Cζ + Cχ + 1) * ((M : ℝ) + 1) ^ (Θ + ε₀)) * (Cs * ((q * R : ℕ) : ℝ) ^ ε₀) :=
          mul_le_mul_of_nonneg_left (hsm hqR1 M) (by positivity)
      _ = Ctot * ((q * R : ℕ) : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀) := by dsimp [Ctot]; ring
      _ ≤ Ctot * ((q * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hqRr1 (by linarith only [hε₀_le, hε])) hCtot.le)
            (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hε₀_le, hε]))
            (by positivity) (by positivity)
  · haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    set ψ := χ.primitiveCharacter
    have hψ1 : ψ ≠ 1 := primitiveCharacter_ne_one_of_ne_one hχ1
    have hψprim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hcond_le_qR : (χ.conductor : ℝ) ≤ (q * R : ℕ) := by
      have h1 : χ.conductor ≤ q := Nat.le_of_dvd hq1 χ.conductor_dvd_level
      have h2 : q ≤ q * R := Nat.le_mul_of_pos_right q hR
      exact_mod_cast h1.trans h2
    have hrew : ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n =
        ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n (q * R)),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      rw [Nat.coprime_mul_iff_right]
      by_cases hnq : Nat.Coprime n q
      · have hψeq : ψ n = χ n := by
          have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
            (Nat.isCoprime_iff_coprime.mpr hnq)
          simpa [ψ] using h
        by_cases hnR : Nat.Coprime n R <;> simp [hnq, hnR, hψeq]
      · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hnq ((ZMod.isUnit_iff_coprime n q).mp hu)
        rw [MulChar.map_nonunit _ hnu]
        simp [hnq]
    have hψ_mul : ∀ a b : ℕ, ψ (a * b : ℕ) = ψ a * ψ b := fun a b => by
      rw [Nat.cast_mul, map_mul]
    rw [hrew, sum_coprime_moebius_mul_eq_sum_smooth hqR1 hψ_mul M]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
          ‖ψ d * ∑ m ∈ Icc 1 (M / d), ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ψ m‖
        ≤ ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
            (4 * (Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
              ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          rw [norm_mul]
          have hψd : ‖ψ d‖ ≤ 1 := ψ.norm_le_one d
          calc
            ‖ψ d‖ * ‖∑ m ∈ Icc 1 (M / d), ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ψ m‖
              ≤ 1 * (Cχ * (χ.conductor : ℝ) ^ ε₀ * (((M / d : ℕ) : ℝ) + 1) ^ (Θ + ε₀)) :=
                mul_le_mul hψd (hprim_bd χ.conductor ψ hψ1 hψprim (M / d))
                  (norm_nonneg _) zero_le_one
            _ ≤ ((Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀) *
                  (((M / d : ℕ) : ℝ) + 1) ^ (Θ + ε₀) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hCζ0]) (by positivity))
                  (by positivity)
            _ ≤ ((Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀) *
                  (4 * ((M : ℝ) + 1) ^ (Θ + ε₀) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left (div_add_one_rpow_le hd1 hα_lo hα_hi) (by positivity)
            _ = (4 * (Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
                  ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by ring
      _ = (4 * (Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
            ∑ d ∈ (Icc 1 M).filter (RHTower.CoprimeMobius.IsSmooth ((q * R).primeFactors : Set ℕ)),
              ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← mul_sum]
      _ ≤ (4 * (Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
            (Cs * ((q * R : ℕ) : ℝ) ^ ε₀) :=
          mul_le_mul_of_nonneg_left (hsm hqR1 M) (by positivity)
      _ ≤ Ctot * (((q * R : ℕ) : ℝ) ^ ε₀ * ((q * R : ℕ) : ℝ) ^ ε₀) * ((M : ℝ) + 1) ^ (Θ + ε₀) := by
          have hrpow_cond : (χ.conductor : ℝ) ^ ε₀ ≤ ((q * R : ℕ) : ℝ) ^ ε₀ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcond_le_qR hε₀.le
          have h1 : 4 * (Cζ + Cχ + 1) * (χ.conductor : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀) *
                (Cs * ((q * R : ℕ) : ℝ) ^ ε₀) =
              (Ctot * ((q * R : ℕ) : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
                (χ.conductor : ℝ) ^ ε₀ := by
            dsimp [Ctot]; ring
          have h2 : Ctot * (((q * R : ℕ) : ℝ) ^ ε₀ * ((q * R : ℕ) : ℝ) ^ ε₀) *
                ((M : ℝ) + 1) ^ (Θ + ε₀) =
              (Ctot * ((q * R : ℕ) : ℝ) ^ ε₀ * ((M : ℝ) + 1) ^ (Θ + ε₀)) *
                ((q * R : ℕ) : ℝ) ^ ε₀ := by
            ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hrpow_cond (by positivity)
      _ = Ctot * ((q * R : ℕ) : ℝ) ^ (2 * ε₀) * ((M : ℝ) + 1) ^ (Θ + ε₀) := by
          rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hqRr1), two_mul]
      _ ≤ Ctot * ((q * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hqRr1 (by linarith only [hε₀_le])) hCtot.le)
            (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hε₀_le, hε]))
            (by positivity) (by positivity)

/-! ## Coprime Möbius in reduced residue classes and maximal Bombieri–Vinogradov -/

/-- Exact character-orthogonality identity for coprime Möbius sums in a reduced residue class
`n ≡ c [MOD m]`, `gcd(c, m) = 1`. -/
theorem sum_coprime_moebius_modEq_eq_character_avg {m : ℕ} [NeZero m] {c : ℕ}
    (hc : Nat.Coprime c m) (R M : ℕ) :
    ((∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
        (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) =
      (m.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ m,
          χ ((c : ZMod m)⁻¹) *
            ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
              ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n := by
  have hc_unit : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  have hφ_ne : (m.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hinner : ∀ χ : DirichletCharacter ℂ m,
      χ ((c : ZMod m)⁻¹) *
          ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n =
        ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ ((c : ZMod m)⁻¹) * χ n) := by
    intro χ
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  simp_rw [hinner]
  rw [sum_comm]
  have horth : ∀ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
      ∑ χ : DirichletCharacter ℂ m,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ ((c : ZMod m)⁻¹) * χ n) =
        if n ≡ c [MOD m] then (m.totient : ℂ) * ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0 := by
    intro n _
    rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (n : ZMod m)]
    have heq_iff : ((c : ZMod m) = (n : ZMod m)) ↔ n ≡ c [MOD m] := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
    by_cases hmod : n ≡ c [MOD m]
    · rw [if_pos (heq_iff.mpr hmod), if_pos hmod, mul_comm]
    · rw [if_neg (fun h => hmod (heq_iff.mp h)), if_neg hmod, mul_zero]
  rw [sum_congr rfl horth, ← sum_filter, filter_filter, ← mul_sum, inv_mul_cancel_left₀ hφ_ne]
  push_cast
  rfl

/-- **Pointwise power-saving bound for coprime Möbius sums in every reduced residue class.** -/
theorem exists_uniform_abs_sum_coprime_moebius_progression_le_of_zeroFree {Θ : ℝ}
    (hΘ : (1 : ℝ) / 2 ≤ Θ) (hΘ1 : Θ ≤ 1)
    (hzf_zeta : ∀ s : ℂ, Θ < s.re → riemannZeta s ≠ 0)
    (hzf_dir : DirichletZeroFreeRightOf Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {c : ℕ}, Nat.Coprime c m →
      ∀ {R : ℕ}, 1 ≤ R → ∀ M : ℕ,
        |∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) := by
  obtain ⟨C, hC, htw⟩ :=
    exists_uniform_norm_sum_coprime_twisted_moebius_le_of_zeroFree hΘ hΘ1 hzf_zeta hzf_dir hε
  refine ⟨C, hC, fun {m} hm {c} hc {R} hR M => ?_⟩
  haveI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hφ_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hid := congrArg norm (sum_coprime_moebius_modEq_eq_character_avg hc R M)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast] at hid
  rw [hid]
  have hsum_le :
      ‖∑ χ : DirichletCharacter ℂ m,
          χ ((c : ZMod m)⁻¹) *
            ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
              ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
        (m.totient : ℝ) * (C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ χ : DirichletCharacter ℂ m,
          ‖χ ((c : ZMod m)⁻¹) *
            ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
              ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖
        ≤ ∑ _χ : DirichletCharacter ℂ m,
            (C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε)) := by
          refine sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_mul (χ.norm_le_one _) (htw m χ hR M) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      _ = (m.totient : ℝ) * (C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε)) := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  calc
    (m.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ m,
        χ ((c : ZMod m)⁻¹) *
          ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖
      ≤ (m.totient : ℝ)⁻¹ *
          ((m.totient : ℝ) * (C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hφ_pos.le)
    _ = C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (Θ + ε) :=
        inv_mul_cancel_left₀ hφ_pos.ne' _

/-- Maximal reduced-residue and moving-endpoint coprime Möbius discrepancy at modulus `m ≥ 1`
up to height `H`. -/
def maxCoprimeMoebiusDiscrepancy (R H m : ℕ) (hm : 1 ≤ m) : ℝ :=
  have hne_c : ((Icc 1 m).filter (fun c => Nat.Coprime c m)).Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hm⟩, Nat.coprime_one_left m⟩⟩
  have hne_v : (range (H + 1)).Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero H)
  ((Icc 1 m).filter (fun c => Nat.Coprime c m)).sup' hne_c fun c =>
    (range (H + 1)).sup' hne_v fun v =>
      |∑ n ∈ (Icc 1 v).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
          (ArithmeticFunction.moebius n : ℝ)|

theorem abs_sum_coprime_moebius_le_maxDiscrepancy {R H m c v : ℕ} (hm : 1 ≤ m)
    (hc : Nat.Coprime c m) (hv : v ≤ H) :
    |∑ n ∈ (Icc 1 v).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
        (ArithmeticFunction.moebius n : ℝ)| ≤
      maxCoprimeMoebiusDiscrepancy R H m hm := by
  let c' : ℕ := if c % m = 0 then m else c % m
  have hc'_mem : c' ∈ (Icc 1 m).filter (fun x => Nat.Coprime x m) := by
    dsimp only [c']
    split_ifs with h0
    · have hm1 : m = 1 := by
        have hdvd : m ∣ c := Nat.dvd_of_mod_eq_zero h0
        have := Nat.dvd_gcd hdvd (dvd_refl m)
        rwa [hc, Nat.dvd_one] at this
      subst hm1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
    · have hlt : c % m < m := Nat.mod_lt c hm
      have hcop' : Nat.Coprime (c % m) m := (Nat.coprime_mod_left_iff hm).mpr hc
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hlt.le⟩, hcop'⟩
  have hmod_eq : ∀ n : ℕ, (n ≡ c [MOD m]) ↔ (n ≡ c' [MOD m]) := by
    intro n
    dsimp only [c']
    split_ifs with h0
    · simp [Nat.ModEq, h0]
    · simp [Nat.ModEq, Nat.mod_mod]
  have hset_eq : (Icc 1 v).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]) =
      (Icc 1 v).filter (fun n => Nat.Coprime n R ∧ n ≡ c' [MOD m]) := by
    ext n
    simp only [mem_filter, hmod_eq n]
  rw [hset_eq]
  unfold maxCoprimeMoebiusDiscrepancy
  refine (le_sup' (fun u =>
      |∑ n ∈ (Icc 1 u).filter (fun n => Nat.Coprime n R ∧ n ≡ c' [MOD m]),
          (ArithmeticFunction.moebius n : ℝ)|)
    (mem_range.mpr (Nat.lt_succ_of_le hv))).trans ?_
  exact le_sup' (s := (Icc 1 m).filter (fun x => Nat.Coprime x m))
    (f := fun x => (range (H + 1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero H)) fun u =>
      |∑ n ∈ (Icc 1 u).filter (fun n => Nat.Coprime n R ∧ n ≡ x [MOD m]),
          (ArithmeticFunction.moebius n : ℝ)|)
    hc'_mem

/-- **Maximal coprime Möbius Bombieri–Vinogradov bound** right of a zero-free frontier `Θ`. -/
theorem exists_maximal_moebius_bv_le_of_zeroFree {Θ : ℝ}
    (hΘ : (1 : ℝ) / 2 ≤ Θ) (hΘ1 : Θ ≤ 1)
    (hzf_zeta : ∀ s : ℂ, Θ < s.re → riemannZeta s ≠ 0)
    (hzf_dir : DirichletZeroFreeRightOf Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q R : ℕ}, 1 ≤ Q → 1 ≤ R → ∀ H : ℕ,
      ∑ m ∈ (Icc 1 Q).attach,
          maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1 ≤
        C * (Q : ℝ) ^ (1 + ε) * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) := by
  obtain ⟨C, hC, hprog⟩ :=
    exists_uniform_abs_sum_coprime_moebius_progression_le_of_zeroFree hΘ hΘ1 hzf_zeta hzf_dir hε
  refine ⟨C, hC, fun {Q R} hQ hR H => ?_⟩
  have hQr_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hterm : ∀ m : {x // x ∈ Icc 1 Q},
      maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1 ≤
        C * (Q : ℝ) ^ ε * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) := by
    intro m
    obtain ⟨hm1, hmQ⟩ := mem_Icc.mp m.2
    unfold maxCoprimeMoebiusDiscrepancy
    refine sup'_le _ _ fun c hc => sup'_le _ _ fun v hv => ?_
    have hcm : Nat.Coprime c m.1 := (mem_filter.mp hc).2
    have hvH : v ≤ H := Nat.lt_succ_iff.mp (mem_range.mp hv)
    have hmR_le : ((m.1 * R : ℕ) : ℝ) ≤ (Q : ℝ) * (R : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmQ) (Nat.cast_nonneg R)
    calc
      |∑ n ∈ (Icc 1 v).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m.1]),
          (ArithmeticFunction.moebius n : ℝ)|
        ≤ C * ((m.1 * R : ℕ) : ℝ) ^ ε * ((v : ℝ) + 1) ^ (Θ + ε) := hprog hm1 hcm hR v
      _ ≤ C * ((Q : ℝ) * (R : ℝ)) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hmR_le hε.le) hC.le)
            (Real.rpow_le_rpow (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hvH 1) (by linarith only [hΘ, hε]))
            (by positivity) (by positivity)
      _ = C * (Q : ℝ) ^ ε * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) := by
          rw [Real.mul_rpow hQr_pos.le (Nat.cast_nonneg R)]
          ring
  calc
    ∑ m ∈ (Icc 1 Q).attach, maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1
      ≤ ∑ _m ∈ (Icc 1 Q).attach, (C * (Q : ℝ) ^ ε * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε)) :=
        sum_le_sum fun m _ => hterm m
    _ = (Q : ℝ) * (C * (Q : ℝ) ^ ε * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε)) := by
        rw [sum_const, card_attach, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = C * ((Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ ε) * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) := by
        rw [Real.rpow_one]
        ring
    _ = C * (Q : ℝ) ^ (1 + ε) * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (Θ + ε) := by
        rw [← Real.rpow_add hQr_pos]

end

end GaloisForLFunctions.Goldbach.Parity
