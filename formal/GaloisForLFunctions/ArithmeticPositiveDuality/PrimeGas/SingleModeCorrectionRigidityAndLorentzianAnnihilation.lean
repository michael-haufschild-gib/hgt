import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.BornSingleModePowerUpperBoundAndZeroFreeEquivalence
import GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.LeversThatBiteFailInTheWorlds
import GaloisForLFunctions.SquareRootThreshold.TheFiveSixthsFacesOfTheZeroAbscissa
import GaloisForLFunctions.InfiniteRankPurityTheory.TheZerosContainNoClassOfOneFrobenius

/-!
# Single-Mode Born Correction Rigidity, Quotient Bohr-Doublet Non-Cancellation, Lorentzian Radial Dichotomy, and Ruler-World Obstructions

For fixed `0 < σ < 1 / 2`, `t ≠ 0`, and `k₀ ∈ ℤ \ {0}`, `bornCoefficient σ t k₀ N` approaches the
rotating Lorentzian limit `(1 - 2σ) / ((1 - 2σ) + i k₀ t) · (N + 2)^{-i k₀ t}` while its
two-constant smooth subtraction `bornCoefficient - renormSmoothBornCoefficient c₁ c₀` decays at
every rate `α ∈ (0, α₀)` (`α₀ ≤ 1 / 2`) if and only if `zeroReSup ≤ 1 - α₀`. This module proves five
unconditional structural laws governing all local and global mechanisms for single-mode power decay
across `(0, 1 / 2)`:

1. **Cross-frequency discrete Riccati conservation and multiplicity-tolerant integer-norm step
   extraction (`bornStepExtraction_cross_mode_eq`, `integerNormBornStep_eq`)**:
   - For all `σ ∈ ℝ`, all nonzero frequencies `(t₁, k₁), (t₂, k₂) ∈ (ℝ \ {0}) × (ℤ \ {0})`, and all
     `j ≥ 3`, `bornStepExtraction σ t₁ k₁ j = bornStepExtraction σ t₂ k₂ j = ((1 - bornMass σ j / bornMass σ (j + 1) : ℝ) : ℂ)`.
     Evaluating at a low-height point `|k₀ t| ≤ 184` does not decouple high-ordinate zeros of `ζ`.
   - More generally, for any finite family `q : ι → ℕ` of integer norms (with arbitrary fiber
     multiplicities), every element of the step fiber `{i ∈ S | q i = j + 3}` shares the identical
     phase `(phase t (j + 3))^{-k}`, so the normalized mode satisfies the same discrete Riccati step
     law without unique factorization or multiplicity-one hypotheses.

2. **Two-constant normal form and universal step-regular correction rigidity
   (`generalSmoothBornCoefficient_sub_renorm_power_tendsto_zero`,
   `generalSmoothBornCoefficient_power_bound_iff_zeroFree`,
   `zeroReSup_le_one_sub_of_stepRegular_single_octave`,
   `zeroReSup_le_one_sub_of_stepRegular_approximant`,
   `zero_forces_stepRegular_octave_oscillation`)**:
   - Every generalized smooth model `(smoothPrimeSum s (N + 2) + g₁ N) / (smoothPrimeSum s₀ (N + 2) + g₀ N)`
     whose corrections satisfy `‖g₁ N - c₁‖ ≤ K (N + 2)^{1/2 - 2σ}` and
     `|g₀ N - c₀| ≤ K (N + 2)^{1/2 - 2σ}` (including proper prime-power Chebyshev `Π`-corrections)
     differs from `renormSmoothBornCoefficient c₁ c₀` by `o((N + 2)^{-α})` for **every** `α < 1 / 2`.
   - Without assuming any integral representation, if **any** step-regular sequence `F : ℕ → ℂ`
     (`‖F(n + 1) - F(n)‖ ≤ L / (n + 2)`) approximates `bornCoefficient σ t k₀` to `O((n + 2)^{-α})`
     (`0 < α < 1 / 2`) and has smooth PNT octave step fidelity `O((m + 2)^{-β})` at `0 < β < α`,
     then `zeroReSup ≤ 1 - β`. Contrapositively, any strip zero `riemannZeta ρ = 0` (`0 < Re ρ < 1 / 2`)
     forces `Ω((m + 2)^β)` octave step oscillations in **every** step-regular `O((n + 2)^{-α})`
     approximant `F` across all `β ∈ (Re ρ, α)`.

3. **Quotient-coupled boundary non-vanishing, Bohr-doublet Parseval positivity, and the Lorentzian
   circle radial dichotomy (`quotientBoundaryMultiplier_norm_bounds`,
   `bohrDoubletFactor_period_mean_square`, `complex_ladder_harmonic_eq_zero_iff`,
   `lorentzian_circle_re_eq_norm_sq`, `lorentzian_radial_recurrence_iff_const`,
   `riemannZeta_radial_annihilation_progression_eq_zero`)**:
   - Numerator–denominator quotient coupling multiplies `thetaError(N + 2)` by a nonvanishing factor
     bounded between `(1 - 2σ)(1 - L_∞) > 0` and `(1 - 2σ)(1 + L_∞)`, and maps each zero `ρ` into a
     two-frequency Bohr doublet `{γ, γ + ω}` (`ω = k₀ t ≠ 0`) with strictly positive period mean
     square `a² / ((a² + ω²) ‖ρ - (1 - a)‖²) + 1 / ‖ρ - (1 - a) + i ω‖² > 0`.
   - On an `ω`-periodic vertical progression `ρ_m = ρ₀ + i m ω`, the **complex** mode harmonic
     `(a / (a + i ω)) μ_m - μ_{m-1} = 0` for real `(μ_m, μ_{m-1})` forces `μ_m = μ_{m-1} = 0`.
   - By contrast, on the Lorentzian circle `B_∞ = a / (a + i ω)` where `Re(B_∞) = ‖B_∞‖²`, the
     **radial** modulus-annihilation recurrence `conj(B_∞) μ(m - 1) + B_∞ μ(m + 1) - 2 ‖B_∞‖² μ(m) = 0`
     holds **if and only if** `μ` is constant (`∀ m, μ m = μ 0`). Coupling with
     `exists_riemannZeta_ne_zero_progression` proves that any `ζ`-zero-supported real sequence `μ`
     on a strip progression satisfying the radial recurrence vanishes identically.

4. **Exact `IsRuler` / `IsLever` integration, Stage-2 Newman-constant sharpening, and `IsEulerWorld`
   obstruction (`bornModeWidthReading_zero_iff_riemannHypothesis`, `isRuler_bornModeWidthReading`,
   `bornModeWidthReading_congr`, `bornMode_lever_iff_zetaZeroWidth_lever`,
   `zetaZeroWidth_le_stage2_vertex`, `newmanConstant_le_stage2_vertex`,
   `wdHeatThreshold_le_stage2_vertex`, `bornModeWidthReading_stage2_seed`,
   `exists_eulerWorld_violates_decay_lever_above_one_third`)**:
   - `BornModeWidthReading σ t k₀` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`,
     invariant across all `(σ, t, k₀)`, with `BornModeWidthReading σ t k₀ 0 ↔ RiemannHypothesis`.
   - The Stage-2 strip narrows `zetaZeroWidth ≤ 59987 / 160000` (`< 3 / 8`), sharpening the
     de Bruijn–Newman constant to `Λ ≤ 3598440169 / 51200000000` (`< 9 / 128`) and the slice heat
     threshold to `≤ 3598440169 / 76800000000` (`< 3 / 64`).
   - Integer-norm Euler worlds (`IsEulerWorld`) realize every decay barrier `α_⋆ ∈ (1 / 3, 1 / 2)`
     (`zeroAbscissa Z = 1 - α_⋆ ∈ (1 / 2, 2 / 3)`), blocking every functional-equation-free lever.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn

open Filter Finset MeasureTheory Real Set
open GaloisForLFunctions.HTGeometry
open scoped Topology BigOperators

attribute [-instance]
  GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.HeckeTauberian.instMeasurableSpace
  RCLike.toInnerProductSpaceReal

/-! ### Section 1: Cross-Frequency Discrete Riccati Conservation & Multiplicity-Tolerant Integer-Norm Step Extraction -/

/-- **Exact cross-frequency discrete Riccati conservation (`j ≥ 3`):** for every `σ ∈ ℝ`, every pair
of nonzero frequencies `(t₁, k₁), (t₂, k₂) ∈ (ℝ \ {0}) × (ℤ \ {0})`, and every `j ≥ 3`,
`bornStepExtraction σ t₁ k₁ j` and `bornStepExtraction σ t₂ k₂ j` are identically equal to
`((1 - bornMass σ j / bornMass σ (j + 1) : ℝ) : ℂ)`. Changing the evaluation frequency `(t, k)`
cancels out of the nonlinear step operator at every cutoff `j ≥ 3`. -/
theorem bornStepExtraction_cross_mode_eq (σ : ℝ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    {j : ℕ} (hj : 3 ≤ j) :
    bornStepExtraction σ t₁ k₁ j = bornStepExtraction σ t₂ k₂ j ∧
      bornStepExtraction σ t₁ k₁ j = ((1 - bornMass σ j / bornMass σ (j + 1) : ℝ) : ℂ) := by
  obtain ⟨heq₁, hre₁, _⟩ := bornStepExtraction_eq_and_prime_iff σ ht₁ hk₁ hj
  obtain ⟨heq₂, _, _⟩ := bornStepExtraction_eq_and_prime_iff σ ht₂ hk₂ hj
  refine ⟨heq₁.trans heq₂.symm, ?_⟩
  have him0 : (bornStepExtraction σ t₁ k₁ j).im = 0 := by
    rw [heq₁]; split_ifs <;> simp
  apply Complex.ext
  · simp only [Complex.ofReal_re]; linarith only [hre₁]
  · simp only [him0, Complex.ofReal_im]

/-- Truncated `q^{-2σ}`-weighted mass of an arbitrary finite family of integer norms `q : ι → ℕ`
on `S : Finset ι` (allowing arbitrary fiber multiplicities). -/
def integerNormBornMass {ι : Type*} (S : Finset ι) (q : ι → ℕ) (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ S.filter (fun i => q i < N + 3), (q i : ℝ) ^ (-(2 * σ))

/-- Normalized `k`-th circle Fourier mode of an arbitrary finite family of integer norms `q : ι → ℕ`
on `S : Finset ι` at exponent `σ`, clock `t`, and cutoff `N`. -/
def integerNormBornCoefficient {ι : Type*} (S : Finset ι) (q : ι → ℕ)
    (σ t : ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  (∑ i ∈ S.filter (fun i => q i < N + 3),
    (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (phase t (q i) : ℂ) ^ (-k)) /
    (integerNormBornMass S q σ N : ℂ)

/-- Positivity of `integerNormBornMass` whenever `S` contains at least one generator of norm `2`
and all generators in `S` are nonzero (`1 ≤ q i`). -/
theorem integerNormBornMass_pos {ι : Type*} {S : Finset ι} {q : ι → ℕ}
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hq₀ : q i₀ = 2) (σ : ℝ) (N : ℕ) :
    0 < integerNormBornMass S q σ N := by
  unfold integerNormBornMass
  refine sum_pos' (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg (q i)) _) ?_
  refine ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, by omega⟩, ?_⟩
  rw [hq₀]
  exact Real.rpow_pos_of_pos zero_lt_two _

/-- **Multiplicity-tolerant integer-norm discrete Riccati step identity:** for any finite index set
`S : Finset ι` and integer-norm map `q : ι → ℕ` (with no unique-factorization or multiplicity-one
assumption), every element of the step fiber `{i ∈ S | q i = j + 3}` carries the identical phase
`(phase t (j + 3))^{-k}`, so the nonlinear step extraction equals
`((1 - integerNormBornMass S q σ j / integerNormBornMass S q σ (j + 1) : ℝ) : ℂ)`. -/
theorem integerNormBornStep_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (q : ι → ℕ)
    (σ t : ℝ) (k : ℤ) (j : ℕ)
    (hMj : integerNormBornMass S q σ j ≠ 0)
    (hMj1 : integerNormBornMass S q σ (j + 1) ≠ 0)
    (hden : (phase t (j + 3) : ℂ) ^ (-k) ≠ integerNormBornCoefficient S q σ t k j) :
    (integerNormBornCoefficient S q σ t k (j + 1) - integerNormBornCoefficient S q σ t k j) /
        ((phase t (j + 3) : ℂ) ^ (-k) - integerNormBornCoefficient S q σ t k j) =
      ((1 - integerNormBornMass S q σ j / integerNormBornMass S q σ (j + 1) : ℝ) : ℂ) := by
  set F₀ : Finset ι := S.filter (fun i => q i < j + 3)
  set F_eq : Finset ι := S.filter (fun i => q i = j + 3)
  set F₁ : Finset ι := S.filter (fun i => q i < (j + 1) + 3)
  have hdisj : Disjoint F₀ F_eq := by
    rw [Finset.disjoint_left]
    intro i hi0 hieq
    have hlt : q i < j + 3 := (Finset.mem_filter.mp hi0).2
    have heq : q i = j + 3 := (Finset.mem_filter.mp hieq).2
    omega
  have hunion : F₁ = F₀ ∪ F_eq := by
    ext i
    simp only [F₁, F₀, F_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hiS, hlt⟩
      by_cases heq : q i = j + 3
      · exact Or.inr ⟨hiS, heq⟩
      · exact Or.inl ⟨hiS, by omega⟩
    · rintro (⟨hiS, hlt⟩ | ⟨hiS, heq⟩) <;> exact ⟨hiS, by omega⟩
  set ΔM : ℝ := ∑ i ∈ F_eq, (q i : ℝ) ^ (-(2 * σ))
  have hM_split : integerNormBornMass S q σ (j + 1) = integerNormBornMass S q σ j + ΔM := by
    change (∑ i ∈ F₁, (q i : ℝ) ^ (-(2 * σ))) = (∑ i ∈ F₀, (q i : ℝ) ^ (-(2 * σ))) + ΔM
    rw [hunion, Finset.sum_union hdisj]
  set z₃ : ℂ := (phase t (j + 3) : ℂ) ^ (-k)
  have hfib_sum : (∑ i ∈ F_eq, (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (phase t (q i) : ℂ) ^ (-k)) =
      (ΔM : ℂ) * z₃ := by
    have hcongr : (∑ i ∈ F_eq, (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (phase t (q i) : ℂ) ^ (-k)) =
        ∑ i ∈ F_eq, (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * z₃ :=
      Finset.sum_congr rfl fun i hi => by
        rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, ← Finset.sum_mul, Complex.ofReal_sum]
  have hMj_c : (integerNormBornMass S q σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMj
  have hMj1_c : (integerNormBornMass S q σ (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMj1
  have hden_ne : z₃ - integerNormBornCoefficient S q σ t k j ≠ 0 := sub_ne_zero.mpr hden
  set U₀ : ℂ := ∑ i ∈ F₀, (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (phase t (q i) : ℂ) ^ (-k)
  have hU₀_eq : U₀ = integerNormBornCoefficient S q σ t k j * (integerNormBornMass S q σ j : ℂ) := by
    change U₀ = (U₀ / (integerNormBornMass S q σ j : ℂ)) * (integerNormBornMass S q σ j : ℂ)
    rw [div_mul_cancel₀ _ hMj_c]
  have hB1_eq : integerNormBornCoefficient S q σ t k (j + 1) =
      (integerNormBornCoefficient S q σ t k j * (integerNormBornMass S q σ j : ℂ) + (ΔM : ℂ) * z₃) /
        (integerNormBornMass S q σ (j + 1) : ℂ) := by
    change (∑ i ∈ F₁, (((q i : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) * (phase t (q i) : ℂ) ^ (-k)) /
        (integerNormBornMass S q σ (j + 1) : ℂ) = _
    rw [hunion, Finset.sum_union hdisj, hfib_sum, ← hU₀_eq]
  have hstep_num : integerNormBornCoefficient S q σ t k (j + 1) -
      integerNormBornCoefficient S q σ t k j =
      ((ΔM / integerNormBornMass S q σ (j + 1) : ℝ) : ℂ) *
        (z₃ - integerNormBornCoefficient S q σ t k j) := by
    rw [hB1_eq, hM_split, Complex.ofReal_div, Complex.ofReal_add]
    set m₀c : ℂ := (integerNormBornMass S q σ j : ℂ)
    set dmc : ℂ := (ΔM : ℂ)
    set bc : ℂ := integerNormBornCoefficient S q σ t k j
    have hm_sum_ne : m₀c + dmc ≠ 0 := by
      rw [← Complex.ofReal_add, ← hM_split]; exact hMj1_c
    field_simp [hm_sum_ne]
    ring
  rw [hstep_num, mul_div_cancel_right₀ _ hden_ne]
  congr 1
  rw [hM_split]
  set m₀ : ℝ := integerNormBornMass S q σ j
  have hm_sum_r : m₀ + ΔM ≠ 0 := by rwa [← hM_split]
  field_simp [hm_sum_r]
  ring

/-! ### Section 2: Two-Constant Normal Form (`generalSmoothBornCoefficient`) & Universal Step-Regular Correction Rigidity -/

/-- Public real smooth Born mass `(smoothPrimeSum (2σ) x).re` governing the smooth PNT prime-sum
denominator on `x ≥ 2`. -/
def smoothBornMass (σ x : ℝ) : ℝ :=
  (smoothPrimeSum ((2 * σ : ℝ) : ℂ) x).re

/-- Generalized smooth Born Fourier mode allowing arbitrary cutoff-dependent numerator and
denominator corrections `(g₁, g₀)` (such as proper prime-power Chebyshev `Π`-corrections or
explicit-formula trivial-zero tails). -/
def generalSmoothBornCoefficient (g₁ : ℕ → ℂ) (g₀ : ℕ → ℝ) (σ t : ℝ) (k : ℤ) (N : ℕ) : ℂ :=
  (smoothPrimeSum (((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I) ((N + 2 : ℕ) : ℝ) + g₁ N) /
    (smoothPrimeSum ((2 * σ : ℝ) : ℂ) ((N + 2 : ℕ) : ℝ) + (g₀ N : ℂ))

/-- Nonlinear single-mode step extraction applied to an arbitrary sequence `F : ℕ → ℂ`. At
`F = bornCoefficient σ t k`, this coincides definitionally with `bornStepExtraction σ t k`. -/
def seqStepExtraction (t : ℝ) (k : ℤ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  (F (n + 1) - F n) / ((phase t (n + 3) : ℂ) ^ (-k) - F n)

@[simp]
theorem seqStepExtraction_bornCoefficient (σ t : ℝ) (k : ℤ) (n : ℕ) :
    seqStepExtraction t k (bornCoefficient σ t k) n = bornStepExtraction σ t k n := rfl

private theorem exists_pos_forall_le_of_tendsto_zero_local {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, f n ≤ C := by
  have hev : ∀ᶠ n : ℕ in atTop, f n ≤ 1 := hf.eventually (Iic_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set C : ℝ := 1 + ∑ k ∈ Finset.range N₀, |f k|
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, |f k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C, by dsimp only [C]; positivity, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans (by dsimp only [C]; linarith only [hsum_nn])
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : |f n| ≤ ∑ k ∈ Finset.range N₀, |f k| :=
      Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) hmem
    have hfn : f n ≤ |f n| := le_abs_self _
    dsimp only [C]; linarith only [hfn, hle]

private theorem ofReal_smoothBornMass {σ : ℝ} (_hσ1 : σ < 1 / 2) {x : ℝ} (hx2 : 2 ≤ x) :
    (smoothBornMass σ x : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x ∧
      smoothBornMass σ x =
        (2 : ℝ) ^ (-(2 * σ)) +
          x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
          ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
          (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
          1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) := by
  set H : ℝ :=
    (2 : ℝ) ^ (-(2 * σ)) +
      x ^ (1 - 2 * σ) / ((1 - 2 * σ) * Real.log x) -
      ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
      (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) +
      1 / (1 - 2 * σ) * (∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2)
  have hcpow : ∀ (y r : ℝ), 0 < y → ((y ^ r : ℝ) : ℂ) = (y : ℂ) ^ (r : ℂ) :=
    fun y r hy => Complex.ofReal_cpow hy.le r
  have hx_pos : 0 < x := by linarith only [hx2]
  have hint_eq : ((∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 : ℝ) : ℂ) =
      ∫ u in (2 : ℝ)..x, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ) ^ 2 := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx2] at hu
    have hu_pos : 0 < u := by linarith only [hu.1]
    rw [Complex.ofReal_div, hcpow u (-(2 * σ)) hu_pos, Complex.ofReal_neg, Complex.ofReal_pow]
  have hc : (H : ℂ) = smoothPrimeSum ((2 * σ : ℝ) : ℂ) x := by
    dsimp only [H]
    unfold smoothPrimeSum _root_.RHTower.primeCpowAbelWeight
      _root_.RHTower.primeCpowAbelPrimitive _root_.RHTower.primeCpowLogSqIntegral
    push_cast
    rw [hint_eq, hcpow 2 (-(2 * σ)) zero_lt_two, hcpow 2 (1 - 2 * σ) zero_lt_two,
      hcpow x (1 - 2 * σ) hx_pos]
    simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hre : smoothBornMass σ x = H := by
    rw [smoothBornMass, ← hc, Complex.ofReal_re]
  exact ⟨hre ▸ hc, hre⟩

private theorem smoothPrimeSum_sub_eq_integral_local {s : ℂ} (hs1 : s ≠ 1) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothPrimeSum s y - smoothPrimeSum s x =
      ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hI1 : IntervalIntegrable (fun u : ℝ =>
      (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume x y := by
    have hc : ContinuousOn (fun u : ℝ =>
        (1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
          (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) (Icc 2 y) :=
      (continuousOn_const.mul _root_.RHTower.continuousOn_cpow_div_log).sub
        _root_.RHTower.continuousOn_cpow_div_log_sq
    exact (hc.mono (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI_main : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume x y :=
    (_root_.RHTower.continuousOn_cpow_div_log.mono
      (Set.Icc_subset_Icc hx2 le_rfl)).intervalIntegrable_of_Icc hxy
  have hI2_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2) volume a b :=
    fun a b ha hab =>
      (_root_.RHTower.continuousOn_cpow_div_log_sq.mono
        (Set.Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => _root_.RHTower.hasDerivAt_primeCpowAbelPrimitive hs1
      (by rw [Set.uIcc_of_le hxy] at hu; linarith only [hx2, hu.1])) hI1
  have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
    (hI2_all 2 x le_rfl hx2) (hI2_all x y hx2 hxy)
  have hsub_int : (∫ u in x..y,
      ((1 - s) * ((u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2)) =
      (1 - s) * (∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ)) -
        ∫ u in x..y, (u : ℂ) ^ (-s) / (Real.log u : ℂ) ^ 2 := by
    rw [intervalIntegral.integral_sub (hI_main.const_mul (1 - s)) (hI2_all x y hx2 hxy),
      intervalIntegral.integral_const_mul]
  rw [hsub_int] at hftc
  unfold smoothPrimeSum _root_.RHTower.primeCpowLogSqIntegral
  rw [← hsplit_int]
  have hpy : (y : ℂ) ^ (1 - s) / ((1 - s) * (Real.log y : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s y / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log y : ℂ) (1 - s)]
  have hpx : (x : ℂ) ^ (1 - s) / ((1 - s) * (Real.log x : ℂ)) =
      _root_.RHTower.primeCpowAbelPrimitive s x / (1 - s) := by
    rw [_root_.RHTower.primeCpowAbelPrimitive, div_div, mul_comm (Real.log x : ℂ) (1 - s)]
  rw [hpy, hpx]
  field_simp [h1s]
  linear_combination -hftc

private theorem smoothBornMass_sub_eq_integral {σ : ℝ} (hσ1 : σ < 1 / 2) {x y : ℝ}
    (hx2 : 2 ≤ x) (hxy : x ≤ y) :
    smoothBornMass σ y - smoothBornMass σ x =
      ∫ u in x..y, u ^ (-(2 * σ)) / Real.log u := by
  have hy2 : 2 ≤ y := hx2.trans hxy
  have hs0_ne1 : ((2 * σ : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith only [this, hσ1]
  have hc := smoothPrimeSum_sub_eq_integral_local hs0_ne1 hx2 hxy
  rw [← (ofReal_smoothBornMass hσ1 hy2).1, ← (ofReal_smoothBornMass hσ1 hx2).1,
    ← Complex.ofReal_sub] at hc
  have hint_c : (∫ u in x..y, (u : ℂ) ^ (-((2 * σ : ℝ) : ℂ)) / (Real.log u : ℂ)) =
      ((∫ u in x..y, u ^ (-(2 * σ)) / Real.log u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hxy] at hu
    have hu_pos : 0 < u := by linarith only [hx2, hu.1]
    rw [Complex.ofReal_div, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_neg]
  rw [hint_c] at hc
  exact Complex.ofReal_inj.mp hc

private theorem smoothBornMass_add_const_asymptotic (c₀ : ℝ) {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    Tendsto (fun x : ℝ =>
      (smoothBornMass σ x + c₀) * ((1 - 2 * σ) * Real.log x / x ^ (1 - 2 * σ))) atTop (𝓝 1) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha : 0 < a := by linarith only [ha_def, hσ1]
  set K₀ : ℝ := (2 : ℝ) ^ (-(2 * σ)) -
    ((2 : ℝ) ^ (-(2 * σ)) / Real.log 2) * Chebyshev.theta 2 -
    (2 * σ) / (1 - 2 * σ) * ((2 : ℝ) ^ (1 - 2 * σ) / Real.log 2) + c₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaj : Tendsto (fun x : ℝ =>
      |K₀| * a * (Real.log x / x ^ a) +
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
        (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
    have h1 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha)).const_mul (|K₀| * a)
    have h2 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos ha)).const_mul
      (1 / (a * (Real.log 2) ^ 2))
    have h3 : Tendsto (fun x : ℝ => (4 / a) * (1 / Real.log x)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (4 / a)
      rw [mul_zero] at h0
      exact h0.congr fun x => by dsimp only [Function.comp_apply]; rw [one_div]
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with x hx16
  have hx2 : 2 ≤ x := by linarith only [hx16]
  have hx_pos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx_pos a
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by
    have : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt (by linarith only [hx16])
  have hsqrt_le : Real.sqrt x ≤ x := by
    have h1 : Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx16])
    rwa [Real.sqrt_sq hx_pos.le] at h1
  have hI_int : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / (Real.log u) ^ 2) volume p q :=
    fun p q hp hpq =>
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hp, hu.1] : u ≠ 0))
        ((ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc p q)) fun u hu =>
          (by linarith only [hp, hu.1] : u ≠ 0)).pow 2)
        fun u hu => pow_ne_zero 2 (Real.log_pos
          (by linarith only [hp, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hpq
  have hrpow_bound : ∀ p q : ℝ, 2 ≤ p → p ≤ q →
      IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q ∧
        (∫ u in p..q, u ^ (a - 1)) ≤ q ^ a / a := by
    intro p q hp hpq
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume p q :=
      (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun t ht =>
        Or.inl (by linarith only [hp, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc hpq
    refine ⟨hint, ?_⟩
    have hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt (fun y : ℝ => y ^ a / a) (t ^ (a - 1)) t := by
      intro t ht; rw [Set.uIcc_of_le hpq] at ht
      have ht0 : 0 < t := by linarith only [hp, ht.1]
      exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht0.ne')).div_const a).congr_deriv
        (mul_div_cancel_left₀ _ ha.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hp_nn : 0 ≤ p ^ a / a := div_nonneg (Real.rpow_nonneg (by linarith only [hp]) a) ha.le
    linarith only [hp_nn]
  obtain ⟨hr1_int, hr1_le⟩ := hrpow_bound 2 (Real.sqrt x) le_rfl hsqrt_ge2
  obtain ⟨hr2_int, hr2_le⟩ := hrpow_bound (Real.sqrt x) x hsqrt_ge2 hsqrt_le
  set J : ℝ := ∫ u in (2 : ℝ)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hx2 fun u hu =>
      div_nonneg (Real.rpow_nonneg (by linarith only [hu.1]) _) (sq_nonneg _)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2) (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le)
  have hJ1 : (∫ u in (2 : ℝ)..(Real.sqrt x), u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_ge2
      (hI_int 2 (Real.sqrt x) le_rfl hsqrt_ge2)
      (hr1_int.const_mul (1 / (Real.log 2) ^ 2)) fun u hu => by
        have hlg : (Real.log 2) ^ 2 ≤ (Real.log u) ^ 2 :=
          pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log zero_lt_two hu.1) 2
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith only [hu.1]) _)
          (pow_pos hlog2_pos 2) hlg
    rw [intervalIntegral.integral_const_mul] at hm
    have hsq_a : (Real.sqrt x) ^ a = x ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * a = a / 2 by ring]
    rw [hsq_a] at hr1_le
    exact hm.trans (mul_le_mul_of_nonneg_left hr1_le (by positivity))
  have hJ2 : (∫ u in (Real.sqrt x)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2) ≤
      (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
    have hm := intervalIntegral.integral_mono_on hsqrt_le
      (hI_int (Real.sqrt x) x hsqrt_ge2 hsqrt_le)
      (hr2_int.const_mul (4 / (Real.log x) ^ 2)) fun u hu => by
        have hlog_half : Real.log x / 2 ≤ Real.log u := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hu.1
          rwa [Real.log_sqrt hx_pos.le] at h
        have hsq_le : (Real.log x / 2) ^ 2 ≤ (Real.log u) ^ 2 :=
          pow_le_pow_left₀ (half_pos hlogx_pos).le hlog_half 2
        have hinv_le : 1 / (Real.log u) ^ 2 ≤ 4 / (Real.log x) ^ 2 := by
          have h := one_div_le_one_div_of_le (pow_pos (half_pos hlogx_pos) 2) hsq_le
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_div] at h
        rw [show -(2 * σ) = a - 1 by linarith only [ha_def], div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (by linarith only [hsqrt_ge2, hu.1]) _)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hr2_le (by positivity))
  have hJ_le : J ≤ (1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) + (4 / (Real.log x) ^ 2) * (x ^ a / a) := by
    have hJ_eq : J = (∫ u in (2 : ℝ)..(Real.sqrt x), u ^ (-(2 * σ)) / (Real.log u) ^ 2) +
        ∫ u in (Real.sqrt x)..x, u ^ (-(2 * σ)) / (Real.log u) ^ 2 := hsplit.symm
    linarith only [hJ_eq, hJ1, hJ2]
  have hid : (smoothBornMass σ x + c₀) * (a * Real.log x / x ^ a) - 1 =
      K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by
    have hsm : smoothBornMass σ x + c₀ = x ^ a / (a * Real.log x) + K₀ + (1 / a) * J := by
      rw [(ofReal_smoothBornMass hσ1 hx2).2]
      dsimp only [K₀, J, a]
      ring
    rw [hsm]
    set P : ℝ := x ^ a
    set L : ℝ := Real.log x
    field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne']
    ring
  rw [Real.norm_eq_abs, hid]
  have hxa_half : x ^ (a / 2) / x ^ a = 1 / x ^ (a / 2) := by
    rw [div_eq_iff hxa_pos.ne', div_mul_eq_mul_div, one_mul,
      eq_div_iff (Real.rpow_pos_of_pos hx_pos _).ne', ← Real.rpow_add hx_pos, add_halves]
  have hJ_mul : J * (Real.log x / x ^ a) ≤
      (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) + (4 / a) * (1 / Real.log x) := by
    have hm := mul_le_mul_of_nonneg_right hJ_le (div_nonneg hlogx_pos.le hxa_pos.le)
    have hrhs : ((1 / (Real.log 2) ^ 2) * (x ^ (a / 2) / a) +
        (4 / (Real.log x) ^ 2) * (x ^ a / a)) * (Real.log x / x ^ a) =
        (1 / (a * (Real.log 2) ^ 2)) * (Real.log x * (x ^ (a / 2) / x ^ a)) +
          (4 / a) * (1 / Real.log x) := by
      field_simp [ha.ne', hlogx_pos.ne', hxa_pos.ne', hlog2_pos.ne']
    rw [hrhs, hxa_half, mul_one_div] at hm
    exact hm
  have hK_abs : |K₀ * (a * Real.log x / x ^ a)| = |K₀| * a * (Real.log x / x ^ a) := by
    rw [abs_mul, abs_of_pos (div_pos (mul_pos ha hlogx_pos) hxa_pos)]; ring
  have hJ_abs : |J * (Real.log x / x ^ a)| = J * (Real.log x / x ^ a) :=
    abs_of_nonneg (mul_nonneg hJ_nn (div_nonneg hlogx_pos.le hxa_pos.le))
  calc |K₀ * (a * Real.log x / x ^ a) + J * (Real.log x / x ^ a)|
      ≤ |K₀ * (a * Real.log x / x ^ a)| + |J * (Real.log x / x ^ a)| := abs_add_le _ _
    _ = |K₀| * a * (Real.log x / x ^ a) + J * (Real.log x / x ^ a) := by rw [hK_abs, hJ_abs]
    _ ≤ |K₀| * a * (Real.log x / x ^ a) +
          ((1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
            (4 / a) * (1 / Real.log x)) := by linarith only [hJ_mul]
    _ = |K₀| * a * (Real.log x / x ^ a) +
          (1 / (a * (Real.log 2) ^ 2)) * (Real.log x / x ^ (a / 2)) +
          (4 / a) * (1 / Real.log x) := by ring

/-- **Two-constant normal form for square-root-subordinate smooth corrections:** across ALL
`0 < σ < 1 / 2`, `t ∈ ℝ`, `k ∈ ℤ`, if `‖g₁ N - c₁‖ ≤ K · (N + 2)^{1/2 - 2σ}` and
`|g₀ N - c₀| ≤ K · (N + 2)^{1/2 - 2σ}` for `N ≥ N₀` (capturing proper prime-power Chebyshev
`Π`-corrections `ψ - ϑ = O(x^{1/2})` and trivial-zero tails), then for **every** `α < 1 / 2`,
`(N + 2)^α · ‖generalSmoothBornCoefficient g₁ g₀ σ t k N - renormSmoothBornCoefficient c₁ c₀ σ t k N‖ → 0`. -/
theorem generalSmoothBornCoefficient_sub_renorm_power_tendsto_zero
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (t : ℝ) (k : ℤ)
    (c₁ : ℂ) (c₀ : ℝ) {g₁ : ℕ → ℂ} {g₀ : ℕ → ℝ}
    {K : ℝ} (hK : 0 ≤ K) {N₀ : ℕ}
    (hg₁ : ∀ N : ℕ, N₀ ≤ N → ‖g₁ N - c₁‖ ≤ K * ((N + 2 : ℕ) : ℝ) ^ (1 / 2 - 2 * σ))
    (hg₀ : ∀ N : ℕ, N₀ ≤ N → |g₀ N - c₀| ≤ K * ((N + 2 : ℕ) : ℝ) ^ (1 / 2 - 2 * σ))
    {α : ℝ} (hα : α < 1 / 2) :
    Tendsto (fun N : ℕ =>
      ((N + 2 : ℕ) : ℝ) ^ α *
        ‖generalSmoothBornCoefficient g₁ g₀ σ t k N -
          renormSmoothBornCoefficient c₁ c₀ σ t k N‖) atTop (𝓝 0) := by
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  let x : ℕ → ℝ := fun N => ((N + 2 : ℕ) : ℝ)
  have hx_top : Tendsto x atTop atTop := by
    simpa only [x, Nat.cast_add, Nat.cast_ofNat] using
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  let sc : ℕ → ℝ := fun N => a * Real.log (x N) / (x N) ^ a
  set s : ℂ := ((2 * σ : ℝ) : ℂ) - (((k : ℝ) * t : ℝ) : ℂ) * Complex.I
  set s₀ : ℂ := ((2 * σ : ℝ) : ℂ)
  let U_ren : ℕ → ℂ := fun N => (smoothPrimeSum s (x N) + c₁) * (sc N : ℂ)
  let U_gen : ℕ → ℂ := fun N => (smoothPrimeSum s (x N) + g₁ N) * (sc N : ℂ)
  let V_ren : ℕ → ℂ := fun N => (smoothPrimeSum s₀ (x N) + (c₀ : ℂ)) * (sc N : ℂ)
  let V_gen : ℕ → ℂ := fun N => (smoothPrimeSum s₀ (x N) + (g₀ N : ℂ)) * (sc N : ℂ)
  have hV_ren_lim : Tendsto V_ren atTop (𝓝 1) := by
    have hm := (smoothBornMass_add_const_asymptotic c₀ hσ0 hσ1).comp hx_top
    have hc := (Complex.continuous_ofReal.tendsto 1).comp hm
    rw [Complex.ofReal_one] at hc
    refine hc.congr fun N => ?_
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    dsimp only [Function.comp_apply, V_ren, s₀, sc]
    rw [← (ofReal_smoothBornMass hσ1 hx2).1, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  have hsc_lim : Tendsto sc atTop (𝓝 0) := by
    have h0 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := ha0)).comp hx_top |>.const_mul a
    rw [mul_zero] at h0
    exact h0.congr fun N => by dsimp only [Function.comp_apply, sc]; ring
  have hU_ren_bdd : ∀ᶠ N : ℕ in atTop, ‖U_ren N‖ ≤ 2 := by
    have hs_ne1 : s ≠ 1 := fun h => by
      have hr := congrArg Complex.re h
      simp only [s, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.one_re] at hr
      linarith only [hr, hσ1]
    set C_init : ℝ := ‖smoothPrimeSum s 2 + c₁‖ + |smoothBornMass σ 2| + |c₀|
    have hub_lim : Tendsto (fun N : ℕ =>
        C_init * sc N + (smoothBornMass σ (x N) + c₀) * sc N) atTop (𝓝 1) := by
      have h1 := hsc_lim.const_mul C_init
      rw [mul_zero] at h1
      have h2 := (smoothBornMass_add_const_asymptotic c₀ hσ0 hσ1).comp hx_top
      have hsum := h1.add h2
      rw [zero_add] at hsum
      exact hsum.congr fun N => by dsimp only [Function.comp_apply, sc, a]
    filter_upwards [hub_lim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))] with N hN_lt
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hsc_nn : 0 ≤ sc N :=
      div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
        (Real.rpow_nonneg (by linarith only [hx2]) a)
    have hdiff_s := smoothPrimeSum_sub_eq_integral_local hs_ne1 le_rfl hx2
    have hdiff_m := smoothBornMass_sub_eq_integral hσ1 le_rfl hx2
    have hint_norm : ‖∫ u in (2 : ℝ)..(x N), (u : ℂ) ^ (-s) / (Real.log u : ℂ)‖ ≤
        smoothBornMass σ (x N) - smoothBornMass σ 2 := by
      have hI_c : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (-s) / (Real.log u : ℂ)) volume 2 (x N) :=
        _root_.RHTower.continuousOn_cpow_div_log.intervalIntegrable_of_Icc hx2
      have hI_r : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume 2 (x N) :=
        (ContinuousOn.div
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hu.1] : u ≠ 0))
          (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc 2 (x N))) fun u hu =>
            (by linarith only [hu.1] : u ≠ 0))
          fun u hu => (Real.log_pos (by linarith only [hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx2
      rw [hdiff_m]
      refine (intervalIntegral.norm_integral_le_integral_norm hx2).trans
        (intervalIntegral.integral_mono_on hx2 hI_c.norm hI_r fun u hu => le_of_eq ?_)
      have hu_pos : 0 < u := by linarith only [hu.1]
      have hlg_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu.1])
      have hs_re : (-s).re = -(2 * σ) := by
        simp only [s, Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hs_re, Complex.norm_real,
        Real.norm_of_nonneg hlg_pos.le]
    have hsp_le : ‖smoothPrimeSum s (x N) + c₁‖ ≤ C_init + (smoothBornMass σ (x N) + c₀) := by
      have hsplit_u : smoothPrimeSum s (x N) + c₁ =
          (smoothPrimeSum s 2 + c₁) + (smoothPrimeSum s (x N) - smoothPrimeSum s 2) := by ring
      rw [hsplit_u, hdiff_s]
      have htri := norm_add_le (smoothPrimeSum s 2 + c₁)
        (∫ u in (2 : ℝ)..(x N), (u : ℂ) ^ (-s) / (Real.log u : ℂ))
      have hm2 := neg_le_abs (smoothBornMass σ 2)
      have hc0_abs := neg_le_abs c₀
      dsimp only [C_init]
      linarith only [htri, hint_norm, hm2, hc0_abs]
    dsimp only [U_ren]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn]
    have hm := mul_le_mul_of_nonneg_right hsp_le hsc_nn
    linarith only [hm, hN_lt, show (C_init + (smoothBornMass σ (x N) + c₀)) * sc N =
      C_init * sc N + (smoothBornMass σ (x N) + c₀) * sc N by ring]
  have hpert_lim : ∀ {α' : ℝ}, α' < 1 / 2 →
      Tendsto (fun N : ℕ => (x N) ^ α' * (K * (x N) ^ (1 / 2 - 2 * σ)) * sc N) atTop (𝓝 0) := by
    intro α' hα'
    set ε : ℝ := (1 / 2 - α') / 2 with hε_def
    have hε_pos : 0 < ε := by linarith only [hε_def, hα']
    have hmaj : Tendsto (fun N : ℕ => K * a * (Real.log (x N) / (x N) ^ ε) * (x N) ^ (-ε))
        atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop hε_pos).tendsto_div_nhds_zero.comp hx_top).const_mul (K * a)
      have h2 := (tendsto_rpow_neg_atTop hε_pos).comp hx_top
      have hm := h1.mul h2
      rw [mul_zero] at hm
      exact hm.congr fun N => by dsimp only [Function.comp_apply]
    refine squeeze_zero' (by
      filter_upwards [eventually_ge_atTop 2] with N _
      have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
      have hsc_nn : 0 ≤ sc N :=
        div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
          (Real.rpow_nonneg (by linarith only [hx2]) a)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hx2]) α')
        (mul_nonneg hK (Real.rpow_nonneg (by linarith only [hx2]) _))) hsc_nn) ?_ hmaj
    filter_upwards [eventually_ge_atTop 2] with N _
    have hx_pos : 0 < x N := by dsimp only [x]; positivity
    dsimp only [sc]
    have hpow_id : (x N) ^ α' * (x N) ^ (1 / 2 - 2 * σ) / (x N) ^ a =
        (1 / (x N) ^ ε) * (x N) ^ (-ε) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos, one_div_mul_eq_div, ← Real.rpow_sub hx_pos]
      congr 1
      linarith only [ha_def, hε_def]
    apply le_of_eq
    calc (x N) ^ α' * (K * (x N) ^ (1 / 2 - 2 * σ)) * (a * Real.log (x N) / (x N) ^ a)
        = K * a * Real.log (x N) * ((x N) ^ α' * (x N) ^ (1 / 2 - 2 * σ) / (x N) ^ a) := by ring
      _ = K * a * (Real.log (x N) / (x N) ^ ε) * (x N) ^ (-ε) := by rw [hpow_id]; ring
  have hU_diff : Tendsto (fun N : ℕ => (x N) ^ α * ‖U_gen N - U_ren N‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      mul_nonneg (Real.rpow_nonneg (by dsimp only [x]; positivity) α) (norm_nonneg _)) ?_
      (hpert_lim hα)
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hsc_nn : 0 ≤ sc N :=
      div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
        (Real.rpow_nonneg (by linarith only [hx2]) a)
    dsimp only [U_gen, U_ren]
    rw [← sub_mul, show smoothPrimeSum s (x N) + g₁ N - (smoothPrimeSum s (x N) + c₁) =
      g₁ N - c₁ by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg₁ N (le_trans (le_max_left _ _) hN))
        (Real.rpow_nonneg (by linarith only [hx2]) α)) hsc_nn
  have hV_diff_any : ∀ {α' : ℝ}, α' < 1 / 2 →
      Tendsto (fun N : ℕ => (x N) ^ α' * ‖V_gen N - V_ren N‖) atTop (𝓝 0) := by
    intro α' hα'
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      mul_nonneg (Real.rpow_nonneg (by dsimp only [x]; positivity) α') (norm_nonneg _)) ?_
      (hpert_lim hα')
    filter_upwards [eventually_ge_atTop (max N₀ 2)] with N hN
    have hx2 : 2 ≤ x N := by dsimp only [x]; exact_mod_cast (by omega : 2 ≤ N + 2)
    have hsc_nn : 0 ≤ sc N :=
      div_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith only [hx2])))
        (Real.rpow_nonneg (by linarith only [hx2]) a)
    dsimp only [V_gen, V_ren]
    rw [← sub_mul, show smoothPrimeSum s₀ (x N) + (g₀ N : ℂ) - (smoothPrimeSum s₀ (x N) + (c₀ : ℂ)) =
      ((g₀ N - c₀ : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg hsc_nn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg₀ N (le_trans (le_max_left _ _) hN))
        (Real.rpow_nonneg (by linarith only [hx2]) α')) hsc_nn
  have hV_gen_lim : Tendsto V_gen atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => V_gen N - V_ren N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.rpow_zero, one_mul] using hV_diff_any (by norm_num : (0 : ℝ) < 1 / 2)
    have hadd := hV_ren_lim.add h0
    rw [add_zero] at hadd
    exact hadd.congr fun N => add_sub_cancel _ _
  have hmaj_tot : Tendsto (fun N : ℕ =>
      ((x N) ^ α * ‖U_gen N - U_ren N‖ * ‖V_ren N‖ +
        2 * ((x N) ^ α * ‖V_gen N - V_ren N‖)) /
        (‖V_gen N‖ * ‖V_ren N‖)) atTop (𝓝 0) := by
    have hnum := (hU_diff.mul hV_ren_lim.norm).add ((hV_diff_any hα).const_mul 2)
    have hden := hV_gen_lim.norm.mul hV_ren_lim.norm
    rw [norm_one, mul_one, mul_zero, add_zero] at hnum
    rw [norm_one, mul_one] at hden
    have hq := hnum.div hden one_ne_zero
    rwa [zero_div] at hq
  refine squeeze_zero' (Eventually.of_forall fun N =>
    mul_nonneg (Real.rpow_nonneg (by positivity) α) (norm_nonneg _)) ?_ hmaj_tot
  filter_upwards [hV_gen_lim.eventually_ne one_ne_zero, hV_ren_lim.eventually_ne one_ne_zero,
    hU_ren_bdd, eventually_ge_atTop 2] with N hVg_ne hVr_ne hUr_le _
  have hx1 : 1 < x N := by dsimp only [x]; exact_mod_cast (by omega : 1 < N + 2)
  have hsc_ne : (sc N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (mul_pos ha0 (Real.log_pos hx1))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) a)).ne'
  have hg_quot : generalSmoothBornCoefficient g₁ g₀ σ t k N = U_gen N / V_gen N := by
    rw [generalSmoothBornCoefficient]; dsimp only [U_gen, V_gen, s, s₀, x]
    rw [mul_div_mul_right _ _ hsc_ne]
  have hr_quot : renormSmoothBornCoefficient c₁ c₀ σ t k N = U_ren N / V_ren N := by
    rw [renormSmoothBornCoefficient]; dsimp only [U_ren, V_ren, s, s₀, x]
    rw [mul_div_mul_right _ _ hsc_ne]
  have hdiff_quot : U_gen N / V_gen N - U_ren N / V_ren N =
      ((U_gen N - U_ren N) * V_ren N - U_ren N * (V_gen N - V_ren N)) /
        (V_gen N * V_ren N) := by
    field_simp [hVg_ne, hVr_ne]; ring
  rw [hg_quot, hr_quot, hdiff_quot, norm_div, norm_mul, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hxα_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
  calc ((N + 2 : ℕ) : ℝ) ^ α *
        ‖(U_gen N - U_ren N) * V_ren N - U_ren N * (V_gen N - V_ren N)‖
      ≤ ((N + 2 : ℕ) : ℝ) ^ α *
          (‖(U_gen N - U_ren N) * V_ren N‖ + ‖U_ren N * (V_gen N - V_ren N)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hxα_nn
    _ ≤ ((N + 2 : ℕ) : ℝ) ^ α *
          (‖U_gen N - U_ren N‖ * ‖V_ren N‖ + 2 * ‖V_gen N - V_ren N‖) := by
        rw [norm_mul (U_gen N - U_ren N), norm_mul (U_ren N)]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hUr_le (norm_nonneg _))) hxα_nn
    _ = _ := by dsimp only [x]; ring

/-- **Equivalence with `zeroReSup ≤ 1 - α₀` is unchanged by any square-root-subordinate smooth
correction `(Δ₁, Δ₀)`:** adding arbitrary `O((N + 2)^{1/2 - 2σ})` profiles `(Δ₁, Δ₀)` (such as proper
prime-power Chebyshev `Π`-sums) to the constant shifts `(c₁, c₀)` preserves the exact `zeroReSup`
equivalence across all `0 < α₀ ≤ 1 / 2`. -/
theorem generalSmoothBornCoefficient_power_bound_iff_zeroFree
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {Δ₁ : ℕ → ℂ} {Δ₀ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) {N₀ : ℕ}
    (hΔ₁ : ∀ N : ℕ, N₀ ≤ N → ‖Δ₁ N‖ ≤ K * ((N + 2 : ℕ) : ℝ) ^ (1 / 2 - 2 * σ))
    (hΔ₀ : ∀ N : ℕ, N₀ ≤ N → |Δ₀ N| ≤ K * ((N + 2 : ℕ) : ℝ) ^ (1 / 2 - 2 * σ))
    {α₀ : ℝ} (hα₀0 : 0 < α₀) (hα₀_half : α₀ ≤ 1 / 2) :
    (∀ α : ℝ, 0 < α → α < α₀ →
      ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
        ∀ N : ℕ,
          ((N + 2 : ℕ) : ℝ) ^ α *
            ‖bornCoefficient σ t k₀ N -
              generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n)
                σ t k₀ N‖ ≤ C) ↔
      _root_.RHTower.zeroReSup ≤ 1 - α₀ := by
  rw [← (renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane
    hσ0 hσ1 ht hk₀ hα₀0 hα₀_half).1]
  have hshift_lim : ∀ (c₁ : ℂ) (c₀ : ℝ) {α : ℝ}, α < 1 / 2 →
      Tendsto (fun N : ℕ =>
        ((N + 2 : ℕ) : ℝ) ^ α *
          ‖generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N -
            renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖) atTop (𝓝 0) :=
    fun c₁ c₀ {α} hα => generalSmoothBornCoefficient_sub_renorm_power_tendsto_zero
      hσ0 hσ1 t k₀ c₁ c₀ hK
      (fun N hN => by simpa only [add_sub_cancel_left] using hΔ₁ N hN)
      (fun N hN => by simpa only [add_sub_cancel_left] using hΔ₀ N hN) hα
  constructor
  · intro hgen α hα0 hα_lt
    obtain ⟨c₁, c₀, C, hC_pos, hC⟩ := hgen α hα0 hα_lt
    obtain ⟨C', hC'_pos, hC'⟩ :=
      exists_pos_forall_le_of_tendsto_zero_local (hshift_lim c₁ c₀ (lt_of_lt_of_le hα_lt hα₀_half))
    refine ⟨c₁, c₀, C + C', add_pos hC_pos hC'_pos, fun N => ?_⟩
    have hx_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
    have htri : ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ ≤
        ‖bornCoefficient σ t k₀ N -
            generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N‖ +
          ‖generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N -
            renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le
          (bornCoefficient σ t k₀ N -
            generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N)
          (generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N -
            renormSmoothBornCoefficient c₁ c₀ σ t k₀ N)
    have hm := mul_le_mul_of_nonneg_left htri hx_nn
    rw [mul_add] at hm
    exact hm.trans (add_le_add (hC N) (hC' N))
  · intro hren α hα0 hα_lt
    obtain ⟨c₁, c₀, C, hC_pos, hC⟩ := hren α hα0 hα_lt
    obtain ⟨C', hC'_pos, hC'⟩ :=
      exists_pos_forall_le_of_tendsto_zero_local (hshift_lim c₁ c₀ (lt_of_lt_of_le hα_lt hα₀_half))
    refine ⟨c₁, c₀, C + C', add_pos hC_pos hC'_pos, fun N => ?_⟩
    have hx_nn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ α := Real.rpow_nonneg (by positivity) α
    have htri : ‖bornCoefficient σ t k₀ N -
        generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N‖ ≤
        ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ +
          ‖generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N -
            renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ := by
      have h := norm_sub_le
        (bornCoefficient σ t k₀ N - renormSmoothBornCoefficient c₁ c₀ σ t k₀ N)
        (generalSmoothBornCoefficient (fun n => c₁ + Δ₁ n) (fun n => c₀ + Δ₀ n) σ t k₀ N -
          renormSmoothBornCoefficient c₁ c₀ σ t k₀ N)
      rwa [sub_sub_sub_cancel_right] at h
    have hm := mul_le_mul_of_nonneg_left htri hx_nn
    rw [mul_add] at hm
    exact hm.trans (add_le_add (hC N) (hC' N))

private theorem div_le_div_of_le_of_le_local {a b c d : ℝ}
    (hc : 0 ≤ c) (hac : a ≤ c) (hd : 0 < d) (hdb : d ≤ b) :
    a / b ≤ c / d :=
  (div_le_div_of_nonneg_right hac (hd.trans_le hdb).le).trans
    (div_le_div_of_nonneg_left hc hd hdb)

private theorem sum_Ico_diff_mul_eq_local {α : Type*} [CommRing α]
    (f g : ℕ → α) {m K : ℕ} (hmK : m ≤ K) :
    ∑ n ∈ Finset.Ico m K, (f (n + 1) - f n) * g n =
      f K * g K - f m * g m - ∑ n ∈ Finset.Ico m K, f (n + 1) * (g (n + 1) - g n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
  induction d with
  | zero => simp
  | succ d ih =>
    have hmd : m ≤ m + d := by omega
    rw [show m + (d + 1) = (m + d) + 1 by omega,
      Finset.sum_Ico_succ_top hmd, Finset.sum_Ico_succ_top hmd, ih hmd]
    ring

private theorem neg_log_one_sub_sub_le_sq_local {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |-Real.log (1 - u) - u| ≤ u ^ 2 := by
  have hint1 : IntervalIntegrable (fun y : ℝ => y / (1 - y)) volume 0 u := by
    refine (ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id) ?_).intervalIntegrable_of_Icc hu0
    intro y hy; dsimp only [Pi.sub_apply, id]; linarith only [hy.2, hu_half]
  have hint2 : IntervalIntegrable (fun y : ℝ => 2 * y) volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  have hderiv1 : ∀ y ∈ Set.uIcc 0 u,
      HasDerivAt (fun x : ℝ => -Real.log (1 - x) - x) (y / (1 - y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hu0] at hy
    have h1y : 0 < 1 - y := by linarith only [hy.2, hu_half]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).congr_deriv (by ring)
    exact (((hd_sub.log h1y.ne').neg).sub (hasDerivAt_id' y)).congr_deriv (by field_simp [h1y.ne']; ring)
  have hval1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint1
  simp only [sub_zero, Real.log_one, neg_zero] at hval1
  have hderiv2 : ∀ y ∈ Set.uIcc 0 u, HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y :=
    fun y _ => ((hasDerivAt_id' y).pow 2).congr_deriv (by norm_num)
  have hval2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 hint2
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at hval2
  have hnonneg : 0 ≤ -Real.log (1 - u) - u := by
    rw [← hval1]
    exact intervalIntegral.integral_nonneg hu0 fun y hy =>
      div_nonneg hy.1 (by linarith only [hy.2, hu_half])
  have hle : -Real.log (1 - u) - u ≤ u ^ 2 := by
    rw [← hval1, ← hval2]
    refine intervalIntegral.integral_mono_on hu0 hint1 hint2 fun y hy => ?_
    have h1y : 1 / 2 ≤ 1 - y := by linarith only [hy.2, hu_half]
    calc y / (1 - y) ≤ y / (1 / 2) := div_le_div_of_nonneg_left hy.1 (by norm_num) h1y
      _ = 2 * y := by ring
  rw [abs_of_nonneg hnonneg]
  exact hle

private theorem abs_exp_sub_one_le_two_abs_local {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  have hexp_half_lt2 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      have := Real.exp_one_lt_d9
      linarith only [this]
    nlinarith only [hsq, Real.exp_pos (1 / 2)]
  rcases le_total 0 r with hr0 | hr0
  · have hr_half : r ≤ 1 / 2 := (le_abs_self r).trans hr
    have hint1 : IntervalIntegrable Real.exp volume 0 r := Real.continuous_exp.intervalIntegrable 0 r
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => Real.hasDerivAt_exp y) hint1
    rw [Real.exp_zero] at hval
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hr0)), abs_of_nonneg hr0, ← hval]
    have hmono := intervalIntegral.integral_mono_on hr0 hint1
      (intervalIntegrable_const (c := (2 : ℝ))) fun y hy =>
        (Real.exp_le_exp.mpr (hy.2.trans hr_half)).trans hexp_half_lt2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  · set u : ℝ := -r
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith only [hr0]
    have hint1 : IntervalIntegrable (fun y : ℝ => Real.exp (-y)) volume 0 u :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -Real.exp (-x)) (f' := fun x : ℝ => Real.exp (-x))
      (fun y _ => (((hasDerivAt_neg y).exp).neg).congr_deriv (by ring)) hint1
    simp only [neg_zero, Real.exp_zero] at hval
    have h1_sub : 1 - Real.exp r = ∫ y in (0 : ℝ)..u, Real.exp (-y) := by
      dsimp only [u] at hval; rw [neg_neg] at hval; linarith only [hval]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hr0)),
      show |r| = u by dsimp only [u]; rw [abs_of_nonpos hr0], h1_sub]
    have hmono := intervalIntegral.integral_mono_on hu0 hint1
      (intervalIntegrable_const (c := (1 : ℝ))) fun y hy =>
        Real.exp_le_one_iff.mpr (by linarith only [hy.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
    linarith only [hmono, hu0]

private theorem norm_exp_I_sub_le_local (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  wlog hle : θ₂ ≤ θ₁ generalizing θ₁ θ₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this θ₂ θ₁ (le_of_not_ge hle)
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I) * Complex.I)
      volume θ₂ θ₁ := (by fun_prop : Continuous _).intervalIntegrable θ₂ θ₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => by
      have hid_c : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
        simpa only [id, Complex.real_smul, mul_one, one_smul] using
          (hasDerivAt_id y).smul_const (1 : ℂ)
      simpa only [one_mul] using (hid_c.mul_const Complex.I).cexp) hint
  rw [← hftc]
  have hnorm1 : ∀ y ∈ Set.uIoc θ₂ θ₁,
      ‖Complex.exp ((y : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun y _ => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm1
  rwa [one_mul] at hb

private theorem log_sub_log_le_div_local {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    Real.log v - Real.log u ≤ (v - u) / u := by
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume u v :=
    (ContinuousOn.inv₀ (continuousOn_id : ContinuousOn (fun t : ℝ => t) (Icc u v)) fun t ht =>
      (by linarith only [hu, ht.1] : t ≠ 0)).intervalIntegrable_of_Icc huv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Real.hasDerivAt_log
      (by rw [Set.uIcc_of_le huv] at ht; exact (by linarith only [hu, ht.1] : t ≠ 0))) hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on huv hint
    (intervalIntegrable_const (c := u⁻¹)) fun t ht => inv_anti₀ hu ht.1
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hmono

private theorem theta_deficit_bound_of_smoothBornMass_diff
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    {M₂ : ℕ} {C_HM : ℝ} (hC_HM : 0 < C_HM)
    (hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |smoothBornMass σ ((m + 2 : ℕ) : ℝ) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ)) :
    ∃ (m₀ : ℕ) (C_fin : ℝ), 0 < C_fin ∧
      ∀ N : ℕ, m₀ ≤ N →
        ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
          C_fin * ((N + 2 : ℕ) : ℝ) ^ (1 - β) := by
  set m₀ : ℕ := max M₂ 4
  let G : ℕ → ℝ := fun j => smoothBornMass σ ((j + 2 : ℕ) : ℝ) - bornMass σ j
  let w : ℕ → ℝ := fun j => ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ)
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  have htheta_step : ∀ j : ℕ, 4 ≤ j →
      w j * (bornMass σ (j + 1) - bornMass σ j) =
        Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) := by
    intro j _
    have hth_eq : Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ) =
        if (j + 3).Prime then Real.log ((j + 3 : ℕ) : ℝ) else 0 := by
      rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
        Finset.sum_filter, Finset.sum_filter,
        show j + 3 = (j + 2) + 1 by omega, Finset.sum_Ioc_succ_top (Nat.zero_le _)]; ring
    have hbm_eq : bornMass σ (j + 1) - bornMass σ j =
        if (j + 3).Prime then ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ)) else 0 := by
      by_cases hp : (j + 3).Prime
      · have hins : primes (j + 1) = insert (j + 3) (primes j) := by
          ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
            fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
        have hnot : j + 3 ∉ primes j := fun hm => (Nat.mem_primesBelow.mp hm).1.ne rfl
        rw [if_pos hp, bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]; ring
      · have heq_pr : primes (j + 1) = primes j := by
          ext p; simp only [primes, Nat.mem_primesBelow]
          exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = j + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
            fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
        rw [if_neg hp, bornMass, bornMass, heq_pr, sub_self]
    rw [hth_eq, hbm_eq]; split_ifs with hp
    · dsimp only [w]
      have hpos : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
      calc ((j + 3 : ℕ) : ℝ) ^ (2 * σ) * Real.log ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))
          = (((j + 3 : ℕ) : ℝ) ^ (2 * σ) * ((j + 3 : ℕ) : ℝ) ^ (-(2 * σ))) * Real.log ((j + 3 : ℕ) : ℝ) := by ring
        _ = Real.log ((j + 3 : ℕ) : ℝ) := by rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
    · ring
  have hsmooth_step_ge1 : ∀ j : ℕ, 4 ≤ j →
      1 ≤ w j * (smoothBornMass σ ((j + 3 : ℕ) : ℝ) - smoothBornMass σ ((j + 2 : ℕ) : ℝ)) := by
    intro j _
    set x0 : ℝ := ((j + 2 : ℕ) : ℝ)
    set x1 : ℝ := ((j + 3 : ℕ) : ℝ)
    have hx0_2 : 2 ≤ x0 := by dsimp only [x0]; exact_mod_cast (by omega : 2 ≤ j + 2)
    have hx1_eq : x1 = x0 + 1 := by dsimp only [x0, x1]; push_cast; ring
    have hx01 : x0 ≤ x1 := by linarith only [hx1_eq]
    have hx1_pos : 0 < x1 := by linarith only [hx0_2, hx01]
    have hlog1_pos : 0 < Real.log x1 := Real.log_pos (by linarith only [hx0_2, hx1_eq])
    rw [smoothBornMass_sub_eq_integral hσ1 hx0_2 hx01]
    have hcont : IntervalIntegrable (fun u : ℝ => u ^ (-(2 * σ)) / Real.log u) volume x0 x1 :=
      (ContinuousOn.div
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hx0_2, hu.1] : u ≠ 0))
        (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc x0 x1)) fun u hu =>
          (by linarith only [hx0_2, hu.1] : u ≠ 0))
        fun u hu => (Real.log_pos (by linarith only [hx0_2, hu.1] : (1 : ℝ) < u)).ne').intervalIntegrable_of_Icc hx01
    have hm := intervalIntegral.integral_mono_on hx01
      (intervalIntegrable_const (c := x1 ^ (-(2 * σ)) / Real.log x1)) hcont fun u hu =>
        div_le_div_of_le_of_le_local (Real.rpow_nonneg (by linarith only [hx0_2, hu.1]) _)
          (Real.rpow_le_rpow_of_nonpos (by linarith only [hx0_2, hu.1]) hu.2 (by linarith only [hσ0]))
          (Real.log_pos (by linarith only [hx0_2, hu.1])) (Real.log_le_log (by linarith only [hx0_2, hu.1]) hu.2)
    rw [intervalIntegral.integral_const, show x1 - x0 = 1 by linarith only [hx1_eq], one_smul] at hm
    have hw_pos : 0 < w j := mul_pos (Real.rpow_pos_of_pos hx1_pos _) hlog1_pos
    have hprod := mul_le_mul_of_nonneg_left hm hw_pos.le
    have hlhs : w j * (x1 ^ (-(2 * σ)) / Real.log x1) = 1 := by
      dsimp only [w]
      change (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1) = 1
      have h1 : x1 ^ (2 * σ) * x1 ^ (-(2 * σ)) = 1 := by
        rw [← Real.rpow_add hx1_pos, add_neg_cancel, Real.rpow_zero]
      calc (x1 ^ (2 * σ) * Real.log x1) * (x1 ^ (-(2 * σ)) / Real.log x1)
          = (x1 ^ (2 * σ) * x1 ^ (-(2 * σ))) * (Real.log x1 / Real.log x1) := by ring
        _ = 1 := by rw [h1, div_self hlog1_pos.ne', one_mul]
    rwa [hlhs] at hprod
  have hw_diff_bound : ∀ j : ℕ, 4 ≤ j →
      |w (j + 1) - w j| ≤ 3 * ((j + 3 : ℕ) : ℝ) ^ (2 * σ - 1) * Real.log ((j + 3 : ℕ) : ℝ) := by
    intro j _
    set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
    set u1 : ℝ := ((j + 4 : ℕ) : ℝ)
    have hu0_ge7 : (7 : ℝ) ≤ u0 := by dsimp only [u0]; exact_mod_cast (by omega : 7 ≤ j + 3)
    have hu0_pos : 0 < u0 := by linarith only [hu0_ge7]
    have hu1_eq : u1 = u0 + 1 := by dsimp only [u0, u1]; push_cast; ring
    have hu01 : u0 ≤ u1 := by linarith only [hu1_eq]
    have hlog_u0_ge1 : 1 ≤ Real.log u0 := by
      have hexp_lt7 : Real.exp 1 ≤ 7 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt7.trans hu0_ge7)
      rwa [Real.log_exp] at h
    have hlog_u1_le : Real.log u1 ≤ 2 * Real.log u0 := by
      have h := log_sub_log_le_div_local hu0_pos hu01
      rw [show u1 - u0 = 1 by linarith only [hu1_eq]] at h
      have hinv : 1 / u0 ≤ 1 := div_le_one_of_le₀ (by linarith only [hu0_ge7]) hu0_pos.le
      linarith only [h, hinv, hlog_u0_ge1]
    let d_fn : ℝ → ℝ := fun u => u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
    have hint : IntervalIntegrable d_fn volume u0 u1 :=
      (ContinuousOn.mul
        (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
          Or.inl (by linarith only [hu0_ge7, hu.1] : u ≠ 0))
        ((continuousOn_const.mul (ContinuousOn.log (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Icc u0 u1))
          fun u hu => (by linarith only [hu0_ge7, hu.1] : u ≠ 0))).add
          continuousOn_const)).intervalIntegrable_of_Icc hu01
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hu01] at hu
        have hu_pos : 0 < u := by linarith only [hu0_ge7, hu.1]
        have hd1 := Real.hasDerivAt_rpow_const (x := u) (p := 2 * σ) (Or.inl hu_pos.ne')
        have hd2 := Real.hasDerivAt_log hu_pos.ne'
        refine (hd1.mul hd2).congr_deriv ?_
        have hpow_inv : u ^ (2 * σ) * u⁻¹ = u ^ (2 * σ - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos, show 2 * σ + -1 = 2 * σ - 1 by ring]
        dsimp only [d_fn]; rw [hpow_inv]; ring) hint
    simp only [Pi.mul_apply] at hftc
    have hd_nn : ∀ u ∈ Icc u0 u1, 0 ≤ d_fn u := fun u hu =>
      mul_nonneg (Real.rpow_nonneg (by linarith only [hu0_ge7, hu.1]) _)
        (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
    have hdiff_nn : 0 ≤ w (j + 1) - w j := by
      dsimp only [w]
      change 0 ≤ u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0
      rw [← hftc]; exact intervalIntegral.integral_nonneg hu01 hd_nn
    rw [abs_of_nonneg hdiff_nn]
    dsimp only [w]
    change u1 ^ (2 * σ) * Real.log u1 - u0 ^ (2 * σ) * Real.log u0 ≤ 3 * u0 ^ (2 * σ - 1) * Real.log u0
    rw [← hftc]
    have hm := intervalIntegral.integral_mono_on hu01 hint
      (intervalIntegrable_const (c := 3 * u0 ^ (2 * σ - 1) * Real.log u0)) fun u hu => by
        have hrp : u ^ (2 * σ - 1) ≤ u0 ^ (2 * σ - 1) :=
          Real.rpow_le_rpow_of_nonpos hu0_pos hu.1 (by linarith only [hσ1])
        have hlg : 2 * σ * Real.log u + 1 ≤ 3 * Real.log u0 := by
          have hlu : Real.log u ≤ 2 * Real.log u0 :=
            (Real.log_le_log (by linarith only [hu0_ge7, hu.1]) hu.2).trans hlog_u1_le
          nlinarith only [hσ0, hσ1, hlu, hlog_u0_ge1]
        dsimp only [d_fn]
        calc u ^ (2 * σ - 1) * (2 * σ * Real.log u + 1)
            ≤ u0 ^ (2 * σ - 1) * (3 * Real.log u0) :=
              mul_le_mul hrp hlg
                (by have hlu := Real.log_pos (by linarith only [hu0_ge7, hu.1] : (1 : ℝ) < u); nlinarith only [hσ0, hlu])
                (Real.rpow_nonneg hu0_pos.le _)
          _ = 3 * u0 ^ (2 * σ - 1) * Real.log u0 := by ring
    simpa only [intervalIntegral.integral_const, show u1 - u0 = 1 by linarith only [hu1_eq], one_smul] using hm
  set C₀ : ℝ := |((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ) - G m₀ * w m₀|
  set C_fin : ℝ := C₀ + 4 * C_HM + 3 * C_HM / (1 - β) + 1
  refine ⟨m₀, C_fin, by dsimp only [C_fin, C₀]; positivity, fun N hN => ?_⟩
  have hm0_M2 : M₂ ≤ m₀ := le_max_left M₂ 4
  have hm0_4 : 4 ≤ m₀ := le_max_right M₂ 4
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge6 : (6 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 6 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge6]
  have h1_le_xN_pow : 1 ≤ xN ^ (1 - β) := Real.one_le_rpow (by linarith only [hxN_ge6]) h1_sub_β.le
  have hstep_le : ((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ) ≤
      (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) +
        (G N * w N - G m₀ * w m₀ - ∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) := by
    have htel_lhs : (((N + 2 : ℕ) : ℝ) - Chebyshev.theta ((N + 2 : ℕ) : ℝ)) -
        (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
        ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
      have htel_gen : ∀ k : ℕ, m₀ ≤ k →
          (((k + 2 : ℕ) : ℝ) - Chebyshev.theta ((k + 2 : ℕ) : ℝ)) -
            (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico m₀ k,
            (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd]
          have hih := ih hmd
          have hc1 : ((m₀ + d + 1 + 2 : ℕ) : ℝ) = ((m₀ + d + 3 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m₀ + d + 1 + 2 = m₀ + d + 3)
          rw [hc1]; push_cast at hih ⊢; linarith only [hih]
      exact htel_gen N hN
    have hsum_le : ∑ j ∈ Finset.Ico m₀ N,
          (1 - (Chebyshev.theta ((j + 3 : ℕ) : ℝ) - Chebyshev.theta ((j + 2 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.Ico m₀ N, (G (j + 1) - G j) * w j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hs1 := hsmooth_step_ge1 j hj4
      have ht1 := htheta_step j hj4
      dsimp only [G]
      rw [show ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) by push_cast; ring]
      linarith only [hs1, ht1,
        show (smoothBornMass σ ((j + 3 : ℕ) : ℝ) - bornMass σ (j + 1) -
            (smoothBornMass σ ((j + 2 : ℕ) : ℝ) - bornMass σ j)) * w j =
          w j * (smoothBornMass σ ((j + 3 : ℕ) : ℝ) - smoothBornMass σ ((j + 2 : ℕ) : ℝ)) -
            w j * (bornMass σ (j + 1) - bornMass σ j) by ring]
    rw [sum_Ico_diff_mul_eq_local G w hN] at hsum_le
    linarith only [htel_lhs, hsum_le]
  have hGN_wN : |G N * w N| ≤ 4 * C_HM * xN ^ (1 - β) := by
    have hGN := hmass_diff N (le_trans hm0_M2 hN)
    set xN1 : ℝ := ((N + 3 : ℕ) : ℝ)
    have hxN_le1 : xN ≤ xN1 := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 2 ≤ N + 3)
    have hxN1_le2 : xN1 ≤ 2 * xN := by dsimp only [xN, xN1]; exact_mod_cast (by omega : N + 3 ≤ 2 * (N + 2))
    have hlog_xN_ge1 : 1 ≤ Real.log xN := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxN_ge6)
      rwa [Real.log_exp] at h
    have hlog_xN_pos : 0 < Real.log xN := lt_of_lt_of_le zero_lt_one hlog_xN_ge1
    have hlog_xN1_le : Real.log xN1 ≤ 2 * Real.log xN := by
      have h := log_sub_log_le_div_local hxN_pos hxN_le1
      rw [show xN1 - xN = 1 by dsimp only [xN, xN1]; push_cast; ring] at h
      have hinv : 1 / xN ≤ 1 := div_le_one_of_le₀ (by linarith only [hxN_ge6]) hxN_pos.le
      linarith only [h, hinv, hlog_xN_ge1]
    have hrp_2σ : xN1 ^ (2 * σ) ≤ 2 * xN ^ (2 * σ) := by
      calc xN1 ^ (2 * σ) ≤ (2 * xN) ^ (2 * σ) :=
            Real.rpow_le_rpow (hxN_pos.trans_le hxN_le1).le hxN1_le2 (by linarith only [hσ0])
        _ = (2 : ℝ) ^ (2 * σ) * xN ^ (2 * σ) := Real.mul_rpow zero_le_two hxN_pos.le
        _ ≤ 2 * xN ^ (2 * σ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hσ1])).trans_eq (Real.rpow_one 2))
              (Real.rpow_nonneg hxN_pos.le _)
    have hwN_le : |w N| ≤ 4 * xN ^ (2 * σ) * Real.log xN := by
      dsimp only [w]
      have hpos : 0 ≤ xN1 ^ (2 * σ) * Real.log xN1 :=
        mul_nonneg (Real.rpow_nonneg (hxN_pos.trans_le hxN_le1).le _)
          (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1]))
      change |xN1 ^ (2 * σ) * Real.log xN1| ≤ 4 * xN ^ (2 * σ) * Real.log xN
      rw [abs_of_nonneg hpos]
      calc xN1 ^ (2 * σ) * Real.log xN1
          ≤ (2 * xN ^ (2 * σ)) * (2 * Real.log xN) :=
            mul_le_mul hrp_2σ hlog_xN1_le
              (Real.log_nonneg (by linarith only [hxN_ge6, hxN_le1])) (by positivity)
        _ = 4 * xN ^ (2 * σ) * Real.log xN := by ring
    rw [abs_mul]
    calc |G N| * |w N|
        ≤ (C_HM * xN ^ (1 - 2 * σ - β) / Real.log xN) * (4 * xN ^ (2 * σ) * Real.log xN) :=
          mul_le_mul hGN hwN_le (abs_nonneg _) (by positivity)
      _ = 4 * C_HM * (xN ^ (1 - 2 * σ - β) * xN ^ (2 * σ)) := by field_simp [hlog_xN_pos.ne']
      _ = 4 * C_HM * xN ^ (1 - β) := by
          rw [← Real.rpow_add hxN_pos, show 1 - 2 * σ - β + 2 * σ = 1 - β by ring]
  have hsbp_bound : |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)| ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    have hsum_rpow : ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ xN ^ (1 - β) / (1 - β) := by
      have hstep_int : ∀ j : ℕ, 4 ≤ j →
          ((j + 3 : ℕ) : ℝ) ^ (-β) ≤ ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) := by
        intro j _
        set a0 : ℝ := ((j + 2 : ℕ) : ℝ)
        set a1 : ℝ := ((j + 3 : ℕ) : ℝ)
        have ha0_pos : 0 < a0 := by dsimp only [a0]; positivity
        have ha01 : a0 ≤ a1 := by dsimp only [a0, a1]; exact_mod_cast (by omega : j + 2 ≤ j + 3)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume a0 a1 :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [ha0_pos, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc ha01
        have hm := intervalIntegral.integral_mono_on ha01
          (intervalIntegrable_const (c := a1 ^ (-β))) hint fun u hu =>
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha0_pos hu.1) hu.2 (by linarith only [hβ0])
        simpa only [intervalIntegral.integral_const,
          show a1 - a0 = 1 by dsimp only [a0, a1]; push_cast; ring, one_smul] using hm
      have hadj_int : ∀ k : ℕ, m₀ ≤ k →
          (∑ j ∈ Finset.Ico m₀ k, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β)) =
            ∫ u in ((m₀ + 2 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), u ^ (-β) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m₀ ≤ m₀ + d := by omega
          rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ih hmd]
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              ((m₀ + 2 : ℕ) : ℝ) (((m₀ + d) + 2 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + 2 ≤ m₀ + d + 2))
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-β)) volume
              (((m₀ + d) + 2 : ℕ) : ℝ) (((m₀ + d) + 3 : ℕ) : ℝ) :=
            (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
              Or.inl (by rw [Set.mem_Icc] at hu; change u ≠ 0
                         have : (2 : ℝ) ≤ (((m₀ + d) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + d + 2)
                         linarith only [this, hu.1])).intervalIntegrable_of_Icc
              (by exact_mod_cast (by omega : m₀ + d + 2 ≤ m₀ + d + 3))
          rw [show (((m₀ + d) + 1 + 2 : ℕ) : ℝ) = (((m₀ + d) + 3 : ℕ) : ℝ) by push_cast; ring]
          exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have htot_int : (∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β)) ≤ xN ^ (1 - β) / (1 - β) := by
        have hm2 : 2 ≤ ((m₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₀ + 2)
        have hmN : ((m₀ + 2 : ℕ) : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : m₀ + 2 ≤ N + 2)
        have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1 - β) - 1)) volume ((m₀ + 2 : ℕ) : ℝ) xN :=
          (ContinuousOn.rpow_const (fun _ _ => continuousWithinAt_id) fun u hu =>
            Or.inl (by linarith only [hm2, hu.1] : u ≠ 0)).intervalIntegrable_of_Icc hmN
        have hd : ∀ u ∈ Set.uIcc ((m₀ + 2 : ℕ) : ℝ) xN,
            HasDerivAt (fun y : ℝ => y ^ (1 - β) / (1 - β)) (u ^ ((1 - β) - 1)) u := by
          intro u hu; rw [Set.uIcc_of_le hmN] at hu
          have hu0 : 0 < u := by linarith only [hm2, hu.1]
          exact ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hu0.ne')).div_const (1 - β)).congr_deriv
            (mul_div_cancel_left₀ _ h1_sub_β.ne')
        rw [show (-β : ℝ) = (1 - β) - 1 by ring, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        have hnn : 0 ≤ (((m₀ + 2 : ℕ) : ℝ)) ^ (1 - β) / (1 - β) :=
          div_nonneg (Real.rpow_nonneg (by positivity) _) h1_sub_β.le
        linarith only [hnn]
      calc ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β)
          ≤ ∑ j ∈ Finset.Ico m₀ N, ∫ u in ((j + 2 : ℕ) : ℝ)..((j + 3 : ℕ) : ℝ), u ^ (-β) :=
            Finset.sum_le_sum fun j hj => hstep_int j (le_trans hm0_4 (Finset.mem_Ico.mp hj).1)
        _ = ∫ u in ((m₀ + 2 : ℕ) : ℝ)..xN, u ^ (-β) := hadj_int N hN
        _ ≤ xN ^ (1 - β) / (1 - β) := htot_int
    have hterm : ∀ j ∈ Finset.Ico m₀ N,
        |G (j + 1) * (w (j + 1) - w j)| ≤ 3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β) := by
      intro j hj
      have hj4 : 4 ≤ j := le_trans hm0_4 (Finset.mem_Ico.mp hj).1
      have hj_M2 : M₂ ≤ j := le_trans hm0_M2 (Finset.mem_Ico.mp hj).1
      have hGj1 := hmass_diff (j + 1) (by omega)
      have hc3 : ((j + 1 + 2 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
      dsimp only [G]
      rw [hc3] at hGj1 ⊢
      set u0 : ℝ := ((j + 3 : ℕ) : ℝ)
      have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
      have hlog_u0_pos : 0 < Real.log u0 :=
        Real.log_pos (by dsimp only [u0]; exact_mod_cast (by omega : 1 < j + 3))
      rw [abs_mul]
      calc |smoothBornMass σ u0 - bornMass σ (j + 1)| * |w (j + 1) - w j|
          ≤ (C_HM * u0 ^ (1 - 2 * σ - β) / Real.log u0) * (3 * u0 ^ (2 * σ - 1) * Real.log u0) :=
            mul_le_mul hGj1 (hw_diff_bound j hj4) (abs_nonneg _) (by positivity)
        _ = 3 * C_HM * (u0 ^ (1 - 2 * σ - β) * u0 ^ (2 * σ - 1)) := by field_simp [hlog_u0_pos.ne']
        _ = 3 * C_HM * u0 ^ (-β) := by
            rw [← Real.rpow_add hu0_pos, show 1 - 2 * σ - β + (2 * σ - 1) = -β by ring]
    calc |∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)|
        ≤ ∑ j ∈ Finset.Ico m₀ N, |G (j + 1) * (w (j + 1) - w j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico m₀ N, (3 * C_HM * ((j + 3 : ℕ) : ℝ) ^ (-β)) := Finset.sum_le_sum hterm
      _ = 3 * C_HM * ∑ j ∈ Finset.Ico m₀ N, ((j + 3 : ℕ) : ℝ) ^ (-β) := by rw [← Finset.mul_sum]
      _ ≤ 3 * C_HM * (xN ^ (1 - β) / (1 - β)) := mul_le_mul_of_nonneg_left hsum_rpow (by positivity)
      _ = (3 * C_HM / (1 - β)) * xN ^ (1 - β) := by ring
  have hC0_le : (((m₀ + 2 : ℕ) : ℝ) - Chebyshev.theta ((m₀ + 2 : ℕ) : ℝ)) - G m₀ * w m₀ ≤
      C₀ * xN ^ (1 - β) :=
    (le_abs_self _).trans ((mul_one C₀).symm.le.trans
      (mul_le_mul_of_nonneg_left h1_le_xN_pow (by dsimp only [C₀]; positivity)))
  have hGN_le : G N * w N ≤ 4 * C_HM * xN ^ (1 - β) := (le_abs_self _).trans hGN_wN
  have hsbp_le : -(∑ j ∈ Finset.Ico m₀ N, G (j + 1) * (w (j + 1) - w j)) ≤
      (3 * C_HM / (1 - β)) * xN ^ (1 - β) := (neg_le_abs _).trans hsbp_bound
  have htot : xN - Chebyshev.theta xN ≤ (C₀ + 4 * C_HM + 3 * C_HM / (1 - β)) * xN ^ (1 - β) := by
    linarith only [hstep_le, hC0_le, hGN_le, hsbp_le]
  exact htot.trans (mul_le_mul_of_nonneg_right
    (by dsimp only [C_fin]; linarith only) (Real.rpow_nonneg hxN_pos.le _))

/-- **Single-octave universal step-regular approximant rigidity:** let `0 < σ < 1 / 2`, `t ≠ 0`,
`k₀ ≠ 0`, `0 < β < α < 1 / 2`, and let `F : ℕ → ℂ` be **any** sequence (not assumed to come from
any explicit formula or integral) satisfying:
1. step regularity `‖F(n + 1) - F(n)‖ ≤ L / (n + 2)` for `n ≥ N₁`;
2. mode approximation `(n + 2)^α · ‖bornCoefficient σ t k₀ n - F(n)‖ ≤ C` for `n ≥ N₀`;
3. octave step fidelity `|(∑_{n=m}^{2m+1} (seqStepExtraction t k₀ F n).re) - log(smoothBornMass σ (2m+4) / smoothBornMass σ (m+2))| ≤ K_F · (m + 2)^{-β}` for `m ≥ M_F`.
Then `_root_.RHTower.zeroReSup ≤ 1 - β`. -/
theorem zeroReSup_le_one_sub_of_stepRegular_single_octave
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα_half : α < 1 / 2)
    {F : ℕ → ℂ} {L C K_F : ℝ} (hL : 0 < L) (hC : 0 < C) (hKF : 0 < K_F)
    {N₁ N₀ M_F : ℕ}
    (hstep_F : ∀ n : ℕ, N₁ ≤ n → ‖F (n + 1) - F n‖ ≤ L / ((n + 2 : ℕ) : ℝ))
    (happ : ∀ n : ℕ, N₀ ≤ n → ((n + 2 : ℕ) : ℝ) ^ α * ‖bornCoefficient σ t k₀ n - F n‖ ≤ C)
    (hoct_F : ∀ m : ℕ, M_F ≤ m →
      |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
          Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
            smoothBornMass σ ((m + 2 : ℕ) : ℝ))| ≤
        K_F * ((m + 2 : ℕ) : ℝ) ^ (-β)) :
    _root_.RHTower.zeroReSup ≤ 1 - β := by
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hβ_half : β < 1 / 2 := lt_trans hβα hα_half
  have h1_sub_β : 0 < 1 - β := by linarith only [hβ_half]
  set a : ℝ := 1 - 2 * σ with ha_def
  have ha0 : 0 < a := by linarith only [ha_def, hσ1]
  have ha1 : a < 1 := by linarith only [ha_def, hσ0]
  set ω : ℝ := (k₀ : ℝ) * t with hω_def
  have hω_ne : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk₀) ht
  let xseq : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ)
  have hx_top : Tendsto xseq atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have herr : ∀ n : ℕ, N₀ ≤ n → ‖bornCoefficient σ t k₀ n - F n‖ ≤ C * (xseq n) ^ (-α) := by
    intro n hn
    have hxn_pos : 0 < xseq n := by dsimp only [xseq]; positivity
    have hm := mul_le_mul_of_nonneg_left (happ n hn) (Real.rpow_nonneg hxn_pos.le (-α))
    have h1 : (xseq n) ^ (-α) * ((xseq n) ^ α * ‖bornCoefficient σ t k₀ n - F n‖) =
        ‖bornCoefficient σ t k₀ n - F n‖ := by
      dsimp only [xseq]
      rw [← mul_assoc, ← Real.rpow_add hxn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [h1, mul_comm] at hm
    exact hm
  have hlor_lt1 : bornLorentzianLimit σ t k₀ < 1 := by
    rw [bornLorentzianLimit, ← ha_def, ← hω_def]
    have hsq_gt : a ^ 2 < a ^ 2 + ω ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hω_ne)
    have hsqrt_gt : a < Real.sqrt (a ^ 2 + ω ^ 2) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg a) hsq_gt
      rwa [Real.sqrt_sq ha0.le] at h1
    exact (div_lt_one (lt_trans ha0 hsqrt_gt)).mpr hsqrt_gt
  set δ : ℝ := (1 - bornLorentzianLimit σ t k₀) / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith only [hδ_def, hlor_lt1]
  have h1_sub_δ : bornLorentzianLimit σ t k₀ < 1 - δ := by linarith only [hδ_def, hlor_lt1]
  have hbc_lim : Tendsto (fun n : ℕ => ‖bornCoefficient σ t k₀ n‖) atTop
      (𝓝 (bornLorentzianLimit σ t k₀)) :=
    subcritical_norm_bornCoefficient_tendsto hσ0 hσ1 t k₀
  have hF_lim : Tendsto (fun n : ℕ => ‖F n‖) atTop (𝓝 (bornLorentzianLimit σ t k₀)) := by
    have hdiff0 : Tendsto (fun n : ℕ => ‖bornCoefficient σ t k₀ n‖ - ‖F n‖) atTop (𝓝 0) := by
      have hm : Tendsto (fun n : ℕ => C * (xseq n) ^ (-α)) atTop (𝓝 0) := by
        have h0 := ((tendsto_rpow_neg_atTop hα0).comp hx_top).const_mul C
        rwa [mul_zero] at h0
      refine squeeze_zero_norm' ?_ hm
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [Real.norm_eq_abs]
      exact (abs_norm_sub_norm_le _ _).trans (herr n hn)
    have hsub := hbc_lim.sub hdiff0
    rw [sub_zero] at hsub
    exact hsub.congr fun n => sub_sub_cancel _ _
  have hH_asymp : Tendsto (fun n : ℕ =>
      smoothBornMass σ (xseq n) * (a * Real.log (xseq n) / (xseq n) ^ a)) atTop (𝓝 1) := by
    have hm := (smoothBornMass_add_const_asymptotic 0 hσ0 hσ1).comp hx_top
    exact hm.congr fun n => by dsimp only [Function.comp_apply, a]; rw [add_zero]
  have hM_asymp : Tendsto (fun n : ℕ =>
      bornMass σ n * (a * Real.log (xseq n) / (xseq n) ^ a)) atTop (𝓝 1) := by
    have hm := (powerMass_asymptotic ha0 ha1).comp hx_top
    refine hm.congr fun n => ?_
    dsimp only [Function.comp_apply, xseq]
    have hcut : cutoff ((n + 2 : ℕ) : ℝ) = n := by unfold cutoff; rw [Nat.floor_natCast]; omega
    rw [powerMass, hcut, bornMass, mul_div_assoc]
    have hsum_eq : (∑ p ∈ primes n, (p : ℝ) ^ (a - 1)) = ∑ p ∈ primes n, bornWeight σ p :=
      Finset.sum_congr rfl fun p _ => by
        rw [bornWeight, show a - 1 = -(2 * σ) by linarith only [ha_def]]
    rw [hsum_eq]
  have hev_base : ∀ᶠ n : ℕ in atTop,
      1 / 2 ≤ smoothBornMass σ (xseq n) * (a * Real.log (xseq n) / (xseq n) ^ a) ∧
      smoothBornMass σ (xseq n) * (a * Real.log (xseq n) / (xseq n) ^ a) ≤ 2 ∧
      1 / 2 ≤ bornMass σ n * (a * Real.log (xseq n) / (xseq n) ^ a) ∧
      ‖F n‖ ≤ 1 - δ ∧
      ‖bornCoefficient σ t k₀ n‖ ≤ 1 - δ ∧
      2 * a * (Real.log (xseq n) / xseq n) ≤ 1 / 2 ∧
      (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β) ≤ 1 ∧
      Real.log (xseq n) / (xseq n) ^ (α - β) ≤ 1 := by
    have hl1 : Tendsto (fun n : ℕ => 2 * a * (Real.log (xseq n) / xseq n)) atTop (𝓝 0) := by
      have h0 := ((_root_.RHTower.tendsto_log_div_rpow_atTop (ha := zero_lt_one)).comp hx_top).const_mul (2 * a)
      rw [mul_zero] at h0
      exact h0.congr fun n => by dsimp only [Function.comp_apply]; rw [Real.rpow_one]
    have hl2 : Tendsto (fun n : ℕ => (Real.log (xseq n)) ^ 2 / (xseq n) ^ (1 - β)) atTop (𝓝 0) := by
      have h0 := (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := half_pos h1_sub_β)).comp hx_top |>.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      dsimp only [Function.comp_apply]
      rw [div_pow, ← Real.rpow_natCast ((xseq n) ^ ((1 - β) / 2)) 2,
        ← Real.rpow_mul (by dsimp only [xseq]; positivity : 0 ≤ xseq n),
        show (1 - β) / 2 * (2 : ℕ) = 1 - β by push_cast; ring]
    have hl3 : Tendsto (fun n : ℕ => Real.log (xseq n) / (xseq n) ^ (α - β)) atTop (𝓝 0) :=
      (_root_.RHTower.tendsto_log_div_rpow_atTop (ha := sub_pos.mpr hβα)).comp hx_top
    filter_upwards [
      hH_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hM_asymp.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hF_lim.eventually (Iic_mem_nhds h1_sub_δ),
      hbc_lim.eventually (Iic_mem_nhds h1_sub_δ),
      hl1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hl2.eventually (Iic_mem_nhds zero_lt_one),
      hl3.eventually (Iic_mem_nhds zero_lt_one)] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1.1, h1.2, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hev_base
  obtain ⟨N_b, hN_b⟩ := hev_base
  set M₁ : ℕ := max (max (max 4 N_b) (max N₁ N₀)) M_F
  let u_d : ℕ → ℝ := fun n => 1 - bornMass σ n / bornMass σ (n + 1)
  let r : ℕ → ℝ := fun n => Real.log (bornMass σ n / smoothBornMass σ ((n + 2 : ℕ) : ℝ))
  let E : ℕ → ℂ := fun n => bornCoefficient σ t k₀ n - F n
  let g : ℕ → ℂ := fun n => ((phase t (n + 3) : ℂ) ^ (-k₀) - F n)⁻¹
  have hph_exp : ∀ q : ℕ, (phase t q : ℂ) ^ (-k₀) =
      Complex.exp (((ω * Real.log (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro q
    rw [phase, ← Circle.coe_zpow, ← Circle.exp_intCast_mul, Circle.coe_exp]
    congr 2; rw [hω_def, Int.cast_neg]; ring
  set C_g : ℝ := (|ω| + L) / δ ^ 2
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; positivity
  have hg_step : ∀ n : ℕ, M₁ ≤ n →
      ‖g n‖ ≤ 1 / δ ∧ ‖g (n + 1) - g n‖ ≤ C_g / xseq n := by
    intro n hn
    have hn_Nb : N_b ≤ n := le_trans (le_trans (le_max_right 4 N_b) (le_trans (le_max_left _ _) (le_max_left _ _))) hn
    have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₀) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
    have hFn : ‖F n‖ ≤ 1 - δ := (hN_b n hn_Nb).2.2.2.1
    have hFn1 : ‖F (n + 1)‖ ≤ 1 - δ := (hN_b (n + 1) (by omega)).2.2.2.1
    set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
    set z₄ : ℂ := (phase t (n + 4) : ℂ) ^ (-k₀)
    have hz3 : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
    have hz4 : ‖z₄‖ = 1 := by dsimp only [z₄]; rw [norm_zpow, Circle.norm_coe, one_zpow]
    have hden0 : δ ≤ ‖z₃ - F n‖ := by
      have h := norm_sub_norm_le z₃ (F n); rw [hz3] at h; linarith only [h, hFn]
    have hden1 : δ ≤ ‖z₄ - F (n + 1)‖ := by
      have h := norm_sub_norm_le z₄ (F (n + 1)); rw [hz4] at h; linarith only [h, hFn1]
    have hden0_ne : z₃ - F n ≠ 0 := fun h => by rw [h, norm_zero] at hden0; linarith only [hδ_pos, hden0]
    have hden1_ne : z₄ - F (n + 1) ≠ 0 := fun h => by rw [h, norm_zero] at hden1; linarith only [hδ_pos, hden1]
    refine ⟨?_, ?_⟩
    · dsimp only [g]; rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le hδ_pos hden0
    · dsimp only [g]
      rw [show n + 1 + 3 = n + 4 by omega]
      change ‖(z₄ - F (n + 1))⁻¹ - (z₃ - F n)⁻¹‖ ≤ C_g / xseq n
      have hinv_sub : (z₄ - F (n + 1))⁻¹ - (z₃ - F n)⁻¹ =
          ((z₃ - z₄) + (F (n + 1) - F n)) / ((z₄ - F (n + 1)) * (z₃ - F n)) := by
        field_simp [hden0_ne, hden1_ne]; ring
      rw [hinv_sub, norm_div, norm_mul]
      have hxn_pos : 0 < xseq n := by dsimp only [xseq]; positivity
      have hz_diff : ‖z₃ - z₄‖ ≤ |ω| / xseq n := by
        dsimp only [z₃, z₄]
        rw [hph_exp (n + 3), hph_exp (n + 4), norm_sub_rev]
        have hexp_b := norm_exp_I_sub_le_local (ω * Real.log ((n + 4 : ℕ) : ℝ))
          (ω * Real.log ((n + 3 : ℕ) : ℝ))
        have h3_pos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
        have h34 : ((n + 3 : ℕ) : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ n + 4)
        rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h3_pos h34))] at hexp_b
        have hlg : Real.log ((n + 4 : ℕ) : ℝ) - Real.log ((n + 3 : ℕ) : ℝ) ≤ 1 / xseq n := by
          have h1 := log_sub_log_le_div_local h3_pos h34
          rw [show ((n + 4 : ℕ) : ℝ) - ((n + 3 : ℕ) : ℝ) = 1 by push_cast; ring] at h1
          exact h1.trans (one_div_le_one_div_of_le hxn_pos
            (by dsimp only [xseq]; exact_mod_cast (by omega : n + 2 ≤ n + 3)))
        exact hexp_b.trans ((mul_le_mul_of_nonneg_left hlg (abs_nonneg ω)).trans_eq (mul_one_div _ _))
      have hnum_le : ‖(z₃ - z₄) + (F (n + 1) - F n)‖ ≤ (|ω| + L) / xseq n :=
        (norm_add_le _ _).trans ((add_le_add hz_diff (hstep_F n hn_N1)).trans_eq (by ring))
      calc ‖(z₃ - z₄) + (F (n + 1) - F n)‖ / (‖z₄ - F (n + 1)‖ * ‖z₃ - F n‖)
          ≤ ((|ω| + L) / xseq n) / (δ * δ) :=
            div_le_div_of_le_of_le_local (by positivity) hnum_le (mul_pos hδ_pos hδ_pos)
              (mul_le_mul hden1 hden0 hδ_pos.le (norm_nonneg _))
        _ = C_g / xseq n := by dsimp only [C_g]; field_simp [hδ_pos.ne', hxn_pos.ne']
  set C_oct : ℝ := 16 * a ^ 2 + 4 * a * C / δ + 2 * C / δ + C * C_g + K_F
  have hC_oct_pos : 0 < C_oct := by dsimp only [C_oct]; positivity
  have hoct : ∀ m : ℕ, M₁ ≤ m →
      |r (2 * m + 2) - r m| ≤ C_oct * (xseq m) ^ (-β) := by
    intro m hm
    have hm4 : 4 ≤ m := le_trans (le_trans (le_max_left 4 N_b) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
    have hm_Nb : N_b ≤ m := le_trans (le_trans (le_max_right 4 N_b) (le_trans (le_max_left _ _) (le_max_left _ _))) hm
    have hm_N0 : N₀ ≤ m := le_trans (le_trans (le_max_right N₁ N₀) (le_trans (le_max_right _ _) (le_max_left _ _))) hm
    have hm_MF : M_F ≤ m := le_trans (le_max_right _ M_F) hm
    set K : ℕ := 2 * m + 2
    have hmK : m ≤ K := by omega
    set xm : ℝ := xseq m
    have hxm_ge6 : (6 : ℝ) ≤ xm := by dsimp only [xm, xseq]; exact_mod_cast (by omega : 6 ≤ m + 2)
    have hxm_pos : 0 < xm := by linarith only [hxm_ge6]
    have hlog_xm_ge1 : 1 ≤ Real.log xm := by
      have hexp_lt6 : Real.exp 1 ≤ 6 := by have := Real.exp_one_lt_d9; linarith
      have h := Real.log_le_log (Real.exp_pos 1) (hexp_lt6.trans hxm_ge6)
      rwa [Real.log_exp] at h
    have hcard_Ico : ((Finset.Ico m K).card : ℝ) = xm := by
      rw [Nat.card_Ico]; dsimp only [K, xm, xseq]; exact_mod_cast (by omega : 2 * m + 2 - m = m + 2)
    obtain ⟨_, _, _, _, _, _, hlog2_xm, hlog_αβ_xm⟩ := hN_b m hm_Nb
    have hud_info : ∀ n ∈ Finset.Ico m K,
        (u_d n : ℂ) = bornStepExtraction σ t k₀ n ∧
        0 ≤ u_d n ∧ u_d n ≤ 1 / 2 ∧ u_d n ≤ 4 * a * Real.log xm / xm := by
      intro n hn
      have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_lt : n < K := (Finset.mem_Ico.mp hn).2
      obtain ⟨_, hre_d, _⟩ := bornStepExtraction_eq_and_prime_iff σ ht hk₀ (by omega : 3 ≤ n)
      obtain ⟨_, hcid⟩ := bornStepExtraction_cross_mode_eq σ ht ht hk₀ hk₀ (by omega : 3 ≤ n)
      have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      have hud_nn_le : 0 ≤ u_d n ∧ u_d n ≤ ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
        dsimp only [u_d]
        by_cases hp : (n + 3).Prime
        · have hins : primes (n + 1) = insert (n + 3) (primes n) := by
            ext p; simp only [primes, Nat.mem_primesBelow, Finset.mem_insert]
            exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact Or.inl h; exact Or.inr ⟨by omega, hpp⟩],
              fun h => h.elim (fun hr => ⟨by omega, hr ▸ hp⟩) (fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩)⟩
          have hnot : n + 3 ∉ primes n := fun hm' => (Nat.mem_primesBelow.mp hm').1.ne rfl
          have hsucc : bornMass σ (n + 1) = ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) + bornMass σ n := by
            rw [bornMass, hins, Finset.sum_insert hnot, bornMass, bornWeight]
          have h1 : 1 - bornMass σ n / bornMass σ (n + 1) =
              ((n + 3 : ℕ) : ℝ) ^ (-(2 * σ)) / bornMass σ (n + 1) := by
            have hm1_ne := (hbm_pos (n + 1)).ne'
            rw [hsucc] at hm1_ne ⊢; field_simp [hm1_ne]; ring
          rw [h1]; exact ⟨div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos (n + 1)).le, le_rfl⟩
        · have heq_pr : primes (n + 1) = primes n := by
            ext p; simp only [primes, Nat.mem_primesBelow]
            exact ⟨fun ⟨hlt, hpp⟩ => by by_cases h : p = n + 3 <;> [exact absurd (h ▸ hpp) hp; exact ⟨by omega, hpp⟩],
              fun ⟨hlt, hpp⟩ => ⟨by omega, hpp⟩⟩
          have h1 : bornMass σ (n + 1) = bornMass σ n := by rw [bornMass, bornMass, heq_pr]
          rw [h1, div_self (hbm_pos n).ne', sub_self]
          exact ⟨le_rfl, div_nonneg (Real.rpow_nonneg (by positivity) _) (hbm_pos n).le⟩
      have hM_n1_lo := (hN_b (n + 1) (by omega)).2.2.1
      have hud_half_raw := (hN_b (n + 1) (by omega)).2.2.2.2.2.1
      set xn1 : ℝ := xseq (n + 1)
      have hxn1_eq : xn1 = ((n + 3 : ℕ) : ℝ) := rfl
      have hxn1_pos : 0 < xn1 := by rw [hxn1_eq]; positivity
      have hlog_xn1_pos : 0 < Real.log xn1 :=
        Real.log_pos (by rw [hxn1_eq]; exact_mod_cast (by omega : 1 < n + 3))
      have hsc1_pos : 0 < a * Real.log xn1 / xn1 ^ a :=
        div_pos (mul_pos ha0 hlog_xn1_pos) (Real.rpow_pos_of_pos hxn1_pos a)
      have hM1_bound : xn1 ^ a / (2 * a * Real.log xn1) ≤ bornMass σ (n + 1) := by
        refine le_trans (le_of_eq ?_) ((div_le_iff₀ hsc1_pos).mpr hM_n1_lo)
        field_simp [ha0.ne', hlog_xn1_pos.ne', (Real.rpow_pos_of_pos hxn1_pos a).ne']
      have hud_le_xn1 : u_d n ≤ 2 * a * (Real.log xn1 / xn1) := by
        calc u_d n ≤ xn1 ^ (-(2 * σ)) / bornMass σ (n + 1) := by rw [hxn1_eq]; exact hud_nn_le.2
          _ ≤ xn1 ^ (-(2 * σ)) / (xn1 ^ a / (2 * a * Real.log xn1)) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hxn1_pos.le _)
                (div_pos (Real.rpow_pos_of_pos hxn1_pos a) (by positivity)) hM1_bound
          _ = 2 * a * (Real.log xn1 / xn1) := by
              have hxa_split : xn1 ^ a = xn1 ^ (-(2 * σ)) * xn1 := by
                rw [show a = -(2 * σ) + 1 by linarith only [ha_def], Real.rpow_add hxn1_pos, Real.rpow_one]
              rw [hxa_split]
              have hrp_ne : xn1 ^ (-(2 * σ)) ≠ 0 := (Real.rpow_pos_of_pos hxn1_pos _).ne'
              field_simp [hrp_ne, hlog_xn1_pos.ne', hxn1_pos.ne', ha0.ne']
      have hxn1_le_2xm : xn1 ≤ 2 * xm := by
        rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : n + 3 ≤ 2 * (m + 2))
      have hlog_xn1_le : Real.log xn1 ≤ 2 * Real.log xm := by
        have h1 := Real.log_le_log hxn1_pos hxn1_le_2xm
        rw [Real.log_mul two_ne_zero hxm_pos.ne'] at h1
        have hlog2_le1 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
        linarith only [h1, hlog2_le1, hlog_xm_ge1]
      have hud_xm : u_d n ≤ 4 * a * Real.log xm / xm := by
        calc u_d n ≤ (2 * a * Real.log xn1) / xn1 := by linarith only [hud_le_xn1,
              show 2 * a * (Real.log xn1 / xn1) = (2 * a * Real.log xn1) / xn1 by ring]
          _ ≤ (2 * a * (2 * Real.log xm)) / xm :=
              div_le_div_of_le_of_le_local (by positivity)
                (mul_le_mul_of_nonneg_left hlog_xn1_le (by positivity)) hxm_pos
                (by rw [hxn1_eq]; dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 3))
          _ = 4 * a * Real.log xm / xm := by ring
      exact ⟨hcid.symm, hud_nn_le.1, hud_le_xn1.trans hud_half_raw, hud_xm⟩
    have hlog_born_tel : Real.log (bornMass σ K / bornMass σ m) =
        ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n)) := by
      have hbm_pos : ∀ k : ℕ, 0 < bornMass σ k := fun k => by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      have htel : ∀ k : ℕ, m ≤ k →
          Real.log (bornMass σ k) - Real.log (bornMass σ m) =
            ∑ n ∈ Finset.Ico m k, (Real.log (bornMass σ (n + 1)) - Real.log (bornMass σ n)) := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => simp
        | succ d ih =>
          have hmd : m ≤ m + d := by omega
          rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Ico_succ_top hmd, ← ih hmd]; ring
      rw [Real.log_div (hbm_pos K).ne' (hbm_pos m).ne', htel K hmK]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : 1 - u_d n = bornMass σ n / bornMass σ (n + 1) := by dsimp only [u_d]; ring
      rw [h1, Real.log_div (hbm_pos n).ne' (hbm_pos (n + 1)).ne']; ring
    have hquad_d : |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)| ≤
        16 * a ^ 2 * xm ^ (-β) := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          |-Real.log (1 - u_d n) - u_d n| ≤ 16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 := by
        intro n hn
        obtain ⟨_, hud0, hud_half, hud_xm⟩ := hud_info n hn
        calc |-Real.log (1 - u_d n) - u_d n|
            ≤ (u_d n) ^ 2 := neg_log_one_sub_sub_le_sq_local hud0 hud_half
          _ ≤ (4 * a * Real.log xm / xm) ^ 2 := pow_le_pow_left₀ hud0 hud_xm 2
          _ = 16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2 := by ring
      have hsum1 : |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)| ≤
          16 * a ^ 2 * (Real.log xm) ^ 2 / xm := by
        calc |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)|
            ≤ ∑ n ∈ Finset.Ico m K, |-Real.log (1 - u_d n) - u_d n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ Finset.Ico m K, (16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) := Finset.sum_le_sum hterm
          _ = xm * (16 * a ^ 2 * (Real.log xm) ^ 2 / xm ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
          _ = 16 * a ^ 2 * (Real.log xm) ^ 2 / xm := by field_simp [hxm_pos.ne']
      have hlg2 : (Real.log xm) ^ 2 ≤ xm ^ (1 - β) :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog2_xm
      have hpow_split : xm = xm ^ (1 - β) * xm ^ β := by
        rw [← Real.rpow_add hxm_pos, show 1 - β + β = 1 by ring, Real.rpow_one]
      calc |∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)|
          ≤ 16 * a ^ 2 * xm ^ (1 - β) / (xm ^ (1 - β) * xm ^ β) := by
            refine hsum1.trans ?_; rw [← hpow_split]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlg2 (by positivity)) hxm_pos.le
        _ = 16 * a ^ 2 * xm ^ (-β) := by
            rw [Real.rpow_neg hxm_pos.le]
            field_simp [(Real.rpow_pos_of_pos hxm_pos (1 - β)).ne',
              (Real.rpow_pos_of_pos hxm_pos β).ne']
    have hdecomp_F : ∀ n ∈ Finset.Ico m K,
        (u_d n : ℂ) - seqStepExtraction t k₀ F n =
          (E (n + 1) - E n) * g n + (u_d n : ℂ) * E n * g n := by
      intro n hn
      have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
      obtain ⟨hud_c, _, _, _⟩ := hud_info n hn
      have hFn : ‖F n‖ ≤ 1 - δ := (hN_b n (le_trans hm_Nb hn_m)).2.2.2.1
      have hBn : ‖bornCoefficient σ t k₀ n‖ ≤ 1 - δ := (hN_b n (le_trans hm_Nb hn_m)).2.2.2.2.1
      set z₃ : ℂ := (phase t (n + 3) : ℂ) ^ (-k₀)
      have hz3 : ‖z₃‖ = 1 := by dsimp only [z₃]; rw [norm_zpow, Circle.norm_coe, one_zpow]
      have hden_F : z₃ - F n ≠ 0 := fun h => by
        have hge := norm_sub_norm_le z₃ (F n); rw [h, norm_zero, hz3] at hge
        linarith only [hge, hFn, hδ_pos]
      have hden_B : z₃ - bornCoefficient σ t k₀ n ≠ 0 := fun h => by
        have hge := norm_sub_norm_le z₃ (bornCoefficient σ t k₀ n); rw [h, norm_zero, hz3] at hge
        linarith only [hge, hBn, hδ_pos]
      dsimp only [seqStepExtraction, E, g]
      rw [hud_c, bornStepExtraction]
      set B₀ : ℂ := bornCoefficient σ t k₀ n
      set B₁ : ℂ := bornCoefficient σ t k₀ (n + 1)
      set F₀ : ℂ := F n
      set F₁ : ℂ := F (n + 1)
      change (B₁ - B₀) / (z₃ - B₀) - (F₁ - F₀) / (z₃ - F₀) =
        ((B₁ - F₁) - (B₀ - F₀)) * (z₃ - F₀)⁻¹ + ((B₁ - B₀) / (z₃ - B₀)) * (B₀ - F₀) * (z₃ - F₀)⁻¹
      field_simp [hden_F, hden_B]
      ring
    have hmain_sum : ‖∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n‖ ≤
        (2 * C / δ + C * C_g) * xm ^ (-β) := by
      rw [sum_Ico_diff_mul_eq_local E g hmK]
      have hxm_β_le : xm ^ (-α) ≤ xm ^ (-β) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hxm_ge6]) (by linarith only [hβα])
      have hEK : ‖E K * g K‖ ≤ (C / δ) * xm ^ (-β) := by
        rw [norm_mul]
        have hpK : (xseq K) ^ (-α) ≤ xm ^ (-β) :=
          (Real.rpow_le_rpow_of_nonpos hxm_pos
            (by dsimp only [K, xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ 2 * m + 2 + 2))
            (by linarith only [hα0])).trans hxm_β_le
        calc ‖E K‖ * ‖g K‖ ≤ (C * xm ^ (-β)) * (1 / δ) :=
              mul_le_mul ((herr K (le_trans hm_N0 hmK)).trans (mul_le_mul_of_nonneg_left hpK hC.le))
                (hg_step K (le_trans hm hmK)).1 (norm_nonneg _) (by positivity)
          _ = (C / δ) * xm ^ (-β) := by ring
      have hEm : ‖E m * g m‖ ≤ (C / δ) * xm ^ (-β) := by
        rw [norm_mul]
        calc ‖E m‖ * ‖g m‖ ≤ (C * xm ^ (-β)) * (1 / δ) :=
              mul_le_mul ((herr m hm_N0).trans (mul_le_mul_of_nonneg_left hxm_β_le hC.le))
                (hg_step m hm).1 (norm_nonneg _) (by positivity)
          _ = (C / δ) * xm ^ (-β) := by ring
      have hsbp : ‖∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n)‖ ≤ C * C_g * xm ^ (-β) := by
        have hterm : ∀ n ∈ Finset.Ico m K,
            ‖E (n + 1) * (g (n + 1) - g n)‖ ≤ C * C_g * xm ^ (-1 - β) := by
          intro n hn
          have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
          have hp1 : (xseq (n + 1)) ^ (-α) ≤ xm ^ (-β) :=
            (Real.rpow_le_rpow_of_nonpos hxm_pos
              (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 1 + 2))
              (by linarith only [hα0])).trans hxm_β_le
          have hgd_xm : ‖g (n + 1) - g n‖ ≤ C_g / xm :=
            (hg_step n (le_trans hm hn_m)).2.trans
              (div_le_div_of_nonneg_left hC_g_pos.le hxm_pos
                (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)))
          rw [norm_mul]
          calc ‖E (n + 1)‖ * ‖g (n + 1) - g n‖
              ≤ (C * xm ^ (-β)) * (C_g / xm) :=
                mul_le_mul ((herr (n + 1) (by omega)).trans (mul_le_mul_of_nonneg_left hp1 hC.le))
                  hgd_xm (norm_nonneg _) (by positivity)
            _ = C * C_g * (xm ^ (-β) * xm ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
            _ = C * C_g * xm ^ (-1 - β) := by
                rw [← Real.rpow_add hxm_pos, show -β + -1 = -1 - β by ring]
        calc ‖∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n)‖
            ≤ ∑ n ∈ Finset.Ico m K, ‖E (n + 1) * (g (n + 1) - g n)‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Ico m K, (C * C_g * xm ^ (-1 - β)) := Finset.sum_le_sum hterm
          _ = C * C_g * (xm ^ (1 : ℝ) * xm ^ (-1 - β)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, Real.rpow_one]; ring
          _ = C * C_g * xm ^ (-β) := by
              rw [← Real.rpow_add hxm_pos, show (1 : ℝ) + (-1 - β) = -β by ring]
      have htri1 := norm_sub_le (E K * g K - E m * g m)
        (∑ n ∈ Finset.Ico m K, E (n + 1) * (g (n + 1) - g n))
      have htri2 := norm_sub_le (E K * g K) (E m * g m)
      linarith only [htri1, htri2, hEK, hEm, hsbp,
        show (C / δ) * xm ^ (-β) + (C / δ) * xm ^ (-β) + C * C_g * xm ^ (-β) =
          (2 * C / δ + C * C_g) * xm ^ (-β) by ring]
    have hcross_sum : ‖∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E n * g n‖ ≤
        (4 * a * C / δ) * xm ^ (-β) := by
      have hterm : ∀ n ∈ Finset.Ico m K,
          ‖(u_d n : ℂ) * E n * g n‖ ≤ (4 * a * C / δ) * Real.log xm * xm ^ (-1 - α) := by
        intro n hn
        have hn_m : m ≤ n := (Finset.mem_Ico.mp hn).1
        obtain ⟨_, hud0, _, hud_xm⟩ := hud_info n hn
        have hp_n : (xseq n) ^ (-α) ≤ xm ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hxm_pos
            (by dsimp only [xm, xseq]; exact_mod_cast (by omega : m + 2 ≤ n + 2)) (by linarith only [hα0])
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hud0]
        calc u_d n * ‖E n‖ * ‖g n‖
            ≤ (4 * a * Real.log xm / xm) * (C * xm ^ (-α)) * (1 / δ) :=
              mul_le_mul
                (mul_le_mul hud_xm
                  ((herr n (le_trans hm_N0 hn_m)).trans (mul_le_mul_of_nonneg_left hp_n hC.le))
                  (norm_nonneg _) (by positivity))
                (hg_step n (le_trans hm hn_m)).1 (norm_nonneg _) (by positivity)
          _ = (4 * a * C / δ) * Real.log xm * (xm ^ (-1 : ℝ) * xm ^ (-α)) := by
              rw [Real.rpow_neg_one]; ring
          _ = (4 * a * C / δ) * Real.log xm * xm ^ (-1 - α) := by
              rw [← Real.rpow_add hxm_pos, show -1 + -α = -1 - α by ring]
      have hlog_le : Real.log xm ≤ xm ^ (α - β) :=
        (div_le_one (Real.rpow_pos_of_pos hxm_pos _)).mp hlog_αβ_xm
      calc ‖∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E n * g n‖
          ≤ ∑ n ∈ Finset.Ico m K, ‖(u_d n : ℂ) * E n * g n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico m K, ((4 * a * C / δ) * Real.log xm * xm ^ (-1 - α)) := Finset.sum_le_sum hterm
        _ = (4 * a * C / δ) * Real.log xm * (xm ^ (1 : ℝ) * xm ^ (-1 - α)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, Real.rpow_one]; ring
        _ = (4 * a * C / δ) * Real.log xm * xm ^ (-α) := by
            rw [← Real.rpow_add hxm_pos, show (1 : ℝ) + (-1 - α) = -α by ring]
        _ ≤ (4 * a * C / δ) * xm ^ (α - β) * xm ^ (-α) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              (Real.rpow_nonneg hxm_pos.le _)
        _ = (4 * a * C / δ) * xm ^ (-β) := by
            rw [mul_assoc, ← Real.rpow_add hxm_pos, show α - β + -α = -β by ring]
    have hlin_re : |∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re)| ≤
        (4 * a * C / δ + 2 * C / δ + C * C_g) * xm ^ (-β) := by
      have hre_eq : (∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re)) =
          (∑ n ∈ Finset.Ico m K, ((u_d n : ℂ) - seqStepExtraction t k₀ F n)).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun n _ => by simp
      rw [hre_eq, Finset.sum_congr rfl hdecomp_F, Finset.sum_add_distrib]
      have hre_le := Complex.abs_re_le_norm
        ((∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n) +
          ∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E n * g n)
      have htri := norm_add_le
        (∑ n ∈ Finset.Ico m K, (E (n + 1) - E n) * g n)
        (∑ n ∈ Finset.Ico m K, (u_d n : ℂ) * E n * g n)
      linarith only [hre_le, htri, hmain_sum, hcross_sum,
        show (2 * C / δ + C * C_g) * xm ^ (-β) + (4 * a * C / δ) * xm ^ (-β) =
          (4 * a * C / δ + 2 * C / δ + C * C_g) * xm ^ (-β) by ring]
    have hr_diff_eq : r K - r m =
        (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)) +
          (∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re)) +
          ((∑ n ∈ Finset.Ico m K, (seqStepExtraction t k₀ F n).re) -
            Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
              smoothBornMass σ ((m + 2 : ℕ) : ℝ))) := by
      have hbm_m : 0 < bornMass σ m := by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      have hbm_K : 0 < bornMass σ K := by
        apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
      have hHm : 0 < smoothBornMass σ ((m + 2 : ℕ) : ℝ) := by
        have hlo := (hN_b m hm_Nb).1
        have hsc_pos : 0 < a * Real.log xm / xm ^ a :=
          div_pos (mul_pos ha0 (lt_of_lt_of_le zero_lt_one hlog_xm_ge1)) (Real.rpow_pos_of_pos hxm_pos a)
        exact lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos)
          ((div_le_iff₀ hsc_pos).mpr hlo)
      have hHK : 0 < smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) := by
        have hlo := (hN_b K (le_trans hm_Nb hmK)).1
        have hxK_eq : xseq K = ((2 * m + 4 : ℕ) : ℝ) := rfl
        have hxK_pos : 0 < xseq K := by rw [hxK_eq]; positivity
        have hlgK_pos : 0 < Real.log (xseq K) :=
          Real.log_pos (by rw [hxK_eq]; exact_mod_cast (by omega : 1 < 2 * m + 4))
        have hscK_pos : 0 < a * Real.log (xseq K) / (xseq K) ^ a :=
          div_pos (mul_pos ha0 hlgK_pos) (Real.rpow_pos_of_pos hxK_pos a)
        have hp := lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hscK_pos)
          ((div_le_iff₀ hscK_pos).mpr hlo)
        rwa [hxK_eq] at hp
      have hK4 : ((K + 2 : ℕ) : ℝ) = ((2 * m + 4 : ℕ) : ℝ) := rfl
      dsimp only [r]
      rw [hK4, Real.log_div hbm_K.ne' hHK.ne', Real.log_div hbm_m.ne' hHm.ne',
        Real.log_div hHK.ne' hHm.ne']
      have h1 : (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)) +
          (∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re)) +
          ∑ n ∈ Finset.Ico m K, (seqStepExtraction t k₀ F n).re =
          ∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hlg_b := hlog_born_tel
      rw [Real.log_div hbm_K.ne' hbm_m.ne'] at hlg_b
      linarith only [h1, hlg_b]
    have hoF := hoct_F m hm_MF
    rw [hr_diff_eq]
    have htri1 := abs_add_le
      ((∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n)) +
        ∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re))
      ((∑ n ∈ Finset.Ico m K, (seqStepExtraction t k₀ F n).re) -
        Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) / smoothBornMass σ ((m + 2 : ℕ) : ℝ)))
    have htri2 := abs_add_le
      (∑ n ∈ Finset.Ico m K, (-Real.log (1 - u_d n) - u_d n))
      (∑ n ∈ Finset.Ico m K, (u_d n - (seqStepExtraction t k₀ F n).re))
    dsimp only [C_oct, xm] at hquad_d hlin_re hoF ⊢
    linarith only [htri1, htri2, hquad_d, hlin_re, hoF,
      show 16 * a ^ 2 * (xseq m) ^ (-β) +
        (4 * a * C / δ + 2 * C / δ + C * C_g) * (xseq m) ^ (-β) + K_F * (xseq m) ^ (-β) =
        (16 * a ^ 2 + 4 * a * C / δ + 2 * C / δ + C * C_g + K_F) * (xseq m) ^ (-β) by ring]
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hquot := hM_asymp.div hH_asymp one_ne_zero
    rw [div_one] at hquot
    have hlog_lim := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hlog_lim
    refine hlog_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply, Pi.div_apply, r, xseq]
    have hxn_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hsc_ne : a * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ^ a ≠ 0 :=
      (div_pos (mul_pos ha0 (Real.log_pos hxn_gt1))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hxn_gt1) a)).ne'
    rw [mul_div_mul_right _ _ hsc_ne]
  let τ : ℕ → ℕ := fun k => 2 * k + 2
  have hτ_ge : ∀ (j k : ℕ), k + j ≤ τ^[j] k := by
    intro j; induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k; have h := ih k; rw [Function.iterate_succ_apply']
      change k + (j + 1) ≤ 2 * (τ^[j] k) + 2; omega
  have hτ_x : ∀ (j k : ℕ), xseq (τ^[j] k) = (2 : ℝ) ^ j * xseq k := by
    intro j; induction j with
    | zero => intro k; simp [xseq]
    | succ j ih =>
      intro k; rw [Function.iterate_succ_apply', pow_succ']
      have hk := ih k; dsimp only [xseq, τ] at hk ⊢; push_cast at hk ⊢; linarith only [hk]
  set q_r : ℝ := (2 : ℝ) ^ (-β)
  have hq_pos : 0 < q_r := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q_r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hβ0])
  have h1q_pos : 0 < 1 - q_r := by linarith only [hq_lt1]
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, q_r ^ j ≤ 1 / (1 - q_r) := by
    intro K
    have hid : (1 - q_r) * ∑ j ∈ Finset.range K, q_r ^ j = 1 - q_r ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    exact (le_div_iff₀' h1q_pos).mpr (by rw [hid]; linarith only [pow_nonneg hq_pos.le K])
  set C_r : ℝ := C_oct / (1 - q_r)
  have hC_r_pos : 0 < C_r := div_pos hC_oct_pos h1q_pos
  have hr_bound : ∀ m : ℕ, M₁ ≤ m → |r m| ≤ C_r * (xseq m) ^ (-β) := by
    intro m hm
    have hK_bound : ∀ K : ℕ, |r m - r (τ^[K] m)| ≤ C_r * (xseq m) ^ (-β) := by
      intro K
      have htel : r m - r (τ^[K] m) = ∑ j ∈ Finset.range K, (r (τ^[j] m) - r (τ (τ^[j] m))) := by
        induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, Function.iterate_succ_apply', ← ih]; ring
      rw [htel]
      have hterm : ∀ j ∈ Finset.range K,
          |r (τ^[j] m) - r (τ (τ^[j] m))| ≤ C_oct * (xseq m) ^ (-β) * q_r ^ j := by
        intro j _
        have hkj : M₁ ≤ τ^[j] m := le_trans hm (le_trans (Nat.le_add_right m j) (hτ_ge j m))
        have ho := hoct (τ^[j] m) hkj
        rw [abs_sub_comm] at ho
        have hx_pow : (xseq (τ^[j] m)) ^ (-β) = (xseq m) ^ (-β) * q_r ^ j := by
          rw [hτ_x j m, Real.mul_rpow (pow_nonneg zero_le_two j) (by dsimp only [xseq]; positivity),
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            mul_comm (j : ℝ) (-β), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          dsimp only [q_r]; ring
        rwa [hx_pow, ← mul_assoc] at ho
      calc |∑ j ∈ Finset.range K, (r (τ^[j] m) - r (τ (τ^[j] m)))|
          ≤ ∑ j ∈ Finset.range K, |r (τ^[j] m) - r (τ (τ^[j] m))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range K, (C_oct * (xseq m) ^ (-β) * q_r ^ j) := Finset.sum_le_sum hterm
        _ = C_oct * (xseq m) ^ (-β) * ∑ j ∈ Finset.range K, q_r ^ j := by rw [← Finset.mul_sum]
        _ ≤ C_oct * (xseq m) ^ (-β) * (1 / (1 - q_r)) :=
            mul_le_mul_of_nonneg_left (hgeom K)
              (mul_nonneg hC_oct_pos.le (Real.rpow_nonneg (by dsimp only [xseq]; positivity) _))
        _ = C_r * (xseq m) ^ (-β) := by dsimp only [C_r]; ring
    have hτ_top : Tendsto (fun K : ℕ => τ^[K] m) atTop atTop :=
      tendsto_atTop_mono (fun K => le_trans (Nat.le_add_left K m) (hτ_ge K m)) tendsto_id
    have hlim_K : Tendsto (fun K : ℕ => |r m - r (τ^[K] m)|) atTop (𝓝 |r m|) := by
      have hs := ((tendsto_const_nhds (x := r m)).sub (hr_lim.comp hτ_top)).abs
      rwa [sub_zero] at hs
    exact le_of_tendsto hlim_K (Eventually.of_forall hK_bound)
  have hev_M2 : ∀ᶠ m : ℕ in atTop, C_r * (xseq m) ^ (-β) ≤ 1 / 2 := by
    have h0 : Tendsto (fun m : ℕ => C_r * (xseq m) ^ (-β)) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop hβ0).comp hx_top).const_mul C_r
      rwa [mul_zero] at hm
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_atTop] at hev_M2
  obtain ⟨N_m2, hN_m2⟩ := hev_M2
  set M₂ : ℕ := max M₁ N_m2
  set C_HM : ℝ := 4 * C_r / a
  have hmass_diff : ∀ m : ℕ, M₂ ≤ m →
      |smoothBornMass σ ((m + 2 : ℕ) : ℝ) - bornMass σ m| ≤
        C_HM * ((m + 2 : ℕ) : ℝ) ^ (1 - 2 * σ - β) / Real.log ((m + 2 : ℕ) : ℝ) := by
    intro m hm
    have hm_M1 : M₁ ≤ m := le_trans (le_max_left M₁ N_m2) hm
    have hm_Nb : N_b ≤ m := le_trans (le_trans (le_max_right 4 N_b) (le_trans (le_max_left _ _) (le_max_left _ _))) hm_M1
    obtain ⟨hH_lo, hH_hi, _, _, _, _, _, _⟩ := hN_b m hm_Nb
    set xm : ℝ := xseq m
    have hxm_pos : 0 < xm := by dsimp only [xm, xseq]; positivity
    have hlog_pos : 0 < Real.log xm := Real.log_pos (by dsimp only [xm, xseq]; exact_mod_cast (by omega : 1 < m + 2))
    have hxa_pos : 0 < xm ^ a := Real.rpow_pos_of_pos hxm_pos a
    have hsc_pos : 0 < a * Real.log xm / xm ^ a := div_pos (mul_pos ha0 hlog_pos) hxa_pos
    have hH_pos : 0 < smoothBornMass σ xm :=
      lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hsc_pos) ((div_le_iff₀ hsc_pos).mpr hH_lo)
    have hH_upper : smoothBornMass σ xm ≤ 2 * xm ^ a / (a * Real.log xm) := by
      refine ((le_div_iff₀ hsc_pos).mpr hH_hi).trans (le_of_eq ?_)
      field_simp [ha0.ne', hlog_pos.ne', hxa_pos.ne']
    have hM_pos : 0 < bornMass σ m := by
      apply sum_pos' (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
      exact ⟨2, Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩, Real.rpow_pos_of_pos (by norm_num) _⟩
    have hrm_le : |r m| ≤ C_r * xm ^ (-β) := hr_bound m hm_M1
    have hrm_half : |r m| ≤ 1 / 2 := hrm_le.trans (hN_m2 m (le_trans (le_max_right M₁ N_m2) hm))
    have hexp_rm : Real.exp (r m) = bornMass σ m / smoothBornMass σ xm :=
      Real.exp_log (div_pos hM_pos hH_pos)
    have hdiff_eq : |smoothBornMass σ xm - bornMass σ m| =
        smoothBornMass σ xm * |Real.exp (r m) - 1| := by
      rw [hexp_rm, show smoothBornMass σ xm - bornMass σ m =
        -(smoothBornMass σ xm * (bornMass σ m / smoothBornMass σ xm - 1)) by
        field_simp [hH_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hH_pos]
    change |smoothBornMass σ xm - bornMass σ m| ≤ C_HM * xm ^ (1 - 2 * σ - β) / Real.log xm
    rw [hdiff_eq]
    calc smoothBornMass σ xm * |Real.exp (r m) - 1|
        ≤ (2 * xm ^ a / (a * Real.log xm)) * (2 * (C_r * xm ^ (-β))) :=
          mul_le_mul hH_upper
            ((abs_exp_sub_one_le_two_abs_local hrm_half).trans (mul_le_mul_of_nonneg_left hrm_le zero_le_two))
            (abs_nonneg _) (by positivity)
      _ = (4 * C_r / a) * (xm ^ a * xm ^ (-β)) / Real.log xm := by ring
      _ = C_HM * xm ^ (1 - 2 * σ - β) / Real.log xm := by
          rw [← Real.rpow_add hxm_pos, show a + -β = 1 - 2 * σ - β by linarith only [ha_def]]
  obtain ⟨m₀, C_fin, _, hth_upper⟩ :=
    theta_deficit_bound_of_smoothBornMass_diff hσ0 hσ1 hβ0 hβ_half (by dsimp only [C_HM]; positivity) hmass_diff
  by_contra hgt
  replace hgt : 1 - β < _root_.RHTower.zeroReSup := not_le.mp hgt
  set b : ℝ := ((1 - β) + _root_.RHTower.zeroReSup) / 2 with hb_def
  have hb_lt_sup : b < _root_.RHTower.zeroReSup := by linarith only [hb_def, hgt]
  have hb_gt_1β : 1 - β < b := by linarith only [hb_def, hgt]
  have hb_pos : 0 < b := by linarith only [hb_gt_1β, hβ_half]
  set η_gap : ℝ := b - (1 - β) with hη_gap
  have hη_pos : 0 < η_gap := by linarith only [hη_gap, hb_gt_1β]
  have hgrow : Tendsto (fun y : ℝ => (y - 1) ^ η_gap) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hlow := _root_.RHTower.frequently_chebyshevPsi_sub_lt_neg_rpow hb_lt_sup
  have hev_y := (eventually_ge_atTop (((m₀ + 6 : ℕ) : ℝ))).and
    (hgrow.eventually_gt_atTop (C_fin + 1))
  obtain ⟨y, hy_lt, hy_ge_m0, hy_gt_C⟩ := (hlow.and_eventually hev_y).exists
  have hy_ge6 : (6 : ℝ) ≤ y := le_trans (by exact_mod_cast (by omega : 6 ≤ m₀ + 6)) hy_ge_m0
  set M : ℕ := ⌊y⌋₊
  have hy_pos : 0 < y := by linarith only [hy_ge6]
  have hM_le_y : (M : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_M1 : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  have hM_ge : m₀ + 6 ≤ M := Nat.le_floor hy_ge_m0
  set N : ℕ := M - 2
  have hN_ge_m0 : m₀ ≤ N := by omega
  have hN2_eq : N + 2 = M := by omega
  set xN : ℝ := ((N + 2 : ℕ) : ℝ)
  have hxN_ge4 : (4 : ℝ) ≤ xN := by dsimp only [xN]; exact_mod_cast (by omega : 4 ≤ N + 2)
  have hxN_pos : 0 < xN := by linarith only [hxN_ge4]
  have htheta_fl : Chebyshev.theta y = Chebyshev.theta xN := by
    dsimp only [xN]; rw [hN2_eq, Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  have hth_le_psi : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hdiff_gt : y ^ b - 1 < xN - Chebyshev.theta xN := by
    rw [← htheta_fl]; dsimp only [xN]; rw [hN2_eq]
    linarith only [hy_lt, hth_le_psi, hy_lt_M1]
  have hxb_le_yb : xN ^ b ≤ y ^ b := by
    dsimp only [xN]; rw [hN2_eq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_y hb_pos.le
  have hxN_up : xN - Chebyshev.theta xN ≤ C_fin * xN ^ (1 - β) := hth_upper N hN_ge_m0
  have h1_le_pow : 1 ≤ xN ^ (1 - β) := Real.one_le_rpow (by linarith only [hxN_ge4]) h1_sub_β.le
  have hxb_lt : xN ^ b < (C_fin + 1) * xN ^ (1 - β) := by
    linarith only [hxb_le_yb, hdiff_gt, hxN_up, h1_le_pow]
  have hxb_split : xN ^ b = xN ^ η_gap * xN ^ (1 - β) := by
    rw [← Real.rpow_add hxN_pos]; congr 1; linarith only [hη_gap]
  rw [hxb_split] at hxb_lt
  have hpow_1β_pos : 0 < xN ^ (1 - β) := Real.rpow_pos_of_pos hxN_pos _
  have hxN_η_lt : xN ^ η_gap < C_fin + 1 := by nlinarith only [hxb_lt, hpow_1β_pos]
  have hy1_le_xN : y - 1 ≤ xN := by dsimp only [xN]; rw [hN2_eq]; linarith only [hy_lt_M1]
  have hy1_pow_le : (y - 1) ^ η_gap ≤ xN ^ η_gap :=
    Real.rpow_le_rpow (by linarith only [hy_ge6]) hy1_le_xN hη_pos.le
  linarith only [hy_gt_C, hy1_pow_le, hxN_η_lt]

/-- **Universal step-regular approximant rigidity (`0 < α < 1 / 2`):** if any step-regular sequence
`F : ℕ → ℂ` approximates `bornCoefficient σ t k₀` to order `O((n + 2)^{-α})` at a single fixed
`(σ, t, k₀)` (`0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`) and satisfies smooth PNT octave step fidelity at
every `β ∈ (0, α)`, then `_root_.RHTower.zeroReSup ≤ 1 - α`. -/
theorem zeroReSup_le_one_sub_of_stepRegular_approximant
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hα_half : α < 1 / 2)
    {F : ℕ → ℂ} {L C : ℝ} (hL : 0 < L) (hC : 0 < C) {N₁ N₀ : ℕ}
    (hstep_F : ∀ n : ℕ, N₁ ≤ n → ‖F (n + 1) - F n‖ ≤ L / ((n + 2 : ℕ) : ℝ))
    (happ : ∀ n : ℕ, N₀ ≤ n → ((n + 2 : ℕ) : ℝ) ^ α * ‖bornCoefficient σ t k₀ n - F n‖ ≤ C)
    (hoct_all : ∀ β : ℝ, 0 < β → β < α →
      ∃ (K_F : ℝ) (M_F : ℕ), 0 < K_F ∧
        ∀ m : ℕ, M_F ≤ m →
          |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
              Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
                smoothBornMass σ ((m + 2 : ℕ) : ℝ))| ≤
            K_F * ((m + 2 : ℕ) : ℝ) ^ (-β)) :
    _root_.RHTower.zeroReSup ≤ 1 - α := by
  by_contra hgt
  replace hgt : 1 - α < _root_.RHTower.zeroReSup := not_le.mp hgt
  set β : ℝ := max (α / 2) (1 - (1 - α + _root_.RHTower.zeroReSup) / 2)
  have hβ0 : 0 < β := lt_of_lt_of_le (half_pos hα0) (le_max_left _ _)
  have hβα : β < α := max_lt (by linarith only [hα0]) (by linarith only [hgt])
  obtain ⟨K_F, M_F, hKF, hoct_F⟩ := hoct_all β hβ0 hβα
  have hle := zeroReSup_le_one_sub_of_stepRegular_single_octave
    hσ0 hσ1 ht hk₀ hβ0 hβα hα_half hL hC hKF hstep_F happ hoct_F
  have hm : 1 - (1 - α + _root_.RHTower.zeroReSup) / 2 ≤ β := le_max_right _ _
  linarith only [hle, hm, hgt]

/-- **Zero-forced octave oscillation of every step-regular approximant:** if `riemannZeta ρ = 0`
with `0 < Re ρ < 1 / 2`, then for **every** `(σ, t, k₀)` (`0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`),
**every** `α ∈ (Re ρ, 1 / 2)`, **every** step-regular sequence `F : ℕ → ℂ` achieving
`(n + 2)^α · ‖bornCoefficient σ t k₀ n - F(n)‖ ≤ C`, **every** `β ∈ (Re ρ, α)`, and **every** `K_F > 0`,
there exists an unbounded sequence `φ → ∞` along which `F`'s nonlinear octave step sum deviates from
`log(smoothBornMass σ (2 φ_j + 4) / smoothBornMass σ (φ_j + 2))` by strictly more than
`K_F · (φ_j + 2)^{-β}`. -/
theorem zero_forces_stepRegular_octave_oscillation {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1 / 2) (hζ : riemannZeta ρ = 0)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {α β : ℝ} (hβ_lo : ρ.re < β) (hβα : β < α) (hα_half : α < 1 / 2)
    {F : ℕ → ℂ} {L C K_F : ℝ} (hL : 0 < L) (hC : 0 < C) (hKF : 0 < K_F)
    {N₁ N₀ : ℕ}
    (hstep_F : ∀ n : ℕ, N₁ ≤ n → ‖F (n + 1) - F n‖ ≤ L / ((n + 2 : ℕ) : ℝ))
    (happ : ∀ n : ℕ, N₀ ≤ n → ((n + 2 : ℕ) : ℝ) ^ α * ‖bornCoefficient σ t k₀ n - F n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ j : ℕ,
        K_F < ((φ j + 2 : ℕ) : ℝ) ^ β *
          |(∑ n ∈ Finset.Ico (φ j) (2 * φ j + 2), (seqStepExtraction t k₀ F n).re) -
              Real.log (smoothBornMass σ ((2 * φ j + 4 : ℕ) : ℝ) /
                smoothBornMass σ ((φ j + 2 : ℕ) : ℝ))| := by
  have h1_sub_le : 1 - ρ.re ≤ _root_.RHTower.zeroReSup := by
    set w : ℂ := 1 - ρ
    have hw_re : w.re = 1 - ρ.re := by simp [w]
    have hw0 : 0 < w.re := by linarith only [hw_re, hρ1]
    have hw1 : w.re < 1 := by linarith only [hw_re, hρ0]
    have hw_ne1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw1; exact lt_irrefl 1 hw1
    have hζ1 : riemannZeta w = 0 :=
      _root_.RHTower.riemannZeta_one_sub_eq_zero_of_mem_openStrip hζ hρ0 (by linarith only [hρ1])
    obtain ⟨q, hq⟩ := _root_.RHTower.exists_xiZeroCopy_of_xi_eq_zero
      ((_root_.RHTower.xi_eq_zero_iff hw0 hw_ne1).mpr hζ1)
    have hle := _root_.RHTower.re_le_zeroReSup q
    rwa [hq, hw_re] at hle
  have hfreq : ∃ᶠ m : ℕ in atTop,
      K_F < ((m + 2 : ℕ) : ℝ) ^ β *
        |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
            Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
              smoothBornMass σ ((m + 2 : ℕ) : ℝ))| := by
    by_contra hnot_freq
    rw [Filter.not_frequently, Filter.eventually_atTop] at hnot_freq
    obtain ⟨M_F, hM_F⟩ := hnot_freq
    have hoct_F : ∀ m : ℕ, M_F ≤ m →
        |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
            Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
              smoothBornMass σ ((m + 2 : ℕ) : ℝ))| ≤
          K_F * ((m + 2 : ℕ) : ℝ) ^ (-β) := by
      intro m hm
      have hle := not_lt.mp (hM_F m hm)
      set xm : ℝ := ((m + 2 : ℕ) : ℝ)
      have hxm_pos : 0 < xm := by dsimp only [xm]; positivity
      have hm_mul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hxm_pos.le (-β))
      have h1 : xm ^ (-β) * (xm ^ β *
          |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
              Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
                smoothBornMass σ ((m + 2 : ℕ) : ℝ))|) =
          |(∑ n ∈ Finset.Ico m (2 * m + 2), (seqStepExtraction t k₀ F n).re) -
              Real.log (smoothBornMass σ ((2 * m + 4 : ℕ) : ℝ) /
                smoothBornMass σ ((m + 2 : ℕ) : ℝ))| := by
        rw [← mul_assoc, ← Real.rpow_add hxm_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [h1, mul_comm (xm ^ (-β)) K_F] at hm_mul
      exact hm_mul
    have hsup_le := zeroReSup_le_one_sub_of_stepRegular_single_octave
      hσ0 hσ1 ht hk₀ (lt_trans hρ0 hβ_lo) hβα hα_half hL hC hKF hstep_F happ hoct_F
    linarith only [h1_sub_le, hsup_le, hβ_lo]
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  exact ⟨φ, hφ_mono.tendsto_atTop, hφ⟩

/-! ### Section 3: Quotient-Coupled Non-Vanishing, Bohr-Doublet Parseval Positivity, & Lorentzian Circle Radial Dichotomy -/

/-- Complex Lorentzian amplitude `a / (a + i ω)` governing the subcritical rotating-phasor limit
`bornCoefficient σ t k N ≈ bornLorentzianComplex (1 - 2σ) (k t) · (N + 2)^{-i k t}`. -/
def bornLorentzianComplex (a ω : ℝ) : ℂ :=
  (a : ℂ) / ((a : ℂ) + (ω : ℂ) * Complex.I)

/-- Quotient-coupled boundary multiplier `(1 - 2σ) (e^{i ω L} - a / (a + i ω))` multiplying
`thetaError(e^L)` in the numerator–denominator quotient residual `U(N) - B_∞ V(N)`. -/
def quotientBoundaryMultiplier (σ ω L : ℝ) : ℂ :=
  ((1 - 2 * σ : ℝ) : ℂ) *
    (Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I) - bornLorentzianComplex (1 - 2 * σ) ω)

/-- Two-frequency Bohr-doublet explicit-formula kernel `(a / (a + i ω)) / (ρ - (1 - a)) - e^{i ω L} / (ρ - (1 - a) + i ω)`
describing the exact coupling of a single zero `ρ` into the quotient residual at `L = log(N + 2)`. -/
def bohrDoubletFactor (a ω : ℝ) (ρ : ℂ) (L : ℝ) : ℂ :=
  bornLorentzianComplex a ω / (ρ - ((1 - a : ℝ) : ℂ)) -
    Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I) /
      (ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I)

private theorem ofReal_add_I_re (u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp

private theorem ofReal_add_I_im (u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * Complex.I).im = v := by simp

private theorem mul_ofReal_add_I_eq (u v a ω : ℝ)
    (hre : u * a - v * ω = a) (him : u * ω + v * a = 0) :
    ((u : ℂ) + (v : ℂ) * Complex.I) * ((a : ℂ) + (ω : ℂ) * Complex.I) = (a : ℂ) := by
  apply Complex.ext
  · simp [hre]
  · simp [him]

private theorem bornLorentzianComplex_rect {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    bornLorentzianComplex a ω =
      ((a ^ 2 / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) +
        ((-(a * ω) / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hden_ne : (a : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := fun h => by
    have hr := congrArg Complex.re h
    simp at hr
    linarith only [ha, hr]
  have hsq_pos : 0 < a ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ω)
  rw [bornLorentzianComplex, div_eq_iff hden_ne]
  exact (mul_ofReal_add_I_eq (a ^ 2 / (a ^ 2 + ω ^ 2)) (-(a * ω) / (a ^ 2 + ω ^ 2)) a ω
    (by field_simp [hsq_pos.ne']; ring) (by field_simp [hsq_pos.ne']; ring)).symm

/-- **Lorentzian circle identity (`Re B_∞ = ‖B_∞‖²`, `Im B_∞ ≠ 0`):** for every `a > 0` and `ω : ℝ`,
`bornLorentzianComplex a ω` lies on the circle `{z ∈ ℂ | z.re = ‖z‖²}` tangent to the imaginary axis
at `0` and passing through `1`, with `‖B_∞‖ = a / √(a² + ω²)` and `Im B_∞ = -a ω / (a² + ω²)`. -/
theorem lorentzian_circle_re_eq_norm_sq {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (bornLorentzianComplex a ω).re = a ^ 2 / (a ^ 2 + ω ^ 2) ∧
      (bornLorentzianComplex a ω).im = -(a * ω) / (a ^ 2 + ω ^ 2) ∧
      ‖bornLorentzianComplex a ω‖ = a / Real.sqrt (a ^ 2 + ω ^ 2) ∧
      (bornLorentzianComplex a ω).re = ‖bornLorentzianComplex a ω‖ ^ 2 := by
  have hsq_pos : 0 < a ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ω)
  have hrect := bornLorentzianComplex_rect ha ω
  have hre : (bornLorentzianComplex a ω).re = a ^ 2 / (a ^ 2 + ω ^ 2) := by
    rw [hrect, ofReal_add_I_re]
  have him : (bornLorentzianComplex a ω).im = -(a * ω) / (a ^ 2 + ω ^ 2) := by
    rw [hrect, ofReal_add_I_im]
  have hnorm_den : ‖(a : ℂ) + (ω : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + ω ^ 2) := by
    have hsq_n : ‖(a : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + ω ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [← hsq_n, Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖bornLorentzianComplex a ω‖ = a / Real.sqrt (a ^ 2 + ω ^ 2) := by
    rw [bornLorentzianComplex, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, hnorm_den]
  have hsq : ‖bornLorentzianComplex a ω‖ ^ 2 = a ^ 2 / (a ^ 2 + ω ^ 2) := by
    rw [hnorm, div_pow, Real.sq_sqrt hsq_pos.le]
  exact ⟨hre, him, hnorm, hre.trans hsq.symm⟩

/-- **Quotient-coupled boundary multiplier non-vanishing bounds:** for every `0 < σ < 1 / 2`,
`ω ≠ 0`, and `L ∈ ℝ`, `‖quotientBoundaryMultiplier σ ω L‖` is bounded strictly away from zero and
infinity across all logarithmic cutoffs `L`:
`0 < (1 - 2σ)(1 - (1 - 2σ)/√((1 - 2σ)² + ω²)) ≤ ‖quotientBoundaryMultiplier σ ω L‖ ≤ (1 - 2σ)(1 + (1 - 2σ)/√((1 - 2σ)² + ω²))`. -/
theorem quotientBoundaryMultiplier_norm_bounds {σ : ℝ} (_hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {ω : ℝ} (hω : ω ≠ 0) (L : ℝ) :
    let a : ℝ := 1 - 2 * σ
    let L_inf : ℝ := a / Real.sqrt (a ^ 2 + ω ^ 2)
    0 < a * (1 - L_inf) ∧
      a * (1 - L_inf) ≤ ‖quotientBoundaryMultiplier σ ω L‖ ∧
      ‖quotientBoundaryMultiplier σ ω L‖ ≤ a * (1 + L_inf) := by
  intro a L_inf
  have ha : 0 < a := by dsimp only [a]; linarith only [hσ1]
  have hsqrt_gt : a < Real.sqrt (a ^ 2 + ω ^ 2) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right (a ^ 2) (sq_pos_of_ne_zero hω))
    rwa [Real.sqrt_sq ha.le] at h1
  have hL_lt1 : L_inf < 1 := (div_lt_one (lt_trans ha hsqrt_gt)).mpr hsqrt_gt
  have hpos : 0 < a * (1 - L_inf) := mul_pos ha (by linarith only [hL_lt1])
  have hexp_n : ‖Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (ω * L)
  have hB_n : ‖bornLorentzianComplex a ω‖ = L_inf := (lorentzian_circle_re_eq_norm_sq ha ω).2.2.1
  rw [quotientBoundaryMultiplier, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  change _ ∧ a * (1 - L_inf) ≤ a * ‖Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I) - bornLorentzianComplex a ω‖ ∧
    a * ‖Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I) - bornLorentzianComplex a ω‖ ≤ a * (1 + L_inf)
  have hlo := norm_sub_norm_le (Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)) (bornLorentzianComplex a ω)
  have hhi := norm_sub_le (Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)) (bornLorentzianComplex a ω)
  rw [hexp_n, hB_n] at hlo hhi
  exact ⟨hpos, mul_le_mul_of_nonneg_left hlo ha.le, mul_le_mul_of_nonneg_left hhi ha.le⟩

/-- **Exact Bohr-doublet Parseval mean-square identity:** for `a > 0`, `ω ≠ 0`, `L₀ ∈ ℝ`, and any
`ρ ∈ ℂ` (`ρ ≠ 1 - a`, `ρ ≠ 1 - a - i ω`), averaging `‖bohrDoubletFactor a ω ρ L‖²` over one phase
period `[L₀, L₀ + 2π / |ω|]` annihilates the cross term and equals the strictly positive sum of
the two separate channel energies:
`(|ω| / (2π)) ∫_{L₀}^{L₀ + 2π / |ω|} ‖bohrDoubletFactor a ω ρ L‖² dL = a² / ((a² + ω²) ‖ρ - (1 - a)‖²) + 1 / ‖ρ - (1 - a) + i ω‖² > 0`. -/
theorem bohrDoubletFactor_period_mean_square {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0)
    {ρ : ℂ} (hρ₁ : ρ ≠ ((1 - a : ℝ) : ℂ)) (hρ₂ : ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I ≠ 0)
    (L₀ : ℝ) :
    let P : ℝ := 2 * Real.pi / |ω|
    let E_tot : ℝ :=
      a ^ 2 / ((a ^ 2 + ω ^ 2) * ‖ρ - ((1 - a : ℝ) : ℂ)‖ ^ 2) +
        1 / ‖ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2
    0 < E_tot ∧
      (|ω| / (2 * Real.pi)) * (∫ L in L₀..(L₀ + P), ‖bohrDoubletFactor a ω ρ L‖ ^ 2) = E_tot := by
  intro P E_tot
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hP_pos : 0 < P := div_pos hpi_pos habs_pos
  have hsq_pos : 0 < a ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ω)
  have hd1_pos : 0 < ‖ρ - ((1 - a : ℝ) : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ₁))
  have hd2_pos : 0 < ‖ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ₂)
  have hE_pos : 0 < E_tot := by dsimp only [E_tot]; positivity
  refine ⟨hE_pos, ?_⟩
  set z₁ : ℂ := bornLorentzianComplex a ω / (ρ - ((1 - a : ℝ) : ℂ))
  set z₂ : ℂ := 1 / (ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I)
  have hz1_sq : ‖z₁‖ ^ 2 = a ^ 2 / ((a ^ 2 + ω ^ 2) * ‖ρ - ((1 - a : ℝ) : ℂ)‖ ^ 2) := by
    dsimp only [z₁]
    rw [norm_div, div_pow, ← (lorentzian_circle_re_eq_norm_sq ha ω).2.2.2,
      (lorentzian_circle_re_eq_norm_sq ha ω).1, div_div]
  have hz2_sq : ‖z₂‖ ^ 2 = 1 / ‖ρ - ((1 - a : ℝ) : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2 := by
    dsimp only [z₂]; rw [norm_div, norm_one, div_pow, one_pow]
  have hnorm_sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  set c_cos : ℝ := -2 * (z₁.re * z₂.re + z₁.im * z₂.im)
  set c_sin : ℝ := -2 * (z₁.im * z₂.re - z₁.re * z₂.im)
  have hexpand : ∀ L : ℝ,
      ‖bohrDoubletFactor a ω ρ L‖ ^ 2 =
        E_tot + c_cos * Real.cos (ω * L) + c_sin * Real.sin (ω * L) := by
    intro L
    have hfac : bohrDoubletFactor a ω ρ L =
        z₁ - z₂ * Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I) := by
      dsimp only [bohrDoubletFactor, z₁, z₂]; ring
    rw [hfac, hnorm_sq]
    have hexp_re : (Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)).re = Real.cos (ω * L) :=
      Complex.exp_ofReal_mul_I_re (ω * L)
    have hexp_im : (Complex.exp (((ω * L : ℝ) : ℂ) * Complex.I)).im = Real.sin (ω * L) :=
      Complex.exp_ofReal_mul_I_im (ω * L)
    have hcs : Real.cos (ω * L) ^ 2 + Real.sin (ω * L) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ω * L)
    have hE_eq : E_tot = (z₁.re ^ 2 + z₁.im ^ 2) + (z₂.re ^ 2 + z₂.im ^ 2) := by
      dsimp only [E_tot]; rw [← hz1_sq, ← hz2_sq, hnorm_sq z₁, hnorm_sq z₂]
    rw [hE_eq]
    dsimp only [c_cos, c_sin]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, hexp_re, hexp_im]
    linear_combination (z₂.re ^ 2 + z₂.im ^ 2) * hcs
  have hcos_int : ∫ L in L₀..(L₀ + P), Real.cos (ω * L) = 0 := by
    have hint : IntervalIntegrable (fun L : ℝ => Real.cos (ω * L)) volume L₀ (L₀ + P) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hd : ∀ L ∈ Set.uIcc L₀ (L₀ + P),
        HasDerivAt (fun x : ℝ => Real.sin (ω * x) / ω) (Real.cos (ω * L)) L := fun L _ =>
      ((((hasDerivAt_id L).const_mul ω).sin).div_const ω).congr_deriv
        (by dsimp only [id]; rw [mul_one, mul_div_cancel_right₀ _ hω])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · have hp : ω * (L₀ + P) = ω * L₀ - 2 * Real.pi := by
        dsimp only [P]; rw [abs_of_neg hlt]; field_simp [hω]; ring
      rw [hp, Real.sin_sub_two_pi, sub_self]
    · have hp : ω * (L₀ + P) = ω * L₀ + 2 * Real.pi := by
        dsimp only [P]; rw [abs_of_pos hgt]; field_simp [hω]
      rw [hp, Real.sin_add_two_pi, sub_self]
  have hsin_int : ∫ L in L₀..(L₀ + P), Real.sin (ω * L) = 0 := by
    have hint : IntervalIntegrable (fun L : ℝ => Real.sin (ω * L)) volume L₀ (L₀ + P) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hd : ∀ L ∈ Set.uIcc L₀ (L₀ + P),
        HasDerivAt (fun x : ℝ => -Real.cos (ω * x) / ω) (Real.sin (ω * L)) L := fun L _ =>
      (((((hasDerivAt_id L).const_mul ω).cos).neg).div_const ω).congr_deriv
        (by dsimp only [id]; field_simp [hω])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · have hp : ω * (L₀ + P) = ω * L₀ - 2 * Real.pi := by
        dsimp only [P]; rw [abs_of_neg hlt]; field_simp [hω]; ring
      rw [hp, Real.cos_sub_two_pi, sub_self]
    · have hp : ω * (L₀ + P) = ω * L₀ + 2 * Real.pi := by
        dsimp only [P]; rw [abs_of_pos hgt]; field_simp [hω]
      rw [hp, Real.cos_add_two_pi, sub_self]
  have hI1 : IntervalIntegrable (fun _ : ℝ => E_tot) volume L₀ (L₀ + P) := intervalIntegrable_const
  have hI2 : IntervalIntegrable (fun L : ℝ => c_cos * Real.cos (ω * L)) volume L₀ (L₀ + P) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul c_cos).intervalIntegrable _ _
  have hI3 : IntervalIntegrable (fun L : ℝ => c_sin * Real.sin (ω * L)) volume L₀ (L₀ + P) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul c_sin).intervalIntegrable _ _
  have hint_eq : (∫ L in L₀..(L₀ + P), ‖bohrDoubletFactor a ω ρ L‖ ^ 2) = P * E_tot := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcos_int, hsin_int]
    simp only [smul_eq_mul, mul_zero, add_zero, add_sub_cancel_left]
  rw [hint_eq]
  dsimp only [P]
  field_simp [habs_pos.ne', Real.pi_ne_zero]

/-- **Complex periodic-ladder trivial-kernel law:** on an `ω`-periodic vertical progression
`ρ_m = ρ₀ + i m ω`, the complex harmonic coefficient `bornLorentzianComplex a ω * μ₁ - μ₀`
(`a > 0`, `ω ≠ 0`) vanishes for real multiplicities `(μ₁, μ₀) ∈ ℝ²` **if and only if**
`μ₁ = 0 ∧ μ₀ = 0`, because `Im(bornLorentzianComplex a ω) = -a ω / (a² + ω²) ≠ 0`. -/
theorem complex_ladder_harmonic_eq_zero_iff {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0)
    (μ₁ μ₀ : ℝ) :
    bornLorentzianComplex a ω * (μ₁ : ℂ) - (μ₀ : ℂ) = 0 ↔ μ₁ = 0 ∧ μ₀ = 0 := by
  constructor
  · intro h
    have hsq_pos : 0 < a ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ω)
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, sub_zero, Complex.zero_im] at him
    rw [(lorentzian_circle_re_eq_norm_sq ha ω).2.1] at him
    have him_coeff_ne : -(a * ω) / (a ^ 2 + ω ^ 2) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha.ne' hω)) hsq_pos.ne'
    have hμ1 : μ₁ = 0 := (mul_eq_zero.mp him).resolve_left him_coeff_ne
    rw [hμ1, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero] at h
    exact ⟨hμ1, h⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- **Lorentzian circle radial recurrence classification:** because `bornLorentzianComplex a ω`
(`a > 0`, `ω ≠ 0`) satisfies `Re(B_∞) = ‖B_∞‖²` and `Im(B_∞) ≠ 0`, a real sequence `μ : ℤ → ℝ`
satisfies the radial modulus-annihilation recurrence
`∀ m : ℤ, conj(B_∞) μ(m - 1) + B_∞ μ(m + 1) - 2 ‖B_∞‖² μ(m) = 0`
**if and only if** `μ` is constant (`∀ m : ℤ, μ m = μ 0`). -/
theorem lorentzian_radial_recurrence_iff_const {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0)
    (μ : ℤ → ℝ) :
    (∀ m : ℤ,
      (starRingEnd ℂ) (bornLorentzianComplex a ω) * (μ (m - 1) : ℂ) +
        bornLorentzianComplex a ω * (μ (m + 1) : ℂ) -
        ((2 * ‖bornLorentzianComplex a ω‖ ^ 2 : ℝ) : ℂ) * (μ m : ℂ) = 0) ↔
      ∀ m : ℤ, μ m = μ 0 := by
  obtain ⟨hre_val, him_val, _, hre_eq_sq⟩ := lorentzian_circle_re_eq_norm_sq ha ω
  have hsq_pos : 0 < a ^ 2 + ω ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg ω)
  have hre_pos : 0 < (bornLorentzianComplex a ω).re := by
    rw [hre_val]; exact div_pos (sq_pos_of_pos ha) hsq_pos
  have him_ne : (bornLorentzianComplex a ω).im ≠ 0 := by
    rw [him_val]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha.ne' hω)) hsq_pos.ne'
  constructor
  · intro hrec
    have hstep : ∀ k : ℤ, μ (k + 1) = μ k := by
      intro k
      have hm := hrec (k + 1)
      rw [show (k + 1 : ℤ) - 1 = k by ring] at hm
      have him_eq := congrArg Complex.im hm
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul, sub_zero,
        Complex.zero_im] at him_eq
      have him_fac : (bornLorentzianComplex a ω).im * (μ (k + 1 + 1) - μ k) = 0 := by
        linarith only [him_eq]
      have heven : μ (k + 1 + 1) = μ k := sub_eq_zero.mp ((mul_eq_zero.mp him_fac).resolve_left him_ne)
      have hre_eq := congrArg Complex.re hm
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre_eq
      rw [← hre_eq_sq] at hre_eq
      have hre_fac : (bornLorentzianComplex a ω).re * (μ k + μ (k + 1 + 1) - 2 * μ (k + 1)) = 0 := by
        linarith only [hre_eq]
      have hmid := (mul_eq_zero.mp hre_fac).resolve_left hre_pos.ne'
      linarith only [heven, hmid]
    have hnat : ∀ n : ℕ, μ (n : ℤ) = μ 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Nat.cast_succ, hstep (n : ℤ), ih]
    have hneg : ∀ n : ℕ, μ (-(n : ℤ)) = μ 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have hs := hstep (-((n + 1 : ℕ) : ℤ))
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at hs
        exact hs.symm.trans ih
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n
    · exact hneg n
  · intro hconst m
    rw [hconst (m - 1), hconst (m + 1), hconst m, ← hre_eq_sq]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, zero_mul, sub_zero,
        Complex.zero_im]
      ring

/-- **Exclusion of nontrivial radial Lorentzian kernels on strip progressions for `riemannZeta`:**
unlike finite-field curve zeta functions (whose constant-multiplicity periodic zero ladders lie in
the radial kernel by `lorentzian_radial_recurrence_iff_const`), any real sequence `μ : ℤ → ℝ`
supported on `{m ∈ ℤ | riemannZeta (ρ₀ + i m ω) = 0}` (`0 < Re ρ₀ < 1`, `ω ≠ 0`) that satisfies the
radial Lorentzian recurrence vanishes identically (`∀ m : ℤ, μ m = 0`). -/
theorem riemannZeta_radial_annihilation_progression_eq_zero
    {ρ₀ : ℂ} (h0 : 0 < ρ₀.re) (h1 : ρ₀.re < 1)
    {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : ω ≠ 0) {μ : ℤ → ℝ}
    (hsupp : ∀ m : ℤ, riemannZeta (ρ₀ + (((m : ℝ) * ω : ℝ) : ℂ) * Complex.I) ≠ 0 → μ m = 0)
    (hrec : ∀ m : ℤ,
      (starRingEnd ℂ) (bornLorentzianComplex a ω) * (μ (m - 1) : ℂ) +
        bornLorentzianComplex a ω * (μ (m + 1) : ℂ) -
        ((2 * ‖bornLorentzianComplex a ω‖ ^ 2 : ℝ) : ℂ) * (μ m : ℂ) = 0) :
    ∀ m : ℤ, μ m = 0 := by
  have hconst := (lorentzian_radial_recurrence_iff_const ha hω μ).mp hrec
  obtain ⟨n, -, hn_ne⟩ :=
    GaloisForLFunctions.InfiniteRankPurityTheory.exists_riemannZeta_ne_zero_progression
      h0 h1 (abs_pos.mpr hω) 0
  have hex_m : ∃ m : ℤ, riemannZeta (ρ₀ + (((m : ℝ) * ω : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    rcases lt_or_gt_of_ne hω with hlt | hgt
    · refine ⟨-n, ?_⟩
      have heq : ((-n : ℤ) : ℝ) * ω = (n : ℝ) * |ω| := by
        rw [abs_of_neg hlt, Int.cast_neg]; ring
      rwa [heq]
    · refine ⟨n, ?_⟩
      have heq : (n : ℝ) * ω = (n : ℝ) * |ω| := by rw [abs_of_pos hgt]
      rwa [heq]
  obtain ⟨m₀, hm₀⟩ := hex_m
  have hμ0 : μ 0 = 0 := (hconst m₀).symm.trans (hsupp m₀ hm₀)
  exact fun m => (hconst m).trans hμ0

/-! ### Section 4: Exact `IsRuler` / `IsLever` Integration, Stage-2 Newman-Constant Sharpening (`Λ ≤ 3598440169 / 51200000000`), and `IsEulerWorld` Obstruction -/

/-- Width reading `BornModeWidthReading σ t k₀ β` at a single point `(σ, t)` and nonzero mode `k₀`:
asserts that `bornCoefficient - renormSmoothBornCoefficient` admits uniform power decay across all
`0 < α < 1 / 2 - β`. -/
def BornModeWidthReading (σ t : ℝ) (k₀ : ℤ) (β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 - β →
    ∃ (c₁ : ℂ) (c₀ C : ℝ), 0 < C ∧
      ∀ N : ℕ,
        ((N + 2 : ℕ) : ℝ) ^ α *
          ‖bornCoefficient σ t k₀ N - renormSmoothBornCoefficient c₁ c₀ σ t k₀ N‖ ≤ C

/-- **At width `β = 0`, `BornModeWidthReading σ t k₀ 0` at ONE single `(σ, t, k₀)` (`0 < σ < 1 / 2`,
`t ≠ 0`, `k₀ ≠ 0`) is unconditionally equivalent to `RiemannHypothesis`.** -/
theorem bornModeWidthReading_zero_iff_riemannHypothesis
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BornModeWidthReading σ t k₀ 0 ↔ RiemannHypothesis := by
  obtain ⟨hiff_sup, hiff_zf⟩ :=
    renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane
      hσ0 hσ1 ht hk₀ (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have hbm : BornModeWidthReading σ t k₀ 0 ↔
      ∀ z : ℂ, 1 / 2 < z.re → riemannZeta z ≠ 0 := by
    unfold BornModeWidthReading
    simp only [sub_zero]
    exact hiff_sup.trans (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hiff_zf)
  rw [hbm, _root_.RHTower.riemannHypothesis_iff_riemannZeta_ne_zero_of_mem_upper_strip]
  exact ⟨fun h z hz_half _ => h z hz_half, fun h z hz_half => by
    by_cases hz1 : 1 ≤ z.re
    · exact riemannZeta_ne_zero_of_one_le_re hz1
    · exact h z hz_half (not_le.mp hz1)⟩

/-- **`BornModeWidthReading σ t k₀` is an exact `IsRuler` for `zetaZeroWidth` on `[0, 1 / 2)`:**
for every `0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`, and `β ∈ [0, 1 / 2)`,
`zetaZeroWidth ≤ β ↔ BornModeWidthReading σ t k₀ β`. -/
theorem isRuler_bornModeWidthReading
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsRuler
      GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth
      (Ico 0 (1 / 2)) (BornModeWidthReading σ t k₀) := by
  intro β hβ
  have hβ0 : 0 ≤ β := hβ.1
  have hβ_half : β < 1 / 2 := hβ.2
  have hα0_pos : 0 < 1 / 2 - β := by linarith only [hβ_half]
  have hα0_le : 1 / 2 - β ≤ 1 / 2 := by linarith only [hβ0]
  have hc_ge : 1 / 2 ≤ 1 / 2 + β := by linarith only [hβ0]
  rw [GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le hβ0,
    ← GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le hc_ge,
    show (1 / 2 : ℝ) + β = 1 - (1 / 2 - β) by ring]
  exact (renormSmoothBornCoefficient_power_bound_iff_zeroFree_halfPlane
    hσ0 hσ1 ht hk₀ hα0_pos hα0_le).1.symm

/-- **Point-and-mode invariance (`IsRuler.congr`):** any two points `(σ₁, t₁, k₁)` and
`(σ₂, t₂, k₂)` (including low-height points `|k₁ t₁| ≤ 184` and arbitrarily high-ordinate points)
have identical width readings across `[0, 1 / 2)`. -/
theorem bornModeWidthReading_congr
    {σ₁ σ₂ : ℝ} (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ < 1 / 2) (hσ₂0 : 0 < σ₂) (hσ₂1 : σ₂ < 1 / 2)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    {β : ℝ} (hβ : β ∈ Ico (0 : ℝ) (1 / 2)) :
    BornModeWidthReading σ₁ t₁ k₁ β ↔ BornModeWidthReading σ₂ t₂ k₂ β :=
  (isRuler_bornModeWidthReading hσ₁0 hσ₁1 ht₁ hk₁).congr
    (isRuler_bornModeWidthReading hσ₂0 hσ₂1 ht₂ hk₂) hβ

/-- **Measuring is not moving (`IsRuler.forall_reading_iff`):** a self-map `T` of `[0, 1 / 2)`
improves every reading of `BornModeWidthReading σ t k₀` if and only if it improves every bound of
`zetaZeroWidth` on `[0, 1 / 2)`. -/
theorem bornMode_lever_iff_zetaZeroWidth_lever
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0)
    {T : ℝ → ℝ} (hT : ∀ b ∈ Ico (0 : ℝ) (1 / 2), T b ∈ Ico (0 : ℝ) (1 / 2)) :
    (∀ b ∈ Ico (0 : ℝ) (1 / 2),
      BornModeWidthReading σ t k₀ b → BornModeWidthReading σ t k₀ (T b)) ↔
      ∀ b ∈ Ico (0 : ℝ) (1 / 2),
        GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ b →
          GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ T b :=
  (isRuler_bornModeWidthReading hσ0 hσ1 ht hk₀).forall_reading_iff hT

/-- **Unconditional Stage-2 zero-width bound (`zetaZeroWidth ≤ 59987 / 160000 < 3 / 8`):**
strictly sharpens `zetaZeroWidth_le_three_eighths` (`3 / 8 = 60000 / 160000`). -/
theorem zetaZeroWidth_le_stage2_vertex :
    GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ≤ 59987 / 160000 := by
  have h1 : _root_.RHTower.zetaZeroAbscissa ≤ 139987 / 160000 :=
    (GaloisForLFunctions.SquareRootThreshold.zeroReSup_le_iff_zetaZeroAbscissa_le
      (by norm_num : (1 / 2 : ℝ) ≤ 139987 / 160000)).mp zeroReSup_le_stage2_vertex
  refine (GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_le_iff_zetaZeroAbscissa_le
    (by norm_num : (0 : ℝ) ≤ 59987 / 160000)).mpr ?_
  linarith only [h1]

/-- **Unconditional Stage-2 sharpening of the de Bruijn–Newman constant:**
`Λ ≤ 3598440169 / 51200000000` (`< 9 / 128 = 3600000000 / 51200000000`). -/
theorem newmanConstant_le_stage2_vertex :
    _root_.RHTower.DeBruijn.newmanConstant ≤ 3598440169 / 51200000000 ∧
      (3598440169 / 51200000000 : ℝ) < 9 / 128 := by
  have hsq : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ^ 2 ≤ (59987 / 160000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      zetaZeroWidth_le_stage2_vertex 2
  have h := GaloisForLFunctions.SquareRootThreshold.newmanConstant_le_half_sq_zetaZeroWidth
  exact ⟨by linarith only [h, hsq], by norm_num⟩

/-- **Unconditional Stage-2 sharpening of the slice heat threshold:**
`wdHeatThreshold ≤ 3598440169 / 76800000000` (`< 3 / 64 = 3600000000 / 76800000000`). -/
theorem wdHeatThreshold_le_stage2_vertex :
    _root_.RHTower.DeBruijn.wdHeatThreshold ≤ 3598440169 / 76800000000 ∧
      (3598440169 / 76800000000 : ℝ) < 3 / 64 := by
  have hsq : GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth ^ 2 ≤ (59987 / 160000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ GaloisForLFunctions.SquareRootThreshold.zetaZeroWidth_nonneg
      zetaZeroWidth_le_stage2_vertex 2
  have h := _root_.RHTower.DeBruijn.wdHeatThreshold_le_third_sq_zetaZeroWidth
  exact ⟨by linarith only [h, hsq], by norm_num⟩

/-- **Unconditional Stage-2 seed on `BornModeWidthReading`:** `BornModeWidthReading σ t k₀ (59987 / 160000)`
holds unconditionally at every `(σ, t, k₀)` (`0 < σ < 1 / 2`, `t ≠ 0`, `k₀ ≠ 0`), corresponding to
`1 / 2 - 59987 / 160000 = 20013 / 160000`. -/
theorem bornModeWidthReading_stage2_seed
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    {t : ℝ} (ht : t ≠ 0) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) :
    BornModeWidthReading σ t k₀ (59987 / 160000) :=
  (isRuler_bornModeWidthReading hσ0 hσ1 ht hk₀ (59987 / 160000) ⟨by norm_num, by norm_num⟩).mp
    zetaZeroWidth_le_stage2_vertex

/-- **`IsEulerWorld` barrier across every target decay exponent `α_⋆ ∈ (1 / 3, 1 / 2)`:**
for every `α_⋆ ∈ (1 / 3, 1 / 2)` and every abscissa map `T : ℝ → ℝ` that bites at `1 - α_⋆`
(`T(1 - α_⋆) < 1 - α_⋆`, i.e. improves the decay threshold `α_⋆` to `1 - T(1 - α_⋆) > α_⋆`), there
exists an integer-norm Euler world `Z` (`IsEulerWorld Z`: natural norms `q_k ≥ 2`, linear semigroup
counting, continuation to `{Re s > 1 / 3, s ≠ 1}`, and no critical-line zeros) with
`1 - zeroAbscissa Z = α_⋆` for which `T` fails to be a lever. Any proof pushing the single-mode
decay exponent across `(1 / 3, 1 / 2)` must use the functional equation. -/
theorem exists_eulerWorld_violates_decay_lever_above_one_third
    {α_star : ℝ} (hα_lo : 1 / 3 < α_star) (hα_hi : α_star < 1 / 2)
    {T : ℝ → ℝ} (hT : T (1 - α_star) < 1 - α_star) :
    ∃ Z : Zeta23.ZeroConfig,
      GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsEulerWorld Z ∧
        1 - GaloisForLFunctions.ZeroConfigurationGeometry.ConfigAbscissa.zeroAbscissa Z = α_star ∧
        ¬ GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.IsLever
          (GaloisForLFunctions.ZeroConfigurationGeometry.ConfigAbscissa.zeroAbscissa Z) T := by
  have hb : 1 - α_star ∈ Ioo (1 / 2 : ℝ) (2 / 3) := ⟨by linarith only [hα_hi], by linarith only [hα_lo]⟩
  obtain ⟨Z, hZ, hΘ⟩ :=
    GaloisForLFunctions.ExponentDynamicsOfTheCriticalStrip.exists_eulerWorld_zeroAbscissa_eq hb
  refine ⟨Z, hZ, by linarith only [hΘ], fun hlev => ?_⟩
  have hle := hlev.le_apply_self
  rw [hΘ] at hle
  linarith only [hle, hT]

#print axioms bornStepExtraction_cross_mode_eq
#print axioms integerNormBornMass_pos
#print axioms integerNormBornStep_eq
#print axioms generalSmoothBornCoefficient_sub_renorm_power_tendsto_zero
#print axioms generalSmoothBornCoefficient_power_bound_iff_zeroFree
#print axioms zeroReSup_le_one_sub_of_stepRegular_single_octave
#print axioms zeroReSup_le_one_sub_of_stepRegular_approximant
#print axioms zero_forces_stepRegular_octave_oscillation
#print axioms lorentzian_circle_re_eq_norm_sq
#print axioms quotientBoundaryMultiplier_norm_bounds
#print axioms bohrDoubletFactor_period_mean_square
#print axioms complex_ladder_harmonic_eq_zero_iff
#print axioms lorentzian_radial_recurrence_iff_const
#print axioms riemannZeta_radial_annihilation_progression_eq_zero
#print axioms bornModeWidthReading_zero_iff_riemannHypothesis
#print axioms isRuler_bornModeWidthReading
#print axioms bornModeWidthReading_congr
#print axioms bornMode_lever_iff_zetaZeroWidth_lever
#print axioms zetaZeroWidth_le_stage2_vertex
#print axioms newmanConstant_le_stage2_vertex
#print axioms wdHeatThreshold_le_stage2_vertex
#print axioms bornModeWidthReading_stage2_seed
#print axioms exists_eulerWorld_violates_decay_lever_above_one_third

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CriticalBorn
