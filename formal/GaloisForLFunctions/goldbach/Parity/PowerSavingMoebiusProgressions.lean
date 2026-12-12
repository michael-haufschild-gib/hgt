import GaloisForLFunctions.MetaplecticMobiusDescent.Detector.Stage2HighTransportAndZeroFree
import GaloisForLFunctions.goldbach.Parity.PowerSavingMoebiusEngine

/-!
# Unconditional power-saving Möbius twists, coprime progressions, and maximal Bombieri–Vinogradov

Discharging the zero-free hypotheses of `PowerSavingMoebiusEngine` against the unconditional
Stage-2 zero-free half-plane `Re s > 139987 / 160000` (`Stage2HighTransportAndZeroFree`) for both
`riemannZeta` and all nonprincipal Dirichlet `L`-functions establishes unconditionally:

1. `exists_norm_sum_moebius_le_stage2` and `exists_uniform_norm_sum_primitive_twisted_moebius_le`:
   conductor-uniform power-saving Möbius bounds at exponent `139987 / 160000 + ε`.
2. `exists_uniform_norm_sum_coprime_twisted_moebius_le`:
   `‖∑_{1 ≤ n ≤ M, (n, R) = 1} μ(n) χ(n)‖ ≤ C(ε) (q R)^ε (M + 1)^(139987 / 160000 + ε)`
   uniformly across all `q ≥ 1`, all `χ mod q` (principal, nonprincipal, primitive, or imprimitive),
   all `R ≥ 1`, and all `M ∈ ℕ`.
3. `exists_uniform_abs_sum_coprime_moebius_progression_le`:
   `|∑_{1 ≤ n ≤ M, (n, R) = 1, n ≡ c [MOD m]} μ(n)| ≤ C(ε) (m R)^ε (M + 1)^(139987 / 160000 + ε)`
   pointwise for every `m ≥ 1`, every `c` with `gcd(c, m) = 1`, every `R ≥ 1`, and every `M ∈ ℕ`.
4. `exists_maximal_moebius_bombieri_vinogradov_le` and `exists_power_saving_moebius_bv_at_one_eighth`:
   maximal reduced-residue and moving-endpoint coprime Möbius Bombieri–Vinogradov discrepancy up to
   `Q ≤ (H + 1)^(1 / 8)` and `R ≤ (H + 1)^C₀` satisfies the polynomial power-saving bound
   `≤ C'(C₀) (H + 1)^(1 - 1 / 160000)` unconditionally.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction

noncomputable section
set_option autoImplicit false

/-- Unconditional Stage-2 zero-free abscissa `139987 / 160000 = 1 - (1 / 8 + 13 / 160000)`. -/
def stage2MoebiusExponent : ℝ := 139987 / 160000

theorem dirichletZeroFreeRightOf_stage2 : DirichletZeroFreeRightOf stage2MoebiusExponent :=
  fun _r _hr ψ _s hs hψ =>
    _root_.GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.DirichletCharacter.LFunction_ne_zero_of_stage2_vertex_lt_re
      ψ hs (fun h => hψ h.1)

theorem riemannZeta_zeroFreeRightOf_stage2 :
    ∀ s : ℂ, stage2MoebiusExponent < s.re → riemannZeta s ≠ 0 :=
  fun _s hs =>
    _root_.GaloisForLFunctions.MetaplecticMobiusDescent.CubicEisenstein.riemannZeta_ne_zero_of_stage2_vertex_lt_re
      hs

/-- **Unconditional untwisted Mertens bound at `139987 / 160000 + ε`.** -/
theorem exists_norm_sum_moebius_le_stage2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      ‖RHTower.mobiusMertensPartialSum M‖ ≤
        C * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
  RHTower.mobiusMertens_subpower_of_zeroFree
    (by unfold stage2MoebiusExponent; norm_num)
    (by unfold stage2MoebiusExponent; norm_num)
    riemannZeta_zeroFreeRightOf_stage2 ε hε

/-- **Unconditional conductor-uniform primitive twisted Möbius bound at `139987 / 160000 + ε`.** -/
theorem exists_uniform_norm_sum_primitive_twisted_moebius_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r),
      ψ ≠ 1 → ψ.IsPrimitive → ∀ M : ℕ,
        ‖∑ n ∈ Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ n‖ ≤
          C * (r : ℝ) ^ ε * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
  exists_uniform_norm_sum_primitive_twisted_moebius_le_of_zeroFree
    (by unfold stage2MoebiusExponent; norm_num)
    (by unfold stage2MoebiusExponent; norm_num)
    dirichletZeroFreeRightOf_stage2 hε

/-- **Unconditional universal coprime Möbius character twist bound** across all `q ≥ 1`, all
`χ mod q` (principal, nonprincipal, primitive, or imprimitive), and all `R ≥ 1`. -/
theorem exists_uniform_norm_sum_coprime_twisted_moebius_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {R : ℕ}, 1 ≤ R →
      ∀ M : ℕ,
        ‖∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ ≤
          C * ((q * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
  exists_uniform_norm_sum_coprime_twisted_moebius_le_of_zeroFree
    (by unfold stage2MoebiusExponent; norm_num)
    (by unfold stage2MoebiusExponent; norm_num)
    riemannZeta_zeroFreeRightOf_stage2 dirichletZeroFreeRightOf_stage2 hε

/-- **Unconditional pointwise power-saving coprime Möbius bound in every reduced residue class.** -/
theorem exists_uniform_abs_sum_coprime_moebius_progression_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ {c : ℕ}, Nat.Coprime c m →
      ∀ {R : ℕ}, 1 ≤ R → ∀ M : ℕ,
        |∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C * ((m * R : ℕ) : ℝ) ^ ε * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
  exists_uniform_abs_sum_coprime_moebius_progression_le_of_zeroFree
    (by unfold stage2MoebiusExponent; norm_num)
    (by unfold stage2MoebiusExponent; norm_num)
    riemannZeta_zeroFreeRightOf_stage2 dirichletZeroFreeRightOf_stage2 hε

/-- **Unconditional maximal coprime Möbius Bombieri–Vinogradov theorem.** -/
theorem exists_maximal_moebius_bombieri_vinogradov_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q R : ℕ}, 1 ≤ Q → 1 ≤ R → ∀ H : ℕ,
      ∑ m ∈ (Icc 1 Q).attach,
          maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1 ≤
        C * (Q : ℝ) ^ (1 + ε) * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
  exists_maximal_moebius_bv_le_of_zeroFree
    (by unfold stage2MoebiusExponent; norm_num)
    (by unfold stage2MoebiusExponent; norm_num)
    riemannZeta_zeroFreeRightOf_stage2 dirichletZeroFreeRightOf_stage2 hε

/-- **Unconditional polynomial power-saving maximal coprime Möbius Bombieri–Vinogradov bound at
level `1 / 8`** (`Q ≤ (H + 1)^(1 / 8)`, `R ≤ (H + 1)^C₀`, saving `(H + 1)^(-1 / 160000)`). -/
theorem exists_power_saving_moebius_bv_at_one_eighth {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q R H : ℕ}, 1 ≤ Q → 1 ≤ R →
      (Q : ℝ) ≤ ((H : ℝ) + 1) ^ (1 / 8 : ℝ) →
      (R : ℝ) ≤ ((H : ℝ) + 1) ^ C₀ →
        ∑ m ∈ (Icc 1 Q).attach,
            maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1 ≤
          C * ((H : ℝ) + 1) ^ (1 - 1 / 160000 : ℝ) := by
  let ε : ℝ := 12 / (160000 * (C₀ + 3))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, hbv⟩ := exists_maximal_moebius_bombieri_vinogradov_le hε
  refine ⟨C, hC, fun {Q R H} hQ hR hQH hRH => ?_⟩
  have hB1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have hBpos : 0 < (H : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hB1
  have hQ_pow : (Q : ℝ) ^ (1 + ε) ≤ ((H : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) := by
    calc
      (Q : ℝ) ^ (1 + ε) ≤ (((H : ℝ) + 1) ^ (1 / 8 : ℝ)) ^ (1 + ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hQH (by positivity)
      _ = ((H : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) :=
        (Real.rpow_mul hBpos.le _ _).symm
  have hR_pow : (R : ℝ) ^ ε ≤ ((H : ℝ) + 1) ^ (C₀ * ε) := by
    calc
      (R : ℝ) ^ ε ≤ (((H : ℝ) + 1) ^ C₀) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg R) hRH hε.le
      _ = ((H : ℝ) + 1) ^ (C₀ * ε) :=
        (Real.rpow_mul hBpos.le _ _).symm
  have hexp_le : (1 / 8 : ℝ) * (1 + ε) + C₀ * ε + (stage2MoebiusExponent + ε) ≤
      1 - 1 / 160000 := by
    have hden : 0 < 160000 * (C₀ + 3) := by positivity
    have hfrac : (C₀ + 9 / 8) * ε ≤ 12 / 160000 := by
      dsimp [ε]
      rw [show (C₀ + 9 / 8) * (12 / (160000 * (C₀ + 3))) =
          (12 * (C₀ + 9 / 8)) / (160000 * (C₀ + 3)) by ring,
        div_le_div_iff₀ hden (by norm_num)]
      linarith only [hC₀]
    unfold stage2MoebiusExponent
    linarith only [hfrac]
  calc
    ∑ m ∈ (Icc 1 Q).attach, maxCoprimeMoebiusDiscrepancy R H m.1 (mem_Icc.mp m.2).1
      ≤ C * (Q : ℝ) ^ (1 + ε) * (R : ℝ) ^ ε * ((H : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
        hbv hQ hR H
    _ ≤ C * ((H : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) * ((H : ℝ) + 1) ^ (C₀ * ε) *
          ((H : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hQ_pow hC.le)
            hR_pow (by positivity) (by positivity))
          (by positivity)
    _ = C * (((H : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε) + C₀ * ε + (stage2MoebiusExponent + ε))) := by
        rw [mul_assoc C, mul_assoc C, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        ring
    _ ≤ C * ((H : ℝ) + 1) ^ (1 - 1 / 160000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 hexp_le) hC.le

end

end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.mobiusAF_eq_smoothAF_mul_moebius
#print axioms GaloisForLFunctions.Goldbach.Parity.sum_coprime_moebius_mul_eq_sum_smooth
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_norm_sum_moebius_le_stage2
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_uniform_norm_sum_primitive_twisted_moebius_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_uniform_norm_sum_coprime_twisted_moebius_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_uniform_abs_sum_coprime_moebius_progression_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_maximal_moebius_bombieri_vinogradov_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_power_saving_moebius_bv_at_one_eighth
