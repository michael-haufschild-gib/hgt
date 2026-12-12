import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.CompositionBoundary.ZeroClosure
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.CompositionBoundary.Regularity

/-!
# Complete Closure of Prime-Ray Composition-Response Zeros Over the Right Half-Plane and Convergent Zero-Freeness of Thermal Zeta Packets

This module classifies the convergent zero locus of `compositionResponse` across the full physical
`MissingWave` space, across single-prime-ray preparations (`onPrimeRay p`), and across the
`ζ`-carrying thermal packet family:

1. **Real-axis positivity and open nonreal right-half-plane confinement
   (`compositionResponse_real_pos`, `allMeasuredZeros`,
   `allMeasuredZeros_subset_openRightHalfPlane_nonreal`)**:
   every `v : MissingWave` has strictly positive real `compositionResponse v (x : ℂ)` at every
   real temperature `x` with `finiteSplit v (x : ℂ)`, confining all convergent `compositionResponse`
   zeros to `{s : ℂ | 0 < s.re ∧ s.im ≠ 0}`.

2. **Closed-form geometric-dipole prime-ray omission and analytic off-line zeros
   (`geometricDipoleOmission`, `geometricDipole_prime_support`, `geometricDipole_analytic_on_line`,
   `geometricDipole_zero_at_odd_clock`)**:
   for every prime `p` and every abscissa `σ₀ > 0`, an explicit convex combination of a two-point
   dipole on `{1, p}` and a geometric tail along `p^k` (`onPrimeRay p`) defines a physical
   `MissingWave` whose `splitAbscissa` lies strictly to the left of `σ₀` (so `compositionResponse`
   is holomorphic across `Re s = σ₀`) and which vanishes identically at every odd clock harmonic
   `σ₀ + i (j + 1 / 2) π / log p` (`j ∈ ℤ`).

3. **Full closed right-half-plane density of prime-ray and general response zeros
   (`allPrimeRayMeasuredZeros`, `closure_allPrimeRayMeasuredZeros`, `closure_allMeasuredZeros`)**:
   whereas `measuredZeros N` (`ZeroClosure.lean`) restricted to the single critical-radius lacunary
   family `lacunaryOmission p` (`closure = {Re s = 1 / 2}`), allowing general prime-ray omissions
   with `p ≥ N` expands the closure for every `N : ℕ` to `{s : ℂ | 0 ≤ s.re}`.

4. **Exact `ζ`-quotient law and convergent zero-freeness of thermal packets
   (`thermalExteriorPacket`, `compositionResponse_thermalExteriorPacket_eq_zeta_div`,
   `compositionResponse_thermalExteriorPacket_ne_zero`)**:
   for every `t : HeatVectorDomain` with `Re t ≤ 1`, throughout its convergent split domain
   `Re s > 1 - Re t`,
   `compositionResponse (thermalExteriorPacket t ht) s = ζ(2 s - 1 + 2 Re t) / ζ(2 Re t) ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CompositionBoundary

open Complex Filter Set Metric
open GaloisForLFunctions.HTGeometry
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas
open GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.ShellMixing
open _root_.RHTower.PrimeCoShift
open scoped Topology

/-! ### Part 1: Real-Axis Positivity and Open Nonreal Right-Half-Plane Confinement -/

/-- At every real temperature `x` in its convergent split domain, `compositionResponse v (x : ℂ)`
is real and strictly positive. -/
theorem compositionResponse_real_pos (v : MissingWave) {x : ℝ} (h : finiteSplit v (x : ℂ)) :
    compositionResponse v (x : ℂ) = (((compositionResponse v (x : ℂ)).re : ℝ) : ℂ) ∧
    0 < (compositionResponse v (x : ℂ)).re := by
  have hsum : Summable (fun k : ℕ =>
      shellMass (x : ℂ) (number k) * occupationProbability v (number k)) :=
    (finiteSplit_iff_law v (x : ℂ)).mp h
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ,
      r = ∑' k : ℕ, shellMass (x : ℂ) (number k) * occupationProbability v (number k) := ⟨_, rfl⟩
  have hread : splitMassReading v (x : ℂ) r := by
    rw [splitMassReading_iff, hr_def]
    exact hsum.hasSum
  have hresp : compositionResponse v (x : ℂ) = (r : ℂ) := compositionResponse_of_reading hread
  have hex : ∃ k₀ : ℕ, 0 < occupationProbability v (number k₀) := by
    by_contra! hall
    have hz : ∀ k : ℕ, occupationProbability v (number k) = 0 := fun k =>
      le_antisymm (hall k) ((exteriorLaw v).property.1 (number k))
    have h1 := (occupationProbability_sum v).tsum_eq
    simp only [hz, tsum_zero] at h1
    norm_num at h1
  obtain ⟨k₀, hk₀⟩ := hex
  have hterm_pos : 0 < shellMass (x : ℂ) (number k₀) * occupationProbability v (number k₀) :=
    mul_pos (Real.exp_pos _) hk₀
  have hterm_le : shellMass (x : ℂ) (number k₀) * occupationProbability v (number k₀) ≤ r := by
    rw [hr_def]
    simpa only [Finset.sum_singleton] using
      hsum.sum_le_tsum ({k₀} : Finset ℕ) (fun k _ =>
        mul_nonneg (Real.exp_pos _).le ((exteriorLaw v).property.1 (number k)))
  have hr_pos : 0 < r := hterm_pos.trans_le hterm_le
  rw [hresp, Complex.ofReal_re]
  exact ⟨rfl, hr_pos⟩

/-- Convergent `compositionResponse` zeros across all physical exterior preparations. -/
def allMeasuredZeros : Set ℂ :=
  {s : ℂ | ∃ v : MissingWave, finiteSplit v s ∧ compositionResponse v s = 0}

/-- Convergent `compositionResponse` zeros across all prime-ray physical exterior preparations
supported on primes `p ≥ N`. -/
def allPrimeRayMeasuredZeros (N : ℕ) : Set ℂ :=
  {s : ℂ | ∃ p : Nat.Primes, N ≤ (p : ℕ) ∧
    ∃ v : MissingWave, onPrimeRay p v.val ∧ finiteSplit v s ∧ compositionResponse v s = 0}

theorem allPrimeRayMeasuredZeros_subset_allMeasuredZeros (N : ℕ) :
    allPrimeRayMeasuredZeros N ⊆ allMeasuredZeros := by
  rintro s ⟨_, _, v, _, hf, hz⟩
  exact ⟨v, hf, hz⟩

/-- Every convergent `compositionResponse` zero of every `v : MissingWave` lies strictly inside the
open right half-plane and strictly off the real axis. -/
theorem allMeasuredZeros_subset_openRightHalfPlane_nonreal :
    allMeasuredZeros ⊆ {s : ℂ | 0 < s.re ∧ s.im ≠ 0} := by
  rintro s ⟨v, hf, hz⟩
  have hre : 0 < s.re := (exists_finiteSplit_iff s).mp ⟨v, hf⟩
  refine ⟨hre, fun him0 => ?_⟩
  have hs_real : s = (s.re : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [him0, Complex.ofReal_im]
  rw [hs_real] at hf hz
  have hpos := (compositionResponse_real_pos v hf).2
  rw [hz, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-! ### Part 2: Closed-Form Geometric-Dipole Prime-Ray Omission and Analytic Off-Line Zeros -/

/-- Two-point prime-ray dipole supported on `{0, 1}` with weights `θ` and `1 - θ`. -/
def dipoleBaseCoeff (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | 1 => 1 - θ
  | _ + 2 => 0

private lemma hasSum_two_terms {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    (f : ℕ → α) (hf : ∀ k : ℕ, f (k + 2) = 0) :
    HasSum f (f 0 + f 1) := by
  apply (hasSum_nat_add_iff' 2).mp
  have hsum2 : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, sub_self]
  simpa only [hf] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : α)) 0)

private def dipoleBeta (σ₀ : ℝ) : ℝ := min (σ₀ / 2) (1 / 4)

private def dipoleR (p : Nat.Primes) (σ₀ : ℝ) : ℝ :=
  Real.exp ((1 - 2 * σ₀) * energy (primePNat p))

private def dipoleQ (p : Nat.Primes) (σ₀ : ℝ) : ℝ :=
  Real.exp (-(1 - dipoleBeta σ₀) * energy (primePNat p))

private def dipoleGamma (p : Nat.Primes) (σ₀ : ℝ) : ℝ :=
  (1 - dipoleQ p σ₀) / (1 + dipoleQ p σ₀ * dipoleR p σ₀)

private def dipoleEta (p : Nat.Primes) (σ₀ : ℝ) : ℝ :=
  dipoleR p σ₀ / (2 + dipoleR p σ₀)

private def dipoleTheta (p : Nat.Primes) (σ₀ : ℝ) : ℝ :=
  (dipoleR p σ₀ - (dipoleR p σ₀ / 2) * dipoleGamma p σ₀) / (1 + dipoleR p σ₀)

private lemma dipole_param_bounds (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    0 < dipoleBeta σ₀ ∧ dipoleBeta σ₀ ≤ σ₀ / 2 ∧ dipoleBeta σ₀ ≤ 1 / 4 ∧
    0 < dipoleR p σ₀ ∧
    0 < dipoleQ p σ₀ ∧ dipoleQ p σ₀ < 1 ∧
    0 < dipoleGamma p σ₀ ∧ dipoleGamma p σ₀ < 1 ∧
    0 < dipoleEta p σ₀ ∧ dipoleEta p σ₀ < 1 ∧
    0 < dipoleTheta p σ₀ ∧ dipoleTheta p σ₀ < 1 := by
  have hL : 0 < energy (primePNat p) := prime_energy_pos p
  have hβ_pos : 0 < dipoleBeta σ₀ := lt_min (half_pos hσ₀) (by norm_num)
  have hβ_le_half : dipoleBeta σ₀ ≤ σ₀ / 2 := min_le_left _ _
  have hβ_le_q : dipoleBeta σ₀ ≤ 1 / 4 := min_le_right _ _
  have hr_pos : 0 < dipoleR p σ₀ := Real.exp_pos _
  have hq_pos : 0 < dipoleQ p σ₀ := Real.exp_pos _
  have hq_lt1 : dipoleQ p σ₀ < 1 := by
    unfold dipoleQ
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (by linarith) hL)
  have hqr_pos : 0 < dipoleQ p σ₀ * dipoleR p σ₀ := mul_pos hq_pos hr_pos
  have hγ_pos : 0 < dipoleGamma p σ₀ := by
    unfold dipoleGamma; exact div_pos (by linarith) (by linarith)
  have hγ_lt1 : dipoleGamma p σ₀ < 1 := by
    unfold dipoleGamma; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hη_pos : 0 < dipoleEta p σ₀ := by
    unfold dipoleEta; exact div_pos hr_pos (by linarith)
  have hη_lt1 : dipoleEta p σ₀ < 1 := by
    unfold dipoleEta; exact (div_lt_one (by linarith)).mpr (by linarith)
  have hrγ_pos : 0 < (dipoleR p σ₀ / 2) * dipoleGamma p σ₀ :=
    mul_pos (half_pos hr_pos) hγ_pos
  have hrγ_lt : (dipoleR p σ₀ / 2) * dipoleGamma p σ₀ < dipoleR p σ₀ / 2 :=
    mul_lt_of_lt_one_right (half_pos hr_pos) hγ_lt1
  have hθ_pos : 0 < dipoleTheta p σ₀ := by
    unfold dipoleTheta; exact div_pos (by linarith) (by linarith)
  have hθ_lt1 : dipoleTheta p σ₀ < 1 := by
    unfold dipoleTheta; exact (div_lt_one (by linarith)).mpr (by linarith)
  exact ⟨hβ_pos, hβ_le_half, hβ_le_q, hr_pos, hq_pos, hq_lt1,
    hγ_pos, hγ_lt1, hη_pos, hη_lt1, hθ_pos, hθ_lt1⟩

/-- Prime-ray occupation probabilities combining the two-point dipole `(1 - η) d_k(θ)` with the
geometric tail `η (1 - q) q^k`. -/
def geometricDipoleCoeff (p : Nat.Primes) (σ₀ : ℝ) (k : ℕ) : ℝ :=
  (1 - dipoleEta p σ₀) * dipoleBaseCoeff (dipoleTheta p σ₀) k +
    dipoleEta p σ₀ * (1 - dipoleQ p σ₀) * (dipoleQ p σ₀) ^ k

private lemma dipoleBaseCoeff_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∀ k : ℕ, 0 ≤ dipoleBaseCoeff θ k
  | 0 => h0
  | 1 => sub_nonneg.mpr h1
  | _ + 2 => le_rfl

private lemma geometricDipoleCoeff_ge_tail (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (k : ℕ) :
    dipoleEta p σ₀ * (1 - dipoleQ p σ₀) * (dipoleQ p σ₀) ^ k ≤ geometricDipoleCoeff p σ₀ k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hη1, hθ0, hθ1⟩ := dipole_param_bounds p hσ₀
  unfold geometricDipoleCoeff
  have hnn : 0 ≤ (1 - dipoleEta p σ₀) * dipoleBaseCoeff (dipoleTheta p σ₀) k :=
    mul_nonneg (by linarith) (dipoleBaseCoeff_nonneg hθ0.le hθ1.le k)
  linarith

private lemma geometricDipoleCoeff_nonneg (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (k : ℕ) :
    0 ≤ geometricDipoleCoeff p σ₀ k := by
  obtain ⟨_, _, _, _, hq0, hq1, _, _, hη0, _, _, _⟩ := dipole_param_bounds p hσ₀
  have htail_nn : 0 ≤ dipoleEta p σ₀ * (1 - dipoleQ p σ₀) * (dipoleQ p σ₀) ^ k :=
    mul_nonneg (mul_nonneg hη0.le (by linarith)) (pow_nonneg hq0.le k)
  exact htail_nn.trans (geometricDipoleCoeff_ge_tail p hσ₀ k)

private lemma geometricDipoleCoeff_hasSum_complex (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {z : ℂ} (hz : dipoleQ p σ₀ * ‖z‖ < 1) :
    HasSum (fun k : ℕ => (geometricDipoleCoeff p σ₀ k : ℂ) * z ^ k)
      ((((1 - dipoleEta p σ₀ : ℝ) : ℂ) *
          ((dipoleTheta p σ₀ : ℂ) + ((1 - dipoleTheta p σ₀ : ℝ) : ℂ) * z)) +
        (((dipoleEta p σ₀ * (1 - dipoleQ p σ₀) : ℝ) : ℂ) *
          (1 - (dipoleQ p σ₀ : ℂ) * z)⁻¹)) := by
  obtain ⟨_, _, _, _, hq0, _, _, _, _, _, _, _⟩ := dipole_param_bounds p hσ₀
  have hd : HasSum (fun k : ℕ => (dipoleBaseCoeff (dipoleTheta p σ₀) k : ℂ) * z ^ k)
      ((dipoleTheta p σ₀ : ℂ) + ((1 - dipoleTheta p σ₀ : ℝ) : ℂ) * z) := by
    simpa only [dipoleBaseCoeff, pow_zero, mul_one, pow_one] using
      hasSum_two_terms (fun k : ℕ => (dipoleBaseCoeff (dipoleTheta p σ₀) k : ℂ) * z ^ k)
        (fun k => by simp [dipoleBaseCoeff])
  have hqz_norm : ‖(dipoleQ p σ₀ : ℂ) * z‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hg : HasSum (fun k : ℕ => ((dipoleQ p σ₀ : ℂ) * z) ^ k)
      ((1 - (dipoleQ p σ₀ : ℂ) * z)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hqz_norm
  have hcomb := (hd.mul_left (((1 - dipoleEta p σ₀ : ℝ) : ℂ))).add
    (hg.mul_left (((dipoleEta p σ₀ * (1 - dipoleQ p σ₀) : ℝ) : ℂ)))
  refine hcomb.congr fun k => ?_
  unfold geometricDipoleCoeff
  rw [mul_pow]
  push_cast
  ring

private lemma geometricDipoleCoeff_hasSum_one (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasSum (geometricDipoleCoeff p σ₀) 1 := by
  obtain ⟨_, _, _, _, hq0, hq1, _, _, _, _, _, _⟩ := dipole_param_bounds p hσ₀
  have hd : HasSum (dipoleBaseCoeff (dipoleTheta p σ₀)) 1 := by
    have h0 := hasSum_two_terms (dipoleBaseCoeff (dipoleTheta p σ₀)) (fun _ => rfl)
    simpa only [dipoleBaseCoeff, add_sub_cancel] using h0
  have hg : HasSum (fun k : ℕ => (dipoleQ p σ₀) ^ k) ((1 - dipoleQ p σ₀)⁻¹) :=
    hasSum_geometric_of_lt_one hq0.le hq1
  have hcomb := (hd.mul_left (1 - dipoleEta p σ₀)).add
    (hg.mul_left (dipoleEta p σ₀ * (1 - dipoleQ p σ₀)))
  have hval : (1 - dipoleEta p σ₀) * 1 +
      dipoleEta p σ₀ * (1 - dipoleQ p σ₀) * (1 - dipoleQ p σ₀)⁻¹ = 1 := by
    have hne : 1 - dipoleQ p σ₀ ≠ 0 := by linarith
    rw [mul_assoc (dipoleEta p σ₀), mul_inv_cancel₀ hne]
    ring
  rw [hval] at hcomb
  exact hcomb

/-- Probability law on `ℕ+` extending `geometricDipoleCoeff p σ₀` by `0` outside `primeRayLabel p`. -/
def geometricDipoleLaw (p : Nat.Primes) (σ₀ : ℝ) : ℕ+ → ℝ :=
  Function.extend (primeRayLabel p) (geometricDipoleCoeff p σ₀) (fun _ => 0)

theorem geometricDipoleLaw_at (p : Nat.Primes) (σ₀ : ℝ) (k : ℕ) :
    geometricDipoleLaw p σ₀ (primeRayLabel p k) = geometricDipoleCoeff p σ₀ k :=
  (primeRayLabel_injective p).extend_apply _ _ _

theorem geometricDipoleLaw_off (p : Nat.Primes) (σ₀ : ℝ) {n : ℕ+}
    (hn : n ∉ Set.range (primeRayLabel p)) :
    geometricDipoleLaw p σ₀ n = 0 :=
  Function.extend_apply' _ _ _ hn

private lemma geometricDipoleLaw_nonneg (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (n : ℕ+) :
    0 ≤ geometricDipoleLaw p σ₀ n := by
  by_cases h : n ∈ Set.range (primeRayLabel p)
  · obtain ⟨k, rfl⟩ := h
    rw [geometricDipoleLaw_at]
    exact geometricDipoleCoeff_nonneg p hσ₀ k
  · exact (geometricDipoleLaw_off p σ₀ h).ge

private lemma geometricDipoleLaw_sum (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasSum (geometricDipoleLaw p σ₀) 1 := by
  apply ((primeRayLabel_injective p).hasSum_iff
    (fun n hn => geometricDipoleLaw_off p σ₀ hn)).mp
  have he : geometricDipoleLaw p σ₀ ∘ primeRayLabel p = geometricDipoleCoeff p σ₀ :=
    funext (geometricDipoleLaw_at p σ₀)
  rw [he]
  exact geometricDipoleCoeff_hasSum_one p hσ₀

private lemma geometricDipoleLaw_infinite_mean (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ¬ Summable (fun k : ℕ => geometricDipoleLaw p σ₀ (number k) / occupationWeight k) := by
  intro hsum
  obtain ⟨hβ0, _, _, _, _, hq1, _, _, hη0, _, _, _⟩ := dipole_param_bounds p hσ₀
  have hL : 0 < energy (primePNat p) := prime_energy_pos p
  have hpnat : Summable (fun n : ℕ+ => shellMass 0 n * geometricDipoleLaw p σ₀ n) := by
    apply Equiv.pnatEquivNat.symm.summable_iff.mp
    refine hsum.congr fun k => ?_
    change geometricDipoleLaw p σ₀ (number k) / occupationWeight k =
      shellMass 0 (number k) * geometricDipoleLaw p σ₀ (number k)
    rw [shellMass_zero_eq_inv_occupationWeight, div_eq_inv_mul]
  have hoff : ∀ n : ℕ+, n ∉ Set.range (primeRayLabel p) →
      shellMass 0 n * geometricDipoleLaw p σ₀ n = 0 := fun n hn => by
    rw [geometricDipoleLaw_off p σ₀ hn, mul_zero]
  have hray0 : Summable ((fun n : ℕ+ => shellMass 0 n * geometricDipoleLaw p σ₀ n) ∘
      primeRayLabel p) :=
    ((primeRayLabel_injective p).summable_iff hoff).mpr hpnat
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = dipoleEta p σ₀ * (1 - dipoleQ p σ₀) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact mul_pos hη0 (by linarith)
  have hterm_ge : ∀ k : ℕ,
      δ ≤ ((fun n : ℕ+ => shellMass 0 n * geometricDipoleLaw p σ₀ n) ∘ primeRayLabel p) k := by
    intro k
    change δ ≤ shellMass 0 (primeRayLabel p k) * geometricDipoleLaw p σ₀ (primeRayLabel p k)
    rw [geometricDipoleLaw_at]
    have hsm_ge : 1 ≤ shellMass 0 (primeRayLabel p k) * (dipoleQ p σ₀) ^ k := by
      rw [shellMass, Complex.zero_re, mul_zero, sub_zero, one_mul, energy_primeRayLabel,
        dipoleQ, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      have hid : (k : ℝ) * energy (primePNat p) +
          (k : ℝ) * (-(1 - dipoleBeta σ₀) * energy (primePNat p)) =
          (k : ℝ) * (dipoleBeta σ₀ * energy (primePNat p)) := by ring
      rw [hid]
      exact mul_nonneg (Nat.cast_nonneg k) (mul_nonneg hβ0.le hL.le)
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * (shellMass 0 (primeRayLabel p k) * (dipoleQ p σ₀) ^ k) :=
          mul_le_mul_of_nonneg_left hsm_ge hδ_pos.le
      _ = shellMass 0 (primeRayLabel p k) *
            (dipoleEta p σ₀ * (1 - dipoleQ p σ₀) * (dipoleQ p σ₀) ^ k) := by
          rw [hδ_def]; ring
      _ ≤ shellMass 0 (primeRayLabel p k) * geometricDipoleCoeff p σ₀ k :=
          mul_le_mul_of_nonneg_left (geometricDipoleCoeff_ge_tail p hσ₀ k) (Real.exp_pos _).le
  have hconst : Summable (fun _ : ℕ => δ) :=
    hray0.of_nonneg_of_le (fun _ => hδ_pos.le) hterm_ge
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconst.tendsto_atTop_zero) δ hδ_pos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hlt
  exact lt_irrefl δ hlt

/-- Exterior probability law underlying `geometricDipoleOmission p hσ₀`. -/
def geometricDipoleExteriorLaw (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : ExteriorLaw :=
  ⟨geometricDipoleLaw p σ₀,
    geometricDipoleLaw_nonneg p hσ₀,
    Equiv.pnatEquivNat.symm.hasSum_iff.mpr (geometricDipoleLaw_sum p hσ₀),
    geometricDipoleLaw_infinite_mean p hσ₀⟩

/-- Closed-form prime-ray physical exterior omission (`onPrimeRay p`) whose `compositionResponse`
is analytic across `Re s = σ₀` and vanishes at every odd clock harmonic on `Re s = σ₀`. -/
def geometricDipoleOmission (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) : MissingWave :=
  lawOmission (geometricDipoleExteriorLaw p hσ₀)

theorem geometricDipole_probability (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    occupationProbability (geometricDipoleOmission p hσ₀) = geometricDipoleLaw p σ₀ :=
  lawOmission_probability _

theorem geometricDipole_prime_support (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    onPrimeRay p (geometricDipoleOmission p hσ₀).val := by
  intro n hn
  change lawVector (geometricDipoleExteriorLaw p hσ₀) n = 0
  rw [lawVector_apply]
  change (Real.sqrt (geometricDipoleLaw p σ₀ n) : ℂ) = 0
  rw [geometricDipoleLaw_off p σ₀ hn, Real.sqrt_zero, Complex.ofReal_zero]

private lemma geometricDipole_q_mul_heat_norm_lt_one (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {s : ℂ} (hs : σ₀ - dipoleBeta σ₀ / 2 ≤ s.re) :
    dipoleQ p σ₀ * ‖heat (2 * s - 1) (primePNat p)‖ < 1 := by
  obtain ⟨hβ0, hβ_half, _, _, _, _, _, _, _, _, _, _⟩ := dipole_param_bounds p hσ₀
  have hL : 0 < energy (primePNat p) := prime_energy_pos p
  rw [composition_heat_norm, shellMass, dipoleQ, ← Real.exp_add, ← Real.exp_zero]
  refine Real.exp_lt_exp.mpr ?_
  have hexp_lt : -(1 - dipoleBeta σ₀) + (1 - 2 * s.re) < 0 := by linarith
  nlinarith

private lemma geometricDipole_finiteSplit_of_re_ge (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {s : ℂ} (hs : σ₀ - dipoleBeta σ₀ / 2 ≤ s.re) :
    finiteSplit (geometricDipoleOmission p hσ₀) s := by
  apply (response_absolute_iff _ _).mp
  rw [geometricDipole_probability]
  have hq_lt := geometricDipole_q_mul_heat_norm_lt_one p hσ₀ hs
  have hray_c := (geometricDipoleCoeff_hasSum_complex p hσ₀
    (z := (‖heat (2 * s - 1) (primePNat p)‖ : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])).summable
  have hray_r : Summable (fun k : ℕ =>
      ‖(geometricDipoleCoeff p σ₀ k : ℂ) * heat (2 * s - 1) (primeRayLabel p k)‖) := by
    refine hray_c.norm.congr fun k => ?_
    rw [heat_primeRayLabel, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hoff : ∀ n : ℕ+, n ∉ Set.range (primeRayLabel p) →
      ‖(geometricDipoleLaw p σ₀ n : ℂ) * heat (2 * s - 1) n‖ = 0 := fun n hn => by
    rw [geometricDipoleLaw_off p σ₀ hn, Complex.ofReal_zero, zero_mul, norm_zero]
  apply ((primeRayLabel_injective p).summable_iff hoff).mp
  refine hray_r.congr fun k => ?_
  change ‖(geometricDipoleCoeff p σ₀ k : ℂ) * heat (2 * s - 1) (primeRayLabel p k)‖ =
    ‖(geometricDipoleLaw p σ₀ (primeRayLabel p k) : ℂ) * heat (2 * s - 1) (primeRayLabel p k)‖
  rw [geometricDipoleLaw_at]

/-- `splitAbscissa (geometricDipoleOmission p hσ₀)` lies strictly to the left of `σ₀`, so
`compositionResponse (geometricDipoleOmission p hσ₀)` is analytic at every point with `Re s ≥ σ₀`. -/
theorem geometricDipole_analytic_on_line (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    splitAbscissa (geometricDipoleOmission p hσ₀) < s.re ∧
    AnalyticAt ℂ (compositionResponse (geometricDipoleOmission p hσ₀)) s := by
  obtain ⟨hβ0, _, _, _, _, _, _, _, _, _, _, _⟩ := dipole_param_bounds p hσ₀
  set a : ℝ := σ₀ - dipoleBeta σ₀ / 2
  have ha_split : finiteSplit (geometricDipoleOmission p hσ₀) (a : ℂ) :=
    geometricDipole_finiteSplit_of_re_ge p hσ₀ (by rw [Complex.ofReal_re])
  have habs_le : splitAbscissa (geometricDipoleOmission p hσ₀) ≤ a := by
    have h := (finiteSplit_iff_abscissa (geometricDipoleOmission p hσ₀) (a : ℂ)).mp ha_split
    rw [Complex.ofReal_re] at h
    rcases h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have habs_lt : splitAbscissa (geometricDipoleOmission p hσ₀) < s.re :=
    lt_of_le_of_lt habs_le (by dsimp only [a]; linarith)
  exact ⟨habs_lt, compositionResponse_analytic_at _ habs_lt⟩

/-- Odd clock harmonic on the vertical line `Re s = σ₀` for prime `p` and index `j : ℤ`:
`σ₀ + i (j + 1 / 2) π / log p`. -/
def shiftedPrimeClockZeroPoint (p : Nat.Primes) (σ₀ : ℝ) (j : ℤ) : ℂ :=
  (σ₀ : ℂ) + ((((j : ℝ) + 1 / 2) * (Real.pi / energy (primePNat p)) : ℝ) : ℂ) * Complex.I

theorem shiftedPrimeClockZeroPoint_re (p : Nat.Primes) (σ₀ : ℝ) (j : ℤ) :
    (shiftedPrimeClockZeroPoint p σ₀ j).re = σ₀ := by
  simp only [shiftedPrimeClockZeroPoint, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem shiftedPrimeClockZeroPoint_im (p : Nat.Primes) (σ₀ : ℝ) (j : ℤ) :
    (shiftedPrimeClockZeroPoint p σ₀ j).im =
      ((j : ℝ) + 1 / 2) * (Real.pi / energy (primePNat p)) := by
  simp only [shiftedPrimeClockZeroPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im]
  ring

private lemma heat_at_shiftedPrimeClockZeroPoint (p : Nat.Primes) (σ₀ : ℝ) (j : ℤ) :
    heat (2 * shiftedPrimeClockZeroPoint p σ₀ j - 1) (primePNat p) =
      -((dipoleR p σ₀ : ℝ) : ℂ) := by
  have hL_ne : (energy (primePNat p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (prime_energy_pos p).ne'
  have harg : -(2 * shiftedPrimeClockZeroPoint p σ₀ j - 1) * (energy (primePNat p) : ℂ) =
      (((1 - 2 * σ₀) * energy (primePNat p) : ℝ) : ℂ) +
        (((-j - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I) := by
    unfold shiftedPrimeClockZeroPoint
    push_cast
    field_simp [hL_ne]
    ring
  rw [heat, harg, Complex.exp_add, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I (-j - 1), Complex.exp_pi_mul_I,
    one_mul, mul_neg_one, dipoleR, Complex.ofReal_exp]

/-- For every prime `p`, every `σ₀ > 0`, and every `j : ℤ`, `geometricDipoleOmission p hσ₀`
converges and vanishes identically at `shiftedPrimeClockZeroPoint p σ₀ j` on `Re s = σ₀`. -/
theorem geometricDipole_zero_at_odd_clock (p : Nat.Primes) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (j : ℤ) :
    finiteSplit (geometricDipoleOmission p hσ₀) (shiftedPrimeClockZeroPoint p σ₀ j) ∧
    compositionResponse (geometricDipoleOmission p hσ₀)
      (shiftedPrimeClockZeroPoint p σ₀ j) = 0 := by
  obtain ⟨hβ0, _, _, hr_pos, hq_pos, _, _, _, _, _, _, _⟩ := dipole_param_bounds p hσ₀
  set s := shiftedPrimeClockZeroPoint p σ₀ j
  have hs_re : σ₀ - dipoleBeta σ₀ / 2 ≤ s.re := by
    rw [shiftedPrimeClockZeroPoint_re]; linarith
  have hf : finiteSplit (geometricDipoleOmission p hσ₀) s :=
    geometricDipole_finiteSplit_of_re_ge p hσ₀ hs_re
  refine ⟨hf, ?_⟩
  have hq_lt := geometricDipole_q_mul_heat_norm_lt_one p hσ₀ hs_re
  have hray_sum := geometricDipoleCoeff_hasSum_complex p hσ₀
    (z := heat (2 * s - 1) (primePNat p)) hq_lt
  have hoff : ∀ n : ℕ+, n ∉ Set.range (primeRayLabel p) →
      (geometricDipoleLaw p σ₀ n : ℂ) * heat (2 * s - 1) n = 0 := fun n hn => by
    rw [geometricDipoleLaw_off p σ₀ hn, Complex.ofReal_zero, zero_mul]
  have hpnat_sum : HasSum (fun n : ℕ+ =>
      (geometricDipoleLaw p σ₀ n : ℂ) * heat (2 * s - 1) n)
      ((((1 - dipoleEta p σ₀ : ℝ) : ℂ) *
          ((dipoleTheta p σ₀ : ℂ) +
            ((1 - dipoleTheta p σ₀ : ℝ) : ℂ) * heat (2 * s - 1) (primePNat p))) +
        (((dipoleEta p σ₀ * (1 - dipoleQ p σ₀) : ℝ) : ℂ) *
          (1 - (dipoleQ p σ₀ : ℂ) * heat (2 * s - 1) (primePNat p))⁻¹)) := by
    apply ((primeRayLabel_injective p).hasSum_iff hoff).mp
    refine hray_sum.congr fun k => ?_
    change (geometricDipoleCoeff p σ₀ k : ℂ) * heat (2 * s - 1) (primePNat p) ^ k =
      (geometricDipoleLaw p σ₀ (primeRayLabel p k) : ℂ) * heat (2 * s - 1) (primeRayLabel p k)
    rw [geometricDipoleLaw_at, heat_primeRayLabel]
  rw [compositionResponse, geometricDipole_probability, hpnat_sum.tsum_eq,
    heat_at_shiftedPrimeClockZeroPoint]
  have h1qr_pos : 0 < 1 + dipoleQ p σ₀ * dipoleR p σ₀ := by positivity
  have h2r_pos : 0 < 2 + dipoleR p σ₀ := by linarith
  have h1r_pos : 0 < 1 + dipoleR p σ₀ := by linarith
  have hreal_zero :
      (1 - dipoleEta p σ₀) *
          (dipoleTheta p σ₀ + (1 - dipoleTheta p σ₀) * (-dipoleR p σ₀)) +
        (dipoleEta p σ₀ * (1 - dipoleQ p σ₀)) *
          (1 + dipoleQ p σ₀ * dipoleR p σ₀)⁻¹ = 0 := by
    unfold dipoleEta dipoleTheta dipoleGamma
    field_simp [h1qr_pos.ne', h2r_pos.ne', h1r_pos.ne']
    ring
  have hcast :
      ((((1 - dipoleEta p σ₀ : ℝ) : ℂ) *
          ((dipoleTheta p σ₀ : ℂ) +
            ((1 - dipoleTheta p σ₀ : ℝ) : ℂ) * (-(dipoleR p σ₀ : ℂ)))) +
        (((dipoleEta p σ₀ * (1 - dipoleQ p σ₀) : ℝ) : ℂ) *
          (1 - (dipoleQ p σ₀ : ℂ) * (-(dipoleR p σ₀ : ℂ)))⁻¹)) =
      (((1 - dipoleEta p σ₀) *
          (dipoleTheta p σ₀ + (1 - dipoleTheta p σ₀) * (-dipoleR p σ₀)) +
        (dipoleEta p σ₀ * (1 - dipoleQ p σ₀)) *
          (1 + dipoleQ p σ₀ * dipoleR p σ₀)⁻¹ : ℝ) : ℂ) := by
    have hden : (1 : ℂ) - (dipoleQ p σ₀ : ℂ) * (-(dipoleR p σ₀ : ℂ)) =
        ((1 + dipoleQ p σ₀ * dipoleR p σ₀ : ℝ) : ℂ) := by push_cast; ring
    rw [hden, ← Complex.ofReal_inv]
    push_cast
    ring
  rw [hcast, hreal_zero, Complex.ofReal_zero]

/-! ### Part 3: Full Closed Right-Half-Plane Density of Prime-Ray and General Response Zeros -/

private lemma exists_prime_ge_with_small_clock_step (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Nat.Primes, N ≤ (p : ℕ) ∧ Real.pi / (2 * energy (primePNat p)) < δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (Real.pi / (2 * δ)))
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max N K)
  let p : Nat.Primes := ⟨q, hprime⟩
  have hKq : K ≤ q := (le_max_right _ _).trans hq
  have hlog : Real.pi / (2 * δ) < energy (primePNat p) := by
    rw [← Real.log_exp (Real.pi / (2 * δ))]
    exact Real.log_lt_log (Real.exp_pos _) (hK.trans_le (by exact_mod_cast hKq))
  have hπ := (div_lt_iff₀ (mul_pos two_pos hδ)).mp hlog
  have hlt : Real.pi / (2 * energy (primePNat p)) < δ := by
    rw [div_lt_iff₀ (mul_pos two_pos (prime_energy_pos p))]
    nlinarith [prime_energy_pos p]
  exact ⟨p, (le_max_left _ _).trans hq, hlt⟩

private lemma odd_clock_height_error (p : Nat.Primes) (t : ℝ) :
    |t - ((⌊t / (Real.pi / energy (primePNat p))⌋ : ℤ) + 1 / 2 : ℝ) *
        (Real.pi / energy (primePNat p))| ≤
      Real.pi / (2 * energy (primePNat p)) := by
  set h : ℝ := Real.pi / energy (primePNat p)
  have hh_pos : 0 < h := div_pos Real.pi_pos (prime_energy_pos p)
  set j : ℤ := ⌊t / h⌋
  have hlo : (j : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le _)
  have hhi : t < ((j : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one _)
  have hhalf : h / 2 = Real.pi / (2 * energy (primePNat p)) := by
    dsimp only [h]; ring
  rw [← hhalf, abs_le]
  constructor <;> linarith

/-- For every prime cutoff `N : ℕ`, the closure of prime-ray convergent `compositionResponse`
zeros (`p ≥ N`) equals the entire closed right half-plane `{s : ℂ | 0 ≤ s.re}`. -/
theorem closure_allPrimeRayMeasuredZeros (N : ℕ) :
    closure (allPrimeRayMeasuredZeros N) = {s : ℂ | 0 ≤ s.re} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_re)
    intro z hz
    exact ((allMeasuredZeros_subset_openRightHalfPlane_nonreal
      (allPrimeRayMeasuredZeros_subset_allMeasuredZeros N hz)).1).le
  · intro s (hs : 0 ≤ s.re)
    rw [Metric.mem_closure_iff]
    intro ε hε
    set σ₀ : ℝ := max s.re (ε / 3)
    have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le (by positivity : 0 < ε / 3) (le_max_right _ _)
    have hre_err : |s.re - σ₀| ≤ ε / 3 := by
      dsimp only [σ₀]
      rcases le_total s.re (ε / 3) with hle | hge
      · rw [max_eq_right hle, abs_le]; constructor <;> linarith
      · rw [max_eq_left hge, sub_self, abs_zero]; positivity
    obtain ⟨p, hpN, hstep⟩ :=
      exists_prime_ge_with_small_clock_step N (show 0 < ε / 3 by positivity)
    set j : ℤ := ⌊s.im / (Real.pi / energy (primePNat p))⌋
    set z : ℂ := shiftedPrimeClockZeroPoint p σ₀ j
    have hz_mem : z ∈ allPrimeRayMeasuredZeros N :=
      ⟨p, hpN, geometricDipoleOmission p hσ₀_pos,
        geometricDipole_prime_support p hσ₀_pos,
        geometricDipole_zero_at_odd_clock p hσ₀_pos j⟩
    have him_err : |s.im - z.im| < ε / 3 := by
      rw [shiftedPrimeClockZeroPoint_im]
      exact (odd_clock_height_error p s.im).trans_lt hstep
    have hdist : dist s z < ε := by
      rw [dist_eq_norm]
      calc ‖s - z‖
          ≤ |(s - z).re| + |(s - z).im| := Complex.norm_le_abs_re_add_abs_im (s - z)
        _ = |s.re - σ₀| + |s.im - z.im| := by
            rw [Complex.sub_re, Complex.sub_im, shiftedPrimeClockZeroPoint_re]
        _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hre_err him_err
        _ < ε := by linarith
    exact ⟨z, hz_mem, hdist⟩

/-- The closure of all physical `MissingWave` convergent `compositionResponse` zeros equals the
entire closed right half-plane `{s : ℂ | 0 ≤ s.re}`. -/
theorem closure_allMeasuredZeros :
    closure allMeasuredZeros = {s : ℂ | 0 ≤ s.re} := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le continuous_const Complex.continuous_re)
    intro z hz
    exact (allMeasuredZeros_subset_openRightHalfPlane_nonreal hz).1.le
  · calc {s : ℂ | 0 ≤ s.re}
        = closure (allPrimeRayMeasuredZeros 0) := (closure_allPrimeRayMeasuredZeros 0).symm
      _ ⊆ closure allMeasuredZeros :=
          closure_mono (allPrimeRayMeasuredZeros_subset_allMeasuredZeros 0)

/-! ### Part 4: Exact `ζ`-Quotient Law and Convergent Zero-Freeness of Thermal Packets -/

/-- Exterior thermal packet `MissingWave` for `t : HeatVectorDomain` with `1 / 2 < Re t ≤ 1`. -/
def thermalExteriorPacket (t : HeatVectorDomain) (ht : t.val.re ≤ 1) : MissingWave :=
  ⟨packet t, fun hm => (not_lt_of_ge ht) ((packet_in_range_iff t).mp hm)⟩

theorem thermalExteriorPacket_finiteSplit_iff
    (t : HeatVectorDomain) (ht : t.val.re ≤ 1) (s : ℂ) :
    finiteSplit (thermalExteriorPacket t ht) s ↔ 1 < s.re + t.val.re :=
  packet_split_finite_iff t s

private lemma tsum_heat_eq_riemannZeta {u : ℂ} (hu : 1 < u.re) :
    (∑' n : ℕ+, heat u n) = riemannZeta u := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hu, ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [heat_eq_cpow, Complex.cpow_neg, one_div]
  change (((↑(k + 1) : ℂ) ^ u)⁻¹) = (1 : ℂ) / ((k : ℂ) + 1) ^ u
  rw [one_div, Nat.cast_add, Nat.cast_one]

private lemma packet_apply_norm_sq_cast (t : HeatVectorDomain) (n : ℕ+) :
    ((‖packet t n‖ ^ 2 : ℝ) : ℂ) = heat ((2 * t.val.re : ℝ) : ℂ) n := by
  rw [packet_apply, norm_heat, sq, ← Real.exp_add, Complex.ofReal_exp, heat]
  congr 1
  push_cast
  ring

private lemma packet_norm_sq_cast_eq_riemannZeta (t : HeatVectorDomain) :
    ((‖packet t‖ ^ 2 : ℝ) : ℂ) = riemannZeta ((2 * t.val.re : ℝ) : ℂ) := by
  have hu : 1 < (((2 * t.val.re : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; linarith [t.property]
  rw [lp_norm_sq_eq_tsum (packet t), Complex.ofReal_tsum, ← tsum_heat_eq_riemannZeta hu]
  exact tsum_congr (packet_apply_norm_sq_cast t)

/-- **Exact `ζ`-quotient identity for thermal packets:** throughout its convergent split domain
`finiteSplit (thermalExteriorPacket t ht) s` (`Re s > 1 - Re t`),
`compositionResponse (thermalExteriorPacket t ht) s = ζ(2 s - 1 + 2 Re t) / ζ(2 Re t)`. -/
theorem compositionResponse_thermalExteriorPacket_eq_zeta_div
    (t : HeatVectorDomain) (ht : t.val.re ≤ 1) {s : ℂ}
    (hs : finiteSplit (thermalExteriorPacket t ht) s) :
    compositionResponse (thermalExteriorPacket t ht) s =
      riemannZeta (2 * s - 1 + ((2 * t.val.re : ℝ) : ℂ)) /
        riemannZeta ((2 * t.val.re : ℝ) : ℂ) := by
  have hst : 1 < s.re + t.val.re := (thermalExteriorPacket_finiteSplit_iff t ht s).mp hs
  have hu : 1 < (2 * s - 1 + ((2 * t.val.re : ℝ) : ℂ)).re := by
    have h2 : ((2 : ℂ) * s).re = 2 * s.re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.add_re, Complex.sub_re, h2, Complex.one_re, Complex.ofReal_re]
    linarith
  rw [compositionResponse]
  have hterm : ∀ n : ℕ+,
      (occupationProbability (thermalExteriorPacket t ht) n : ℂ) * heat (2 * s - 1) n =
        heat (2 * s - 1 + ((2 * t.val.re : ℝ) : ℂ)) n /
          riemannZeta ((2 * t.val.re : ℝ) : ℂ) := fun n => by
    unfold occupationProbability
    change (((‖packet t n‖ ^ 2 / ‖packet t‖ ^ 2 : ℝ) : ℂ)) * heat (2 * s - 1) n = _
    rw [Complex.ofReal_div, packet_apply_norm_sq_cast, packet_norm_sq_cast_eq_riemannZeta,
      div_mul_eq_mul_div, mul_comm (heat _ n), ← heat_add]
  simp_rw [hterm]
  rw [tsum_div_const, tsum_heat_eq_riemannZeta hu]

/-- **Convergent zero-freeness of `ζ`-carrying thermal packets:** for every `t : HeatVectorDomain`
with `Re t ≤ 1` (`1 / 2 < Re t ≤ 1`), `compositionResponse (thermalExteriorPacket t ht) s ≠ 0`
at every point `s` of its convergent split domain `finiteSplit`. -/
theorem compositionResponse_thermalExteriorPacket_ne_zero
    (t : HeatVectorDomain) (ht : t.val.re ≤ 1) {s : ℂ}
    (hs : finiteSplit (thermalExteriorPacket t ht) s) :
    compositionResponse (thermalExteriorPacket t ht) s ≠ 0 := by
  have hst : 1 < s.re + t.val.re := (thermalExteriorPacket_finiteSplit_iff t ht s).mp hs
  have hu : 1 < (2 * s - 1 + ((2 * t.val.re : ℝ) : ℂ)).re := by
    have h2 : ((2 : ℂ) * s).re = 2 * s.re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.add_re, Complex.sub_re, h2, Complex.one_re, Complex.ofReal_re]
    linarith
  have hv : 1 < (((2 * t.val.re : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; linarith [t.property]
  rw [compositionResponse_thermalExteriorPacket_eq_zeta_div t ht hs]
  exact div_ne_zero
    (riemannZeta_ne_zero_of_one_lt_re hu)
    (riemannZeta_ne_zero_of_one_lt_re hv)

#print axioms compositionResponse_real_pos
#print axioms allMeasuredZeros_subset_openRightHalfPlane_nonreal
#print axioms geometricDipole_prime_support
#print axioms geometricDipole_analytic_on_line
#print axioms geometricDipole_zero_at_odd_clock
#print axioms closure_allPrimeRayMeasuredZeros
#print axioms closure_allMeasuredZeros
#print axioms compositionResponse_thermalExteriorPacket_eq_zeta_div
#print axioms compositionResponse_thermalExteriorPacket_ne_zero

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.CompositionBoundary
