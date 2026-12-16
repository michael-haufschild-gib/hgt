import GaloisForLFunctions.goldbach.OddCharacters.UniversalAdaptiveCauchySchwarzAndGridSampling

/-!
# Overlapping Cross-Packet Bilinear Polarization, Signed Oscillatory Chiral Goldbach Extraction, and Complex-Span `N^(2a)` Probe Coercivity

`DisjointPacketDiagonalityAndRayleighFloor` showed that support-disjoint left-chiral packets have
zero cross-packet Mellin interference. This module analyzes **arbitrarily overlapping, signed, and
complex-oscillatory** superpositions in `leftChiralSubspace` and `rightChiralSubspace`:

1. **Universal overlapping cross-packet bilinear polarization
   (`chiral_overlapping_cross_pairing_eq`):**
   For every `k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every pair
   of (arbitrarily overlapping) left-chiral profiles `ψ₁, ψ₂ : CentralProfile`,
   `Re ⟪v_N(ψ₁), T v_N(ψ₂.reflect)⟫_ℂ + Re ⟪v_N(ψ₂), T v_N(ψ₁.reflect)⟫_ℂ = (2 ∫ ψ₁(u) ψ₂(u) du) * 𝔖(N) - bilinearCorrelation (rawSplitWeight ψ₁) (rawSplitWeight ψ₂) N`.

2. **Exact signed oscillatory chiral Goldbach polarization, automatic square-positivity, and
   prime-pair extraction (`signedChiral_goldbach_polarization`, `signedChiral_correlation_nonneg`,
   `signedChiral_pairing_eq_l2Mass_mul_singularSeries_of_grid_vanishing`,
   `centralPrimePairs_nonempty_of_signedChiral_bound`):**
   Across the entire real algebraic span `η(u) = ∑ i ∈ s, α i * ψ i u` (`α i ∈ ℝ` of arbitrary
   signs, including zero-mean wavelets `∫ η(u) du = 0`), reflection symmetry `Φ(1 - u) = Φ(u)` of
   `Φ(u) = η(u) + η(1 - u)` forces `Φ(p.1 / N) * Φ(p.2 / N) = Φ(p.1 / N)² ≥ 0` on every coprime
   antidiagonal pair! Thus the chiral Goldbach polarization identity and prime-pair extraction
   criterion hold unconditionally without the `[0, 1]` nonnegativity constraint of `CentralProfile`,
   while grid-avoiding oscillatory wavepackets still saturate `100%` of the main term.

3. **Universal complex-span `N^(2a)` Cauchy–Schwarz probe coercivity
   (`complexChiralSpan_cauchy_schwarz_ge_l2Mass_mul_pow`):**
   Across the entire complex algebraic span `V_-(z) = ∑ i ∈ s, z i • v_N(ψ i)` (`z i ∈ ℂ`),
   linearity of holomorphic point-evaluation Hardy probes enforces the universal `N^(2a)` norm floor
   `((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * (2 * ∫_{1/3}^{1/2} ‖∑ i ∈ s, z i * ψ i u‖² du) * N^(2a) ≤ 2 ‖V_-(z)‖ ‖V_+(conj z)‖`,
   ruling out destructive Mellin norm cancellation by zero-mean or complex-phase wavelets.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace Topology ContDiff Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopSignedOsc : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceSignedOsc (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-! ## §1. Universal Overlapping Cross-Packet Bilinear Chiral Polarization -/

/-- Unconditional symmetric split weight `u ↦ ψ u + ψ (1 - u)` of any `CentralProfile` (without
requiring a nonvanishing witness). -/
def rawSplitWeight (ψ : CentralProfile) (u : ℝ) : ℝ :=
  ψ u + ψ (1 - u)

/-- Bilinear coprime antidiagonal Goldbach correlation of two real test profiles `f, g : ℝ → ℝ`. -/
def bilinearCorrelation (f g : ℝ → ℝ) (N : ℕ) : ℝ :=
  (∑ p ∈ antidiagonal N, if p.1.Coprime N then
    coefficient f N p.1 * coefficient g N p.2 else 0) / N

@[simp]
theorem bilinearCorrelation_self (f : ℝ → ℝ) (N : ℕ) :
    bilinearCorrelation f f N = correlation f N := rfl

private lemma chiralHardyVector_zero_of_eq_zero (Ψ : CentralProfile)
    (h0 : ∀ x : ℝ, Ψ x = 0) {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    chiralHardyVector Ψ N hN hab = 0 := by
  have hcomp : chiralCompanion Ψ = 0 := by
    ext u
    change (Real.sqrt u : ℂ) * (Ψ u : ℂ) = 0
    simp [h0 u]
  have hmellin : ∀ z : ℂ, mellin (chiralCompanion Ψ) z = 0 := by
    intro z
    simp [mellin, hcomp]
  have htest : ∀ t : ℝ, conj (chiralQuadBoundaryTest Ψ N a t) = 0 := by
    intro t
    simp [chiralQuadBoundaryTest, chiralMellinMultiplier, hmellin]
  have hlift : leftLift a (fun t => conj (chiralQuadBoundaryTest Ψ N a t)) = 0 := by
    ext z
    by_cases hz : z.re = a <;> simp [leftLift, hz, htest]
  let hmΨ : Measurable (fun t => conj (chiralQuadBoundaryTest Ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous Ψ hN a).measurable
  let hiΨ := leftLift_memLp hab hmΨ (conjugateChiralQuadBoundaryTest_memLp Ψ hN a)
  have htoLp : hiΨ.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest Ψ N a t))) = 0 := by
    rw [← MemLp.toLp_zero]
    exact MemLp.toLp_congr hiΨ MemLp.zero (Eventually.of_forall (congrFun hlift))
  unfold chiralHardyVector
  change (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hiΨ.toLp _) = 0
  rw [htoLp, map_zero, smul_zero]

private lemma integrable_mul_centralProfile (ψ₁ ψ₂ : CentralProfile) :
    Integrable (fun u : ℝ => ψ₁ u * ψ₂ u) := by
  have hc : HasCompactSupport (fun u : ℝ => ψ₁ u * ψ₂ u) :=
    HasCompactSupport.intro isCompact_Icc fun u hx => by
      have h0 : ψ₁ u = 0 := Function.notMem_support.mp fun hu => hx (ψ₁.supported hu)
      simp [h0]
  exact (ψ₁.smooth.continuous.mul ψ₂.smooth.continuous).integrable_of_hasCompactSupport hc

private lemma rawSplitWeight_mul_eq {ψ₁ ψ₂ : CentralProfile}
    (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂) (u : ℝ) :
    rawSplitWeight ψ₁ u * rawSplitWeight ψ₂ u =
      ψ₁ u * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u) := by
  unfold rawSplitWeight
  have hcross1 : ψ₁ u * ψ₂ (1 - u) = 0 := by
    by_cases hu1 : ψ₁ u = 0
    · simp [hu1]
    · have hlt : u < 1 / 2 := (h₁ hu1).2
      have hu2 : ψ₂ (1 - u) = 0 := by
        by_contra hne
        have hlt2 : 1 - u < 1 / 2 := (h₂ hne).2
        linarith only [hlt, hlt2]
      simp [hu2]
  have hcross2 : ψ₁ (1 - u) * ψ₂ u = 0 := by
    by_cases hu2 : ψ₂ u = 0
    · simp [hu2]
    · have hlt : u < 1 / 2 := (h₂ hu2).2
      have hu1 : ψ₁ (1 - u) = 0 := by
        by_contra hne
        have hlt1 : 1 - u < 1 / 2 := (h₁ hne).2
        linarith only [hlt, hlt1]
      simp [hu1]
  calc
    (ψ₁ u + ψ₁ (1 - u)) * (ψ₂ u + ψ₂ (1 - u))
      = ψ₁ u * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u) +
          ψ₁ u * ψ₂ (1 - u) + ψ₁ (1 - u) * ψ₂ u := by ring
    _ = ψ₁ u * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u) := by rw [hcross1, hcross2]; ring

/-- **Universal overlapping cross-packet bilinear chiral polarization:**
for every `k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every pair of
(arbitrarily overlapping) left-chiral profiles `ψ₁, ψ₂ : CentralProfile`,
`Re ⟪v_{k+2}(ψ₁), T v_{k+2}(ψ₂.reflect)⟫_ℂ + Re ⟪v_{k+2}(ψ₂), T v_{k+2}(ψ₁.reflect)⟫_ℂ`
equals `(2 * ∫ u, ψ₁ u * ψ₂ u) * 𝔖(k + 2) - bilinearCorrelation (rawSplitWeight ψ₁) (rawSplitWeight ψ₂) (k + 2)`. -/
theorem chiral_overlapping_cross_pairing_eq
    {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    (⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
        unconditionalHardyOperator hN ha hab.le hb
          (chiralHardyVector ψ₂.reflect (k + 2) (by omega) hab)⟫_ℂ).re +
      (⟪chiralHardyVector ψ₂ (k + 2) (by omega) hab,
        unconditionalHardyOperator hN ha hab.le hb
          (chiralHardyVector ψ₁.reflect (k + 2) (by omega) hab)⟫_ℂ).re =
      (2 * ∫ u : ℝ, ψ₁ u * ψ₂ u) * singularSeries (k + 2) -
        bilinearCorrelation (rawSplitWeight ψ₁) (rawSplitWeight ψ₂) (k + 2) := by
  by_cases hnz₁ : ∃ x, ψ₁ x ≠ 0
  · by_cases hnz₂ : ∃ x, ψ₂ x ≠ 0
    · obtain ⟨x₁, hx₁⟩ := hnz₁
      have hnz_avg : ∃ x, (ψ₁.avg ψ₂) x ≠ 0 := by
        refine ⟨x₁, ?_⟩
        rw [CentralProfile.avg_apply]
        have hpos : 0 < ψ₁ x₁ := lt_of_le_of_ne (ψ₁.values x₁).1 (Ne.symm hx₁)
        have hnn : 0 ≤ ψ₂ x₁ := (ψ₂.values x₁).1
        linarith only [hpos, hnn]
      let φ₁ := splitTestWeight ψ₁ h₁ ⟨x₁, hx₁⟩
      let φ₂ := splitTestWeight ψ₂ h₂ hnz₂
      let φa := splitTestWeight (ψ₁.avg ψ₂) (h₁.avg h₂) hnz_avg
      have hraw1 : (φ₁ : ℝ → ℝ) = rawSplitWeight ψ₁ := rfl
      have hraw2 : (φ₂ : ℝ → ℝ) = rawSplitWeight ψ₂ := rfl
      have hφa_eq : ∀ u : ℝ, φa u = (φ₁ u + φ₂ u) / 2 := by
        intro u
        simp only [φa, φ₁, φ₂, splitTestWeight_apply, CentralProfile.avg_apply]
        ring
      have hφa_sq : ∀ u : ℝ,
          φa u ^ 2 = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 +
            (1 / 2 : ℝ) * (ψ₁ u * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u)) := by
        intro u
        have hmul := rawSplitWeight_mul_eq h₁ h₂ u
        rw [← hraw1, ← hraw2] at hmul
        rw [hφa_eq u]
        calc
          ((φ₁ u + φ₂ u) / 2) ^ 2
            = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 +
                (1 / 2 : ℝ) * (φ₁ u * φ₂ u) := by ring
          _ = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 +
                (1 / 2 : ℝ) * (ψ₁ u * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u)) := by rw [hmul]
      have hmass_eq :
          φa.mass = (1 / 4 : ℝ) * φ₁.mass + (1 / 4 : ℝ) * φ₂.mass +
            ∫ u : ℝ, ψ₁ u * ψ₂ u := by
        have hi1 : Integrable (fun u : ℝ => φ₁ u ^ 2) :=
          (φ₁.smooth.continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.intro isCompact_Icc fun u hx => by
              have h0 : φ₁ u = 0 := Function.notMem_support.mp fun hu => hx (φ₁.supported hu)
              simp [h0])
        have hi2 : Integrable (fun u : ℝ => φ₂ u ^ 2) :=
          (φ₂.smooth.continuous.pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.intro isCompact_Icc fun u hx => by
              have h0 : φ₂ u = 0 := Function.notMem_support.mp fun hu => hx (φ₂.supported hu)
              simp [h0])
        have hi12 : Integrable (fun u : ℝ => ψ₁ u * ψ₂ u) := integrable_mul_centralProfile ψ₁ ψ₂
        have hi12_refl : Integrable (fun u : ℝ => ψ₁ (1 - u) * ψ₂ (1 - u)) :=
          hi12.comp_sub_left 1
        unfold TestWeight.mass
        simp_rw [hφa_sq]
        rw [integral_add ((hi1.const_mul _).add (hi2.const_mul _))
            ((hi12.add hi12_refl).const_mul _),
          integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_add hi12 hi12_refl,
          integral_sub_left_eq_self (fun u : ℝ => ψ₁ u * ψ₂ u) volume 1]
        ring
      have hcorr_eq :
          correlation φa (k + 2) =
            (1 / 4 : ℝ) * correlation φ₁ (k + 2) + (1 / 4 : ℝ) * correlation φ₂ (k + 2) +
              (1 / 2 : ℝ) * bilinearCorrelation φ₁ φ₂ (k + 2) := by
        have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        unfold correlation bilinearCorrelation
        have hterm : ∀ p ∈ antidiagonal (k + 2),
            (if p.1.Coprime (k + 2) then
              coefficient φa (k + 2) p.1 * coefficient φa (k + 2) p.2 else 0) =
            (1 / 4 : ℝ) * (if p.1.Coprime (k + 2) then
              coefficient φ₁ (k + 2) p.1 * coefficient φ₁ (k + 2) p.2 else 0) +
            (1 / 4 : ℝ) * (if p.1.Coprime (k + 2) then
              coefficient φ₂ (k + 2) p.1 * coefficient φ₂ (k + 2) p.2 else 0) +
            (1 / 2 : ℝ) * (if p.1.Coprime (k + 2) then
              coefficient φ₁ (k + 2) p.1 * coefficient φ₂ (k + 2) p.2 else 0) := by
          intro p hp
          by_cases hcop : p.1.Coprime (k + 2)
          · rw [if_pos hcop, if_pos hcop, if_pos hcop, if_pos hcop]
            have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = ((k + 2 : ℕ) : ℝ) := by
              exact_mod_cast mem_antidiagonal.mp hp
            have hu_comp : (p.2 : ℝ) / ((k + 2 : ℕ) : ℝ) =
                1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
              field_simp [hNr_pos.ne']
              linarith only [hp_sum]
            have hsym1 : φ₁ ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
                φ₁ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
              rw [hu_comp, φ₁.symmetric]
            have hsym2 : φ₂ ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
                φ₂ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
              rw [hu_comp, φ₂.symmetric]
            have hsym_a : φa ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
                φa ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
              rw [hu_comp, φa.symmetric]
            unfold coefficient
            rw [hsym1, hsym2, hsym_a, hφa_eq ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))]
            ring
          · simp [hcop]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      have hpol1 := chiral_goldbach_polarization hN h₁ ⟨x₁, hx₁⟩ ha hab hb
      have hpol2 := chiral_goldbach_polarization hN h₂ hnz₂ ha hab hb
      have hpola := chiral_goldbach_polarization hN (h₁.avg h₂) hnz_avg ha hab hb
      change φ₁.mass * singularSeries (k + 2) - correlation φ₁ (k + 2) = _ at hpol1
      change φ₂.mass * singularSeries (k + 2) - correlation φ₂ (k + 2) = _ at hpol2
      change φa.mass * singularSeries (k + 2) - correlation φa (k + 2) = _ at hpola
      have hrefl_avg : (ψ₁.avg ψ₂).reflect = ψ₁.reflect.avg ψ₂.reflect := by
        cases ψ₁; cases ψ₂; rfl
      rw [chiralHardyVector_avg ψ₁ ψ₂ (by omega) hab, hrefl_avg,
        chiralHardyVector_avg ψ₁.reflect ψ₂.reflect (by omega) hab] at hpola
      let T := unconditionalHardyOperator hN ha hab.le hb
      let u₁ := chiralHardyVector ψ₁ (k + 2) (by omega) hab
      let u₂ := chiralHardyVector ψ₂ (k + 2) (by omega) hab
      let w₁ := chiralHardyVector ψ₁.reflect (k + 2) (by omega) hab
      let w₂ := chiralHardyVector ψ₂.reflect (k + 2) (by omega) hab
      change φa.mass * singularSeries (k + 2) - correlation φa (k + 2) =
        2 * (⟪(1 / 2 : ℂ) • (u₁ + u₂), T ((1 / 2 : ℂ) • (w₁ + w₂))⟫_ℂ).re at hpola
      have hexp :
          (⟪(1 / 2 : ℂ) • (u₁ + u₂), T ((1 / 2 : ℂ) • (w₁ + w₂))⟫_ℂ).re =
            (1 / 4 : ℝ) * ((⟪u₁, T w₁⟫_ℂ).re + (⟪u₂, T w₂⟫_ℂ).re +
              (⟪u₁, T w₂⟫_ℂ).re + (⟪u₂, T w₁⟫_ℂ).re) := by
        rw [map_smul, map_add, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, inner_add_right]
        have hc : conj (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
        have hc' : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
        rw [hc, hc']
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        ring
      rw [hexp, hmass_eq, hcorr_eq, hraw1, hraw2] at hpola
      linarith only [hpol1, hpol2, hpola]
    · have h0₂ : ∀ x, ψ₂ x = 0 := fun x => not_ne_iff.mp fun hne => hnz₂ ⟨x, hne⟩
      have h0₂r : ∀ x, ψ₂.reflect x = 0 := fun x => h0₂ (1 - x)
      have hraw0 : ∀ x, rawSplitWeight ψ₂ x = 0 := fun x => by simp [rawSplitWeight, h0₂]
      rw [chiralHardyVector_zero_of_eq_zero ψ₂ h0₂ (by omega) hab,
        chiralHardyVector_zero_of_eq_zero ψ₂.reflect h0₂r (by omega) hab]
      simp [bilinearCorrelation, coefficient, h0₂, hraw0]
  · have h0₁ : ∀ x, ψ₁ x = 0 := fun x => not_ne_iff.mp fun hne => hnz₁ ⟨x, hne⟩
    have h0₁r : ∀ x, ψ₁.reflect x = 0 := fun x => h0₁ (1 - x)
    have hraw0 : ∀ x, rawSplitWeight ψ₁ x = 0 := fun x => by simp [rawSplitWeight, h0₁]
    rw [chiralHardyVector_zero_of_eq_zero ψ₁ h0₁ (by omega) hab,
      chiralHardyVector_zero_of_eq_zero ψ₁.reflect h0₁r (by omega) hab]
    simp [bilinearCorrelation, coefficient, h0₁, hraw0]

/-! ## §2. Exact Signed Oscillatory Chiral Goldbach Polarization and Prime-Pair Extraction -/

/-- Arbitrary real signed/oscillatory superposition `u ↦ ∑ i ∈ s, α i * ψ i u` in the algebraic
span of left-chiral profiles. -/
def signedLeftProfile {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (u : ℝ) : ℝ :=
  ∑ i ∈ s, α i * ψ i u

/-- Reflection-symmetrized signed split weight `u ↦ η u + η (1 - u)` of `signedLeftProfile`. -/
def signedSplitWeight {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (u : ℝ) : ℝ :=
  signedLeftProfile s α ψ u + signedLeftProfile s α ψ (1 - u)

/-- Left-chiral Hardy subspace vector `∑ i ∈ s, (α i : ℂ) • v_N(ψ i)` of `signedLeftProfile`. -/
def signedLeftHardyVector {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (N : ℕ) (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    hardySpace a b :=
  ∑ i ∈ s, (α i : ℂ) • chiralHardyVector (ψ i) N hN hab

/-- Reflected right-chiral Hardy subspace vector `∑ i ∈ s, (α i : ℂ) • v_N((ψ i).reflect)`. -/
def signedRightHardyVector {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (N : ℕ) (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    hardySpace a b :=
  ∑ i ∈ s, (α i : ℂ) • chiralHardyVector (ψ i).reflect N hN hab

theorem signedSplitWeight_symmetric {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (u : ℝ) :
    signedSplitWeight s α ψ (1 - u) = signedSplitWeight s α ψ u := by
  unfold signedSplitWeight
  rw [sub_sub_cancel, add_comm]

theorem signedLeftProfile_disjoint_reflect {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i)) (u : ℝ) :
    signedLeftProfile s α ψ u = 0 ∨ signedLeftProfile s α ψ (1 - u) = 0 := by
  by_cases hu : u < 1 / 2
  · right
    unfold signedLeftProfile
    refine Finset.sum_eq_zero fun i hi => ?_
    have h0 : ψ i (1 - u) = 0 := by
      by_contra hne
      have hlt : 1 - u < 1 / 2 := (hleft i hi hne).2
      linarith only [hu, hlt]
    simp [h0]
  · left
    unfold signedLeftProfile
    refine Finset.sum_eq_zero fun i hi => ?_
    have h0 : ψ i u = 0 := by
      by_contra hne
      exact hu (hleft i hi hne).2
    simp [h0]

/-- **Exact signed oscillatory chiral Goldbach polarization:**
across the entire real algebraic span of overlapping left-chiral profiles (with no `[0, 1]`
nonnegativity constraint and allowing zero-mean oscillatory wavelets `∫ η(u) du = 0`),
`(2 * ∫ u, (signedLeftProfile s α ψ u) ^ 2) * 𝔖(k + 2) - correlation (signedSplitWeight s α ψ) (k + 2) = 2 * Re ⟪V_-(α), T_{k+2, a, b} V_+(α)⟫_ℂ`. -/
theorem signedChiral_goldbach_polarization
    {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    (2 * ∫ u : ℝ, signedLeftProfile s α ψ u ^ 2) * singularSeries (k + 2) -
        correlation (signedSplitWeight s α ψ) (k + 2) =
      2 * (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
          T (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let uVec : ι → hardySpace a b := fun i => chiralHardyVector (ψ i) (k + 2) (by omega) hab
  let wVec : ι → hardySpace a b := fun j => chiralHardyVector (ψ j).reflect (k + 2) (by omega) hab
  have hrhs :
      2 * (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
          T (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re =
        ∑ i ∈ s, ∑ j ∈ s, α i * α j *
          ((⟪uVec i, T (wVec j)⟫_ℂ).re + (⟪uVec j, T (wVec i)⟫_ℂ).re) := by
    unfold signedLeftHardyVector signedRightHardyVector
    have hexp :
        2 * (⟪∑ i ∈ s, (α i : ℂ) • uVec i, T (∑ j ∈ s, (α j : ℂ) • wVec j)⟫_ℂ).re =
          2 * ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪uVec i, T (wVec j)⟫_ℂ).re := by
      rw [map_sum, sum_inner]
      simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    rw [hexp]
    let S := ∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪uVec i, T (wVec j)⟫_ℂ).re
    have hswap : S = ∑ i ∈ s, ∑ j ∈ s, α j * α i * (⟪uVec j, T (wVec i)⟫_ℂ).re := by
      dsimp only [S]; rw [Finset.sum_comm]
    calc
      2 * S = S + S := two_mul S
      _ = (∑ i ∈ s, ∑ j ∈ s, α i * α j * (⟪uVec i, T (wVec j)⟫_ℂ).re) +
            (∑ i ∈ s, ∑ j ∈ s, α j * α i * (⟪uVec j, T (wVec i)⟫_ℂ).re) := by rw [← hswap]
      _ = ∑ i ∈ s, ∑ j ∈ s, α i * α j *
            ((⟪uVec i, T (wVec j)⟫_ℂ).re + (⟪uVec j, T (wVec i)⟫_ℂ).re) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hpair : ∀ i ∈ s, ∀ j ∈ s,
      (⟪uVec i, T (wVec j)⟫_ℂ).re + (⟪uVec j, T (wVec i)⟫_ℂ).re =
        (2 * ∫ u : ℝ, ψ i u * ψ j u) * singularSeries (k + 2) -
          bilinearCorrelation (rawSplitWeight (ψ i)) (rawSplitWeight (ψ j)) (k + 2) :=
    fun i hi j hj => chiral_overlapping_cross_pairing_eq hN (hleft i hi) (hleft j hj) ha hab hb
  have hint_expand :
      ∫ u : ℝ, signedLeftProfile s α ψ u ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, α i * α j * ∫ u : ℝ, ψ i u * ψ j u := by
    have hpt : ∀ u : ℝ, signedLeftProfile s α ψ u ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (α i * α j) * (ψ i u * ψ j u) := by
      intro u
      unfold signedLeftProfile
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [integral_finset_sum s fun i _ =>
      integrable_finset_sum s fun j _ =>
        (integrable_mul_centralProfile (ψ i) (ψ j)).const_mul (α i * α j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum s fun j _ =>
      (integrable_mul_centralProfile (ψ i) (ψ j)).const_mul (α i * α j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hcorr_expand :
      correlation (signedSplitWeight s α ψ) (k + 2) =
        ∑ i ∈ s, ∑ j ∈ s, α i * α j *
          bilinearCorrelation (rawSplitWeight (ψ i)) (rawSplitWeight (ψ j)) (k + 2) := by
    have hcoeff_eq : ∀ n : ℕ,
        coefficient (signedSplitWeight s α ψ) (k + 2) n =
          ∑ i ∈ s, α i * coefficient (rawSplitWeight (ψ i)) (k + 2) n := by
      intro n
      unfold coefficient signedSplitWeight signedLeftProfile rawSplitWeight
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    unfold correlation bilinearCorrelation
    have hterm : ∀ p ∈ antidiagonal (k + 2),
        (if p.1.Coprime (k + 2) then
          coefficient (signedSplitWeight s α ψ) (k + 2) p.1 *
            coefficient (signedSplitWeight s α ψ) (k + 2) p.2 else 0) =
        ∑ i ∈ s, ∑ j ∈ s, α i * α j *
          (if p.1.Coprime (k + 2) then
            coefficient (rawSplitWeight (ψ i)) (k + 2) p.1 *
              coefficient (rawSplitWeight (ψ j)) (k + 2) p.2 else 0) := by
      intro p _
      by_cases hcop : p.1.Coprime (k + 2)
      · rw [if_pos hcop, hcoeff_eq p.1, hcoeff_eq p.2, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [if_pos hcop]
        ring
      · simp [hcop]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_div, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs, hint_expand, hcorr_expand]
  have hrew :
      (∑ i ∈ s, ∑ j ∈ s, α i * α j *
          ((⟪uVec i, T (wVec j)⟫_ℂ).re + (⟪uVec j, T (wVec i)⟫_ℂ).re)) =
        ∑ i ∈ s, ∑ j ∈ s,
          ((2 * (α i * α j * ∫ u : ℝ, ψ i u * ψ j u)) * singularSeries (k + 2) -
            α i * α j *
              bilinearCorrelation (rawSplitWeight (ψ i)) (rawSplitWeight (ψ j)) (k + 2)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [hpair i hi j hj]
    ring
  rw [hrew]
  simp_rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Automatic square-positivity of signed Goldbach correlation:**
reflection symmetry `Φ(1 - u) = Φ(u)` forces `Φ(p.1 / N) * Φ(p.2 / N) = Φ(p.1 / N)² ≥ 0` on every
coprime antidiagonal pair, so `0 ≤ correlation (signedSplitWeight s α ψ) N` even when `α` takes
negative values and `∫ η(u) du = 0`. -/
theorem signedChiral_correlation_nonneg
    {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ correlation (signedSplitWeight s α ψ) N := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold correlation
  refine div_nonneg (Finset.sum_nonneg fun p hp => ?_) hNr_pos.le
  split_ifs with hcop
  · have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = (N : ℝ) := by
      exact_mod_cast mem_antidiagonal.mp hp
    have hu_comp : (p.2 : ℝ) / (N : ℝ) = 1 - (p.1 : ℝ) / (N : ℝ) := by
      field_simp [hNr_pos.ne']
      linarith only [hp_sum]
    have hsym : signedSplitWeight s α ψ ((p.2 : ℝ) / (N : ℝ)) =
        signedSplitWeight s α ψ ((p.1 : ℝ) / (N : ℝ)) := by
      rw [hu_comp, signedSplitWeight_symmetric]
    unfold coefficient
    rw [hsym]
    have hprod :
        (Λ p.1 * signedSplitWeight s α ψ ((p.1 : ℝ) / (N : ℝ))) *
            (Λ p.2 * signedSplitWeight s α ψ ((p.1 : ℝ) / (N : ℝ))) =
          Λ p.1 * Λ p.2 * signedSplitWeight s α ψ ((p.1 : ℝ) / (N : ℝ)) ^ 2 := by ring
    rw [hprod]
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (sq_nonneg _)
  · exact le_rfl

/-- **Grid-avoiding saturation on signed oscillatory wavepackets:**
any signed/oscillatory left-chiral superposition vanishing on the rational grid `m / (k + 2)`
still has `correlation Φ (k + 2) = 0` and saturates `100%` of the main term
`(2 * ∫ η(u)²) * 𝔖(k + 2)`, even when `∫ η(u) du = 0`. -/
theorem signedChiral_pairing_eq_l2Mass_mul_singularSeries_of_grid_vanishing
    {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {k : ℕ} (hN : 4 ≤ k + 2)
    (hgrid : ∀ m < k + 2, signedLeftProfile s α ψ ((m : ℝ) / ((k + 2 : ℕ) : ℝ)) = 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    correlation (signedSplitWeight s α ψ) (k + 2) = 0 ∧
    2 * (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
        T (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re =
      (2 * ∫ u : ℝ, signedLeftProfile s α ψ u ^ 2) * singularSeries (k + 2) := by
  dsimp only
  have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hcorr0 : correlation (signedSplitWeight s α ψ) (k + 2) = 0 := by
    unfold correlation
    rw [Finset.sum_eq_zero fun p hp => ?_, zero_div]
    split_ifs with hcop
    · have hp_add : p.1 + p.2 = k + 2 := mem_antidiagonal.mp hp
      by_cases hp1_0 : p.1 = 0
      · simp [coefficient, hp1_0]
      · by_cases hp2_0 : p.2 = 0
        · simp [coefficient, hp2_0]
        · have hp1_lt : p.1 < k + 2 := by omega
          have hp2_lt : p.2 < k + 2 := by omega
          have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast hp_add
          have hu_comp : 1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ) =
              (p.2 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
            field_simp [hNr_pos.ne']
            linarith only [hp_sum]
          have hΦ0 : signedSplitWeight s α ψ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) = 0 := by
            unfold signedSplitWeight
            rw [hu_comp, hgrid p.1 hp1_lt, hgrid p.2 hp2_lt, add_zero]
          simp [coefficient, hΦ0]
    · rfl
  have hpol := signedChiral_goldbach_polarization s α ψ hleft hN ha hab hb
  exact ⟨hcorr0, by linarith only [hpol, hcorr0]⟩

/-- **Pointwise signed oscillatory prime-pair extraction criterion:**
dropping `[0, 1]` nonnegativity, if a bounded signed superposition `|η(u)| ≤ M₀` (`0 ≤ M₀`) in the
real span of left-chiral profiles achieves
`2 * Re ⟪V_-(α), T_{k+2, a, b} V_+(α)⟫_ℂ < (2 * ∫ η(u)²) * 𝔖(k + 2) - 4 M₀² (log (k + 2))² / √(k + 2)`,
then `(centralPrimePairs (k + 2)).Nonempty`. -/
theorem centralPrimePairs_nonempty_of_signedChiral_bound
    {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hbound : ∀ u : ℝ, |signedLeftProfile s α ψ u| ≤ M₀)
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    (hbd :
      2 * (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
          unconditionalHardyOperator hN ha hab.le hb
            (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re <
        (2 * ∫ u : ℝ, signedLeftProfile s α ψ u ^ 2) * singularSeries (k + 2) -
          4 * M₀ ^ 2 * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ)) :
    (centralPrimePairs (k + 2)).Nonempty := by
  let N := k + 2
  let Φ := signedSplitWeight s α ψ
  have hpol := signedChiral_goldbach_polarization s α ψ hleft hN ha hab hb
  have hcorr_gt :
      4 * M₀ ^ 2 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ) < correlation Φ N := by
    linarith only [hpol, hbd]
  have hΦ_abs : ∀ u : ℝ, |Φ u| ≤ M₀ := by
    intro u
    dsimp only [Φ, signedSplitWeight]
    rcases signedLeftProfile_disjoint_reflect s α ψ hleft u with h0 | h0
    · rw [h0, zero_add]
      exact hbound (1 - u)
    · rw [h0, add_zero]
      exact hbound u
  have hM₀_pos : 0 < M₀ := by
    rcases eq_or_lt_of_le hM₀ with rfl | hpos
    · have hΦ0 : ∀ u : ℝ, Φ u = 0 := fun u => abs_nonpos_iff.mp (hΦ_abs u)
      have hc0 : correlation Φ N = 0 := by
        unfold correlation coefficient
        simp [hΦ0]
      rw [hc0] at hcorr_gt
      norm_num at hcorr_gt
    · exact hpos
  let Φ_norm : ℝ → ℝ := fun u => |Φ u| / M₀
  have hval_norm : ∀ u : ℝ, Φ_norm u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨div_nonneg (abs_nonneg _) hM₀_pos.le, (div_le_one hM₀_pos).mpr (hΦ_abs u)⟩
  have hsupp_norm : Function.support Φ_norm ⊆ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro u hu
    have hΦ_ne : Φ u ≠ 0 := fun h0 => hu (by simp [Φ_norm, h0])
    by_cases h1 : signedLeftProfile s α ψ u ≠ 0
    · obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hψi : ψ i u ≠ 0 := fun h0 => hci (by simp [h0])
      exact ⟨(hleft i hi hψi).1.le, (hleft i hi hψi).2.le.trans (by norm_num)⟩
    · have h1' : signedLeftProfile s α ψ u = 0 := not_ne_iff.mp h1
      have h2 : signedLeftProfile s α ψ (1 - u) ≠ 0 := fun h2' => by
        apply hΦ_ne
        dsimp only [Φ, signedSplitWeight]
        rw [h1', h2', add_zero]
      obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hψi : ψ i (1 - u) ≠ 0 := fun h0 => hci (by simp [h0])
      have hloc := hleft i hi hψi
      exact ⟨by linarith only [hloc.2], by linarith only [hloc.1]⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcorr_scale : correlation Φ N = M₀ ^ 2 * correlation Φ_norm N := by
    unfold correlation
    have hterm : ∀ p ∈ antidiagonal N,
        (if p.1.Coprime N then coefficient Φ N p.1 * coefficient Φ N p.2 else 0) =
          M₀ ^ 2 * (if p.1.Coprime N then
            coefficient Φ_norm N p.1 * coefficient Φ_norm N p.2 else 0) := by
      intro p hp
      by_cases hcop : p.1.Coprime N
      · rw [if_pos hcop, if_pos hcop]
        have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = (N : ℝ) := by
          exact_mod_cast mem_antidiagonal.mp hp
        have hu_comp : (p.2 : ℝ) / (N : ℝ) = 1 - (p.1 : ℝ) / (N : ℝ) := by
          field_simp [hNr_pos.ne']
          linarith only [hp_sum]
        have hsym : Φ ((p.2 : ℝ) / (N : ℝ)) = Φ ((p.1 : ℝ) / (N : ℝ)) := by
          dsimp only [Φ]
          rw [hu_comp, signedSplitWeight_symmetric]
        have hsym_norm : Φ_norm ((p.2 : ℝ) / (N : ℝ)) = Φ_norm ((p.1 : ℝ) / (N : ℝ)) := by
          dsimp only [Φ_norm]
          rw [hsym]
        unfold coefficient
        rw [hsym, hsym_norm]
        dsimp only [Φ_norm]
        field_simp [hM₀_pos.ne']
        rw [sq_abs]
      · simp [hcop]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_assoc]
  rw [hcorr_scale] at hcorr_gt
  have hcorr_norm_gt :
      4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ) < correlation Φ_norm N := by
    have hrewrite :
        4 * M₀ ^ 2 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ) =
          M₀ ^ 2 * (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ)) := by ring
    rw [hrewrite] at hcorr_gt
    exact lt_of_mul_lt_mul_left hcorr_gt (sq_nonneg M₀)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr_pos
  have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hmulN :
      4 * Real.log (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) < correlation Φ_norm N * (N : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hcorr_norm_gt hNr_pos
    have hsimp :
        (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ)) * (N : ℝ) =
          4 * Real.log (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
      calc
        (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ)) * (N : ℝ)
          = (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [Real.mul_self_sqrt hNr_pos.le]
        _ = 4 * Real.log (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by
            field_simp [hsqrt_pos.ne']
    rwa [hsimp] at hm
  have hpp_rem := correlation_mul_le_count_add_primePowers Φ_norm hval_norm hsupp_norm
    (by omega : 1 ≤ N)
  have hcheb := mul_le_mul_of_nonneg_right (Chebyshev.psi_sub_theta_le hN1) hL_nn
  have hcard_pos_real :
      0 < (((centralPrimePairs N).card : ℝ)) * Real.log (N : ℝ) ^ 2 := by
    nlinarith only [hmulN, hpp_rem, hcheb]
  have hcard_pos : 0 < (centralPrimePairs N).card := by
    by_contra h0
    have hc0 : (centralPrimePairs N).card = 0 := by omega
    rw [hc0, Nat.cast_zero, zero_mul] at hcard_pos_real
    exact lt_irrefl 0 hcard_pos_real
  exact Finset.card_pos.mp hcard_pos

/-! ## §3. Universal Complex-Span `N^(2a)` Cauchy–Schwarz Probe Coercivity -/

private lemma integral_quadEdgeDecay_sq_pos_span :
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

private lemma norm_sq_hardy_eq_boundary_integral_span {a b : ℝ} (w : hardySpace a b) :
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

private lemma point_hardy_probe_norm_sq_le_span {N : ℕ} (hN : 4 ≤ N)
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
  rw [norm_sq_hardy_eq_boundary_integral_span]
  have hae_sq :
      (fun z : ℂ => ‖((w : hardySpace a b) : ℂ → ℂ) z‖ ^ 2) =ᵐ[boundaryMeasure a b]
        fun z : ℂ => ‖F z‖ ^ 2 := by
    filter_upwards [hw_ae] with z hz; rw [hz]
  rw [integral_congr_ae hae_sq,
    integral_boundaryMeasure hF_sq_meas
      ((integrable_boundaryMeasure_iff hF_sq_meas a b).mpr ⟨hline_int a, hline_int b⟩)]
  linarith only [hline_bound a, hline_bound b]

private lemma complexChiralSpan_norm_sq_ge_point
    {ι : Type*} (s : Finset ι) (z : ι → ℂ) (ψ : ι → CentralProfile)
    {N : ℕ} (hN : 4 ≤ N) {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3))
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    (u₀ ^ (1 + 2 * a) * ‖∑ i ∈ s, z i * (ψ i u₀ : ℂ)‖ ^ 2 /
        (32 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) * (N : ℝ) ^ (2 * a) ≤
      ‖∑ i ∈ s, z i • chiralHardyVector (ψ i) N (by omega) hab‖ ^ 2 := by
  obtain ⟨w, hw_ae⟩ := exists_point_hardy_probe hN hu₀ ha0 hab.le
  have hw_norm := point_hardy_probe_norm_sq_le_span hN hu₀ ha0 hab.le hw_ae
  let V := ∑ i ∈ s, z i • chiralHardyVector (ψ i) N (by omega) hab
  have hu₀_pos : 0 < u₀ := lt_trans (by norm_num) hu₀.1
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < u₀ * (N : ℝ) := mul_pos hu₀_pos hNr_pos
  have hI_pos : 0 < ∫ t : ℝ, quadEdgeDecay t ^ 2 := integral_quadEdgeDecay_sq_pos_span
  have hprobe_sum :
      ⟪w, V⟫_ℂ = (Real.sqrt u₀ : ℂ) * ∑ i ∈ s, z i * (ψ i u₀ : ℂ) := by
    dsimp only [V]
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, chiralHardyVector_inner_probe hN (ψ i) hu₀ ha0 hab hw_ae]
    push_cast
    ring
  have hcs : u₀ * ‖∑ i ∈ s, z i * (ψ i u₀ : ℂ)‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖V‖ ^ 2 := by
    have h1 : ‖⟪w, V⟫_ℂ‖ ≤ ‖w‖ * ‖V‖ := by
      simpa using norm_inner_le_norm (𝕜 := ℂ) w V
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hprobe_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hu₀_pos.le] at h2
    exact h2.trans_eq (by ring)
  have hcs2 : u₀ * ‖∑ i ∈ s, z i * (ψ i u₀ : ℂ)‖ ^ 2 ≤
      (32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a)) * ‖V‖ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hw_norm (sq_nonneg _))
  have hden_pos : 0 < 32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a) := by
    positivity
  have hdiv :
      (u₀ * ‖∑ i ∈ s, z i * (ψ i u₀ : ℂ)‖ ^ 2) /
          (32 * (∫ t : ℝ, quadEdgeDecay t ^ 2) * (u₀ * (N : ℝ)) ^ (-2 * a)) ≤
        ‖V‖ ^ 2 := by
    rw [div_le_iff₀ hden_pos, mul_comm (‖V‖ ^ 2)]
    exact hcs2
  refine le_trans ?_ hdiv
  apply le_of_eq
  have hrpow_inv : ((u₀ * (N : ℝ)) ^ (-2 * a))⁻¹ = u₀ ^ (2 * a) * (N : ℝ) ^ (2 * a) := by
    rw [show -2 * a = -(2 * a) by ring, Real.rpow_neg hlam_pos.le, inv_inv,
      Real.mul_rpow hu₀_pos.le hNr_pos.le]
  have hu₀_pow : u₀ ^ (1 + 2 * a) = u₀ * u₀ ^ (2 * a) := by
    rw [Real.rpow_add hu₀_pos, Real.rpow_one]
  rw [div_eq_mul_inv (u₀ * ‖∑ i ∈ s, z i * (ψ i u₀ : ℂ)‖ ^ 2), mul_inv, hrpow_inv, hu₀_pow]
  field_simp [hI_pos.ne']

/-- **Universal complex-span `N^(2a)` Cauchy–Schwarz probe coercivity:**
for every `N ≥ 4`, every `0 < a < b`, every finite family `{ψ i}_{i ∈ s}` of (arbitrarily
overlapping) left-chiral profiles, and every complex amplitude vector `z : ι → ℂ`,
`((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * (2 * ∫_{1/3}^{1/2} ‖∑ i ∈ s, z i * ψ i u‖² du) * N^(2a)`
is bounded above by
`2 * ‖∑ i ∈ s, z i • v_N(ψ i)‖ * ‖∑ i ∈ s, conj (z i) • v_N((ψ i).reflect)‖`. -/
theorem complexChiralSpan_cauchy_schwarz_ge_l2Mass_mul_pow
    {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {N : ℕ} (hN : 4 ≤ N) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2)) /
        (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (2 * ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ‖∑ i ∈ s, z i * (ψ i u : ℂ)‖ ^ 2) *
        (N : ℝ) ^ (2 * a) ≤
      2 * ‖∑ i ∈ s, z i • chiralHardyVector (ψ i) N (by omega) hab‖ *
        ‖∑ i ∈ s, conj (z i) • chiralHardyVector (ψ i).reflect N (by omega) hab‖ := by
  let IQ : ℝ := ∫ t : ℝ, quadEdgeDecay t ^ 2
  have hIQ_pos : 0 < IQ := integral_quadEdgeDecay_sq_pos_span
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let C_a : ℝ := ((2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) / (16 * IQ)) * (N : ℝ) ^ (2 * a)
  let V_minus := ∑ i ∈ s, z i • chiralHardyVector (ψ i) N (by omega) hab
  let V_plus := ∑ i ∈ s, conj (z i) • chiralHardyVector (ψ i).reflect N (by omega) hab
  let R : ℝ := 2 * ‖V_minus‖ * ‖V_plus‖
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  let η : ℝ → ℂ := fun u => ∑ i ∈ s, z i * (ψ i u : ℂ)
  have hpt : ∀ u₀ ∈ Icc (1 / 3 : ℝ) (1 / 2), C_a * ‖η u₀‖ ^ 2 ≤ R := by
    intro u₀ hu₀
    rcases eq_or_lt_of_le hu₀.1 with rfl | hgt
    · have h0 : η (1 / 3 : ℝ) = 0 := by
        dsimp only [η]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hψ0 : ψ i (1 / 3 : ℝ) = 0 :=
          Function.notMem_support.mp fun hs => (hleft i hi hs).1.ne rfl
        simp [hψ0]
      rw [h0]; simpa using hR_nn
    · rcases eq_or_lt_of_le hu₀.2 with rfl | hlt
      · have h0 : η (1 / 2 : ℝ) = 0 := by
          dsimp only [η]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hψ0 : ψ i (1 / 2 : ℝ) = 0 :=
            Function.notMem_support.mp fun hs => (hleft i hi hs).2.ne rfl
          simp [hψ0]
        rw [h0]; simpa using hR_nn
      · have hu_wide : u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) := ⟨hgt, hlt.trans (by norm_num)⟩
        have h1u_wide : 1 - u₀ ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
          ⟨by linarith only [hlt], by linarith only [hgt]⟩
        have h1 := complexChiralSpan_norm_sq_ge_point s z ψ hN hu_wide ha0 hab
        have h2 := complexChiralSpan_norm_sq_ge_point s (fun i => conj (z i))
          (fun i => (ψ i).reflect) hN h1u_wide ha0 hab
        have hnorm_conj :
            ‖∑ i ∈ s, conj (z i) * (((ψ i).reflect (1 - u₀) : ℝ) : ℂ)‖ = ‖η u₀‖ := by
          have hsum_conj :
              (∑ i ∈ s, conj (z i) * (((ψ i).reflect (1 - u₀) : ℝ) : ℂ)) = conj (η u₀) := by
            dsimp only [η]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [CentralProfile.reflect_apply]
          rw [hsum_conj, RCLike.norm_conj]
        rw [hnorm_conj] at h2
        change (u₀ ^ (1 + 2 * a) * ‖η u₀‖ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a) ≤
          ‖V_minus‖ ^ 2 at h1
        change ((1 - u₀) ^ (1 + 2 * a) * ‖η u₀‖ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a) ≤
          ‖V_plus‖ ^ 2 at h2
        have hu_pos : 0 < u₀ := lt_trans (by norm_num) hgt
        have h1u_pos : 0 < 1 - u₀ := by linarith only [hlt]
        have hprod_ge : (2 / 9 : ℝ) ≤ u₀ * (1 - u₀) := by nlinarith only [hgt, hlt]
        have hrpow_ge :
            (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) ≤ (u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) :=
          Real.rpow_le_rpow (by norm_num) hprod_ge (by positivity)
        let L_u : ℝ :=
          ((u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ‖η u₀‖ ^ 2 / (16 * IQ)) * (N : ℝ) ^ (2 * a)
        have hCa_le_Lu : C_a * ‖η u₀‖ ^ 2 ≤ L_u := by
          dsimp only [C_a, L_u]
          have h16_pos : 0 < 16 * IQ := by positivity
          have hcoef :
              (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2) * ‖η u₀‖ ^ 2 / (16 * IQ) ≤
                (u₀ * (1 - u₀)) ^ ((1 + 2 * a) / 2) * ‖η u₀‖ ^ 2 / (16 * IQ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrpow_ge (sq_nonneg _)) h16_pos.le
          have hm := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hNr_pos.le (2 * a))
          refine le_trans (le_of_eq ?_) hm
          ring
        have hLu_sq : L_u ^ 2 ≤ R ^ 2 := by
          have hm := mul_le_mul h1 h2
            (by positivity : 0 ≤ ((1 - u₀) ^ (1 + 2 * a) * ‖η u₀‖ ^ 2 / (32 * IQ)) *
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
                (((u₀ ^ (1 + 2 * a) * ‖η u₀‖ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a)) *
                  (((1 - u₀) ^ (1 + 2 * a) * ‖η u₀‖ ^ 2 / (32 * IQ)) * (N : ℝ) ^ (2 * a))) := by
            dsimp only [L_u]
            field_simp [hIQ_pos.ne']
            rw [hrpow_prod]
            ring
          have hR_eq : R ^ 2 = 4 * (‖V_minus‖ ^ 2 * ‖V_plus‖ ^ 2) := by
            dsimp only [R]; ring
          rw [hL_eq, hR_eq]
          exact mul_le_mul_of_nonneg_left hm (by norm_num)
        have hLu_nn : 0 ≤ L_u := by dsimp only [L_u]; positivity
        have hLu_le_R : L_u ≤ R := by
          nlinarith only [hLu_sq, hLu_nn, hR_nn, mul_nonneg hLu_nn hR_nn]
        exact hCa_le_Lu.trans hLu_le_R
  have hη_cont : Continuous η :=
    continuous_finset_sum s fun i _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (ψ i).smooth.continuous)
  have hint_lhs : IntervalIntegrable (fun u => C_a * ‖η u‖ ^ 2) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
    ((hη_cont.norm.pow 2).const_mul C_a).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun _u => R) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
    intervalIntegrable_const
  have hint_le :=
    intervalIntegral.integral_mono_on (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul6 := mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 6)
  refine le_trans (le_of_eq ?_) (hmul6.trans_eq (by dsimp only [R]; ring))
  dsimp only [C_a, IQ, η]
  ring

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_overlapping_cross_pairing_eq
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.signedChiral_goldbach_polarization
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.signedChiral_correlation_nonneg
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.signedChiral_pairing_eq_l2Mass_mul_singularSeries_of_grid_vanishing
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.centralPrimePairs_nonempty_of_signedChiral_bound
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.complexChiralSpan_cauchy_schwarz_ge_l2Mass_mul_pow
