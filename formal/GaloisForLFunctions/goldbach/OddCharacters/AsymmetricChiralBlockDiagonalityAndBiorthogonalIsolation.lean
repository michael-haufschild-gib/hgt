import GaloisForLFunctions.goldbach.OddCharacters.SignedOscillatoryChiralPolarizationAndProbeCoercivity

/-!
# Single-Entry Disjoint Chiral Orthogonality, Complex Sesquilinear Block-Diagonality, and `L²`-Orthogonal Singular-Series Annihilation

This module resolves asymmetric left-right chiral decoupling (`V_-(z) ≠ V_+(w)`) in `Route ODD`:

1. **Universal real-valuedness & exact single-entry complex vanishing on disjoint packets
   (`chiral_cross_hardy_eq_re`, `chiral_disjoint_single_cross_inner_eq_zero`,
   `disjointChiral_sesquilinear_block_diagonal`):**
   Applying `unconditionalHardyOperator_chiral_isotropic_of_samples` to the asymmetric profile
   `ψ₁.avg ψ₂.reflect` together with `chiral_cross_hardy_symm` proves that every **single
   unsymmetrized** complex inner product `⟪v_{k+2}(ψ₁), T_{k+2, a, b} v_{k+2}(ψ₂.reflect)⟫_ℂ = 0`
   vanishes identically whenever `ψ₁, ψ₂` are support-disjoint left-chiral profiles. Consequently,
   even for completely independent complex amplitude vectors `z, w : ι → ℂ`,
   `⟪∑ i ∈ s, z i • v(ψ i), T (∑ j ∈ s, w j • v((ψ j).reflect))⟫_ℂ = ∑ i ∈ s, conj (z i) * w i * ⟪v(ψ i), T v((ψ i).reflect)⟫_ℂ`.

2. **Asymmetric bi-orthogonal polarization, `L²`-orthogonal `𝔖(k + 2)` annihilation, and pure
   correlation prime-pair extraction (`asymmetricSignedChiral_symmetrized_polarization`,
   `orthogonalSignedChiral_annihilates_singularSeries`,
   `centralPrimePairs_nonempty_of_orthogonalSignedChiral`):**
   On arbitrarily overlapping left-chiral packets, pairing two distinct real signed profiles `η_α`
   and `η_β` yields
   `Re ⟪V_-(α), T V_+(β)⟫_ℂ + Re ⟪V_-(β), T V_+(α)⟫_ℂ = (2 ∫ η_α(u) η_β(u) du) * 𝔖(k + 2) - bilinearCorrelation Φ_α Φ_β (k + 2)`.
   When `∫ η_α(u) η_β(u) du = 0`, the `𝔖(k + 2)` main term vanishes identically, and exceeding the
   `4 M_α M_β (log (k + 2))² / √(k + 2)` prime-power floor forces `(centralPrimePairs (k + 2)).Nonempty`.

3. **Universal bi-orthogonal cross-norm Cauchy–Schwarz barrier
   (`asymmetricSignedChiral_mainTerm_le_cross_norm_sum`):**
   Regrouping `‖V_-(α)‖ ‖V_+(α)‖ ‖V_-(β)‖ ‖V_+(β)‖ = (‖V_-(α)‖ ‖V_+(β)‖) (‖V_-(β)‖ ‖V_+(α)‖)`
   under `L²` Cauchy–Schwarz and probe coercivity bounds
   `((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * (2 * |∫_{1/3}^{1/2} η_α(u) η_β(u) du|) * N^(2a) ≤ ‖V_-(α)‖ ‖V_+(β)‖ + ‖V_-(β)‖ ‖V_+(α)‖`,
   showing that left-right decoupling `η_α ≠ η_β` strictly degrades the main-term-to-Hardy-norm
   ratio by the `L²` cosine factor.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open scoped ComplexConjugate InnerProductSpace Topology ContDiff Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopAsymChiral : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceAsymChiral (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-! ## §1. Single-Entry Disjoint Orthogonality and Complex Sesquilinear Block-Diagonality -/

/-- Every chiral cross-inner-product `⟪v_{k+2}(φ₁), T_{k+2, a, b} v_{k+2}(φ₂)⟫_ℂ` between arbitrary
`CentralProfile` weights is purely real. -/
theorem chiral_cross_hardy_eq_re {k : ℕ} (hN : 4 ≤ k + 2) (φ₁ φ₂ : CentralProfile)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ⟪chiralHardyVector φ₁ (k + 2) (by omega) hab,
      T (chiralHardyVector φ₂ (k + 2) (by omega) hab)⟫_ℂ =
    (((⟪chiralHardyVector φ₁ (k + 2) (by omega) hab,
      T (chiralHardyVector φ₂ (k + 2) (by omega) hab)⟫_ℂ).re : ℝ) : ℂ) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  let v₁ := chiralHardyVector φ₁ (k + 2) (by omega) hab
  let v₂ := chiralHardyVector φ₂ (k + 2) (by omega) hab
  have hsym := unconditionalHardyOperator_symmetric hN ha hab.le hb
  have hcross := chiral_cross_hardy_symm hN φ₁ φ₂ ha hab hb
  change ⟪v₁, T v₂⟫_ℂ = ⟪v₂, T v₁⟫_ℂ at hcross
  have hconj : conj ⟪v₁, T v₂⟫_ℂ = ⟪v₁, T v₂⟫_ℂ := by
    calc
      conj ⟪v₁, T v₂⟫_ℂ = ⟪T v₂, v₁⟫_ℂ := inner_conj_symm (T v₂) v₁
      _ = ⟪v₂, T v₁⟫_ℂ := hsym v₂ v₁
      _ = ⟪v₁, T v₂⟫_ℂ := hcross.symm
  exact (Complex.conj_eq_iff_re.mp hconj).symm

private lemma asymmetric_avg_mul_reflect_eq_zero
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    (hdisj : ∀ x : ℝ, ψ₁ x = 0 ∨ ψ₂ x = 0) (r : ℝ) :
    (ψ₁.avg ψ₂.reflect) r * (ψ₁.avg ψ₂.reflect) (1 - r) = 0 := by
  simp only [CentralProfile.avg_apply, CentralProfile.reflect_apply, sub_sub_cancel]
  have h11 : ψ₁ r * ψ₁ (1 - r) = 0 := by
    by_cases hr : ψ₁ r = 0
    · simp [hr]
    · have hlt : r < 1 / 2 := (h₁ hr).2
      have hr' : ψ₁ (1 - r) = 0 := by
        by_contra hne
        have hlt' : 1 - r < 1 / 2 := (h₁ hne).2
        linarith only [hlt, hlt']
      simp [hr']
  have h22 : ψ₂ (1 - r) * ψ₂ r = 0 := by
    by_cases hr : ψ₂ r = 0
    · simp [hr]
    · have hlt : r < 1 / 2 := (h₂ hr).2
      have hr' : ψ₂ (1 - r) = 0 := by
        by_contra hne
        have hlt' : 1 - r < 1 / 2 := (h₂ hne).2
        linarith only [hlt, hlt']
      simp [hr']
  have h12 : ψ₁ r * ψ₂ r = 0 := by rcases hdisj r with h | h <;> simp [h]
  have h21 : ψ₂ (1 - r) * ψ₁ (1 - r) = 0 := by rcases hdisj (1 - r) with h | h <;> simp [h]
  calc
    ((ψ₁ r + ψ₂ (1 - r)) / 2) * ((ψ₁ (1 - r) + ψ₂ r) / 2)
      = (1 / 4 : ℝ) *
          (ψ₁ r * ψ₁ (1 - r) + ψ₁ r * ψ₂ r +
            ψ₂ (1 - r) * ψ₁ (1 - r) + ψ₂ (1 - r) * ψ₂ r) := by ring
    _ = 0 := by rw [h11, h12, h21, h22]; ring

/-- **Exact single-entry complex vanishing on support-disjoint left-chiral profiles:**
for every `k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every pair of
support-disjoint left-chiral profiles `ψ₁, ψ₂ : CentralProfile`, the single unsymmetrized complex
inner product `⟪v_{k+2}(ψ₁), T_{k+2, a, b} v_{k+2}(ψ₂.reflect)⟫_ℂ` vanishes identically. -/
theorem chiral_disjoint_single_cross_inner_eq_zero
    {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    (hdisj : ∀ x : ℝ, ψ₁ x = 0 ∨ ψ₂ x = 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
      unconditionalHardyOperator hN ha hab.le hb
        (chiralHardyVector ψ₂.reflect (k + 2) (by omega) hab)⟫_ℂ = 0 := by
  let Ψ := ψ₁.avg ψ₂.reflect
  have hcorr0 : correlation Ψ (k + 2) = 0 := by
    have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    unfold correlation
    rw [Finset.sum_eq_zero fun p hp => ?_, zero_div]
    split_ifs with hcop
    · have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast mem_antidiagonal.mp hp
      have hu_comp : (p.2 : ℝ) / ((k + 2 : ℕ) : ℝ) =
          1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
        field_simp [hNr_pos.ne']
        linarith only [hp_sum]
      unfold coefficient
      rw [hu_comp]
      have hmul0 := asymmetric_avg_mul_reflect_eq_zero h₁ h₂ hdisj ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))
      calc
        (Λ p.1 * Ψ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))) *
            (Λ p.2 * Ψ (1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)))
          = Λ p.1 * Λ p.2 *
              (Ψ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) * Ψ (1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))) := by
            ring
        _ = 0 := by rw [hmul0, mul_zero]
    · rfl
  have hnat0 : ∀ j : ℕ, 1 ≤ j → chiralSignedProfile Ψ j = 0 := by
    intro j hj
    by_cases hj1 : j = 1
    · subst hj1
      rw [Nat.cast_one, chiralSignedProfile]
      have hC0 : chiralOrientedProfile Ψ (-1) 1 = 0 := by
        unfold chiralOrientedProfile
        apply integral_eq_zero_of_ae
        filter_upwards with r
        by_contra hne
        obtain ⟨hr, hs⟩ := mul_ne_zero_iff.mp hne
        have ha_supp := Ψ.supported hr
        have hb_supp := Ψ.supported hs
        linarith only [ha_supp.1, hb_supp.2]
      have hJ0 : chiralOrientedProfile Ψ 1 1 = 0 := by
        unfold chiralOrientedProfile
        apply integral_eq_zero_of_ae
        filter_upwards with r
        rw [one_mul]
        exact asymmetric_avg_mul_reflect_eq_zero h₁ h₂ hdisj r
      rw [hC0, hJ0, mul_zero, sub_zero]
    · have hj2 : (3 / 2 : ℝ) < (j : ℝ) := by
        have h2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
        linarith only [h2]
      exact chiralSignedProfile_zero_above Ψ hj2
  have hiso := unconditionalHardyOperator_chiral_isotropic_of_samples hN Ψ hcorr0 hnat0 ha hab hb
  rw [chiralHardyVector_avg ψ₁ ψ₂.reflect (by omega) hab] at hiso
  let T := unconditionalHardyOperator hN ha hab.le hb
  let u₁ := chiralHardyVector ψ₁ (k + 2) (by omega) hab
  let w₂ := chiralHardyVector ψ₂.reflect (k + 2) (by omega) hab
  change ⟪(1 / 2 : ℂ) • (u₁ + w₂), T ((1 / 2 : ℂ) • (u₁ + w₂))⟫_ℂ = 0 at hiso
  have h0_l := unconditionalHardyOperator_leftChiral_isotropic hN h₁ ha hab hb
  have h0_r := unconditionalHardyOperator_rightChiral_isotropic hN h₂.reflect ha hab hb
  have hcross := chiral_cross_hardy_symm hN ψ₁ ψ₂.reflect ha hab hb
  change ⟪u₁, T u₁⟫_ℂ = 0 at h0_l
  change ⟪w₂, T w₂⟫_ℂ = 0 at h0_r
  change ⟪u₁, T w₂⟫_ℂ = ⟪w₂, T u₁⟫_ℂ at hcross
  rw [map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_right,
    h0_l, h0_r, ← hcross] at hiso
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hc] at hiso
  have hhalf : ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((0 + ⟪u₁, T w₂⟫_ℂ) + (⟪u₁, T w₂⟫_ℂ + 0)))) =
      (1 / 2 : ℂ) * ⟪u₁, T w₂⟫_ℂ := by ring
  rw [hhalf] at hiso
  exact (mul_eq_zero.mp hiso).resolve_left (by norm_num)

/-- **Independent complex sesquilinear block-diagonality on disjoint chiral wavepackets:**
even when the left-chiral amplitudes `z : ι → ℂ` and right-chiral amplitudes `w : ι → ℂ` are
completely independent (`z ≠ w`, `z ≠ conj w`), every off-diagonal cross-packet inner product
vanishes identically. -/
theorem disjointChiral_sesquilinear_block_diagonal
    {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0)
    (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    ⟪∑ i ∈ s, z i • chiralHardyVector (ψ i) (k + 2) (by omega) hab,
      T (∑ j ∈ s, w j • chiralHardyVector (ψ j).reflect (k + 2) (by omega) hab)⟫_ℂ =
    ∑ i ∈ s, conj (z i) * w i *
      ⟪chiralHardyVector (ψ i) (k + 2) (by omega) hab,
        T (chiralHardyVector (ψ i).reflect (k + 2) (by omega) hab)⟫_ℂ := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  have hrow : ∀ j ∈ s,
      ⟪z i • chiralHardyVector (ψ i) (k + 2) (by omega) hab,
        T (w j • chiralHardyVector (ψ j).reflect (k + 2) (by omega) hab)⟫_ℂ =
      if j = i then
        conj (z i) * w i *
          ⟪chiralHardyVector (ψ i) (k + 2) (by omega) hab,
            T (chiralHardyVector (ψ i).reflect (k + 2) (by omega) hab)⟫_ℂ
      else 0 := by
    intro j hj
    rw [map_smul, inner_smul_left, inner_smul_right]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      ring
    · rw [if_neg hji,
        chiral_disjoint_single_cross_inner_eq_zero hN (hleft i hi) (hleft j hj)
          (hdisj i hi j hj (Ne.symm hji)) ha hab hb]
      ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' s i]
  simp [hi]

/-! ## §2. Asymmetric Bi-Orthogonal Polarization, `L²`-Orthogonal Main-Term Annihilation, and Cross-Norm Barrier -/

private lemma integrable_mul_signedLeftProfile {ι : Type*} (s : Finset ι)
    (α β : ι → ℝ) (ψ : ι → CentralProfile) :
    Integrable (fun u : ℝ => signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) := by
  have hc : HasCompactSupport (fun u : ℝ => signedLeftProfile s α ψ u) :=
    HasCompactSupport.intro isCompact_Icc fun u hx => by
      unfold signedLeftProfile
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : ψ i u = 0 := Function.notMem_support.mp fun hu => hx ((ψ i).supported hu)
      simp [h0]
  have hc_prod : HasCompactSupport
      (fun u : ℝ => signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) :=
    HasCompactSupport.intro isCompact_Icc fun u hx => by
      have h0 : signedLeftProfile s α ψ u = 0 :=
        Function.notMem_support.mp fun hu => hx (hc.subset_isCompact hu)
      simp [h0]
  have hcontA : Continuous (signedLeftProfile s α ψ) :=
    continuous_finset_sum s fun i _ => continuous_const.mul (ψ i).smooth.continuous
  have hcontB : Continuous (signedLeftProfile s β ψ) :=
    continuous_finset_sum s fun i _ => continuous_const.mul (ψ i).smooth.continuous
  exact (hcontA.mul hcontB).integrable_of_hasCompactSupport hc_prod

/-- **Asymmetric bi-orthogonal signed chiral polarization:**
for any two distinct real signed profiles `η_α, η_β` across arbitrarily overlapping left-chiral
packets `{ψ i}_{i ∈ s}`,
`Re ⟪V_-(α), T V_+(β)⟫_ℂ + Re ⟪V_-(β), T V_+(α)⟫_ℂ = (2 * ∫ u, η_α u * η_β u) * 𝔖(k + 2) - bilinearCorrelation Φ_α Φ_β (k + 2)`. -/
theorem asymmetricSignedChiral_symmetrized_polarization
    {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
        T (signedRightHardyVector s β ψ (k + 2) (by omega) hab)⟫_ℂ).re +
      (⟪signedLeftHardyVector s β ψ (k + 2) (by omega) hab,
        T (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re =
      (2 * ∫ u : ℝ, signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) *
          singularSeries (k + 2) -
        bilinearCorrelation (signedSplitWeight s α ψ) (signedSplitWeight s β ψ) (k + 2) := by
  dsimp only
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hpol_a := signedChiral_goldbach_polarization s α ψ hleft hN ha hab hb
  have hpol_b := signedChiral_goldbach_polarization s β ψ hleft hN ha hab hb
  have hpol_ab := signedChiral_goldbach_polarization s (fun i => α i + β i) ψ hleft hN ha hab hb
  have hprof_add : ∀ u : ℝ,
      signedLeftProfile s (fun i => α i + β i) ψ u =
        signedLeftProfile s α ψ u + signedLeftProfile s β ψ u := by
    intro u
    unfold signedLeftProfile
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsplit_add : ∀ u : ℝ,
      signedSplitWeight s (fun i => α i + β i) ψ u =
        signedSplitWeight s α ψ u + signedSplitWeight s β ψ u := by
    intro u
    unfold signedSplitWeight
    rw [hprof_add u, hprof_add (1 - u)]
    ring
  have hvL_add :
      signedLeftHardyVector s (fun i => α i + β i) ψ (k + 2) (by omega) hab =
        signedLeftHardyVector s α ψ (k + 2) (by omega) hab +
          signedLeftHardyVector s β ψ (k + 2) (by omega) hab := by
    unfold signedLeftHardyVector
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  have hvR_add :
      signedRightHardyVector s (fun i => α i + β i) ψ (k + 2) (by omega) hab =
        signedRightHardyVector s α ψ (k + 2) (by omega) hab +
          signedRightHardyVector s β ψ (k + 2) (by omega) hab := by
    unfold signedRightHardyVector
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  have hint_add :
      ∫ u : ℝ, signedLeftProfile s (fun i => α i + β i) ψ u ^ 2 =
        (∫ u : ℝ, signedLeftProfile s α ψ u ^ 2) +
          (∫ u : ℝ, signedLeftProfile s β ψ u ^ 2) +
          2 * ∫ u : ℝ, signedLeftProfile s α ψ u * signedLeftProfile s β ψ u := by
    have hpt : ∀ u : ℝ, signedLeftProfile s (fun i => α i + β i) ψ u ^ 2 =
        (signedLeftProfile s α ψ u ^ 2 + signedLeftProfile s β ψ u ^ 2) +
          2 * (signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) := by
      intro u; rw [hprof_add u]; ring
    have hi_aa : Integrable (fun u : ℝ => signedLeftProfile s α ψ u ^ 2) := by
      simpa only [sq] using integrable_mul_signedLeftProfile s α α ψ
    have hi_bb : Integrable (fun u : ℝ => signedLeftProfile s β ψ u ^ 2) := by
      simpa only [sq] using integrable_mul_signedLeftProfile s β β ψ
    have hi_ab : Integrable (fun u : ℝ => signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) :=
      integrable_mul_signedLeftProfile s α β ψ
    simp_rw [hpt]
    rw [integral_add (hi_aa.add hi_bb) (hi_ab.const_mul 2), integral_add hi_aa hi_bb,
      integral_const_mul]
  have hcorr_add :
      correlation (signedSplitWeight s (fun i => α i + β i) ψ) (k + 2) =
        correlation (signedSplitWeight s α ψ) (k + 2) +
          correlation (signedSplitWeight s β ψ) (k + 2) +
          2 * bilinearCorrelation (signedSplitWeight s α ψ) (signedSplitWeight s β ψ) (k + 2) := by
    have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    unfold correlation bilinearCorrelation
    have hterm : ∀ p ∈ antidiagonal (k + 2),
        (if p.1.Coprime (k + 2) then
          coefficient (signedSplitWeight s (fun i => α i + β i) ψ) (k + 2) p.1 *
            coefficient (signedSplitWeight s (fun i => α i + β i) ψ) (k + 2) p.2 else 0) =
        (if p.1.Coprime (k + 2) then
          coefficient (signedSplitWeight s α ψ) (k + 2) p.1 *
            coefficient (signedSplitWeight s α ψ) (k + 2) p.2 else 0) +
        (if p.1.Coprime (k + 2) then
          coefficient (signedSplitWeight s β ψ) (k + 2) p.1 *
            coefficient (signedSplitWeight s β ψ) (k + 2) p.2 else 0) +
        2 * (if p.1.Coprime (k + 2) then
          coefficient (signedSplitWeight s α ψ) (k + 2) p.1 *
            coefficient (signedSplitWeight s β ψ) (k + 2) p.2 else 0) := by
      intro p hp
      by_cases hcop : p.1.Coprime (k + 2)
      · rw [if_pos hcop, if_pos hcop, if_pos hcop, if_pos hcop]
        have hp_sum : (p.1 : ℝ) + (p.2 : ℝ) = ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast mem_antidiagonal.mp hp
        have hu_comp : (p.2 : ℝ) / ((k + 2 : ℕ) : ℝ) =
            1 - (p.1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hNr_pos.ne']
          linarith only [hp_sum]
        have hsym_a : signedSplitWeight s α ψ ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            signedSplitWeight s α ψ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          rw [hu_comp, signedSplitWeight_symmetric]
        have hsym_b : signedSplitWeight s β ψ ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            signedSplitWeight s β ψ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
          rw [hu_comp, signedSplitWeight_symmetric]
        unfold coefficient
        rw [hsplit_add ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)),
          hsplit_add ((p.2 : ℝ) / ((k + 2 : ℕ) : ℝ)), hsym_a, hsym_b]
        ring
      · simp [hcop]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hvL_add, hvR_add, hint_add, hcorr_add] at hpol_ab
  let uA := signedLeftHardyVector s α ψ (k + 2) (by omega) hab
  let uB := signedLeftHardyVector s β ψ (k + 2) (by omega) hab
  let wA := signedRightHardyVector s α ψ (k + 2) (by omega) hab
  let wB := signedRightHardyVector s β ψ (k + 2) (by omega) hab
  change _ = 2 * (⟪uA, T wA⟫_ℂ).re at hpol_a
  change _ = 2 * (⟪uB, T wB⟫_ℂ).re at hpol_b
  change _ = 2 * (⟪uA + uB, T (wA + wB)⟫_ℂ).re at hpol_ab
  have hbilin :
      (⟪uA + uB, T (wA + wB)⟫_ℂ).re =
        (⟪uA, T wA⟫_ℂ).re + (⟪uB, T wB⟫_ℂ).re +
          (⟪uA, T wB⟫_ℂ).re + (⟪uB, T wA⟫_ℂ).re := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    ring
  rw [hbilin] at hpol_ab
  linarith only [hpol_a, hpol_b, hpol_ab]

/-- **Exact `L²`-orthogonal `𝔖(k + 2)` main-term annihilation:**
whenever `∫ u, η_α u * η_β u = 0`, the `singularSeries (k + 2)` main term vanishes identically,
isolating `-bilinearCorrelation Φ_α Φ_β (k + 2)`. -/
theorem orthogonalSignedChiral_annihilates_singularSeries
    {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    (horth : (∫ u : ℝ, signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) = 0)
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let T := unconditionalHardyOperator hN ha hab.le hb
    (⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
        T (signedRightHardyVector s β ψ (k + 2) (by omega) hab)⟫_ℂ).re +
      (⟪signedLeftHardyVector s β ψ (k + 2) (by omega) hab,
        T (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re =
      -bilinearCorrelation (signedSplitWeight s α ψ) (signedSplitWeight s β ψ) (k + 2) := by
  dsimp only
  have hpol := asymmetricSignedChiral_symmetrized_polarization s α β ψ hleft hN ha hab hb
  dsimp only at hpol
  rw [horth, mul_zero, zero_mul, zero_sub] at hpol
  exact hpol

/-- **Pure discrete correlation prime-pair extraction via `L²`-orthogonal profiles:**
if `∫ η_α(u) η_β(u) du = 0`, `|η_α| ≤ M_α`, `|η_β| ≤ M_β` (`0 ≤ M_α, M_β`), and
`|Re ⟪V_-(α), T V_+(β)⟫_ℂ + Re ⟪V_-(β), T V_+(α)⟫_ℂ| > 4 M_α M_β (log (k + 2))² / √(k + 2)`,
then `(centralPrimePairs (k + 2)).Nonempty`. -/
theorem centralPrimePairs_nonempty_of_orthogonalSignedChiral
    {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    (horth : (∫ u : ℝ, signedLeftProfile s α ψ u * signedLeftProfile s β ψ u) = 0)
    {M_α M_β : ℝ} (hMα : 0 ≤ M_α) (hMβ : 0 ≤ M_β)
    (hbα : ∀ u : ℝ, |signedLeftProfile s α ψ u| ≤ M_α)
    (hbβ : ∀ u : ℝ, |signedLeftProfile s β ψ u| ≤ M_β)
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    (hgt :
      4 * M_α * M_β * Real.log ((k + 2 : ℕ) : ℝ) ^ 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) <
        |(⟪signedLeftHardyVector s α ψ (k + 2) (by omega) hab,
            unconditionalHardyOperator hN ha hab.le hb
              (signedRightHardyVector s β ψ (k + 2) (by omega) hab)⟫_ℂ).re +
          (⟪signedLeftHardyVector s β ψ (k + 2) (by omega) hab,
            unconditionalHardyOperator hN ha hab.le hb
              (signedRightHardyVector s α ψ (k + 2) (by omega) hab)⟫_ℂ).re|) :
    (centralPrimePairs (k + 2)).Nonempty := by
  let N := k + 2
  let Φ_α := signedSplitWeight s α ψ
  let Φ_β := signedSplitWeight s β ψ
  have hann := orthogonalSignedChiral_annihilates_singularSeries s α β ψ hleft horth hN ha hab hb
  dsimp only at hann
  rw [hann, abs_neg] at hgt
  have hΦα_abs : ∀ u : ℝ, |Φ_α u| ≤ M_α := fun u => by
    dsimp only [Φ_α, signedSplitWeight]
    rcases signedLeftProfile_disjoint_reflect s α ψ hleft u with h0 | h0
    · rw [h0, zero_add]; exact hbα (1 - u)
    · rw [h0, add_zero]; exact hbα u
  have hΦβ_abs : ∀ u : ℝ, |Φ_β u| ≤ M_β := fun u => by
    dsimp only [Φ_β, signedSplitWeight]
    rcases signedLeftProfile_disjoint_reflect s β ψ hleft u with h0 | h0
    · rw [h0, zero_add]; exact hbβ (1 - u)
    · rw [h0, add_zero]; exact hbβ u
  have hMα_pos : 0 < M_α := by
    rcases eq_or_lt_of_le hMα with rfl | hpos
    · have h0 : ∀ u, Φ_α u = 0 := fun u => abs_nonpos_iff.mp (hΦα_abs u)
      have hbc0 : bilinearCorrelation Φ_α Φ_β N = 0 := by simp [bilinearCorrelation, coefficient, h0]
      rw [hbc0] at hgt; norm_num at hgt
    · exact hpos
  have hMβ_pos : 0 < M_β := by
    rcases eq_or_lt_of_le hMβ with rfl | hpos
    · have h0 : ∀ u, Φ_β u = 0 := fun u => abs_nonpos_iff.mp (hΦβ_abs u)
      have hbc0 : bilinearCorrelation Φ_α Φ_β N = 0 := by simp [bilinearCorrelation, coefficient, h0]
      rw [hbc0] at hgt; norm_num at hgt
    · exact hpos
  let Ψ_env : ℝ → ℝ := fun u => max (|Φ_α u| / M_α) (|Φ_β u| / M_β)
  have hval_env : ∀ u : ℝ, Ψ_env u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_trans (div_nonneg (abs_nonneg _) hMα_pos.le) (le_max_left _ _),
      max_le ((div_le_one hMα_pos).mpr (hΦα_abs u)) ((div_le_one hMβ_pos).mpr (hΦβ_abs u))⟩
  have hsupp_split : ∀ (γ : ι → ℝ) (u : ℝ), signedSplitWeight s γ ψ u ≠ 0 →
      u ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro γ u hne
    by_cases h1 : signedLeftProfile s γ ψ u ≠ 0
    · obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hψi : ψ i u ≠ 0 := fun h0 => hci (by simp [h0])
      exact ⟨(hleft i hi hψi).1.le, (hleft i hi hψi).2.le.trans (by norm_num)⟩
    · have h1' : signedLeftProfile s γ ψ u = 0 := not_ne_iff.mp h1
      have h2 : signedLeftProfile s γ ψ (1 - u) ≠ 0 := fun h2' =>
        hne (by simp [signedSplitWeight, h1', h2'])
      obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      have hψi : ψ i (1 - u) ≠ 0 := fun h0 => hci (by simp [h0])
      have hloc := hleft i hi hψi
      exact ⟨by linarith only [hloc.2], by linarith only [hloc.1]⟩
  have hsupp_env : Function.support Ψ_env ⊆ Icc (1 / 3 : ℝ) (2 / 3) := by
    intro u hu
    by_cases ha0 : Φ_α u ≠ 0
    · exact hsupp_split α u ha0
    · have ha0' : Φ_α u = 0 := not_ne_iff.mp ha0
      have hb0 : Φ_β u ≠ 0 := fun hb0' => hu (by simp [Ψ_env, ha0', hb0'])
      exact hsupp_split β u hb0
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hbc_le : |bilinearCorrelation Φ_α Φ_β N| ≤ M_α * M_β * correlation Ψ_env N := by
    unfold bilinearCorrelation correlation
    rw [abs_div, abs_of_pos hNr_pos, mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hNr_pos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hcop : p.1.Coprime N
    · rw [if_pos hcop, if_pos hcop]
      unfold coefficient
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg vonMangoldt_nonneg]
      have hle1 : |Φ_α ((p.1 : ℝ) / (N : ℝ))| ≤ M_α * Ψ_env ((p.1 : ℝ) / (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left
          (le_max_left (|Φ_α ((p.1 : ℝ) / (N : ℝ))| / M_α) _) hMα_pos.le
        rwa [mul_div_cancel₀ _ hMα_pos.ne'] at hm
      have hle2 : |Φ_β ((p.2 : ℝ) / (N : ℝ))| ≤ M_β * Ψ_env ((p.2 : ℝ) / (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left
          (le_max_right _ (|Φ_β ((p.2 : ℝ) / (N : ℝ))| / M_β)) hMβ_pos.le
        rwa [mul_div_cancel₀ _ hMβ_pos.ne'] at hm
      have hm12 := mul_le_mul hle1 hle2 (abs_nonneg _)
        (mul_nonneg hMα_pos.le (hval_env _).1)
      have hmulΛ := mul_le_mul_of_nonneg_left hm12
        (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      linarith only [show (Λ p.1 * |Φ_α ((p.1 : ℝ) / (N : ℝ))|) *
          (Λ p.2 * |Φ_β ((p.2 : ℝ) / (N : ℝ))|) =
          (Λ p.1 * Λ p.2) * (|Φ_α ((p.1 : ℝ) / (N : ℝ))| * |Φ_β ((p.2 : ℝ) / (N : ℝ))|) by ring,
        show M_α * M_β * ((Λ p.1 * Ψ_env ((p.1 : ℝ) / (N : ℝ))) *
          (Λ p.2 * Ψ_env ((p.2 : ℝ) / (N : ℝ)))) =
          (Λ p.1 * Λ p.2) * ((M_α * Ψ_env ((p.1 : ℝ) / (N : ℝ))) *
            (M_β * Ψ_env ((p.2 : ℝ) / (N : ℝ)))) by ring, hmulΛ]
    · simp [hcop]
  have hcorr_gt_scaled :
      (M_α * M_β) * (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ)) <
        (M_α * M_β) * correlation Ψ_env N := by
    calc
      (M_α * M_β) * (4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ))
        = 4 * M_α * M_β * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ) := by ring
      _ < |bilinearCorrelation Φ_α Φ_β N| := hgt
      _ ≤ (M_α * M_β) * correlation Ψ_env N := hbc_le
  have hcorr_gt : 4 * Real.log (N : ℝ) ^ 2 / Real.sqrt (N : ℝ) < correlation Ψ_env N :=
    lt_of_mul_lt_mul_left hcorr_gt_scaled (mul_nonneg hMα_pos.le hMβ_pos.le)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNr_pos
  have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hmulN :
      4 * Real.log (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) < correlation Ψ_env N * (N : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hcorr_gt hNr_pos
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
  have hpp_rem := correlation_mul_le_count_add_primePowers Ψ_env hval_env hsupp_env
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

private lemma intervalIntegral_cs_sq_aux {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), f u * g u) ^ 2 ≤
      (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), f u ^ 2) *
        (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), g u ^ 2) := by
  let A : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), f u ^ 2
  let B : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), g u ^ 2
  let C : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), f u * g u
  have hab : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg (g u)
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have hnn : 0 ≤ ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (f u - t * g u) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
    have hpt : (fun u => (f u - t * g u) ^ 2) =
        fun u => (f u ^ 2 - (2 * t) * (f u * g u)) + t ^ 2 * g u ^ 2 := by
      ext u; ring
    have hi1 : IntervalIntegrable (fun u => f u ^ 2) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
      (hf.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u => f u * g u) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
      (hf.mul hg).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun u => g u ^ 2) volume (1 / 3 : ℝ) (1 / 2 : ℝ) :=
      (hg.pow 2).intervalIntegrable _ _
    rw [hpt, intervalIntegral.integral_add (hi1.sub (hi2.const_mul _)) (hi3.const_mul _),
      intervalIntegral.integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp only [A, B, C]
    linarith only [hnn]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hC0 : C = 0 := by
      by_contra hC_ne
      have h := hquad ((A + 1) / (2 * C))
      rw [← hB0, mul_zero, add_zero] at h
      have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC_ne]
      linarith only [h, hsimp]
    rw [hC0, ← hB0]
    norm_num
  · have h := hquad (C / B)
    have hm := mul_le_mul_of_nonneg_right h hB_pos.le
    have hsimp : (A - 2 * (C / B) * C + (C / B) ^ 2 * B) * B = A * B - C ^ 2 := by
      field_simp [hB_pos.ne']
      ring
    linarith only [hm, hsimp]

/-- **Universal bi-orthogonal cross-norm Cauchy–Schwarz barrier:**
for every `N ≥ 4`, every `0 < a < b`, every finite family `{ψ i}_{i ∈ s}` of (arbitrarily
overlapping) left-chiral profiles, and every pair of real weight vectors `α, β : ι → ℝ`,
`((3 * (2 / 9)^((1 + 2a)/2)) / (16 * ∫ quadEdgeDecay²)) * (2 * |∫_{1/3}^{1/2} η_α(u) η_β(u) du|) * N^(2a)`
is bounded above by `‖V_-(α)‖ * ‖V_+(β)‖ + ‖V_-(β)‖ * ‖V_+(α)‖`. -/
theorem asymmetricSignedChiral_mainTerm_le_cross_norm_sum
    {ι : Type*} (s : Finset ι) (α β : ι → ℝ)
    (ψ : ι → CentralProfile) (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {N : ℕ} (hN : 4 ≤ N) {a b : ℝ} (ha0 : 0 < a) (hab : a < b) :
    ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2)) /
        (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
        (2 * |∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ),
          signedLeftProfile s α ψ u * signedLeftProfile s β ψ u|) *
        (N : ℝ) ^ (2 * a) ≤
      ‖signedLeftHardyVector s α ψ N (by omega) hab‖ *
          ‖signedRightHardyVector s β ψ N (by omega) hab‖ +
        ‖signedLeftHardyVector s β ψ N (by omega) hab‖ *
          ‖signedRightHardyVector s α ψ N (by omega) hab‖ := by
  have hcs_a := complexChiralSpan_cauchy_schwarz_ge_l2Mass_mul_pow s (fun i => (α i : ℂ)) ψ hleft
    hN ha0 hab
  have hcs_b := complexChiralSpan_cauchy_schwarz_ge_l2Mass_mul_pow s (fun i => (β i : ℂ)) ψ hleft
    hN ha0 hab
  simp only [Complex.conj_ofReal] at hcs_a hcs_b
  have hnorm_a : ∀ u : ℝ, ‖∑ i ∈ s, (α i : ℂ) * (ψ i u : ℂ)‖ ^ 2 =
      signedLeftProfile s α ψ u ^ 2 := fun u => by
    have hcast : (∑ i ∈ s, (α i : ℂ) * (ψ i u : ℂ)) = ((signedLeftProfile s α ψ u : ℝ) : ℂ) := by
      unfold signedLeftProfile; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_b : ∀ u : ℝ, ‖∑ i ∈ s, (β i : ℂ) * (ψ i u : ℂ)‖ ^ 2 =
      signedLeftProfile s β ψ u ^ 2 := fun u => by
    have hcast : (∑ i ∈ s, (β i : ℂ) * (ψ i u : ℂ)) = ((signedLeftProfile s β ψ u : ℝ) : ℂ) := by
      unfold signedLeftProfile; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_a] at hcs_a
  simp_rw [hnorm_b] at hcs_b
  change _ ≤ 2 * ‖signedLeftHardyVector s α ψ N (by omega) hab‖ *
    ‖signedRightHardyVector s α ψ N (by omega) hab‖ at hcs_a
  change _ ≤ 2 * ‖signedLeftHardyVector s β ψ N (by omega) hab‖ *
    ‖signedRightHardyVector s β ψ N (by omega) hab‖ at hcs_b
  let K : ℝ :=
    ((3 * (2 / 9 : ℝ) ^ ((1 + 2 * a) / 2)) / (16 * ∫ t : ℝ, quadEdgeDecay t ^ 2)) *
      (N : ℝ) ^ (2 * a)
  have hIQ_nn : 0 ≤ ∫ t : ℝ, quadEdgeDecay t ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hNr_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK_nn : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg
      (div_nonneg (by positivity) (mul_nonneg (by norm_num) hIQ_nn))
      (Real.rpow_nonneg hNr_nn _)
  let Ia : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), signedLeftProfile s α ψ u ^ 2
  let Ib : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), signedLeftProfile s β ψ u ^ 2
  let Iab : ℝ := ∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ),
    signedLeftProfile s α ψ u * signedLeftProfile s β ψ u
  have hIa_nn : 0 ≤ Ia :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hIb_nn : 0 ≤ Ib :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hcontA : Continuous (signedLeftProfile s α ψ) :=
    continuous_finset_sum s fun i _ => continuous_const.mul (ψ i).smooth.continuous
  have hcontB : Continuous (signedLeftProfile s β ψ) :=
    continuous_finset_sum s fun i _ => continuous_const.mul (ψ i).smooth.continuous
  have hcs_int : Iab ^ 2 ≤ Ia * Ib := intervalIntegral_cs_sq_aux hcontA hcontB
  let nLa := ‖signedLeftHardyVector s α ψ N (by omega) hab‖
  let nRa := ‖signedRightHardyVector s α ψ N (by omega) hab‖
  let nLb := ‖signedLeftHardyVector s β ψ N (by omega) hab‖
  let nRb := ‖signedRightHardyVector s β ψ N (by omega) hab‖
  have ha' : K * (2 * Ia) ≤ 2 * nLa * nRa := by
    refine le_trans (le_of_eq ?_) hcs_a
    dsimp only [K, Ia]; ring
  have hb' : K * (2 * Ib) ≤ 2 * nLb * nRb := by
    refine le_trans (le_of_eq ?_) hcs_b
    dsimp only [K, Ib]; ring
  have hprod_le : (K * (2 * |Iab|)) ^ 2 ≤ (nLa * nRb + nLb * nRa) ^ 2 := by
    have hm1 := mul_le_mul ha' hb' (mul_nonneg hK_nn (by linarith only [hIb_nn]))
      (by positivity : 0 ≤ 2 * nLa * nRa)
    have hm2 := mul_le_mul_of_nonneg_left hcs_int (by positivity : 0 ≤ 4 * K ^ 2)
    have habs_sq : |Iab| ^ 2 = Iab ^ 2 := sq_abs Iab
    have hamgm : 4 * (nLa * nRa) * (nLb * nRb) ≤ (nLa * nRb + nLb * nRa) ^ 2 := by
      have hsq : 0 ≤ (nLa * nRb - nLb * nRa) ^ 2 := sq_nonneg _
      linarith only [hsq, show (nLa * nRb + nLb * nRa) ^ 2 - 4 * (nLa * nRa) * (nLb * nRb) =
        (nLa * nRb - nLb * nRa) ^ 2 by ring]
    calc
      (K * (2 * |Iab|)) ^ 2 = 4 * K ^ 2 * |Iab| ^ 2 := by ring
      _ = 4 * K ^ 2 * Iab ^ 2 := by rw [habs_sq]
      _ ≤ 4 * K ^ 2 * (Ia * Ib) := hm2
      _ = (K * (2 * Ia)) * (K * (2 * Ib)) := by ring
      _ ≤ (2 * nLa * nRa) * (2 * nLb * nRb) := hm1
      _ = 4 * (nLa * nRa) * (nLb * nRb) := by ring
      _ ≤ (nLa * nRb + nLb * nRa) ^ 2 := hamgm
  have hlhs_nn : 0 ≤ K * (2 * |Iab|) := mul_nonneg hK_nn (by positivity)
  have hrhs_nn : 0 ≤ nLa * nRb + nLb * nRa := by positivity
  have hle : K * (2 * |Iab|) ≤ nLa * nRb + nLb * nRa := by
    nlinarith only [hprod_le, hlhs_nn, hrhs_nn, mul_nonneg hlhs_nn hrhs_nn]
  refine le_trans (le_of_eq ?_) hle
  dsimp only [K, Iab]
  ring

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_cross_hardy_eq_re
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_disjoint_single_cross_inner_eq_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.disjointChiral_sesquilinear_block_diagonal
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.asymmetricSignedChiral_symmetrized_polarization
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.orthogonalSignedChiral_annihilates_singularSeries
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.centralPrimePairs_nonempty_of_orthogonalSignedChiral
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.asymmetricSignedChiral_mainTerm_le_cross_norm_sum
