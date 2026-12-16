import GaloisForLFunctions.goldbach.OddCharacters.UniversalAdaptiveCauchySchwarzAndGridSampling

/-!
# Cross-Packet Antisymmetry, Disjoint Multi-Packet Chiral Diagonalization, and Euler–Sobolev Grid Pairing Drop

Although `unconditionalHardyOperator` `T_{N, a, b}` on `hardySpace a b` is a globally nonlocal
double-Mellin contour operator, its chiral cross-pairing is strictly local across disjoint spatial
packets:

1. **Exact cross-packet antisymmetry (`chiral_disjoint_cross_pairing_eq_zero`):**
   For every `N = k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every
   pair of support-disjoint left-chiral profiles `ψ₁, ψ₂ : CentralProfile`
   (`∀ x, ψ₁ x = 0 ∨ ψ₂ x = 0`),
   `Re ⟪v_N(ψ₁), T_{N, a, b} v_N(ψ₂.reflect)⟫_ℂ + Re ⟪v_N(ψ₂), T_{N, a, b} v_N(ψ₁.reflect)⟫_ℂ = 0`.

2. **Disjoint multi-packet chiral diagonalization & convex Rayleigh floor
   (`disjointPacketSuperposition_chiral_pairing_eq_sum`,
   `disjointPacketSuperposition_splitMass_eq_sum`,
   `disjointPacketSuperposition_rayleigh_ge_floor`):**
   For any finite family of pairwise support-disjoint left-chiral wavepackets `{ψ i}_{i ∈ s}` and
   amplitudes `c i ∈ [0, 1]`, the superposition `Ψ(x) = ∑ i ∈ s, c i * ψ i x` is an admissible
   left-chiral `CentralProfile` whose chiral contour pairing and split `L²` mass both diagonalize
   with zero off-diagonal interference:
   `2 * Re ⟪v_N(Ψ), T_{N, a, b} v_N(Ψ.reflect)⟫_ℂ = ∑ i ∈ s, c i ^ 2 * (2 * Re ⟪v_N(ψ i), T_{N, a, b} v_N((ψ i).reflect)⟫_ℂ)`
   and `Φ.mass = ∑ i ∈ s, c i ^ 2 * φ_i.mass`. Consequently, no disjoint multi-packet superposition
   can ever lower its mass-normalized Rayleigh pairing below the minimum across its constituent
   packets.

3. **Universal main-term pairing ceiling & quantitative Euler–Sobolev central-grid drop
   (`chiral_pairing_le_mass_mul_singularSeries`,
   `exists_central_grid_witness_chiral_pairing_drop_of_eulerSq_budget`):**
   Nonnegativity of `correlation φ N` imposes the universal ceiling
   `2 * Re ⟪v_N(ψ), T_{N, a, b} v_N(ψ.reflect)⟫_ℂ ≤ φ.mass * 𝔖(N)` (with equality iff
   `correlation φ N = 0`), while under a sub-`(2 / 729) N⁴` Euler–Sobolev budget, the guaranteed
   central grid witness `m ∈ (N / 3, N / 2)` with `ψ(m / N)² ≥ (1 / 24) φ.mass` forces a strict
   quantitative drop `≤ φ.mass * (𝔖(N) - Λ(m) Λ(N - m) / (12 * N))` whenever `m.Coprime N`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open _root_.Complex Set Finset MeasureTheory Filter ArithmeticFunction HTGeometry
open GaloisForLFunctions.Goldbach
open GaloisForLFunctions.Goldbach.LiLiu
open MetaplecticMobiusDescent.Eisenstein
open scoped ComplexConjugate InnerProductSpace Topology ContDiff Classical BigOperators

noncomputable section
set_option autoImplicit false

local instance factTwoNeTopDisjPkt : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

local instance (priority := high) instInnerHardySpaceDisjPkt (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-! ## §1. Cross-Packet Antisymmetry of the Nonlocal Mellin-Contour Operator -/

private lemma toLp_finset_sum_aux {ι : Type*} {μ : Measure ℂ} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (hsum : MemLp (fun z => ∑ i ∈ s, f i z) 2 μ) :
    hsum.toLp (fun z => ∑ i ∈ s, f i z) =
      ∑ i ∈ s.attach, (hf i.1 i.2).toLp (f i.1) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, Finset.attach_empty]
      rw [← MemLp.toLp_zero]
      exact MemLp.toLp_congr hsum MemLp.zero (Eventually.of_forall fun _ => rfl)
  | @insert j t hj ih =>
      have hfj : MemLp (f j) 2 μ := hf j (Finset.mem_insert_self j t)
      have hft_each : ∀ i ∈ t, MemLp (f i) 2 μ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hft_sum : MemLp (fun z => ∑ i ∈ t, f i z) 2 μ :=
        memLp_finset_sum t hft_each
      have hcongr : hsum.toLp (fun z => ∑ i ∈ insert j t, f i z) =
          (hfj.add hft_sum).toLp ((f j) + (fun z => ∑ i ∈ t, f i z)) :=
        MemLp.toLp_congr hsum (hfj.add hft_sum)
          (Eventually.of_forall fun z => Finset.sum_insert hj)
      rw [hcongr, MemLp.toLp_add hfj hft_sum, ih hft_each hft_sum, Finset.attach_insert,
        Finset.sum_insert (by simp [hj]), Finset.sum_image (by intro a _ b _ h; exact Subtype.ext ( by simpa using congrArg Subtype.val h ))]
      rfl

/-- General finite-sum linearity of `chiralHardyVector` whenever `Ψ(x) = ∑ i ∈ s, c i * ψ i x`
pointwise on `ℝ` (including `s = ∅`, where `chiralHardyVector Ψ = 0`). -/
theorem chiralHardyVector_eq_sum_of_apply_eq_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (ψ : ι → CentralProfile) (Ψ : CentralProfile)
    (hΨ : ∀ x : ℝ, Ψ x = ∑ i ∈ s, c i * ψ i x)
    {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    chiralHardyVector Ψ N hN hab =
      ∑ i ∈ s, (c i : ℂ) • chiralHardyVector (ψ i) N hN hab := by
  have hcomp : ∀ u : ℝ, chiralCompanion Ψ u =
      ∑ i ∈ s, (c i : ℂ) * chiralCompanion (ψ i) u := by
    intro u
    simp only [chiralCompanion, Vstar, hΨ u, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmellin : ∀ z : ℂ, mellin (chiralCompanion Ψ) z =
      ∑ i ∈ s, (c i : ℂ) * mellin (chiralCompanion (ψ i)) z := by
    intro z
    have hpt : (fun x : ℝ => (x : ℂ) ^ (z - 1) • chiralCompanion Ψ x) =
        fun x : ℝ => ∑ i ∈ s, (c i : ℂ) * ((x : ℂ) ^ (z - 1) • chiralCompanion (ψ i) x) := by
      ext x
      simp only [hcomp x, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [mellin, hpt]
    rw [integral_finset_sum s fun i _ =>
      (mellin_chiralCompanion_integrable (ψ i) z).const_mul (c i : ℂ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  have htest : ∀ t : ℝ, conj (chiralQuadBoundaryTest Ψ N a t) =
      ∑ i ∈ s, (c i : ℂ) * conj (chiralQuadBoundaryTest (ψ i) N a t) := by
    intro t
    simp only [chiralQuadBoundaryTest, chiralMellinMultiplier, hmellin, Finset.mul_sum,
      Finset.sum_mul, map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  let μ := boundaryMeasure a b
  let g : ι → ℂ → ℂ := fun i =>
    leftLift a (fun t => conj (chiralQuadBoundaryTest (ψ i) N a t))
  have hlift : ∀ z : ℂ, leftLift a (fun t => conj (chiralQuadBoundaryTest Ψ N a t)) z =
      ∑ i ∈ s, (c i : ℂ) * g i z := by
    intro z
    by_cases hz : z.re = a <;> simp [g, leftLift, hz, htest]
  let hmΨ : Measurable (fun t => conj (chiralQuadBoundaryTest Ψ N a t)) :=
    continuous_conj.measurable.comp (chiralQuadBoundaryTest_continuous Ψ hN a).measurable
  let hiΨ := leftLift_memLp hab hmΨ (conjugateChiralQuadBoundaryTest_memLp Ψ hN a)
  let hgi : ∀ i : ι, MemLp (g i) 2 μ := fun i =>
    leftLift_memLp hab
      (continuous_conj.measurable.comp
        (chiralQuadBoundaryTest_continuous (ψ i) hN a).measurable)
      (conjugateChiralQuadBoundaryTest_memLp (ψ i) hN a)
  have hcg : ∀ i ∈ s, MemLp (fun z => (c i : ℂ) * g i z) 2 μ :=
    fun i _ => (hgi i).const_smul (c i : ℂ)
  have hsum_mem : MemLp (fun z => ∑ i ∈ s, (c i : ℂ) * g i z) 2 μ :=
    memLp_finset_sum s hcg
  have htoLp :
      hiΨ.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest Ψ N a t))) =
        ∑ i ∈ s, (c i : ℂ) • (hgi i).toLp (g i) := by
    calc
      hiΨ.toLp (leftLift a (fun t => conj (chiralQuadBoundaryTest Ψ N a t)))
        = hsum_mem.toLp (fun z => ∑ i ∈ s, (c i : ℂ) * g i z) :=
          MemLp.toLp_congr hiΨ hsum_mem (Eventually.of_forall hlift)
      _ = ∑ i ∈ s.attach, (hcg i.1 i.2).toLp (fun z => (c i.1 : ℂ) * g i.1 z) :=
          toLp_finset_sum_aux s (fun i z => (c i : ℂ) * g i z) hcg hsum_mem
      _ = ∑ i ∈ s.attach, (c i.1 : ℂ) • (hgi i.1).toLp (g i.1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← MemLp.toLp_const_smul (c i.1 : ℂ) (hgi i.1)]
          rfl
      _ = ∑ i ∈ s, (c i : ℂ) • (hgi i).toLp (g i) :=
          Finset.sum_attach s fun i => (c i : ℂ) • (hgi i).toLp (g i)
  unfold chiralHardyVector
  change (1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto (hiΨ.toLp _) =
    ∑ i ∈ s, (c i : ℂ) •
      ((1 / (2 * Real.pi) : ℂ) • (hardySpace a b).orthogonalProjectionOnto ((hgi i).toLp (g i)))
  rw [htoLp, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_comm]

private lemma chiralHardyVector_eq_zero_of_forall_zero (Ψ : CentralProfile)
    (h0 : ∀ x : ℝ, Ψ x = 0) {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b) :
    chiralHardyVector Ψ N hN hab = 0 := by
  have h := chiralHardyVector_eq_sum_of_apply_eq_sum (∅ : Finset Unit) (fun _ => 0)
    (fun _ => Ψ) Ψ (fun x => by simp [h0 x]) hN hab
  simpa using h

private lemma splitTestWeight_disjoint_mul_eq_zero
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    (hnz₁ : ∃ x, ψ₁ x ≠ 0) (hnz₂ : ∃ x, ψ₂ x ≠ 0)
    (hdisj : ∀ x : ℝ, ψ₁ x = 0 ∨ ψ₂ x = 0) (u : ℝ) :
    splitTestWeight ψ₁ h₁ hnz₁ u * splitTestWeight ψ₂ h₂ hnz₂ u = 0 := by
  rw [splitTestWeight_apply, splitTestWeight_apply]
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
  have hd1 : ψ₁ u * ψ₂ u = 0 := by
    rcases hdisj u with h | h <;> simp [h]
  have hd2 : ψ₁ (1 - u) * ψ₂ (1 - u) = 0 := by
    rcases hdisj (1 - u) with h | h <;> simp [h]
  calc
    (ψ₁ u + ψ₁ (1 - u)) * (ψ₂ u + ψ₂ (1 - u))
      = ψ₁ u * ψ₂ u + ψ₁ u * ψ₂ (1 - u) + ψ₁ (1 - u) * ψ₂ u + ψ₁ (1 - u) * ψ₂ (1 - u) := by ring
    _ = 0 := by rw [hd1, hcross1, hcross2, hd2]; ring

/-- **Exact cross-packet antisymmetry of `unconditionalHardyOperator`:**
for every `k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every pair of
support-disjoint left-chiral profiles `ψ₁, ψ₂ : CentralProfile`,
`Re ⟪v_N(ψ₁), T v_N(ψ₂.reflect)⟫_ℂ + Re ⟪v_N(ψ₂), T v_N(ψ₁.reflect)⟫_ℂ = 0`. -/
theorem chiral_disjoint_cross_pairing_eq_zero
    {k : ℕ} (hN : 4 ≤ k + 2)
    {ψ₁ ψ₂ : CentralProfile} (h₁ : IsLeftChiral ψ₁) (h₂ : IsLeftChiral ψ₂)
    (hdisj : ∀ x : ℝ, ψ₁ x = 0 ∨ ψ₂ x = 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    (⟪chiralHardyVector ψ₁ (k + 2) (by omega) hab,
        unconditionalHardyOperator hN ha hab.le hb
          (chiralHardyVector ψ₂.reflect (k + 2) (by omega) hab)⟫_ℂ).re +
      (⟪chiralHardyVector ψ₂ (k + 2) (by omega) hab,
        unconditionalHardyOperator hN ha hab.le hb
          (chiralHardyVector ψ₁.reflect (k + 2) (by omega) hab)⟫_ℂ).re = 0 := by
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
      have hφa_eq : ∀ u : ℝ, φa u = (φ₁ u + φ₂ u) / 2 := by
        intro u
        simp only [φa, φ₁, φ₂, splitTestWeight_apply, CentralProfile.avg_apply]
        ring
      have hφa_sq : ∀ u : ℝ, φa u ^ 2 = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 := by
        intro u
        have hmul0 := splitTestWeight_disjoint_mul_eq_zero h₁ h₂ ⟨x₁, hx₁⟩ hnz₂ hdisj u
        change φ₁ u * φ₂ u = 0 at hmul0
        rw [hφa_eq u]
        calc
          ((φ₁ u + φ₂ u) / 2) ^ 2
            = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 +
                (1 / 2 : ℝ) * (φ₁ u * φ₂ u) := by ring
          _ = (1 / 4 : ℝ) * φ₁ u ^ 2 + (1 / 4 : ℝ) * φ₂ u ^ 2 := by rw [hmul0]; ring
      have hmass_eq : φa.mass = (1 / 4 : ℝ) * φ₁.mass + (1 / 4 : ℝ) * φ₂.mass := by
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
        unfold TestWeight.mass
        simp_rw [hφa_sq]
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul]
      have hcorr_eq :
          correlation φa (k + 2) =
            (1 / 4 : ℝ) * correlation φ₁ (k + 2) + (1 / 4 : ℝ) * correlation φ₂ (k + 2) := by
        have hNr_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        unfold correlation
        have hterm : ∀ p ∈ antidiagonal (k + 2),
            (if p.1.Coprime (k + 2) then
              coefficient φa (k + 2) p.1 * coefficient φa (k + 2) p.2 else 0) =
            (1 / 4 : ℝ) * (if p.1.Coprime (k + 2) then
              coefficient φ₁ (k + 2) p.1 * coefficient φ₁ (k + 2) p.2 else 0) +
            (1 / 4 : ℝ) * (if p.1.Coprime (k + 2) then
              coefficient φ₂ (k + 2) p.1 * coefficient φ₂ (k + 2) p.2 else 0) := by
          intro p hp
          by_cases hcop : p.1.Coprime (k + 2)
          · rw [if_pos hcop, if_pos hcop, if_pos hcop]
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
            rw [hsym1, hsym2, hsym_a]
            have hsq := hφa_sq ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))
            calc
              (Λ p.1 * φa ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))) *
                  (Λ p.2 * φa ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)))
                = Λ p.1 * Λ p.2 * φa ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 := by ring
              _ = Λ p.1 * Λ p.2 *
                    ((1 / 4 : ℝ) * φ₁ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 +
                      (1 / 4 : ℝ) * φ₂ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2) := by rw [hsq]
              _ = (1 / 4 : ℝ) * ((Λ p.1 * φ₁ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))) *
                      (Λ p.2 * φ₁ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)))) +
                    (1 / 4 : ℝ) * ((Λ p.1 * φ₂ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ))) *
                      (Λ p.2 * φ₂ ((p.1 : ℝ) / ((k + 2 : ℕ) : ℝ)))) := by ring
          · simp [hcop]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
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
      rw [hexp, hmass_eq, hcorr_eq] at hpola
      linarith only [hpol1, hpol2, hpola]
    · have h0₂ : ∀ x, ψ₂ x = 0 := fun x => not_ne_iff.mp fun hne => hnz₂ ⟨x, hne⟩
      have h0₂r : ∀ x, ψ₂.reflect x = 0 := fun x => h0₂ (1 - x)
      rw [chiralHardyVector_eq_zero_of_forall_zero ψ₂ h0₂ (by omega) hab,
        chiralHardyVector_eq_zero_of_forall_zero ψ₂.reflect h0₂r (by omega) hab]
      simp
  · have h0₁ : ∀ x, ψ₁ x = 0 := fun x => not_ne_iff.mp fun hne => hnz₁ ⟨x, hne⟩
    have h0₁r : ∀ x, ψ₁.reflect x = 0 := fun x => h0₁ (1 - x)
    rw [chiralHardyVector_eq_zero_of_forall_zero ψ₁ h0₁ (by omega) hab,
      chiralHardyVector_eq_zero_of_forall_zero ψ₁.reflect h0₁r (by omega) hab]
    simp

/-! ## §2. Disjoint Multi-Packet Superpositions, Diagonalization, and Convex Rayleigh Floor -/

/-- Superposition `x ↦ ∑ i ∈ s, c i * ψ i x` of a finite family of pairwise support-disjoint
`CentralProfile` packets with amplitudes `c i ∈ [0, 1]`. -/
def disjointPacketSuperposition {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0) :
    CentralProfile where
  toFun x := ∑ i ∈ s, c i * ψ i x
  smooth := ContDiff.sum fun i _ => contDiff_const.mul (ψ i).smooth
  values x := by
    by_cases hex : ∃ i ∈ s, ψ i x ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hex
      have hsum_eq : (∑ i ∈ s, c i * ψ i x) = c i₀ * ψ i₀ x := by
        rw [← Finset.add_sum_erase s _ hi₀]
        have herase : (∑ i ∈ s.erase i₀, c i * ψ i x) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
          have hj_ne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
          rcases hdisj i₀ hi₀ j hj_mem hj_ne x with h0 | h0
          · exact absurd h0 hne
          · simp [h0]
        rw [herase, add_zero]
      rw [hsum_eq]
      exact ⟨mul_nonneg (hc i₀ hi₀).1 ((ψ i₀).values x).1,
        mul_le_one₀ (hc i₀ hi₀).2 ((ψ i₀).values x).1 ((ψ i₀).values x).2⟩
    · have hall0 : ∀ i ∈ s, ψ i x = 0 := fun i hi =>
        not_ne_iff.mp fun hne => hex ⟨i, hi, hne⟩
      have hsum0 : (∑ i ∈ s, c i * ψ i x) = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
      rw [hsum0]
      exact ⟨le_rfl, zero_le_one⟩
  supported := by
    intro x hx
    obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hψi : ψ i x ≠ 0 := fun h0 => hci (by simp [h0])
    exact (ψ i).supported hψi

@[simp]
theorem disjointPacketSuperposition_apply {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0) (x : ℝ) :
    disjointPacketSuperposition s c hc ψ hdisj x = ∑ i ∈ s, c i * ψ i x := rfl

theorem isLeftChiral_disjointPacketSuperposition {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0)
    (hleft : ∀ i ∈ s, IsLeftChiral (ψ i)) :
    IsLeftChiral (disjointPacketSuperposition s c hc ψ hdisj) := by
  intro x hx
  obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hψi : ψ i x ≠ 0 := fun h0 => hci (by simp [h0])
  exact hleft i hi hψi

private lemma sum_bilinear_eq_diag_of_offDiag_antisymm {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (B : ι → ι → ℝ)
    (hanti : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B i j + B j i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, c i * c j * B i j) = ∑ i ∈ s, c i ^ 2 * B i i := by
  let S := ∑ i ∈ s, ∑ j ∈ s, c i * c j * B i j
  have hswap : S = ∑ i ∈ s, ∑ j ∈ s, c j * c i * B j i := by
    dsimp only [S]
    rw [Finset.sum_comm]
  have h2S : 2 * S = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (B i j + B j i) := by
    calc
      2 * S = S + S := two_mul S
      _ = (∑ i ∈ s, ∑ j ∈ s, c i * c j * B i j) +
            (∑ i ∈ s, ∑ j ∈ s, c j * c i * B j i) := by rw [← hswap]
      _ = ∑ i ∈ s, ((∑ j ∈ s, c i * c j * B i j) + (∑ j ∈ s, c j * c i * B j i)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i ∈ s, ∑ j ∈ s, c i * c j * (B i j + B j i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  have hinner : ∀ i ∈ s,
      (∑ j ∈ s, c i * c j * (B i j + B j i)) = 2 * (c i ^ 2 * B i i) := by
    intro i hi
    have hite : ∀ j ∈ s,
        c i * c j * (B i j + B j i) = if j = i then 2 * (c i ^ 2 * B i i) else 0 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        ring
      · rw [if_neg hji, hanti i hi j hj (Ne.symm hji), mul_zero]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' s i]
    simp [hi]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum] at h2S
  linarith only [h2S]

/-- **Exact multi-packet diagonalization of the chiral Mellin-contour pairing:**
for any finite pairwise support-disjoint family `{ψ i}_{i ∈ s}` of left-chiral wavepackets and any
amplitudes `c i ∈ [0, 1]`, all off-diagonal cross-packet terms vanish pairwise, collapsing
`2 * Re ⟪v_N(Ψ), T_{N, a, b} v_N(Ψ.reflect)⟫_ℂ` to `∑ i ∈ s, c i ^ 2 * 2 * Re ⟪v_N(ψ i), T_{N, a, b} v_N((ψ i).reflect)⟫_ℂ`. -/
theorem disjointPacketSuperposition_chiral_pairing_eq_sum
    {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0)
    (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let Ψ := disjointPacketSuperposition s c hc ψ hdisj
    let T := unconditionalHardyOperator hN ha hab.le hb
    2 * (⟪chiralHardyVector Ψ (k + 2) (by omega) hab,
        T (chiralHardyVector Ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re =
      ∑ i ∈ s, c i ^ 2 *
        (2 * (⟪chiralHardyVector (ψ i) (k + 2) (by omega) hab,
            T (chiralHardyVector (ψ i).reflect (k + 2) (by omega) hab)⟫_ℂ).re) := by
  dsimp only
  let Ψ := disjointPacketSuperposition s c hc ψ hdisj
  let T := unconditionalHardyOperator hN ha hab.le hb
  have hvL : chiralHardyVector Ψ (k + 2) (by omega) hab =
      ∑ i ∈ s, (c i : ℂ) • chiralHardyVector (ψ i) (k + 2) (by omega) hab :=
    chiralHardyVector_eq_sum_of_apply_eq_sum s c ψ Ψ (fun _ => rfl) (by omega) hab
  have hvR : chiralHardyVector Ψ.reflect (k + 2) (by omega) hab =
      ∑ j ∈ s, (c j : ℂ) • chiralHardyVector (ψ j).reflect (k + 2) (by omega) hab :=
    chiralHardyVector_eq_sum_of_apply_eq_sum s c (fun j => (ψ j).reflect) Ψ.reflect
      (fun _ => rfl) (by omega) hab
  let u : ι → hardySpace a b := fun i => chiralHardyVector (ψ i) (k + 2) (by omega) hab
  let w : ι → hardySpace a b := fun j => chiralHardyVector (ψ j).reflect (k + 2) (by omega) hab
  let B : ι → ι → ℝ := fun i j => 2 * (⟪u i, T (w j)⟫_ℂ).re
  have hexp :
      2 * (⟪chiralHardyVector Ψ (k + 2) (by omega) hab,
          T (chiralHardyVector Ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * B i j := by
    rw [hvL, hvR, map_sum, sum_inner]
    simp_rw [inner_sum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre_mul : ∀ z : ℂ, (((c i : ℂ) * ((c j : ℂ) * z))).re = c i * c j * z.re := by
      intro z
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    rw [hre_mul]
    dsimp only [B]
    ring
  rw [hexp]
  refine sum_bilinear_eq_diag_of_offDiag_antisymm s c B fun i hi j hj hij => ?_
  have hzero := chiral_disjoint_cross_pairing_eq_zero hN (hleft i hi) (hleft j hj)
    (hdisj i hi j hj hij) ha hab hb
  dsimp only [B, u, w]
  linarith only [hzero]

/-- **Exact quadratic split-mass additivity across disjoint left-chiral packets:**
`(splitTestWeight Ψ).mass = ∑ i ∈ s, c i ^ 2 * (splitTestWeight (ψ i)).mass`. -/
theorem disjointPacketSuperposition_splitMass_eq_sum
    {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0)
    (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    (hnz : ∀ i : ι, ∃ x, ψ i x ≠ 0)
    (hΨ_nz : ∃ x, disjointPacketSuperposition s c hc ψ hdisj x ≠ 0) :
    (splitTestWeight (disjointPacketSuperposition s c hc ψ hdisj)
        (isLeftChiral_disjointPacketSuperposition s c hc ψ hdisj hleft) hΨ_nz).mass =
      ∑ i ∈ s.attach,
        c i.1 ^ 2 * (splitTestWeight (ψ i.1) (hleft i.1 i.2) (hnz i.1)).mass := by
  let Ψ := disjointPacketSuperposition s c hc ψ hdisj
  rw [splitTestWeight_mass Ψ (isLeftChiral_disjointPacketSuperposition s c hc ψ hdisj hleft) hΨ_nz]
  have hpt : ∀ u : ℝ, Ψ u ^ 2 = ∑ i ∈ s, c i ^ 2 * ψ i u ^ 2 := by
    intro u
    change (∑ i ∈ s, c i * ψ i u) ^ 2 = _
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hrow : ∀ j ∈ s, (c i * ψ i u) * (c j * ψ j u) =
        if j = i then c i ^ 2 * ψ i u ^ 2 else 0 := by
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        ring
      · rw [if_neg hji]
        rcases hdisj i hi j hj (Ne.symm hji) u with h0 | h0 <;> simp [h0]
    rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' s i]
    simp [hi]
  have hint_each : ∀ i ∈ s, Integrable (fun u : ℝ => c i ^ 2 * ψ i u ^ 2) := by
    intro i _
    have hc_supp : HasCompactSupport (fun u : ℝ => ψ i u ^ 2) :=
      HasCompactSupport.intro isCompact_Icc fun u hx => by
        have h0 : ψ i u = 0 := Function.notMem_support.mp fun hu => hx ((ψ i).supported hu)
        simp [h0]
    exact (((ψ i).smooth.continuous.pow 2).integrable_of_hasCompactSupport hc_supp).const_mul _
  simp_rw [hpt]
  rw [integral_finset_sum s hint_each, Finset.mul_sum, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, splitTestWeight_mass (ψ i.1) (hleft i.1 i.2) (hnz i.1)]
  ring

/-- **Convex multi-packet Rayleigh lower floor:**
if every constituent sub-packet `ψ i` (`i ∈ s`) satisfies the mass-normalized pairing lower bound
`θ * φ_i.mass ≤ 2 * Re ⟪v_N(ψ i), T_{N, a, b} v_N((ψ i).reflect)⟫_ℂ`, then the disjoint
superposition `Ψ = ∑ i ∈ s, c i * ψ i` satisfies the exact same lower bound
`θ * Φ.mass ≤ 2 * Re ⟪v_N(Ψ), T_{N, a, b} v_N(Ψ.reflect)⟫_ℂ`. -/
theorem disjointPacketSuperposition_rayleigh_ge_floor
    {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ∈ Icc (0 : ℝ) 1)
    (ψ : ι → CentralProfile)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : ℝ, ψ i x = 0 ∨ ψ j x = 0)
    (hleft : ∀ i ∈ s, IsLeftChiral (ψ i))
    (hnz : ∀ i : ι, ∃ x, ψ i x ≠ 0)
    (hΨ_nz : ∃ x, disjointPacketSuperposition s c hc ψ hdisj x ≠ 0)
    {k : ℕ} (hN : 4 ≤ k + 2)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2)
    {θ : ℝ}
    (hfloor : ∀ i : {x // x ∈ s},
      θ * (splitTestWeight (ψ i.1) (hleft i.1 i.2) (hnz i.1)).mass ≤
        2 * (⟪chiralHardyVector (ψ i.1) (k + 2) (by omega) hab,
            unconditionalHardyOperator hN ha hab.le hb
              (chiralHardyVector (ψ i.1).reflect (k + 2) (by omega) hab)⟫_ℂ).re) :
    θ * (splitTestWeight (disjointPacketSuperposition s c hc ψ hdisj)
        (isLeftChiral_disjointPacketSuperposition s c hc ψ hdisj hleft) hΨ_nz).mass ≤
      2 * (⟪chiralHardyVector (disjointPacketSuperposition s c hc ψ hdisj) (k + 2) (by omega) hab,
          unconditionalHardyOperator hN ha hab.le hb
            (chiralHardyVector (disjointPacketSuperposition s c hc ψ hdisj).reflect
              (k + 2) (by omega) hab)⟫_ℂ).re := by
  rw [disjointPacketSuperposition_splitMass_eq_sum s c hc ψ hdisj hleft hnz hΨ_nz,
    disjointPacketSuperposition_chiral_pairing_eq_sum s c hc ψ hdisj hleft hN ha hab hb,
    Finset.mul_sum, ← Finset.sum_attach s]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := mul_le_mul_of_nonneg_left (hfloor i) (sq_nonneg (c i.1))
  linarith only [hm]

/-! ## §3. Universal Main-Term Pairing Ceiling and Quantitative Euler–Sobolev Central-Grid Drop -/

private lemma correlation_nonneg_of_testWeight (φ : TestWeight) (N : ℕ) :
    0 ≤ correlation φ N := by
  unfold correlation
  refine div_nonneg (Finset.sum_nonneg fun p _ => ?_) (Nat.cast_nonneg N)
  split_ifs
  · unfold coefficient
    exact mul_nonneg
      (mul_nonneg vonMangoldt_nonneg (φ.values _).1)
      (mul_nonneg vonMangoldt_nonneg (φ.values _).1)
  · exact le_rfl

/-- **Universal main-term chiral pairing ceiling:**
for every `k + 2 ≥ 4`, every Stage-2 substrip `stage2StripEdge < a < b < 1 / 2`, and every nonzero
left-chiral `ψ : CentralProfile` (`φ = splitTestWeight ψ`),
`2 * Re ⟪v_{k+2}(ψ), T_{k+2, a, b} v_{k+2}(ψ.reflect)⟫_ℂ ≤ φ.mass * singularSeries (k + 2)`,
with equality if and only if `correlation φ (k + 2) = 0`. -/
theorem chiral_pairing_le_mass_mul_singularSeries
    {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let T := unconditionalHardyOperator hN ha hab.le hb
    2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
        T (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re ≤
      φ.mass * singularSeries (k + 2) ∧
    (2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
        T (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re =
      φ.mass * singularSeries (k + 2) ↔ correlation φ (k + 2) = 0) := by
  dsimp only
  let φ := splitTestWeight ψ hleft hnz
  have hpol := chiral_goldbach_polarization hN hleft hnz ha hab hb
  change φ.mass * singularSeries (k + 2) - correlation φ (k + 2) = _ at hpol
  have hnn := correlation_nonneg_of_testWeight φ (k + 2)
  refine ⟨by linarith only [hpol, hnn], ?_⟩
  constructor <;> intro h <;> linarith only [hpol, h]

/-- **Quantitative Euler–Sobolev central-grid pairing drop:**
under a sub-`(2 / 729) (k + 2)⁴` Euler–Sobolev budget, every nonzero left-chiral profile `ψ`
possesses a strictly central integer witness `m` (`k + 2 < 3 * m` and `2 * m < k + 2`) with
`(1 / 24) φ.mass ≤ ψ(m / (k + 2))²` such that whenever `m.Coprime (k + 2)`,
`2 * Re ⟪v_{k+2}(ψ), T_{k+2, a, b} v_{k+2}(ψ.reflect)⟫_ℂ ≤ φ.mass * (𝔖(k + 2) - Λ(m) Λ(k + 2 - m) / (12 * (k + 2)))`. -/
theorem exists_central_grid_witness_chiral_pairing_drop_of_eulerSq_budget
    {k : ℕ} (hN : 4 ≤ k + 2) {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    (hbudget :
      (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), (realEulerSqCompanion ψ u) ^ 2) ≤
        (2 / 729 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ 4) *
          (∫ u in (1 / 3 : ℝ)..(1 / 2 : ℝ), ψ u ^ 2))
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    let φ := splitTestWeight ψ hleft hnz
    let T := unconditionalHardyOperator hN ha hab.le hb
    ∃ m : ℕ, k + 2 < 3 * m ∧ 2 * m < k + 2 ∧
      (1 / 24 : ℝ) * φ.mass ≤ ψ ((m : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 ∧
      (m.Coprime (k + 2) →
        2 * (⟪chiralHardyVector ψ (k + 2) (by omega) hab,
            T (chiralHardyVector ψ.reflect (k + 2) (by omega) hab)⟫_ℂ).re ≤
          φ.mass * (singularSeries (k + 2) -
            Λ m * Λ (k + 2 - m) / (12 * ((k + 2 : ℕ) : ℝ)))) := by
  dsimp only
  let N := k + 2
  let φ := splitTestWeight ψ hleft hnz
  obtain ⟨m, hm_lo, hm_hi, hm_ge⟩ :=
    exists_central_grid_sample_ge_of_eulerSq_budget (by omega : 1 ≤ N) ψ hleft hnz hbudget
  refine ⟨m, hm_lo, hm_hi, hm_ge, fun hcop => ?_⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_le : m ≤ N := by omega
  have hne_pair : (m, N - m) ≠ (N - m, m) := by
    intro heq
    have : m = N - m := congrArg Prod.fst heq
    omega
  have hmem1 : (m, N - m) ∈ antidiagonal N := mem_antidiagonal.mpr (Nat.add_sub_of_le hm_le)
  have hmem2 : (N - m, m) ∈ antidiagonal N := mem_antidiagonal.mpr (Nat.sub_add_cancel hm_le)
  have hcop2 : (N - m).Coprime N := by
    have hprod := (product_coprime_iff (Nat.sub_add_cancel hm_le)).mp
    apply hprod
    rw [Nat.mul_comm]
    exact (product_coprime_iff (Nat.add_sub_of_le hm_le)).mpr hcop
  have hφ_ge_ψ : ψ ((m : ℝ) / (N : ℝ)) ≤ φ ((m : ℝ) / (N : ℝ)) := by
    rw [splitTestWeight_apply]
    linarith only [(ψ.values (1 - (m : ℝ) / (N : ℝ))).1]
  have hφ_comp : φ (((N - m : ℕ) : ℝ) / (N : ℝ)) = φ ((m : ℝ) / (N : ℝ)) := by
    have hsub : (((N - m : ℕ) : ℝ) / (N : ℝ)) = 1 - (m : ℝ) / (N : ℝ) := by
      rw [Nat.cast_sub hm_le]
      field_simp [hNr_pos.ne']
    rw [hsub, φ.symmetric]
  have hψ_sq_le : ψ ((m : ℝ) / (N : ℝ)) ^ 2 ≤ φ ((m : ℝ) / (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (ψ.values _).1 hφ_ge_ψ 2
  have hterm_ge : (1 / 24 : ℝ) * φ.mass * (Λ m * Λ (N - m)) ≤
      coefficient φ N m * coefficient φ N (N - m) := by
    unfold coefficient
    rw [hφ_comp]
    calc
      (1 / 24 : ℝ) * φ.mass * (Λ m * Λ (N - m))
        ≤ ψ ((m : ℝ) / (N : ℝ)) ^ 2 * (Λ m * Λ (N - m)) :=
          mul_le_mul_of_nonneg_right hm_ge (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      _ ≤ φ ((m : ℝ) / (N : ℝ)) ^ 2 * (Λ m * Λ (N - m)) :=
          mul_le_mul_of_nonneg_right hψ_sq_le (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      _ = (Λ m * φ ((m : ℝ) / (N : ℝ))) * (Λ (N - m) * φ ((m : ℝ) / (N : ℝ))) := by ring
  let pairSet : Finset (ℕ × ℕ) := {(m, N - m), (N - m, m)}
  have hsub_anti : pairSet ⊆ antidiagonal N := by
    intro p hp
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hsum_ge :
      2 * ((1 / 24 : ℝ) * φ.mass * (Λ m * Λ (N - m))) ≤
        ∑ p ∈ antidiagonal N,
          if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0 := by
    have hsub_le :
        (∑ p ∈ pairSet,
            if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0) ≤
          ∑ p ∈ antidiagonal N,
            if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_anti fun p _ _ => ?_
      split_ifs
      · unfold coefficient
        exact mul_nonneg
          (mul_nonneg vonMangoldt_nonneg (φ.values _).1)
          (mul_nonneg vonMangoldt_nonneg (φ.values _).1)
      · exact le_rfl
    have heval :
        (∑ p ∈ pairSet,
            if p.1.Coprime N then coefficient φ N p.1 * coefficient φ N p.2 else 0) =
          2 * (coefficient φ N m * coefficient φ N (N - m)) := by
      dsimp only [pairSet]
      rw [Finset.sum_pair hne_pair, if_pos hcop, if_pos hcop2]
      ring
    linarith only [hsub_le, heval, hterm_ge]
  have hcorr_ge :
      φ.mass * (Λ m * Λ (N - m) / (12 * (N : ℝ))) ≤ correlation φ N := by
    unfold correlation
    have hdiv := div_le_div_of_nonneg_right hsum_ge hNr_pos.le
    refine le_trans (le_of_eq ?_) hdiv
    ring
  have hpol := chiral_goldbach_polarization hN hleft hnz ha hab hb
  change φ.mass * singularSeries N - correlation φ N = _ at hpol
  linarith only [hpol, hcorr_ge]

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiralHardyVector_eq_sum_of_apply_eq_sum
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_disjoint_cross_pairing_eq_zero
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.disjointPacketSuperposition_chiral_pairing_eq_sum
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.disjointPacketSuperposition_splitMass_eq_sum
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.disjointPacketSuperposition_rayleigh_ge_floor
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.chiral_pairing_le_mass_mul_singularSeries
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_central_grid_witness_chiral_pairing_drop_of_eulerSq_budget
