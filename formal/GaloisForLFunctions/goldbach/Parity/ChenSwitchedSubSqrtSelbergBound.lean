import GaloisForLFunctions.goldbach.Parity.BonferroniSingletonCollapseAndChenSwitching
import GaloisForLFunctions.goldbach.Parity.BuchstabMoebiusDilationDuality
import GaloisForLFunctions.RHTower.Sieve.PrimeDilationFullSieve
import GaloisForLFunctions.RHTower.Sieve.SelbergRemainderSum

/-!
# Two-Dimensional Selberg Fibre Bound for Sub-`√M` Semiprime Complements, `Route DIL` Positivity Criterion, and Mixed-Semiprime Harmonic Mass Separation

In `BonferroniSingletonCollapseAndChenSwitching`, Chen fibre switching identified the sub-`√M`
semiprime Goldbach complement defect with the sum over `q₁ ∈ subSqrtPrimeShell M z` of two-form
prime-pair counts `#{q₂ ∈ (q₁, ⌊√M⌋] prime : (M - q₁ * q₂).Prime}`. Can a two-dimensional Selberg
upper-bound sieve across the switched fibres show that sub-`√M` semiprime complements — or mixed
semiprime complements `z ≤ q₁ ≤ ⌊√M⌋ < q₂ < M / q₁` — are subdominant to the Goldbach main term
`Θ(𝔖(M) M / (log M)²)`?

This module establishes an exact logarithmic scale separation between the two semiprime classes:

1. **Automatic large-complement floor, `q₁`-independent root count, and per-fibre 2D Selberg bound
   (`sqrt_le_sub_mul_of_mem_subSqrtFibre`, `chenFibre_rootCount_eq`,
   `card_chenFibre_primePair_le`):**
   Every `q₂ ∈ (q₁, ⌊√M⌋]` satisfies `q₁ * q₂ + ⌊√M⌋ ≤ M`, so both `q₂` and `M - q₁ * q₂` exceed
   every sifting prime `p ≤ h < z ≤ q₁` with zero small-complement exceptions. Moreover, whenever
   `gcd(q₁, e) = 1`, the congruence `r (M - q₁ r) ≡ 0 (mod e)` has the exact `q₁`-independent
   Goldbach pair root count `quadraticCongruenceRootCountTotal e M`.

2. **Unconditional `O(𝔖(M) M / (log M)³)` sub-`√M` semiprime bound and `Route DIL` positivity
   criterion (`card_subSqrtSemiprime_complements_le_selberg`,
   `exists_prime_pair_of_moebiusDilationMajorant_gt_selberg`):**
   Summing the `q₁`-independent Mertens–Rankin Selberg denominator across `subSqrtPrimeShell M z`
   bounds `#{p < M prime : IsSubSqrtSemiprime M z (M - p)}` unconditionally by
   `(∑_{q₁} (⌊√M⌋ - q₁)) / ((1 / 2) exp(mertensS h - mertensS P₁)² ∏_{p ∣ M} ((p - 1) / p))`
   plus `P_{M, z} * z_sieve * 6^(log z_sieve / log P₁)`. Combined with
   `moebius_subSqrtOmega_sub_one_eq`, any lower bound on the `Route DIL` Möbius-dilation sum
   exceeding this cubic-logarithm bound certifies a Goldbach prime pair `p + q = M`.

3. **Mixed-semiprime Chen switching and harmonic fibre-mass obstruction
   (`card_mixedSemiprime_complements_eq_fibre_sum`, `sum_subSqrt_fibre_length_le`,
   `sum_mixed_fibre_length_ge`):**
   Mixed-semiprime complements switch bijectively onto fibres `q₂ ∈ (⌊√M⌋, (M - 1) / q₁]`, whose
   total sifted interval mass satisfies
   `∑_{q₁} (((M - 1) / q₁) - ⌊√M⌋) ≥ M * (∑_{q₁} 1 / q₁) - P_{M, z} * (⌊√M⌋ + 1)`, retaining full
   `Θ(M)` harmonic mass at polynomial roughness `z = M^α` (`0 < α < 1 / 2`) rather than the
   `O(M / log M)` sub-`√M` mass `P_{M, z} * (⌊√M⌋ - z)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open ArithmeticFunction Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Large-Complement Floor, `q₁`-Independent Root Density, and Per-Fibre 2D Selberg Bound -/

/-- On every sub-`√M` Chen fibre `q₂ ∈ (q₁, ⌊√M⌋]`, `q₁ * q₂ + ⌊√M⌋ ≤ M`, so the Goldbach
complement `M - q₁ * q₂` is automatically at least `⌊√M⌋`. -/
theorem sqrt_le_sub_mul_of_mem_subSqrtFibre {M q₁ q₂ : ℕ}
    (hq₂ : q₂ ∈ Finset.Ioc q₁ (Nat.sqrt M)) :
    q₁ * q₂ + Nat.sqrt M ≤ M ∧ Nat.sqrt M ≤ M - q₁ * q₂ := by
  obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hq₂
  have h1 : q₁ * q₂ ≤ q₁ * Nat.sqrt M := Nat.mul_le_mul_left q₁ hle
  have h2 : q₁ * Nat.sqrt M + Nat.sqrt M = (q₁ + 1) * Nat.sqrt M := by ring
  have h3 : (q₁ + 1) * Nat.sqrt M ≤ Nat.sqrt M * Nat.sqrt M :=
    Nat.mul_le_mul_right (Nat.sqrt M) (by omega)
  have h4 : Nat.sqrt M * Nat.sqrt M ≤ M := Nat.sqrt_le M
  have hsum : q₁ * q₂ + Nat.sqrt M ≤ M := by omega
  exact ⟨hsum, by omega⟩

/-- Away from primes dividing `q₁`, the Chen-switched two-form congruence
`r * (M - q₁ * r) ≡ 0 (mod e)` has the exact `q₁`-independent Goldbach pair root count
`quadraticCongruenceRootCountTotal e M`. -/
theorem chenFibre_rootCount_eq {e : ℕ} (he : 0 < e) (M q₁ : ℕ) (hcop : Nat.Coprime q₁ e) :
    ((Finset.range e).filter (fun r =>
      (r : ZMod e) * ((M : ZMod e) - (q₁ : ZMod e) * (r : ZMod e)) = 0)).card =
      RHTower.Sieve.quadraticCongruenceRootCountTotal e (M : ℤ) := by
  letI : NeZero e := ⟨he.ne'⟩
  let u : (ZMod e)ˣ := ZMod.unitOfCoprime q₁ hcop
  let f : ZMod e ≃ ZMod e := {
    toFun := fun x => (u : ZMod e) * x - (M : ZMod e)
    invFun := fun y => (↑(u⁻¹) : ZMod e) * (y + (M : ZMod e))
    left_inv := by intro x; simp [← mul_assoc]
    right_inv := by intro y; simp [← mul_assoc] }
  have hfactor (x : ZMod e) :
      f x * (f x + ((M : ℤ) : ZMod e)) =
        (↑(-u) : ZMod e) * (x * ((M : ZMod e) - (q₁ : ZMod e) * x)) := by
    have hu : (u : ZMod e) = (q₁ : ZMod e) := ZMod.coe_unitOfCoprime q₁ hcop
    dsimp [f]
    rw [Units.val_neg, hu, Int.cast_natCast]
    ring
  have hiff (x : ZMod e) :
      x * ((M : ZMod e) - (q₁ : ZMod e) * x) = 0 ↔
        f x * (f x + ((M : ℤ) : ZMod e)) = 0 := by
    rw [hfactor, Units.mul_right_eq_zero]
  let E : {x : ZMod e // x * ((M : ZMod e) - (q₁ : ZMod e) * x) = 0} ≃
      RHTower.Sieve.quadraticCongruenceRoots e (M : ℤ) := {
    toFun := fun x => ⟨f x, (hiff x).mp x.property⟩
    invFun := fun y => ⟨f.symm y.val, (hiff (f.symm y.val)).mpr (by
      rw [f.apply_symm_apply]; exact y.property)⟩
    left_inv := by intro x; apply Subtype.ext; exact f.symm_apply_apply x
    right_inv := by intro y; apply Subtype.ext; exact f.apply_symm_apply y.val }
  have hcard :
      ((Finset.range e).filter (fun r =>
        (r : ZMod e) * ((M : ZMod e) - (q₁ : ZMod e) * (r : ZMod e)) = 0)).card =
      (Finset.univ.filter (fun x : ZMod e =>
        x * ((M : ZMod e) - (q₁ : ZMod e) * x) = 0)).card := by
    refine Finset.card_nbij' (fun r => (r : ZMod e)) (fun x => x.val) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr.2
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt x, ?_⟩
      simpa only [ZMod.natCast_zmod_val] using hx
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      exact ZMod.val_cast_of_lt hr.1
    · intro x _
      exact ZMod.natCast_zmod_val x
  rw [hcard, ← Fintype.card_subtype,
    RHTower.Sieve.quadraticCongruenceRootCountTotal_of_ne_zero he.ne',
    RHTower.Sieve.quadraticCongruenceRootCount]
  exact Fintype.card_congr E

private lemma chenFibre_shifted_rootCount_eq {e : ℕ} (he : 0 < e) (M q₁ : ℕ)
    (hcop : Nat.Coprime q₁ e) :
    ((Finset.range e).filter (fun n =>
      ((q₁ + n : ℕ) : ZMod e) * ((M : ZMod e) - (q₁ : ZMod e) * ((q₁ + n : ℕ) : ZMod e)) = 0)).card =
      RHTower.Sieve.quadraticCongruenceRootCountTotal e (M : ℤ) := by
  letI : NeZero e := ⟨he.ne'⟩
  rw [← chenFibre_rootCount_eq he M q₁ hcop]
  refine Finset.card_nbij'
    (fun n => ((q₁ : ZMod e) + (n : ZMod e)).val)
    (fun r => ((r : ZMod e) - (q₁ : ZMod e)).val) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    refine ⟨ZMod.val_lt _, ?_⟩
    simpa only [ZMod.natCast_zmod_val, Nat.cast_add] using hn.2
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨ZMod.val_lt _, ?_⟩
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel] using hr.2
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [ZMod.natCast_zmod_val, add_sub_cancel_left, ZMod.val_cast_of_lt hn.1]
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    simp only [ZMod.natCast_zmod_val, add_sub_cancel, ZMod.val_cast_of_lt hr.1]

private lemma sum_image_card_filter_ite (S : Finset ℕ) (g : ℕ → ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ v ∈ S.image g, if P v then ((S.filter (fun x => g x = v)).card : ℝ) else 0) =
      ((S.filter (fun x => P (g x))).card : ℝ) := by
  have h1 :
      (∑ v ∈ S.image g, if P v then ((S.filter (fun x => g x = v)).card : ℝ) else 0) =
        ∑ v ∈ S.image g, ∑ x ∈ S.filter (fun x => g x = v), (if P (g x) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcongr :
        (∑ x ∈ S.filter (fun x => g x = v), (if P (g x) then (1 : ℝ) else 0)) =
          ∑ _x ∈ S.filter (fun x => g x = v), (if P v then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> ring
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx),
    Finset.sum_boole]

/-- Fiberwise multiplicity-weighted two-dimensional Selberg sieve on `q₂ ∈ (q₁, ⌊√M⌋]` for the
two-form product `q₂ * (M - q₁ * q₂)`. -/
private def chenFibreSieve (M q₁ : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) (h : ℕ) {z_sieve : ℝ}
    (hz_sieve : 1 ≤ z_sieve) : SelbergSieve :=
  { RHTower.Sieve.roughPairSieve ((Nat.sqrt M - q₁ : ℕ) : ℝ) hP₁ h M hz_sieve with
    support := (Finset.Ioc q₁ (Nat.sqrt M)).image (fun q₂ => q₂ * (M - q₁ * q₂))
    weights := fun v =>
      (((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ => q₂ * (M - q₁ * q₂) = v)).card : ℝ)
    weights_nonneg := fun _ => Nat.cast_nonneg _ }

private lemma chenFibreSieve_boundingSum_eq (M q₁ : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) (h : ℕ)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve) :
    SelbergSieve.selbergBoundingSum (chenFibreSieve M q₁ hP₁ h hz_sieve) =
      SelbergSieve.selbergBoundingSum (RHTower.Sieve.roughPairSieve 0 hP₁ h M hz_sieve) := rfl

private lemma chenFibreSieve_multSum (M q₁ : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) (h : ℕ)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve) (e : ℕ) :
    BoundingSieve.multSum (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) e =
      (((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ => e ∣ q₂ * (M - q₁ * q₂))).card : ℝ) :=
  sum_image_card_filter_ite (Finset.Ioc q₁ (Nat.sqrt M)) (fun q₂ => q₂ * (M - q₁ * q₂)) (e ∣ ·)

private lemma chenFibreSieve_siftedSum (M q₁ : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) (h : ℕ)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve) :
    BoundingSieve.siftedSum (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) =
      (((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ =>
        Nat.Coprime (RHTower.Sieve.rangePrimorial P₁ h) (q₂ * (M - q₁ * q₂)))).card : ℝ) :=
  sum_image_card_filter_ite (Finset.Ioc q₁ (Nat.sqrt M)) (fun q₂ => q₂ * (M - q₁ * q₂))
    (Nat.Coprime (RHTower.Sieve.rangePrimorial P₁ h))

private lemma card_Ioc_dvd_chenFibre_eq_Icc (M q₁ e : ℕ) :
    ((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ => e ∣ q₂ * (M - q₁ * q₂))).card =
      ((Finset.Icc 1 (Nat.sqrt M - q₁)).filter (fun n =>
        ((q₁ + n : ℕ) : ZMod e) *
          ((M : ZMod e) - (q₁ : ZMod e) * ((q₁ + n : ℕ) : ZMod e)) = 0)).card := by
  refine Finset.card_nbij' (fun q₂ => q₂ - q₁) (fun n => q₁ + n) ?_ ?_ ?_ ?_
  · intro q₂ hq₂
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₂ ⊢
    obtain ⟨hmem, hdvd⟩ := hq₂
    obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hprod_le : q₁ * q₂ ≤ M := by
      have hfl := (sqrt_le_sub_mul_of_mem_subSqrtFibre hmem).1
      omega
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hadd : q₁ + (q₂ - q₁) = q₂ := by omega
    rw [hadd]
    have hz : ((q₂ * (M - q₁ * q₂) : ℕ) : ZMod e) = 0 :=
      (ZMod.natCast_eq_zero_iff _ e).mpr hdvd
    rwa [Nat.cast_mul, Nat.cast_sub hprod_le, Nat.cast_mul] at hz
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter] at hn ⊢
    obtain ⟨hmem, hz⟩ := hn
    obtain ⟨hn1, hnL⟩ := Finset.mem_Icc.mp hmem
    have hIoc : q₁ + n ∈ Finset.Ioc q₁ (Nat.sqrt M) :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hprod_le : q₁ * (q₁ + n) ≤ M := by
      have hfl := (sqrt_le_sub_mul_of_mem_subSqrtFibre hIoc).1
      omega
    refine ⟨hIoc, (ZMod.natCast_eq_zero_iff _ e).mp ?_⟩
    rwa [Nat.cast_mul, Nat.cast_sub hprod_le, Nat.cast_mul]
  · intro q₂ hq₂
    have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1
    omega
  · intro n _
    omega

private lemma chenFibreSieve_remainder_le (M q₁ : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) (h : ℕ)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve)
    {e : ℕ} (he : e ∣ RHTower.Sieve.rangePrimorial P₁ h) (hcop : Nat.Coprime q₁ e) :
    |BoundingSieve.rem (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) e| ≤
      (2 : ℝ) ^ e.primeFactors.card := by
  have hsq : Squarefree e :=
    (RHTower.Sieve.rangePrimorial_squarefree P₁ h).squarefree_of_dvd he
  have he0 : 0 < e := Nat.pos_of_ne_zero hsq.ne_zero
  let P (n : ℕ) : Prop :=
    ((q₁ + n : ℕ) : ZMod e) * ((M : ZMod e) - (q₁ : ZMod e) * ((q₁ + n : ℕ) : ZMod e)) = 0
  let S : Finset ℕ := (Finset.range e).filter P
  have hper : ∀ m n : ℕ, m % e = n % e → (P m ↔ P n) := by
    intro m n hmn
    have hcast : (m : ZMod e) = (n : ZMod e) :=
      (ZMod.natCast_eq_natCast_iff m n e).mpr hmn
    dsimp only [P]
    simp only [Nat.cast_add, hcast]
  let L : ℕ := Nat.sqrt M - q₁
  have hsplit := RHTower.Sieve.card_filter_eq_sum_residues he0 L P hper
  have hcast :
      (((Finset.Icc 1 L).filter P).card : ℝ) =
        ∑ r ∈ S, (((Finset.Icc 1 L).filter (fun n => n % e = r)).card : ℝ) := by
    exact_mod_cast hsplit
  have herr :
      |(((Finset.Icc 1 L).filter P).card : ℝ) - (S.card : ℝ) / e * (L : ℝ)| ≤ (S.card : ℝ) := by
    rw [hcast]
    have heq : (S.card : ℝ) / e * (L : ℝ) = ∑ _r ∈ S, (L : ℝ) / e := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [heq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ r ∈ S, |(((Finset.Icc 1 L).filter (fun n => n % e = r)).card : ℝ) - (L : ℝ) / e|)
          ≤ ∑ _r ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' := (Finset.mem_filter.mp hr).1
            have hu := RHTower.Sieve.card_residue_class_le he0 L r
            have hl := RHTower.Sieve.card_residue_class_ge he0 L (Finset.mem_range.mp hr')
            rw [abs_le]
            exact ⟨by linarith only [hl], by linarith only [hu]⟩
      _ = (S.card : ℝ) := by simp
  have hS_eq : S.card = RHTower.Sieve.quadraticCongruenceRootCountTotal e (M : ℤ) :=
    chenFibre_shifted_rootCount_eq he0 M q₁ hcop
  have hnu_eq : RHTower.Sieve.pairNu M e = (S.card : ℝ) / e := by
    rw [hS_eq]
    have h1 := RHTower.Sieve.pairNu_eq_rootDensity hsq M
    simpa only [Nat.cast_id] using h1
  change |BoundingSieve.multSum (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) e -
    RHTower.Sieve.pairNu M e * ((L : ℕ) : ℝ)| ≤ _
  rw [chenFibreSieve_multSum M q₁ hP₁ h hz_sieve e, card_Ioc_dvd_chenFibre_eq_Icc M q₁ e, hnu_eq]
  refine herr.trans ?_
  rw [hS_eq]
  simpa only [Int.natAbs_natCast] using RHTower.Sieve.rootCount_le_two_pow hsq M

/-- **Per-fibre two-dimensional Selberg bound on Chen-switched sub-`√M` prime pairs:**
whenever `2 ≤ P₁`, `h < z`, `1 ≤ z_sieve`, and `q₁ ∈ subSqrtPrimeShell M z`, the prime-pair count
`#{q₂ ∈ (q₁, ⌊√M⌋] prime : (M - q₁ * q₂).Prime}` is bounded above with the `q₁`-independent
Goldbach pair denominator `selbergBoundingSum (roughPairSieve 0 hP₁ h M hz_sieve)`. -/
theorem card_chenFibre_primePair_le (M z : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁) {h : ℕ} (hhz : h < z)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve) {q₁ : ℕ} (hq₁ : q₁ ∈ subSqrtPrimeShell M z) :
    (((Finset.Ioc q₁ (Nat.sqrt M)).filter
      (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ) ≤
      ((Nat.sqrt M - q₁ : ℕ) : ℝ) /
        SelbergSieve.selbergBoundingSum (RHTower.Sieve.roughPairSieve 0 hP₁ h M hz_sieve) +
      ∑ e ∈ (RHTower.Sieve.rangePrimorial P₁ h).divisors,
        if (e : ℝ) ≤ z_sieve then (6 : ℝ) ^ e.primeFactors.card else 0 := by
  obtain ⟨hq₁_Icc, hq₁_prime⟩ := Finset.mem_filter.mp hq₁
  obtain ⟨hzq₁, _⟩ := Finset.mem_Icc.mp hq₁_Icc
  have hcop_prim : Nat.Coprime q₁ (RHTower.Sieve.rangePrimorial P₁ h) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    have hpp : p.Prime := RHTower.Sieve.rangePrimes_prime hp
    refine hq₁_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have heq : q₁ = p := (Nat.prime_dvd_prime_iff_eq hq₁_prime hpp).mp hdvd
    rw [RHTower.Sieve.rangePrimes, Finset.mem_filter, Finset.mem_Icc] at hp
    omega
  have hsub :
      (((Finset.Ioc q₁ (Nat.sqrt M)).filter
        (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ) ≤
      (((Finset.Ioc q₁ (Nat.sqrt M)).filter (fun q₂ =>
        Nat.Coprime (RHTower.Sieve.rangePrimorial P₁ h) (q₂ * (M - q₁ * q₂)))).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun q₂ hq₂ => ?_)
    obtain ⟨hmem, hq₂_pr, hcomp_pr⟩ := Finset.mem_filter.mp hq₂
    have hlt_q₂ : q₁ < q₂ := (Finset.mem_Ioc.mp hmem).1
    have hcomp_ge : Nat.sqrt M ≤ M - q₁ * q₂ := (sqrt_le_sub_mul_of_mem_subSqrtFibre hmem).2
    have hq₁_le_D : q₁ ≤ Nat.sqrt M := (Finset.mem_Icc.mp hq₁_Icc).2
    refine Finset.mem_filter.mpr ⟨hmem, Nat.coprime_prod_left_iff.mpr fun p hp => ?_⟩
    refine (RHTower.Sieve.rangePrimes_prime hp).coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases (RHTower.Sieve.rangePrimes_prime hp).dvd_mul.mp hdvd with h1 | h2
    · exact RHTower.Sieve.not_dvd_of_prime_lt hq₂_pr (by omega) hp h1
    · exact RHTower.Sieve.not_dvd_of_prime_lt hcomp_pr (by omega) hp h2
  refine hsub.trans ?_
  have hbnd := SelbergSieve.selberg_bound_simple (chenFibreSieve M q₁ hP₁ h hz_sieve)
  rw [chenFibreSieve_siftedSum M q₁ hP₁ h hz_sieve,
    chenFibreSieve_boundingSum_eq M q₁ hP₁ h hz_sieve] at hbnd
  refine hbnd.trans (add_le_add le_rfl (Finset.sum_le_sum fun e he => ?_))
  have he_dvd : e ∣ RHTower.Sieve.rangePrimorial P₁ h := (Nat.mem_divisors.mp he).1
  have hr := chenFibreSieve_remainder_le M q₁ hP₁ h hz_sieve he_dvd
    (hcop_prim.coprime_dvd_right he_dvd)
  change (if (e : ℝ) ≤ z_sieve then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors e *
    |BoundingSieve.rem (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) e| else 0) ≤ _
  simp only [RHTower.Sieve.cardDistinctFactors_eq]
  split_ifs
  · calc
      (3 : ℝ) ^ e.primeFactors.card *
          |BoundingSieve.rem (s := (chenFibreSieve M q₁ hP₁ h hz_sieve).toBoundingSieve) e|
        ≤ (3 : ℝ) ^ e.primeFactors.card * (2 : ℝ) ^ e.primeFactors.card :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (6 : ℝ) ^ e.primeFactors.card := by rw [← mul_pow]; norm_num
  · rfl

/-! ## §2. Summed Mertens–Rankin Sub-`√M` Defect Bound and `Route DIL` Positivity Criterion -/

/-- **Unconditional Mertens–Rankin two-dimensional Selberg upper bound on sub-`√M` semiprime
Goldbach complements:** summing `card_chenFibre_primePair_le` across `subSqrtPrimeShell M z` yields
an explicit `O(𝔖(M) M / ((log M) (log h)²)) + P_{M, z} z_sieve 6^(log z_sieve / log P₁)` bound. -/
theorem card_subSqrtSemiprime_complements_le_selberg (M z : ℕ) {P₁ : ℕ} (hP₁ : 2 ≤ P₁)
    {h : ℕ} (hh2 : 2 ≤ h) (hP₁h : P₁ ≤ h) (hhz : h < z)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve)
    (hlev : (h : ℝ) ^ (18 : ℝ) ≤ Real.sqrt z_sieve)
    (hlog : 20 * RHTower.Sieve.mertensFirstConst ≤ Real.log h) :
    (((Finset.range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p))).card : ℝ) ≤
      (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ)) /
        ((1 / 2 : ℝ) * (Real.exp (RHTower.Sieve.mertensS h - RHTower.Sieve.mertensS P₁) ^ (2 : ℕ) *
          ∏ p ∈ (RHTower.Sieve.rangePrimes P₁ h).filter (fun p => p ∣ M),
            (((p : ℝ) - 1) / (p : ℝ)))) +
      (subSqrtPrimeShellCard M z : ℝ) * z_sieve *
        (6 : ℝ) ^ (Real.log z_sieve / Real.log P₁) := by
  rw [card_subSqrtSemiprime_complements_eq_fibre_sum M z, Nat.cast_sum]
  let B₀ : ℝ :=
    SelbergSieve.selbergBoundingSum (RHTower.Sieve.roughPairSieve 0 hP₁ h M hz_sieve)
  let R₀ : ℝ :=
    ∑ e ∈ (RHTower.Sieve.rangePrimorial P₁ h).divisors,
      if (e : ℝ) ≤ z_sieve then (6 : ℝ) ^ e.primeFactors.card else 0
  have hsum_fibres :
      (∑ q₁ ∈ subSqrtPrimeShell M z,
        (((Finset.Ioc q₁ (Nat.sqrt M)).filter
          (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ)) ≤
      (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ)) / B₀ +
        (subSqrtPrimeShellCard M z : ℝ) * R₀ := by
    calc
      (∑ q₁ ∈ subSqrtPrimeShell M z,
          (((Finset.Ioc q₁ (Nat.sqrt M)).filter
            (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card : ℝ))
        ≤ ∑ q₁ ∈ subSqrtPrimeShell M z, (((Nat.sqrt M - q₁ : ℕ) : ℝ) / B₀ + R₀) :=
          Finset.sum_le_sum fun q₁ hq₁ =>
            card_chenFibre_primePair_le M z hP₁ hhz hz_sieve hq₁
      _ = (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ)) / B₀ +
            (subSqrtPrimeShellCard M z : ℝ) * R₀ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
          rfl
  refine hsum_fibres.trans (add_le_add ?_ ?_)
  · have hprod_pos :
        0 < ∏ p ∈ (RHTower.Sieve.rangePrimes P₁ h).filter (fun p => p ∣ M),
          (((p : ℝ) - 1) / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        exact_mod_cast (RHTower.Sieve.rangePrimes_prime (Finset.mem_filter.mp hp).1).one_lt
      exact div_pos (by linarith) (by linarith)
    have hnum_nn : 0 ≤ ∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact div_le_div_of_nonneg_left hnum_nn (by positivity)
      (RHTower.Sieve.selbergBoundingSum_ge_mertens_sharp 0 hP₁ M hz_sieve hh2 hP₁h hlev hlog)
  · have hrem2 := RHTower.Sieve.sum_selbergRemainder_le (hN := h) hP₁ hz_sieve
    have hdouble :
        2 * R₀ =
          ∑ e ∈ (RHTower.Sieve.rangePrimorial P₁ h).divisors,
            if (e : ℝ) ≤ z_sieve then 2 * (6 : ℝ) ^ e.primeFactors.card else 0 := by
      dsimp only [R₀]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hR₀_le : R₀ ≤ z_sieve * (6 : ℝ) ^ (Real.log z_sieve / Real.log P₁) := by
      linarith [hrem2, hdouble]
    have hmul := mul_le_mul_of_nonneg_left hR₀_le (Nat.cast_nonneg (subSqrtPrimeShellCard M z))
    linarith [hmul, show (subSqrtPrimeShellCard M z : ℝ) *
        (z_sieve * (6 : ℝ) ^ (Real.log z_sieve / Real.log P₁)) =
      (subSqrtPrimeShellCard M z : ℝ) * z_sieve *
        (6 : ℝ) ^ (Real.log z_sieve / Real.log P₁) by ring]

/-- **`Route DIL` Möbius-dilation Goldbach prime-pair criterion (`M ≤ z ^ 3`):**
because `moebiusDilationMajorantWeight M z (M - p)` exceeds the large-prime indicator solely by the
sub-`√M` semiprime indicator, any lower bound on its prime-complement sum strictly exceeding the
explicit `O(𝔖(M) M / (log M)³)` Selberg bound certifies a Goldbach prime pair `p + q = M`. -/
theorem exists_prime_pair_of_moebiusDilationMajorant_gt_selberg {M z : ℕ} (hMz : M ≤ z ^ 3)
    {P₁ : ℕ} (hP₁ : 2 ≤ P₁) {h : ℕ} (hh2 : 2 ≤ h) (hP₁h : P₁ ≤ h) (hhz : h < z)
    {z_sieve : ℝ} (hz_sieve : 1 ≤ z_sieve)
    (hlev : (h : ℝ) ^ (18 : ℝ) ≤ Real.sqrt z_sieve)
    (hlog : 20 * RHTower.Sieve.mertensFirstConst ≤ Real.log h)
    (hgt :
      (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ)) /
          ((1 / 2 : ℝ) * (Real.exp (RHTower.Sieve.mertensS h - RHTower.Sieve.mertensS P₁) ^ (2 : ℕ) *
            ∏ p ∈ (RHTower.Sieve.rangePrimes P₁ h).filter (fun p => p ∣ M),
              (((p : ℝ) - 1) / (p : ℝ)))) +
        (subSqrtPrimeShellCard M z : ℝ) * z_sieve *
          (6 : ℝ) ^ (Real.log z_sieve / Real.log P₁) <
      ∑ p ∈ (Finset.range M).filter Nat.Prime, moebiusDilationMajorantWeight M z (M - p)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M := by
  have hsel := card_subSqrtSemiprime_complements_le_selberg M z hP₁ hh2 hP₁h hhz hz_sieve hlev hlog
  have hsum_eq :
      (∑ p ∈ (Finset.range M).filter Nat.Prime, moebiusDilationMajorantWeight M z (M - p)) =
        (∑ p ∈ (Finset.range M).filter Nat.Prime,
          (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0)) +
        (((Finset.range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p))).card : ℝ) := by
    have hpoint :
        (∑ p ∈ (Finset.range M).filter Nat.Prime, moebiusDilationMajorantWeight M z (M - p)) =
          (∑ p ∈ (Finset.range M).filter Nat.Prime,
            (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0)) +
          ∑ p ∈ (Finset.range M).filter Nat.Prime,
            (if IsSubSqrtSemiprime M z (M - p) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpM, hpp⟩ := Finset.mem_filter.mp hp
      have hp_lt : p < M := Finset.mem_range.mp hpM
      exact moebius_subSqrtOmega_sub_one_eq (Nat.sub_lt (by omega) hpp.pos) hMz
    rw [hpoint, Finset.sum_boole]
    have hfilt :
        ((Finset.range M).filter Nat.Prime).filter (fun p => IsSubSqrtSemiprime M z (M - p)) =
          (Finset.range M).filter (fun p => p.Prime ∧ IsSubSqrtSemiprime M z (M - p)) := by
      ext p; simp only [Finset.mem_filter, and_assoc]
    rw [hfilt]
  have hpos_primes :
      0 < ∑ p ∈ (Finset.range M).filter Nat.Prime,
        (if (M - p).Prime ∧ Nat.sqrt M < M - p ∧ z ≤ M - p then (1 : ℝ) else 0) := by
    linarith only [hgt, hsel, hsum_eq]
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_primes.ne'
  obtain ⟨hpM, hpp⟩ := Finset.mem_filter.mp hp
  have hp_lt : p < M := Finset.mem_range.mp hpM
  have hq : (M - p).Prime := by
    by_contra hnq
    rw [if_neg (fun h => hnq h.1)] at hne
    exact hne rfl
  exact ⟨p, M - p, hpp, hq, by omega⟩

/-! ## §3. Mixed-Semiprime Chen Switching and Harmonic Fibre-Mass Scale Separation -/

/-- **Unconditional mixed-semiprime Chen fibre-switching bijection:**
for every `M, z : ℕ`, the count of primes `p < M` whose complement `M - p` is a mixed semiprime
(`z ≤ q₁ ≤ ⌊√M⌋ < q₂`) equals the sum over `q₁ ∈ subSqrtPrimeShell M z` of the two-form fibre
counts `#{q₂ ∈ (⌊√M⌋, (M - 1) / q₁] prime : (M - q₁ * q₂).Prime}`. -/
theorem card_mixedSemiprime_complements_eq_fibre_sum (M z : ℕ) :
    ((Finset.range M).filter (fun p => p.Prime ∧ IsMixedSemiprime M z (M - p))).card =
      ∑ q₁ ∈ subSqrtPrimeShell M z,
        ((Finset.Ioc (Nat.sqrt M) ((M - 1) / q₁)).filter
          (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)).card := by
  let A := (Finset.range M).filter (fun p => p.Prime ∧ IsMixedSemiprime M z (M - p))
  let F (q₁ : ℕ) : Finset ℕ :=
    (Finset.Ioc (Nat.sqrt M) ((M - 1) / q₁)).filter (fun q₂ => q₂.Prime ∧ (M - q₁ * q₂).Prime)
  let B := (subSqrtPrimeShell M z).sigma F
  have hbij : A.card = B.card := by
    calc
      A.card = ∑ _p ∈ A, 1 := by simp
      _ = ∑ _qq ∈ B, 1 := by
        exact Finset.sum_nbij'
          (i := fun p : ℕ => (⟨(M - p).minFac, (M - p) / (M - p).minFac⟩ : Σ _ : ℕ, ℕ))
          (j := fun qq : (Σ _ : ℕ, ℕ) => M - qq.1 * qq.2)
          (fun p hp => by
            obtain ⟨hpM, hpp, q₁, q₂, hq₁, hq₂, hzq₁, hq₁D, hDq₂, hmul⟩ :=
              Finset.mem_filter.mp hp
            have hp_lt : p < M := Finset.mem_range.mp hpM
            have hlt : q₁ < q₂ := lt_of_le_of_lt hq₁D hDq₂
            have hmin : (M - p).minFac = q₁ := hmul ▸ minFac_mul_prime_of_lt hq₁ hq₂ hlt
            have hdiv : (M - p) / (M - p).minFac = q₂ := by
              rw [hmin, hmul, Nat.mul_div_right q₂ hq₁.pos]
            rw [hmin, hdiv]
            refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzq₁, hq₁D⟩, hq₁⟩
            · have hprod_le : q₁ * q₂ ≤ M - 1 := by
                have : M - p ≤ M - 1 := by have := hpp.pos; omega
                omega
              have hq₂_hi : q₂ ≤ (M - 1) / q₁ :=
                (Nat.le_div_iff_mul_le hq₁.pos).mpr (by rw [mul_comm]; exact hprod_le)
              have hsub_eq : M - q₁ * q₂ = p := by omega
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Ioc.mpr ⟨hDq₂, hq₂_hi⟩, hq₂, hsub_eq ▸ hpp⟩)
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hq₁_mem, hq₂_mem⟩ := Finset.mem_sigma.mp hqq
            obtain ⟨hI1, hq₁⟩ := Finset.mem_filter.mp hq₁_mem
            obtain ⟨hzq₁, hq₁D⟩ := Finset.mem_Icc.mp hI1
            obtain ⟨hI2, hq₂, hp_comp⟩ := Finset.mem_filter.mp hq₂_mem
            obtain ⟨hDq₂, hq₂_hi⟩ := Finset.mem_Ioc.mp hI2
            have hprod_le : q₁ * q₂ ≤ M - 1 := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hq₁.pos).mp hq₂_hi
            have hM1 : 1 ≤ M := by
              by_contra hM0
              have h0 : M = 0 := by omega
              subst h0
              simp only [Nat.zero_sub, Nat.zero_div] at hq₂_hi
              omega
            have hprod_lt : q₁ * q₂ < M := by omega
            have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁.pos hq₂.pos
            have hcomp_lt : M - q₁ * q₂ < M := Nat.sub_lt (by omega) hprod_pos
            have hdouble_sub : M - (M - q₁ * q₂) = q₁ * q₂ := by omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcomp_lt, hp_comp, ?_⟩
            rw [hdouble_sub]
            exact ⟨q₁, q₂, hq₁, hq₂, hzq₁, hq₁D, hDq₂, rfl⟩)
          (fun p hp => by
            obtain ⟨hpM, _, q₁, q₂, hq₁, hq₂, _, hq₁D, hDq₂, hmul⟩ := Finset.mem_filter.mp hp
            have hp_lt : p < M := Finset.mem_range.mp hpM
            have hmin : (M - p).minFac = q₁ :=
              hmul ▸ minFac_mul_prime_of_lt hq₁ hq₂ (lt_of_le_of_lt hq₁D hDq₂)
            have hdiv : (M - p) / q₁ = q₂ := by rw [hmul, Nat.mul_div_right q₂ hq₁.pos]
            dsimp only
            rw [hmin, hdiv, ← hmul]
            omega)
          (fun ⟨q₁, q₂⟩ hqq => by
            obtain ⟨hq₁_mem, hq₂_mem⟩ := Finset.mem_sigma.mp hqq
            obtain ⟨hI1, hq₁⟩ := Finset.mem_filter.mp hq₁_mem
            have hq₁D : q₁ ≤ Nat.sqrt M := (Finset.mem_Icc.mp hI1).2
            obtain ⟨hI2, hq₂, _⟩ := Finset.mem_filter.mp hq₂_mem
            obtain ⟨hDq₂, hq₂_hi⟩ := Finset.mem_Ioc.mp hI2
            have hprod_le : q₁ * q₂ ≤ M - 1 := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hq₁.pos).mp hq₂_hi
            have hM1 : 1 ≤ M := by
              by_contra hM0
              have h0 : M = 0 := by omega
              subst h0
              simp only [Nat.zero_sub, Nat.zero_div] at hq₂_hi
              omega
            have hdouble_sub : M - (M - q₁ * q₂) = q₁ * q₂ := by omega
            have hmin : (q₁ * q₂).minFac = q₁ :=
              minFac_mul_prime_of_lt hq₁ hq₂ (lt_of_le_of_lt hq₁D hDq₂)
            dsimp only
            rw [hdouble_sub, hmin, Nat.mul_div_right q₂ hq₁.pos])
          (fun _ _ => rfl)
      _ = B.card := by simp
  rw [hbij, Finset.card_sigma]

/-- Total sifted interval mass of sub-`√M` Chen fibres is at most `P_{M, z} * (⌊√M⌋ - z)`. -/
theorem sum_subSqrt_fibre_length_le (M z : ℕ) :
    (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ)) ≤
      (subSqrtPrimeShellCard M z : ℝ) * ((Nat.sqrt M - z : ℕ) : ℝ) := by
  calc
    (∑ q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - q₁ : ℕ) : ℝ))
        ≤ ∑ _q₁ ∈ subSqrtPrimeShell M z, ((Nat.sqrt M - z : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun q₁ hq₁ => ?_
          have hzq₁ : z ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1
          exact Nat.cast_le.mpr (Nat.sub_le_sub_left hzq₁ (Nat.sqrt M))
    _ = (subSqrtPrimeShellCard M z : ℝ) * ((Nat.sqrt M - z : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl

/-- Total sifted interval mass of mixed-semiprime Chen fibres retains full `M * ∑ (1 / q₁)`
harmonic mass up to `- P_{M, z} * (⌊√M⌋ + 1)`. -/
theorem sum_mixed_fibre_length_ge (M z : ℕ) :
    (M : ℝ) * (∑ q₁ ∈ subSqrtPrimeShell M z, (1 / (q₁ : ℝ))) -
        (subSqrtPrimeShellCard M z : ℝ) * ((Nat.sqrt M : ℝ) + 1) ≤
      ∑ q₁ ∈ subSqrtPrimeShell M z, ((((M - 1) / q₁ - Nat.sqrt M : ℕ) : ℝ)) := by
  have hrew :
      (M : ℝ) * (∑ q₁ ∈ subSqrtPrimeShell M z, (1 / (q₁ : ℝ))) -
          (subSqrtPrimeShellCard M z : ℝ) * ((Nat.sqrt M : ℝ) + 1) =
        ∑ q₁ ∈ subSqrtPrimeShell M z, ((M : ℝ) / (q₁ : ℝ) - ((Nat.sqrt M : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h1 :
        (∑ q₁ ∈ subSqrtPrimeShell M z, (M : ℝ) * (1 / (q₁ : ℝ))) =
          ∑ q₁ ∈ subSqrtPrimeShell M z, (M : ℝ) / (q₁ : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    rfl
  rw [hrew]
  refine Finset.sum_le_sum fun q₁ hq₁ => ?_
  have hq₁_pr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_pr.pos
  have hdiv_nat : M ≤ q₁ * (((M - 1) / q₁) + 1) := by
    have hmod : (M - 1) % q₁ < q₁ := Nat.mod_lt (M - 1) hq₁_pr.pos
    have heucl := Nat.div_add_mod (M - 1) q₁
    have hexp : q₁ * (((M - 1) / q₁) + 1) = q₁ * ((M - 1) / q₁) + q₁ := by ring
    omega
  have hdiv_real : (M : ℝ) / (q₁ : ℝ) - 1 ≤ (((M - 1) / q₁ : ℕ) : ℝ) := by
    have hcast : (M : ℝ) ≤ (q₁ : ℝ) * ((((M - 1) / q₁ : ℕ) : ℝ) + 1) := by
      exact_mod_cast hdiv_nat
    have hdiv := (div_le_iff₀ hq₁_pos).mpr (by linarith only [hcast])
    linarith only [hdiv]
  have hsub_real :
      ((((M - 1) / q₁ : ℕ) : ℝ) - (Nat.sqrt M : ℝ)) ≤
        ((((M - 1) / q₁ - Nat.sqrt M : ℕ) : ℝ)) := by
    by_cases hle : Nat.sqrt M ≤ (M - 1) / q₁
    · rw [Nat.cast_sub hle]
    · have hgt : (M - 1) / q₁ < Nat.sqrt M := Nat.lt_of_not_ge hle
      have hlt_r : (((M - 1) / q₁ : ℕ) : ℝ) < (Nat.sqrt M : ℝ) := Nat.cast_lt.mpr hgt
      have hnn : (0 : ℝ) ≤ ((((M - 1) / q₁ - Nat.sqrt M : ℕ) : ℝ)) := Nat.cast_nonneg _
      linarith only [hlt_r, hnn]
  linarith only [hdiv_real, hsub_real]

#print axioms sqrt_le_sub_mul_of_mem_subSqrtFibre
#print axioms chenFibre_rootCount_eq
#print axioms card_chenFibre_primePair_le
#print axioms card_subSqrtSemiprime_complements_le_selberg
#print axioms exists_prime_pair_of_moebiusDilationMajorant_gt_selberg
#print axioms card_mixedSemiprime_complements_eq_fibre_sum
#print axioms sum_subSqrt_fibre_length_le
#print axioms sum_mixed_fibre_length_ge

end
end GaloisForLFunctions.Goldbach.Parity
