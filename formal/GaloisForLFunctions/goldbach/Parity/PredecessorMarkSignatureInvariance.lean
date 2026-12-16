import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Dirichlet Rough-Semiprime Predecessor-Mark Cloning and Multiplicative Unit-Orbit Invariance

In `PredecessorMarkTypeIICrtAndLattice`, complement divisor marks supported on `1 < a ≤ A` vanish
identically on rough integers (`n.minFac > A`), whereas predecessor divisor marks
`W_{A, c}(n - 1) = ∑_{1 ≤ a ≤ A, a ∣ (n - 1)} c(a)` remain active on odd primes. This module proves
that predecessor divisor marks cannot discriminate rough primes from rough semiprimes — either
pointwise or in reduced-residue moments along semiprime fibres — and evaluates their exact
reduced-residue expectation:

1. **Dirichlet rough-semiprime signature cloning (`coprime_prime_markModulusLcm_of_gt`,
   `exists_rough_semiprime_cloning_predecessorMark`):**
   Every prime `q > A` is coprime to `L_A := lcm(1, …, A)`. Consequently, for every `A ≥ 1`, every
   roughness threshold `z`, and every prime `q₀ > A`, there exist primes `z < q₁ < q₂` such that
   `q₁ q₂` has the **exact same** predecessor divisors `a ∈ [1, A]` as `q₀`, forcing
   `predecessorDivisorMark A c (q₁ * q₂) = predecessorDivisorMark A c q₀` simultaneously for all
   coefficient vectors `c : ℕ → ℝ`.

2. **All-moment multiplicative unit-orbit invariance (`sum_units_predecessorMark_pow_mul_eq`):**
   For every `A ≥ 1`, every `q₁ ≥ 1` coprime to `L_A`, every `c : ℕ → ℝ`, and every exponent
   `m : ℕ`, multiplying by `q₁` permutes the reduced residues in `[1, L_A]` modulo `L_A` and leaves
   `∑_{r ∈ [1, L_A], gcd(r, L_A) = 1} (predecessorDivisorMark A c (q₁ * r))^m` invariant.

3. **Exact totient-reciprocal reduced-residue mean (`mean_units_predecessorMark_eq_sum_div_totient`):**
   By surjectivity of the canonical reduction `(ℤ / L_A ℤ)ˣ →* (ℤ / a ℤ)ˣ` for every `a ∈ [1, A]`,
   the reduced-residue mean of `predecessorDivisorMark A c` over `{u ∈ [1, L_A] : gcd(u, L_A) = 1}`
   equals `∑_{a ∈ [1, A]} c(a) / φ(a)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## Part I: Modulus LCM, Predecessor Divisor Marks, and `ZMod` Congruence Invariance -/

/-- Least common multiple `L_A = lcm(1, …, A)` of all active predecessor mark moduli up to `A`. -/
def markModulusLcm (A : ℕ) : ℕ :=
  (Finset.Icc 1 A).lcm id

/-- Level-`A` predecessor divisor mark `W_{A, c}(n - 1) = ∑_{1 ≤ a ≤ A, a ∣ (n - 1)} c(a)`. -/
def predecessorDivisorMark (A : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 A).filter (fun a => a ∣ (n - 1)), c a

/-- `markModulusLcm A` is strictly positive for every `A : ℕ`. -/
theorem markModulusLcm_pos (A : ℕ) : 0 < markModulusLcm A := by
  by_contra hnot
  have hz : markModulusLcm A = 0 := by omega
  unfold markModulusLcm at hz
  rw [Finset.lcm_eq_zero_iff] at hz
  obtain ⟨a, ha, ha0⟩ := hz
  have ha1 := (Finset.mem_Icc.mp ha).1
  change a = 0 at ha0
  omega

/-- Every modulus `a ∈ [1, A]` divides `markModulusLcm A`. -/
theorem dvd_markModulusLcm {A a : ℕ} (ha : a ∈ Finset.Icc 1 A) :
    a ∣ markModulusLcm A :=
  Finset.dvd_lcm ha

/-- Every prime `q > A` is coprime to `markModulusLcm A = lcm(1, …, A)`. -/
theorem coprime_prime_markModulusLcm_of_gt {A q : ℕ} (hq : Nat.Prime q) (hAq : A < q) :
    Nat.Coprime q (markModulusLcm A) := by
  rw [hq.coprime_iff_not_dvd]
  intro hdvd
  have hprod : q ∣ ∏ x ∈ Finset.Icc 1 A, id x :=
    dvd_trans hdvd (Finset.lcm_dvd_prod (Finset.Icc 1 A) id)
  obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_finsetProd_iff id).mp hprod
  have ha_mem := Finset.mem_Icc.mp ha
  have hle : q ≤ a := Nat.le_of_dvd (by omega) hqa
  omega

alias coprime_prime_lcm_Icc_of_gt := coprime_prime_markModulusLcm_of_gt

private lemma dvd_pred_iff_of_zmod_eq {L a m n : ℕ} (haL : a ∣ L) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : (m : ZMod L) = (n : ZMod L)) :
    a ∣ (m - 1) ↔ a ∣ (n - 1) := by
  have hcast : (m : ZMod a) = (n : ZMod a) := by
    have h := congr_arg (ZMod.castHom haL (ZMod a)) hmn
    simpa only [map_natCast] using h
  rw [← ZMod.natCast_eq_zero_iff (m - 1) a, ← ZMod.natCast_eq_zero_iff (n - 1) a,
    Nat.cast_sub hm, Nat.cast_sub hn, Nat.cast_one, hcast]

/-- Positive integers with the same residue modulo `markModulusLcm A` carry identical level-`A`
predecessor divisor marks for every weight vector `c`. -/
theorem predecessorDivisorMark_eq_of_zmod_eq {A m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : (m : ZMod (markModulusLcm A)) = (n : ZMod (markModulusLcm A))) (c : ℕ → ℝ) :
    predecessorDivisorMark A c m = predecessorDivisorMark A c n := by
  unfold predecessorDivisorMark
  refine congr_arg (fun s => ∑ a ∈ s, c a) (Finset.filter_congr fun a ha => ?_)
  exact dvd_pred_iff_of_zmod_eq (Finset.dvd_lcm ha) hm hn hmn

/-! ## Part II: Canonical `[1, K]` Representatives of `(ZMod K)ˣ` -/

/-- Canonical positive representative in `[1, K]` of a unit `x : (ZMod K)ˣ` (sending the unique
unit of `ZMod 1` to `1`, and using `(x : ZMod K).val ∈ [1, K - 1]` for `K ≥ 2`). -/
private def unitLift (K : ℕ) (x : (ZMod K)ˣ) : ℕ :=
  if K = 1 then 1 else (x : ZMod K).val

private lemma unitLift_ge_one {K : ℕ} (x : (ZMod K)ˣ) :
    1 ≤ unitLift K x := by
  unfold unitLift
  split_ifs with h1
  · omega
  · have hcop : Nat.Coprime (x : ZMod K).val K := ZMod.val_coe_unit_coprime x
    by_contra hlt
    have hz : (x : ZMod K).val = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at hcop
    exact h1 hcop

private lemma unitLift_le {K : ℕ} [NeZero K] (x : (ZMod K)ˣ) :
    unitLift K x ≤ K := by
  unfold unitLift
  split_ifs with h1
  · subst h1; omega
  · exact le_of_lt (ZMod.val_lt (x : ZMod K))

private lemma coprime_unitLift {K : ℕ} (x : (ZMod K)ˣ) :
    Nat.Coprime (unitLift K x) K := by
  unfold unitLift
  split_ifs with h1
  · subst h1
    exact Nat.coprime_one_right 1
  · exact ZMod.val_coe_unit_coprime x

private lemma natCast_unitLift {K : ℕ} [NeZero K] (x : (ZMod K)ˣ) :
    ((unitLift K x : ℕ) : ZMod K) = (x : ZMod K) := by
  unfold unitLift
  split_ifs with h1
  · subst h1
    exact Subsingleton.elim _ _
  · exact ZMod.natCast_zmod_val (x : ZMod K)

private lemma unitLift_unitOfCoprime {K u : ℕ} (hu_mem : u ∈ Finset.Icc 1 K)
    (hcop : Nat.Coprime u K) :
    unitLift K (ZMod.unitOfCoprime u hcop) = u := by
  have hu := Finset.mem_Icc.mp hu_mem
  unfold unitLift
  split_ifs with h1
  · omega
  · have hne : u ≠ K := by
      intro heq
      rw [heq, Nat.coprime_self] at hcop
      exact h1 hcop
    have hlt : u < K := lt_of_le_of_ne hu.2 hne
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma unitOfCoprime_unitLift {K : ℕ} [NeZero K] (x : (ZMod K)ˣ) :
    ZMod.unitOfCoprime (unitLift K x) (coprime_unitLift x) = x := by
  ext
  rw [ZMod.coe_unitOfCoprime, natCast_unitLift x]

/-- Summing any real function over the reduced residues `{u ∈ [1, K] : gcd(u, K) = 1}` coincides
with summing over `(ZMod K)ˣ` via `unitLift K`. -/
private lemma sum_Icc_coprime_eq_sum_units {K : ℕ} [NeZero K] (F : ℕ → ℝ) :
    (∑ u ∈ (Finset.Icc 1 K).filter (fun u => Nat.Coprime u K), F u) =
      ∑ x : (ZMod K)ˣ, F (unitLift K x) := by
  refine Finset.sum_bij'
    (fun u hu => ZMod.unitOfCoprime u (Finset.mem_filter.mp hu).2)
    (fun x _ => unitLift K x)
    (fun _ _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨unitLift_ge_one x, unitLift_le x⟩, coprime_unitLift x⟩)
    (fun u hu => unitLift_unitOfCoprime (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hu).2)
    (fun x _ => unitOfCoprime_unitLift x)
    (fun u hu => by
      rw [unitLift_unitOfCoprime (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2])

/-! ## Part III: Dirichlet Rough-Semiprime Predecessor-Mark Cloning -/

/-- **Dirichlet rough-semiprime predecessor-mark signature cloning:**
for every mark horizon `A ≥ 1`, every roughness threshold `z`, and every prime `q₀ > A`, there exist
primes `q₁, q₂` with `z < q₁ < q₂` such that the rough semiprime `q₁ * q₂` has the exact same
predecessor divisors in `[1, A]` as `q₀` and therefore identical `predecessorDivisorMark A c`
for **every** coefficient vector `c : ℕ → ℝ`. -/
theorem exists_rough_semiprime_cloning_predecessorMark
    {A q₀ : ℕ} (_hA : 1 ≤ A) (z : ℕ) (hq₀ : Nat.Prime q₀) (hAq₀ : A < q₀) :
    ∃ q₁ q₂ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ z < q₁ ∧ q₁ < q₂ ∧
      (∀ a ∈ Finset.Icc 1 A, a ∣ (q₁ * q₂ - 1) ↔ a ∣ (q₀ - 1)) ∧
      (∀ c : ℕ → ℝ,
        predecessorDivisorMark A c (q₁ * q₂) = predecessorDivisorMark A c q₀) := by
  set L : ℕ := markModulusLcm A
  have hL_pos : 0 < L := markModulusLcm_pos A
  haveI : NeZero L := ⟨hL_pos.ne'⟩
  obtain ⟨q₁, hq₁_ge, hq₁_prime⟩ := Nat.exists_infinite_primes (max z A + 1)
  have hzq₁ : z < q₁ := lt_of_le_of_lt (le_max_left z A) (by omega)
  have hAq₁ : A < q₁ := lt_of_le_of_lt (le_max_right z A) (by omega)
  have hcop₁ : Nat.Coprime q₁ L := coprime_prime_markModulusLcm_of_gt hq₁_prime hAq₁
  have hcop₀ : Nat.Coprime q₀ L := coprime_prime_markModulusLcm_of_gt hq₀ hAq₀
  let v₁ : (ZMod L)ˣ := ZMod.unitOfCoprime q₁ hcop₁
  let v₀ : (ZMod L)ˣ := ZMod.unitOfCoprime q₀ hcop₀
  let w : (ZMod L)ˣ := v₁⁻¹ * v₀
  have hcop_w : Nat.Coprime (unitLift L w) L := coprime_unitLift w
  obtain ⟨q₂, hq₁q₂, hq₂_prime, hq₂_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq q₁ (q := L) (a := unitLift L w) hL_pos.ne' hcop_w
  have hq₂_cast : (q₂ : ZMod L) = (w : ZMod L) := by
    rw [(ZMod.natCast_eq_natCast_iff q₂ (unitLift L w) L).mpr hq₂_mod, natCast_unitLift w]
  have hprod_cast : ((q₁ * q₂ : ℕ) : ZMod L) = (q₀ : ZMod L) := by
    have hmul_unit : v₁ * w = v₀ := mul_inv_cancel_left v₁ v₀
    calc
      ((q₁ * q₂ : ℕ) : ZMod L) = (q₁ : ZMod L) * (q₂ : ZMod L) := Nat.cast_mul q₁ q₂
      _ = (v₁ : ZMod L) * (w : ZMod L) := by rw [ZMod.coe_unitOfCoprime, hq₂_cast]
      _ = ((v₁ * w : (ZMod L)ˣ) : ZMod L) := (Units.val_mul v₁ w).symm
      _ = (v₀ : ZMod L) := by rw [hmul_unit]
      _ = (q₀ : ZMod L) := ZMod.coe_unitOfCoprime q₀ hcop₀
  have hprod_ge : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁_prime.pos hq₂_prime.pos
  have hq₀_ge : 1 ≤ q₀ := hq₀.pos
  refine ⟨q₁, q₂, hq₁_prime, hq₂_prime, hzq₁, hq₁q₂, ?_, ?_⟩
  · intro a ha
    exact dvd_pred_iff_of_zmod_eq (Finset.dvd_lcm ha) hprod_ge hq₀_ge hprod_cast
  · intro c
    exact predecessorDivisorMark_eq_of_zmod_eq hprod_ge hq₀_ge hprod_cast c

/-! ## Part IV: Multiplicative Unit-Orbit Moment Invariance Along Semiprime Fibres -/

/-- **All-moment multiplicative invariance of predecessor marks on `(ℤ / L_A ℤ)ˣ`:**
for every `A ≥ 1`, every `q₁ ≥ 1` coprime to `L_A = markModulusLcm A`, every weight vector
`c : ℕ → ℝ`, and every exponent `m : ℕ`, the `m`-th reduced-residue moment of
`r ↦ predecessorDivisorMark A c (q₁ * r)` coincides with that of `u ↦ predecessorDivisorMark A c u`. -/
theorem sum_units_predecessorMark_pow_mul_eq
    {A q₁ : ℕ} (_hA : 1 ≤ A) (hq₁ : 1 ≤ q₁) (hcop₁ : Nat.Coprime q₁ (markModulusLcm A))
    (c : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ (Finset.Icc 1 (markModulusLcm A)).filter (fun r => Nat.Coprime r (markModulusLcm A)),
        predecessorDivisorMark A c (q₁ * r) ^ m) =
      ∑ u ∈ (Finset.Icc 1 (markModulusLcm A)).filter (fun u => Nat.Coprime u (markModulusLcm A)),
        predecessorDivisorMark A c u ^ m := by
  set L : ℕ := markModulusLcm A
  have hL_pos : 0 < L := markModulusLcm_pos A
  haveI : NeZero L := ⟨hL_pos.ne'⟩
  rw [sum_Icc_coprime_eq_sum_units (fun r => predecessorDivisorMark A c (q₁ * r) ^ m),
    sum_Icc_coprime_eq_sum_units (fun u => predecessorDivisorMark A c u ^ m)]
  let u₁ : (ZMod L)ˣ := ZMod.unitOfCoprime q₁ hcop₁
  have hcongr : ∀ x : (ZMod L)ˣ,
      predecessorDivisorMark A c (q₁ * unitLift L x) ^ m =
        predecessorDivisorMark A c (unitLift L (u₁ * x)) ^ m := by
    intro x
    congr 1
    have h1 : 1 ≤ q₁ * unitLift L x := Nat.mul_pos (by omega) (unitLift_ge_one x)
    have h2 : 1 ≤ unitLift L (u₁ * x) := unitLift_ge_one (u₁ * x)
    refine predecessorDivisorMark_eq_of_zmod_eq h1 h2 ?_ c
    calc
      ((q₁ * unitLift L x : ℕ) : ZMod L)
          = (q₁ : ZMod L) * ((unitLift L x : ℕ) : ZMod L) := Nat.cast_mul q₁ _
      _ = (u₁ : ZMod L) * (x : ZMod L) := by
          rw [ZMod.coe_unitOfCoprime, natCast_unitLift x]
      _ = ((u₁ * x : (ZMod L)ˣ) : ZMod L) := (Units.val_mul u₁ x).symm
      _ = ((unitLift L (u₁ * x) : ℕ) : ZMod L) := (natCast_unitLift (u₁ * x)).symm
  rw [Finset.sum_congr rfl (fun x _ => hcongr x)]
  exact Equiv.sum_comp (Equiv.mulLeft u₁) (fun y => predecessorDivisorMark A c (unitLift L y) ^ m)

/-! ## Part V: Exact Totient-Reciprocal Reduced-Residue Mean Formula -/

private lemma card_ker_unitsMap_mul_totient {a L : ℕ} [NeZero a] [NeZero L] (haL : a ∣ L) :
    Nat.card (ZMod.unitsMap haL).ker * Nat.totient a = Nat.totient L := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (ZMod.unitsMap haL).ker
  have e := QuotientGroup.quotientKerEquivOfSurjective _ (ZMod.unitsMap_surjective haL)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h1
  rw [h1, mul_comm]

private lemma dvd_unitLift_pred_iff_mem_ker {a L : ℕ} [NeZero L] (haL : a ∣ L)
    (x : (ZMod L)ˣ) :
    a ∣ (unitLift L x - 1) ↔ x ∈ (ZMod.unitsMap haL).ker := by
  have hx1 : 1 ≤ unitLift L x := unitLift_ge_one x
  have hcast : ZMod.castHom haL (ZMod a) (x : ZMod L) = ((unitLift L x : ℕ) : ZMod a) := by
    rw [← natCast_unitLift x, map_natCast]
  rw [← ZMod.natCast_eq_zero_iff (unitLift L x - 1) a, Nat.cast_sub hx1, Nat.cast_one,
    sub_eq_zero, MonoidHom.mem_ker, Units.ext_iff]
  simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, Units.val_one, hcast]

/-- **Exact totient-reciprocal reduced-residue mean of predecessor divisor marks:**
for every `A : ℕ` and every coefficient vector `c : ℕ → ℝ`, the uniform average of
`predecessorDivisorMark A c` across the `φ(L_A)` reduced residues in `[1, L_A]` equals
`∑_{a ∈ [1, A]} c(a) / φ(a)`. -/
theorem mean_units_predecessorMark_eq_sum_div_totient (A : ℕ) (c : ℕ → ℝ) :
    (1 / (Nat.totient (markModulusLcm A) : ℝ)) *
      (∑ u ∈ (Finset.Icc 1 (markModulusLcm A)).filter
          (fun u => Nat.Coprime u (markModulusLcm A)),
        predecessorDivisorMark A c u) =
      ∑ a ∈ Finset.Icc 1 A, c a / (Nat.totient a : ℝ) := by
  set L : ℕ := markModulusLcm A
  have hL_pos : 0 < L := markModulusLcm_pos A
  haveI : NeZero L := ⟨hL_pos.ne'⟩
  have htotL_pos : (0 : ℝ) < (Nat.totient L : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hL_pos)
  rw [sum_Icc_coprime_eq_sum_units (predecessorDivisorMark A c)]
  have hexpand :
      (∑ x : (ZMod L)ˣ, predecessorDivisorMark A c (unitLift L x)) =
        ∑ a ∈ Finset.Icc 1 A,
          c a * ((Finset.univ.filter (fun x : (ZMod L)ˣ => a ∣ (unitLift L x - 1))).card : ℝ) := by
    calc
      (∑ x : (ZMod L)ˣ, predecessorDivisorMark A c (unitLift L x))
          = ∑ x : (ZMod L)ˣ, ∑ a ∈ Finset.Icc 1 A,
              (if a ∣ (unitLift L x - 1) then c a else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold predecessorDivisorMark
            rw [Finset.sum_filter]
      _ = ∑ a ∈ Finset.Icc 1 A, ∑ x : (ZMod L)ˣ,
            (if a ∣ (unitLift L x - 1) then c a else 0) := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 A,
            c a * ((Finset.univ.filter (fun x : (ZMod L)ˣ =>
              a ∣ (unitLift L x - 1))).card : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haL : a ∣ L := Finset.dvd_lcm ha
  have ha_pos : 0 < a := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp ha).1
  haveI : NeZero a := ⟨ha_pos.ne'⟩
  have htot_a_pos : (0 : ℝ) < (Nat.totient a : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr ha_pos)
  have hcard_eq :
      (Finset.univ.filter (fun x : (ZMod L)ˣ => a ∣ (unitLift L x - 1))).card =
        Nat.card (ZMod.unitsMap haL).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight (fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact dvd_unitLift_pred_iff_mem_ker haL x))
  have hprod_nat :
      (Finset.univ.filter (fun x : (ZMod L)ˣ => a ∣ (unitLift L x - 1))).card * Nat.totient a =
        Nat.totient L := by
    rw [hcard_eq]
    exact card_ker_unitsMap_mul_totient haL
  have hprod_real :
      ((Finset.univ.filter (fun x : (ZMod L)ˣ => a ∣ (unitLift L x - 1))).card : ℝ) *
        (Nat.totient a : ℝ) = (Nat.totient L : ℝ) := by
    exact_mod_cast hprod_nat
  have htotL_ne : (Nat.totient L : ℝ) ≠ 0 := ne_of_gt htotL_pos
  have htot_a_ne : (Nat.totient a : ℝ) ≠ 0 := ne_of_gt htot_a_pos
  have hcard_ne :
      ((Finset.univ.filter (fun x : (ZMod L)ˣ => a ∣ (unitLift L x - 1))).card : ℝ) ≠ 0 :=
    left_ne_zero_of_mul (hprod_real.symm ▸ htotL_ne)
  rw [← hprod_real]
  field_simp [hcard_ne, htot_a_ne]

#print axioms coprime_prime_markModulusLcm_of_gt
#print axioms predecessorDivisorMark_eq_of_zmod_eq
#print axioms exists_rough_semiprime_cloning_predecessorMark
#print axioms sum_units_predecessorMark_pow_mul_eq
#print axioms mean_units_predecessorMark_eq_sum_div_totient

end
end GaloisForLFunctions.Goldbach.Parity
