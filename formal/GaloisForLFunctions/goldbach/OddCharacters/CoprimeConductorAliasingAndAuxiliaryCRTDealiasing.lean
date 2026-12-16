import GaloisForLFunctions.PrimeExponentialSums.MajorArcs
import GaloisForLFunctions.goldbach.PrimePairCharacterMoment

/-!
# Exact Co-Prime Euler-Factor and Mod-`8` Aliasing into Maximal Target Conductors and Auxiliary CRT Target-Cancellation De-Aliasing

In the single-modulus target-character representation of Binary Goldbach (`DirichletCharacter ℂ M`),
only conductors `f ∣ M` exist. Consequently, every local sieve or congruence restriction modulo an
integer `q ∤ M` is invisible to all low-conductor characters modulo `M` and aliases `100%` of its
negative odd-character deficit into maximal conductors `f ≍ M`:

1. **Exact `-1 / 4 = -1 / (3 - 1)²` mod-`3` twin-prime Euler-deficit aliasing at `M = 2 p₀`
   (`conductor_ge_prime_of_ne_one_two_mul_prime`,
   `modThreeSievedUnitProfile_euler_deficit_aliases_to_high_conductors`):**
   For every odd prime `p₀`, every nonprincipal character `Ξ ≠ 1` in `DirichletCharacter ℂ (2 * p₀)`
   has maximal conductor `p₀ ≤ Ξ.conductor`. When `p₀ % 6 = 1`, the unit-normalized mod-`3`-sieved
   profile `u^(3)(n) = (3 / 2) 1_{1 ≤ n < 2 p₀ ∧ gcd(n, 6 p₀) = 1}` has `∑ u^(3)(n) = φ(2 p₀)` and
   `G_{u^(3)}(2 p₀) = (3 / 4) φ(2 p₀)`, forcing the high-conductor sum (`p₀ ≤ Ξ.conductor`) to
   equal `-(1 / 4) φ(2 p₀)` identically.

2. **Complete `-φ(4 p₀)` zero-Goldbach mod-`8` aliasing at `M = 4 p₀`
   (`conductor_lt_prime_four_mul_prime_eq`,
   `modEightEvadingProfile_complete_aliasing_to_high_conductors`):**
   For every odd prime `p₀ ≥ 3`, every character modulo `4 p₀` of conductor `< p₀` is either `1` or
   the lifted conductor-`4` character `χ₄`. When `p₀ % 8 ∈ {1, 3}`, the mod-`8` profile `w₈` on
   `n % 8 ∈ {1, 7}` matches the uniform unit profile on every character of conductor `< p₀`
   (`S(w₈, 1) = φ(4 p₀)` and `S(w₈, χ₄) = 0`), yet satisfies `G_{w₈}(4 p₀) = 0`, forcing the
   high-conductor sum (`p₀ ≤ Ξ.conductor`) to equal `-φ(4 p₀)` identically.

3. **Auxiliary enlarged-circle target-phase cancellation and coprime CRT de-aliasing
   (`auxiliary_enlarged_circle_target_cancellation_eq`,
   `auxiliary_crt_dealiased_goldbach_eq`):**
   On `ℤ/(Q₀ M)ℤ` (`Q₀ ≥ 2`, `M ≥ 2`), the target `M` cancels completely from the target phase
   `e(-M r / (Q₀ M)) = e(-r / Q₀)`, and when `Q₀.Coprime M` reindexing `r ≡ Q₀ x + M y` decouples
   the auxiliary modulus `Q₀` from `ℤ/Mℤ` with zero target phase on `x ∈ range M`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact `-1 / 4` Mod-`3` Twin-Prime Euler-Deficit Aliasing at Conductor `≥ p₀ = M / 2` -/

private lemma dirichlet_char_mod_two_eq_one (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  apply MulChar.ext'
  intro x
  by_cases hx : IsUnit x
  · have hlt : x.val < 2 := ZMod.val_lt x
    have hx_ne0 : x.val ≠ 0 := by
      intro h0
      have hcast : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
      rw [h0, Nat.cast_zero] at hcast
      rw [← hcast] at hx
      exact not_isUnit_zero hx
    have hx1 : x.val = 1 := by omega
    have hxe : x = 1 := by
      rw [← ZMod.natCast_zmod_val x, hx1, Nat.cast_one]
    rw [hxe, map_one, map_one]
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

/-- **Maximal-conductor lower bound on `DirichletCharacter ℂ (2 * p₀)`:**
for every odd prime `p₀`, every nonprincipal character `Ξ ≠ 1` modulo `2 * p₀` satisfies
`p₀ ≤ Ξ.conductor`. -/
theorem conductor_ge_prime_of_ne_one_two_mul_prime {p₀ : ℕ} [NeZero (2 * p₀)]
    (hp₀ : p₀.Prime) (hodd : p₀ % 2 = 1)
    {Ξ : DirichletCharacter ℂ (2 * p₀)} (hΞ : Ξ ≠ 1) :
    p₀ ≤ Ξ.conductor := by
  let f := Ξ.conductor
  have hf0 : 0 < f := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero Ξ)
  have hfdvd : f ∣ 2 * p₀ := Ξ.conductor_dvd_level
  have hf_ne1 : f ≠ 1 := fun h1 => hΞ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  have hf_ne2 : f ≠ 2 := by
    intro h2
    have hprim : Ξ.primitiveCharacter.IsPrimitive := Ξ.primitiveCharacter_isPrimitive
    rw [DirichletCharacter.IsPrimitive] at hprim
    have htriv : ∀ (d : ℕ) (_hd : d = 2) (ψ : DirichletCharacter ℂ d), ψ.conductor = 1 := by
      rintro d rfl ψ
      rw [dirichlet_char_mod_two_eq_one ψ]
      exact DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
    have hc1 : Ξ.primitiveCharacter.conductor = 1 := htriv f h2 Ξ.primitiveCharacter
    dsimp only [f] at h2
    omega
  have hnot_dvd2 : ¬ (f ∣ 2) := by
    intro hd2
    have hle2 : f ≤ 2 := Nat.le_of_dvd (by omega) hd2
    omega
  have hnot_cop : ¬ f.Coprime p₀ := by
    intro hcop
    apply hnot_dvd2
    have hdvd' : f ∣ p₀ * 2 := by rwa [mul_comm] at hfdvd
    exact hcop.dvd_of_dvd_mul_left hdvd'
  have hp_dvd : p₀ ∣ f := by
    by_contra hnd
    have hcop_pf : p₀.Coprime f := (Nat.Prime.coprime_iff_not_dvd hp₀).mpr hnd
    exact hnot_cop hcop_pf.symm
  exact Nat.le_of_dvd hf0 hp_dvd

/-- Unit-normalized mod-`3`-sieved profile on `Ico 1 (2 * p₀)`:
`u^(3)(n) = 3 / 2` if `1 ≤ n < 2 p₀` and `gcd(n, 6 p₀) = 1`, else `0`. -/
def modThreeSievedUnitProfile (p₀ n : ℕ) : ℝ :=
  if n ∈ Ico 1 (2 * p₀) ∧ n.Coprime (6 * p₀) then (3 / 2 : ℝ) else 0

private lemma parity_weighted_character_moment_eq_goldbach {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {u : ℕ → ℝ} (hcop : ∀ n ∈ Ico 1 M, u n ≠ 0 → n.Coprime M) :
    ∑ Ξ : DirichletCharacter ℂ M,
        Ξ (-1) * ((‖∑ n ∈ Ico 1 M, (u n : ℂ) * Ξ (n : ZMod M)‖ ^ 2 : ℝ) : ℂ) =
      (M.totient : ℂ) * ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) := by
  let S_cop := (Ico 1 M).filter (fun n => n.Coprime M)
  have htrim : ∀ Ξ : DirichletCharacter ℂ M,
      ∑ n ∈ Ico 1 M, (u n : ℂ) * Ξ (n : ZMod M) =
        ∑ n ∈ S_cop, (u n : ℂ) * Ξ (n : ZMod M) := fun Ξ => by
    dsimp only [S_cop]
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hc : n.Coprime M
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hu0 : u n = 0 := by by_contra hne; exact hc (hcop n hn hne)
      simp [hu0]
  have hterm : ∀ Ξ : DirichletCharacter ℂ M,
      Ξ (-1) * ((‖∑ n ∈ Ico 1 M, (u n : ℂ) * Ξ (n : ZMod M)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ S_cop, ∑ n₂ ∈ S_cop,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            (Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M))) := by
    intro Ξ
    rw [htrim Ξ]
    have hnsq :
        ((‖∑ n ∈ S_cop, (u n : ℂ) * Ξ (n : ZMod M)‖ ^ 2 : ℝ) : ℂ) =
          (∑ n₁ ∈ S_cop, (u n₁ : ℂ) * Ξ (n₁ : ZMod M)) *
            star (∑ n₂ ∈ S_cop, (u n₂ : ℂ) * Ξ (n₂ : ZMod M)) := by
      change _ = _ * (starRingEnd ℂ) _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hnsq, star_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      Complex.ofReal_mul, map_mul]
    ring
  rw [sum_congr rfl (fun Ξ _ => hterm Ξ), sum_comm]
  have hcomm2 :
      (∑ n₁ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ M, ∑ n₂ ∈ S_cop,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            (Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M)))) =
        ∑ n₁ ∈ S_cop, ∑ n₂ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            (Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M))) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have hrow : ∀ n₁ ∈ S_cop,
      ∑ n₂ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            (Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M))) =
        (M.totient : ℂ) * ((u n₁ * u (M - n₁) : ℝ) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨hn1_ico, hn1_cop⟩ := mem_filter.mp hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn1_ico
    let u₁ : (ZMod M)ˣ := ZMod.unitOfCoprime n₁ hn1_cop
    have hpartner_cop : (M - n₁).Coprime M := by
      simp only [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      rw [← hn1_cop.gcd_eq_one]
      have hd1 := Nat.gcd_dvd_left (M - n₁) M
      have hd2 := Nat.gcd_dvd_right (M - n₁) M
      have hsub := Nat.dvd_sub hd2 hd1
      rw [show M - (M - n₁) = n₁ by omega] at hsub
      exact Nat.dvd_gcd hsub hd2
    have hpartner_mem : (M - n₁) ∈ S_cop :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hpartner_cop⟩
    have hcol : ∀ n₂ ∈ S_cop,
        ∑ Ξ : DirichletCharacter ℂ M,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              (Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M))) =
          if n₂ = M - n₁ then (M.totient : ℂ) * ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
      intro n₂ hn₂
      obtain ⟨hn2_ico, hn2_cop⟩ := mem_filter.mp hn₂
      obtain ⟨_, h2_hi⟩ := mem_Ico.mp hn2_ico
      let u₂ : (ZMod M)ˣ := ZMod.unitOfCoprime n₂ hn2_cop
      rw [← mul_sum]
      have horth :
          (∑ Ξ : DirichletCharacter ℂ M,
              Ξ ((-1 : ZMod M) * (n₁ : ZMod M)) * star (Ξ (n₂ : ZMod M))) =
            if (-u₁ : (ZMod M)ˣ) = u₂ then (M.totient : ℂ) else 0 := by
        have hneg_u1 : ((-u₁ : (ZMod M)ˣ) : ZMod M) = (-1 : ZMod M) * (n₁ : ZMod M) := by
          rw [Units.val_neg, ZMod.coe_unitOfCoprime, neg_one_mul]
        have hu2_coe : (u₂ : ZMod M) = (n₂ : ZMod M) := ZMod.coe_unitOfCoprime n₂ hn2_cop
        simp_rw [← hneg_u1, ← hu2_coe, MulChar.star_apply', MulChar.inv_apply,
          Ring.inverse_unit, ← map_mul]
        rw [DirichletCharacter.sum_characters_eq]
        have heq_u :
            ((((-u₁ : (ZMod M)ˣ) : ZMod M) * (((u₂⁻¹ : (ZMod M)ˣ) : ZMod M))) = 1) ↔
              (-u₁ : (ZMod M)ˣ) = u₂ := by
          change Units.val ((-u₁) * u₂⁻¹) = Units.val (1 : (ZMod M)ˣ) ↔ _
          rw [Units.val_inj, mul_inv_eq_one]
        simp only [heq_u]
      rw [horth]
      have hu_iff : ((-u₁ : (ZMod M)ˣ) = u₂) ↔ (n₂ = M - n₁) := by
        rw [← Units.val_inj, Units.val_neg, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
        constructor
        · intro hcast
          have hp_cast : ((M - n₁ : ℕ) : ZMod M) = -(n₁ : ZMod M) := by
            apply eq_neg_of_add_eq_zero_left
            have h1 : ((M - n₁ : ℕ) : ZMod M) + (n₁ : ZMod M) =
                (((M - n₁) + n₁ : ℕ) : ZMod M) := (Nat.cast_add _ _).symm
            rw [h1, show M - n₁ + n₁ = M by omega, ZMod.natCast_self]
          rw [← hp_cast] at hcast
          have hv := congrArg ZMod.val hcast.symm
          rwa [ZMod.val_natCast_of_lt h2_hi,
            ZMod.val_natCast_of_lt (by omega : M - n₁ < M)] at hv
        · rintro rfl
          symm
          apply eq_neg_of_add_eq_zero_left
          have h1 : ((M - n₁ : ℕ) : ZMod M) + (n₁ : ZMod M) =
              (((M - n₁) + n₁ : ℕ) : ZMod M) := (Nat.cast_add _ _).symm
          rw [h1, show M - n₁ + n₁ = M by omega, ZMod.natCast_self]
      by_cases heq2 : n₂ = M - n₁
      · rw [if_pos (hu_iff.mpr heq2), if_pos heq2, mul_comm]
      · rw [if_neg (fun h => heq2 (hu_iff.mp h)), if_neg heq2, mul_zero]
    rw [sum_congr rfl hcol, sum_ite_eq' S_cop (M - n₁), if_pos hpartner_mem]
  rw [sum_congr rfl hrow, ← mul_sum]
  congr 1
  dsimp only [S_cop]
  rw [sum_filter]
  have hfull :
      ∑ a ∈ Ico 1 M, (if a.Coprime M then ((u a * u (M - a) : ℝ) : ℂ) else 0) =
        ∑ a ∈ Ico 1 M, ((u a * u (M - a) : ℝ) : ℂ) := by
    refine sum_congr rfl fun a ha => ?_
    by_cases hc : a.Coprime M
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hu0 : u a = 0 := by by_contra hne; exact hc (hcop a ha hne)
      simp [hu0]
  rw [hfull, Complex.ofReal_sum]
  have _ := hM
  rfl

/-- **Exact `-1 / 4` mod-`3` twin-prime Euler-deficit aliasing into conductors `≥ p₀ = M / 2`:**
for every prime `p₀` with `p₀ % 6 = 1`, `modThreeSievedUnitProfile p₀` has unit-normalized mass
`φ(2 p₀)`, Goldbach pair weight `(3 / 4) φ(2 p₀)`, and high-conductor deficit `-(1 / 4) φ(2 p₀)`
across `{Ξ mod 2 p₀ : p₀ ≤ Ξ.conductor}`. -/
theorem modThreeSievedUnitProfile_euler_deficit_aliases_to_high_conductors {p₀ : ℕ}
    [NeZero (2 * p₀)] (hp₀ : p₀.Prime) (hmod6 : p₀ % 6 = 1) :
    let u := modThreeSievedUnitProfile p₀
    ∑ n ∈ Ico 1 (2 * p₀), u n = ((2 * p₀).totient : ℝ) ∧
      ∑ a ∈ Ico 1 (2 * p₀), u a * u (2 * p₀ - a) = (3 / 4 : ℝ) * ((2 * p₀).totient : ℝ) ∧
      (1 / (((2 * p₀).totient : ℂ))) *
          ∑ Ξ ∈ (univ : Finset (DirichletCharacter ℂ (2 * p₀))).filter
              (fun Ξ => p₀ ≤ Ξ.conductor),
            Ξ (-1) * ((‖∑ n ∈ Ico 1 (2 * p₀), (u n : ℂ) * Ξ (n : ZMod (2 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        -((((1 / 4 : ℝ) * ((2 * p₀).totient : ℝ) : ℝ)) : ℂ) := by
  intro u
  have hp₀_ge7 : 7 ≤ p₀ := by
    have h2 := hp₀.two_le
    by_contra hlt
    have hp1 : p₀ = 1 := by omega
    exact hp₀.ne_one hp1
  have hodd_p : p₀ % 2 = 1 := by omega
  let j : ℕ := p₀ / 6
  have hj_pos : 1 ≤ j := by dsimp only [j]; omega
  have hp_eq : p₀ = 6 * j + 1 := by dsimp only [j]; omega
  have htot_2p : (2 * p₀).totient = 6 * j := by
    have hcop2p : Nat.Coprime 2 p₀ :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun ⟨c, hc⟩ => by omega)
    rw [Nat.totient_mul hcop2p, Nat.totient_prime hp₀, Nat.totient_prime Nat.prime_two]
    omega
  -- Characterize `n ∈ Ico 1 (2 * p₀)` with `n.Coprime (6 * p₀)`.
  have hcop6p_iff : ∀ n ∈ Ico 1 (2 * p₀),
      n.Coprime (6 * p₀) ↔ (n % 6 = 1 ∨ n % 6 = 5) ∧ n ≠ p₀ := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hn
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hc6, hcp⟩
      have hmod_15 : n % 6 = 1 ∨ n % 6 = 5 := by
        have hnd2 : ¬ 2 ∣ n := fun h2 => by
          have h21 : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd h2 ⟨3, rfl⟩
          rw [hc6.gcd_eq_one] at h21; omega
        have hnd3 : ¬ 3 ∣ n := fun h3 => by
          have h31 : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd h3 ⟨2, rfl⟩
          rw [hc6.gcd_eq_one] at h31; omega
        by_contra hnot
        rcases (show n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 by omega) with h0 | h2 | h3 | h4
        · exact hnd2 ⟨n / 2, by omega⟩
        · exact hnd2 ⟨n / 2, by omega⟩
        · exact hnd3 ⟨n / 3, by omega⟩
        · exact hnd2 ⟨n / 2, by omega⟩
      have hne_p : n ≠ p₀ := by
        rintro rfl
        rw [Nat.coprime_self] at hcp
        omega
      exact ⟨hmod_15, hne_p⟩
    · rintro ⟨hmod_15, hne_p⟩
      refine ⟨?_, ?_⟩
      · have hcop2 : n.Coprime 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun ⟨c, hc⟩ => by omega)).symm
        have hcop3 : n.Coprime 3 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (fun ⟨c, hc⟩ => by omega)).symm
        simpa only [show 2 * 3 = 6 by norm_num] using hcop2.mul_right hcop3
      · apply Nat.Coprime.symm
        refine (Nat.Prime.coprime_iff_not_dvd hp₀).mpr ?_
        rintro ⟨k, rfl⟩
        have hk_pos : 0 < k := by omega
        have hk_lt2 : k < 2 := by
          by_contra h2
          have hge : p₀ * 2 ≤ p₀ * k := Nat.mul_le_mul_left p₀ (by omega)
          omega
        have hk1 : k = 1 := by omega
        subst hk1
        exact hne_p (mul_one p₀)
  -- Explicit set decomposition into `A₁ = ((range (2 j + 1)).erase j).image (6 * · + 1)` and `A₅ = (range (2 j)).image (6 * · + 5)`.
  let A₁ := ((range (2 * j + 1)).erase j).image (fun t => 6 * t + 1)
  let A₅ := (range (2 * j)).image (fun t => 6 * t + 5)
  have hA₁_card : A₁.card = 2 * j := by
    dsimp only [A₁]
    rw [card_image_of_injective _ (fun t₁ t₂ h => by omega),
      card_erase_of_mem (mem_range.mpr (by omega)), card_range]
    omega
  have hA₅_card : A₅.card = 2 * j := by
    dsimp only [A₅]
    rw [card_image_of_injective _ (fun t₁ t₂ h => by omega), card_range]
  have hA_disj : Disjoint A₁ A₅ := by
    rw [disjoint_left]
    intro n h1 h5
    obtain ⟨t₁, _, rfl⟩ := mem_image.mp h1
    obtain ⟨t₂, _, rfl⟩ := mem_image.mp h5
    omega
  have hsupp_eq : (Ico 1 (2 * p₀)).filter (fun n => n.Coprime (6 * p₀)) = A₁ ∪ A₅ := by
    ext n
    simp only [mem_filter, mem_union, A₁, A₅, mem_image, mem_erase, mem_range]
    constructor
    · rintro ⟨hn_ico, hcop⟩
      obtain ⟨hmod_15, hne_p⟩ := (hcop6p_iff n hn_ico).mp hcop
      obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hn_ico
      rcases hmod_15 with hm1 | hm5
      · left
        refine ⟨n / 6, ⟨?_, ?_⟩, by omega⟩
        · intro htj; apply hne_p; omega
        · omega
      · right
        refine ⟨n / 6, ?_, by omega⟩
        omega
    · rintro (⟨t, ⟨ht_ne, ht_lt⟩, rfl⟩ | ⟨t, ht_lt, rfl⟩)
      · have hn_ico : 6 * t + 1 ∈ Ico 1 (2 * p₀) := mem_Ico.mpr ⟨by omega, by omega⟩
        exact ⟨hn_ico, (hcop6p_iff _ hn_ico).mpr ⟨Or.inl (by omega), by omega⟩⟩
      · have hn_ico : 6 * t + 5 ∈ Ico 1 (2 * p₀) := mem_Ico.mpr ⟨by omega, by omega⟩
        exact ⟨hn_ico, (hcop6p_iff _ hn_ico).mpr ⟨Or.inr (by omega), by omega⟩⟩
  have hmass : ∑ n ∈ Ico 1 (2 * p₀), u n = ((2 * p₀).totient : ℝ) := by
    dsimp only [u, modThreeSievedUnitProfile]
    have htrim :
        ∑ n ∈ Ico 1 (2 * p₀),
            (if n ∈ Ico 1 (2 * p₀) ∧ n.Coprime (6 * p₀) then (3 / 2 : ℝ) else 0) =
          ∑ _n ∈ (Ico 1 (2 * p₀)).filter (fun n => n.Coprime (6 * p₀)), (3 / 2 : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      by_cases hc : n.Coprime (6 * p₀)
      · simp [hn, hc]
      · simp [hn, hc]
    rw [htrim, hsupp_eq, sum_const, card_union_of_disjoint hA_disj, hA₁_card, hA₅_card,
      nsmul_eq_mul, htot_2p]
    push_cast
    ring
  have hgold :
      ∑ a ∈ Ico 1 (2 * p₀), u a * u (2 * p₀ - a) = (3 / 4 : ℝ) * ((2 * p₀).totient : ℝ) := by
    have hterm : ∀ a ∈ Ico 1 (2 * p₀),
        u a * u (2 * p₀ - a) = if a ∈ A₁ then (9 / 4 : ℝ) else 0 := by
      intro a ha
      obtain ⟨ha_lo, ha_hi⟩ := mem_Ico.mp ha
      have hpartner_ico : 2 * p₀ - a ∈ Ico 1 (2 * p₀) := mem_Ico.mpr ⟨by omega, by omega⟩
      by_cases ha1 : a ∈ A₁
      · rw [if_pos ha1]
        have ha_mem : a ∈ (Ico 1 (2 * p₀)).filter (fun n => n.Coprime (6 * p₀)) := by
          rw [hsupp_eq]; exact mem_union_left _ ha1
        have ha_cop : a.Coprime (6 * p₀) := (mem_filter.mp ha_mem).2
        obtain ⟨t, ht_mem, rfl⟩ := mem_image.mp ha1
        obtain ⟨ht_ne, ht_lt⟩ := mem_erase.mp ht_mem
        have ht_rng := mem_range.mp ht_lt
        have hp_mod6 : (2 * p₀ - (6 * t + 1)) % 6 = 1 := by omega
        have hp_nep : 2 * p₀ - (6 * t + 1) ≠ p₀ := by omega
        have hp_cop : (2 * p₀ - (6 * t + 1)).Coprime (6 * p₀) :=
          (hcop6p_iff _ hpartner_ico).mpr ⟨Or.inl hp_mod6, hp_nep⟩
        dsimp only [u, modThreeSievedUnitProfile]
        rw [if_pos ⟨ha, ha_cop⟩, if_pos ⟨hpartner_ico, hp_cop⟩]
        norm_num
      · rw [if_neg ha1]
        by_cases ha_cop : a.Coprime (6 * p₀)
        · have ha_in : a ∈ A₁ ∪ A₅ := by rw [← hsupp_eq]; exact mem_filter.mpr ⟨ha, ha_cop⟩
          have ha5 : a ∈ A₅ := (mem_union.mp ha_in).resolve_left ha1
          obtain ⟨t, _, rfl⟩ := mem_image.mp ha5
          have hp_not_cop : ¬ (2 * p₀ - (6 * t + 5)).Coprime (6 * p₀) := by
            intro hpc
            obtain ⟨hmod_p, _⟩ := (hcop6p_iff _ hpartner_ico).mp hpc
            omega
          dsimp only [u, modThreeSievedUnitProfile]
          rw [if_neg (fun h => hp_not_cop h.2), mul_zero]
        · dsimp only [u, modThreeSievedUnitProfile]
          rw [if_neg (fun h => ha_cop h.2), zero_mul]
    have hA₁_sub : A₁ ⊆ Ico 1 (2 * p₀) := by
      intro a ha
      have h : a ∈ (Ico 1 (2 * p₀)).filter (fun n => n.Coprime (6 * p₀)) := by
        rw [hsupp_eq]; exact mem_union_left _ ha
      exact (mem_filter.mp h).1
    rw [sum_congr rfl hterm, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hA₁_sub, sum_const, hA₁_card, nsmul_eq_mul, htot_2p]
    push_cast
    ring
  refine ⟨hmass, hgold, ?_⟩
  have hcop_2p : ∀ n ∈ Ico 1 (2 * p₀), u n ≠ 0 → n.Coprime (2 * p₀) := by
    intro n _ hun
    dsimp only [u, modThreeSievedUnitProfile] at hun
    by_cases h : n ∈ Ico 1 (2 * p₀) ∧ n.Coprime (6 * p₀)
    · exact h.2.coprime_dvd_right ⟨3, by ring⟩
    · exfalso; exact hun (if_neg h)
  have htot_mom := parity_weighted_character_moment_eq_goldbach (by omega : 2 ≤ 2 * p₀) hcop_2p
  have hfilter_eq :
      (univ : Finset (DirichletCharacter ℂ (2 * p₀))).filter (fun Ξ => p₀ ≤ Ξ.conductor) =
        univ.erase 1 := by
    ext Ξ
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq]
    constructor
    · intro hle h1
      subst h1
      have hc1 : (1 : DirichletCharacter ℂ (2 * p₀)).conductor = 1 :=
        DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
      omega
    · intro hne
      exact conductor_ge_prime_of_ne_one_two_mul_prime hp₀ hodd_p hne
  rw [hfilter_eq]
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ (2 * p₀)))] at htot_mom
  have hprin_val :
      (1 : DirichletCharacter ℂ (2 * p₀)) (-1) *
          ((‖∑ n ∈ Ico 1 (2 * p₀),
              (u n : ℂ) * (1 : DirichletCharacter ℂ (2 * p₀)) (n : ZMod (2 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        ((((2 * p₀).totient : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [map_one, one_mul]
    have hsum1 :
        ∑ n ∈ Ico 1 (2 * p₀),
            (u n : ℂ) * (1 : DirichletCharacter ℂ (2 * p₀)) (n : ZMod (2 * p₀)) =
          ((∑ n ∈ Ico 1 (2 * p₀), u n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun n hn => ?_
      by_cases hun : u n = 0
      · simp [hun]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n (2 * p₀)).mpr (hcop_2p n hn hun)),
          mul_one]
    rw [hsum1, hmass, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hprin_val, hgold] at htot_mom
  have hφ_ne : (((2 * p₀).totient : ℂ)) ≠ 0 := by
    rw [htot_2p]; exact_mod_cast (show 6 * j ≠ 0 by omega)
  have hsub_mom :
      ∑ x ∈ univ.erase (1 : DirichletCharacter ℂ (2 * p₀)),
          x (-1) * ((‖∑ n ∈ Ico 1 (2 * p₀), (u n : ℂ) * x (n : ZMod (2 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        (((2 * p₀).totient : ℂ)) * -((((1 / 4 : ℝ) * ((2 * p₀).totient : ℝ) : ℝ)) : ℂ) := by
    have hid :
        (((2 * p₀).totient : ℂ)) * -((((1 / 4 : ℝ) * ((2 * p₀).totient : ℝ) : ℝ)) : ℂ) +
          ((((2 * p₀).totient : ℝ) ^ 2 : ℝ) : ℂ) =
        (((2 * p₀).totient : ℂ)) * ((((3 / 4 : ℝ) * ((2 * p₀).totient : ℝ) : ℝ)) : ℂ) := by
      push_cast; ring
    linear_combination htot_mom + hid
  rw [hsub_mom, one_div, inv_mul_cancel_left₀ hφ_ne]

/-! ## §2. Complete `-φ(4 p₀)` Mod-`8` High-Conductor Aliasing at `M = 4 p₀` -/

private lemma dirichlet_char_mod_four_eq_one_or_chi4 (ψ : DirichletCharacter ℂ 4) :
    ψ = 1 ∨ ψ = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
  have h3_sq : (((3 : ℕ) : ZMod 4) * ((3 : ℕ) : ZMod 4)) = 1 := by
    have h9 : (((3 : ℕ) : ZMod 4) * ((3 : ℕ) : ZMod 4)) = ((1 + 4 * 2 : ℕ) : ZMod 4) := by
      push_cast; ring
    rw [h9]
    push_cast
    rw [ZMod.natCast_self 4, zero_mul, add_zero]
  have hψ3_sq : (ψ ((3 : ℕ) : ZMod 4)) ^ 2 = 1 := by
    rw [sq, ← map_mul, h3_sq, map_one]
  rcases sq_eq_one_iff.mp hψ3_sq with hpos | hneg
  · left
    apply MulChar.ext'
    intro x
    by_cases hx : IsUnit x
    · have hlt : x.val < 4 := ZMod.val_lt x
      have hcop : x.val.Coprime 4 :=
        (ZMod.isUnit_iff_coprime x.val 4).mp (by rw [ZMod.natCast_zmod_val]; exact hx)
      have hodd : x.val % 2 = 1 := by
        by_contra hne
        have h21 : 2 ∣ Nat.gcd x.val 4 := Nat.dvd_gcd ⟨x.val / 2, by omega⟩ ⟨2, rfl⟩
        rw [hcop.gcd_eq_one] at h21; omega
      rcases (show x.val = 1 ∨ x.val = 3 by omega) with h1 | h3
      · have hxe : x = 1 := by rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_one]
        rw [hxe, map_one, map_one]
      · have hxe : x = ((3 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_zmod_val x, h3]
        rw [hxe, hpos, MulChar.one_apply hx]
    · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]
  · right
    apply MulChar.ext'
    intro x
    by_cases hx : IsUnit x
    · have hlt : x.val < 4 := ZMod.val_lt x
      have hcop : x.val.Coprime 4 :=
        (ZMod.isUnit_iff_coprime x.val 4).mp (by rw [ZMod.natCast_zmod_val]; exact hx)
      have hodd : x.val % 2 = 1 := by
        by_contra hne
        have h21 : 2 ∣ Nat.gcd x.val 4 := Nat.dvd_gcd ⟨x.val / 2, by omega⟩ ⟨2, rfl⟩
        rw [hcop.gcd_eq_one] at h21; omega
      rcases (show x.val = 1 ∨ x.val = 3 by omega) with h1 | h3
      · have hxe : x = ((1 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_zmod_val x, h1]
        rw [hxe, Nat.cast_one, map_one, map_one]
      · have hxe : x = ((3 : ℕ) : ZMod 4) := by rw [← ZMod.natCast_zmod_val x, h3]
        rw [hxe, hneg, MulChar.ringHomComp_apply,
          ZMod.χ₄_nat_three_mod_four (by omega : 3 % 4 = 3)]
        norm_num
    · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

/-- **Classification of low-conductor characters (`Ξ.conductor < p₀`) modulo `4 * p₀`:**
for every odd prime `p₀ ≥ 3`, every character `Ξ : DirichletCharacter ℂ (4 * p₀)` with
`Ξ.conductor < p₀` is either `1` or the lifted conductor-`4` odd character. -/
theorem conductor_lt_prime_four_mul_prime_eq {p₀ : ℕ} [NeZero (4 * p₀)]
    (hp₀ : p₀.Prime) (_hp3 : 3 ≤ p₀)
    {Ξ : DirichletCharacter ℂ (4 * p₀)} (hlt : Ξ.conductor < p₀) :
    Ξ = 1 ∨
      Ξ = (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)).changeLevel (dvd_mul_right 4 p₀) := by
  let f := Ξ.conductor
  have hf0 : 0 < f := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero Ξ)
  have hfdvd : f ∣ 4 * p₀ := Ξ.conductor_dvd_level
  have hnot_p : ¬ (p₀ ∣ f) := fun hpf => by
    have hge : p₀ ≤ f := Nat.le_of_dvd hf0 hpf
    omega
  have hcop_fp : f.Coprime p₀ := ((Nat.Prime.coprime_iff_not_dvd hp₀).mpr hnot_p).symm
  have hf4 : f ∣ 4 := by
    have hdvd' : f ∣ p₀ * 4 := by rwa [mul_comm] at hfdvd
    exact hcop_fp.dvd_of_dvd_mul_left hdvd'
  let ψ₄ : DirichletCharacter ℂ 4 := Ξ.primitiveCharacter.changeLevel hf4
  have hΞ_eq : Ξ = ψ₄.changeLevel (dvd_mul_right 4 p₀) := by
    rw [← Ξ.changeLevel_primitiveCharacter]
    apply MulChar.ext'
    intro x
    by_cases hx : IsUnit x
    · let a := x.val
      have hax : (a : ZMod (4 * p₀)) = x := ZMod.natCast_zmod_val x
      have hc4p : a.Coprime (4 * p₀) := (ZMod.isUnit_iff_coprime a (4 * p₀)).mp (by rwa [hax])
      have hc4 : a.Coprime 4 := hc4p.coprime_dvd_right (dvd_mul_right 4 p₀)
      obtain ⟨u4p, hu4p⟩ := (ZMod.isUnit_iff_coprime a (4 * p₀)).mpr hc4p
      obtain ⟨u4, hu4⟩ := (ZMod.isUnit_iff_coprime a 4).mpr hc4
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd Ξ.primitiveCharacter hfdvd u4p
      rw [hu4p, ZMod.cast_natCast hfdvd] at h1
      have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ₄ (dvd_mul_right 4 p₀) u4p
      rw [hu4p, ZMod.cast_natCast (dvd_mul_right 4 p₀)] at h2
      have h3 := DirichletCharacter.changeLevel_eq_cast_of_dvd Ξ.primitiveCharacter hf4 u4
      rw [hu4, ZMod.cast_natCast hf4] at h3
      rw [← hax, h1, h2]
      dsimp only [ψ₄]
      exact h3.symm
    · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]
  rcases dirichlet_char_mod_four_eq_one_or_chi4 ψ₄ with h1 | hchi4
  · left
    rw [hΞ_eq, h1, DirichletCharacter.changeLevel_one]
  · right
    rw [hΞ_eq, hchi4]

/-- Mod-`8` Goldbach-evading profile on `Ico 1 (4 * p₀)`:
`w₈(n) = 2` if `1 ≤ n < 4 p₀`, `gcd(n, 4 p₀) = 1`, and `n % 8 ∈ {1, 7}`, else `0`. -/
def modEightEvadingProfile (p₀ n : ℕ) : ℝ :=
  if n ∈ Ico 1 (4 * p₀) ∧ n.Coprime (4 * p₀) ∧ (n % 8 = 1 ∨ n % 8 = 7) then 2 else 0

/-- **Complete `-φ(4 p₀)` mod-`8` high-conductor aliasing theorem (`p₀ % 8 ∈ {1, 3}` prime):**
`modEightEvadingProfile p₀` matches the uniform unit profile on **every** character of conductor
`< p₀` (`S(w₈, 1) = φ(4 p₀)` and `S(w₈, Ξ) = 0` for all `Ξ ≠ 1` with `Ξ.conductor < p₀`), yet has
`∑_{1 ≤ a < 4 p₀} w₈(a) w₈(4 p₀ - a) = 0`, forcing `100%` of the cancelling deficit `-φ(4 p₀)`
into maximal conductors `p₀ ≤ Ξ.conductor`. -/
theorem modEightEvadingProfile_complete_aliasing_to_high_conductors {p₀ : ℕ}
    [NeZero (4 * p₀)] (hp₀ : p₀.Prime) (hmod8 : p₀ % 8 = 1 ∨ p₀ % 8 = 3) :
    let w := modEightEvadingProfile p₀
    (∑ n ∈ Ico 1 (4 * p₀),
        (w n : ℂ) * (1 : DirichletCharacter ℂ (4 * p₀)) (n : ZMod (4 * p₀)) =
      ((4 * p₀).totient : ℂ)) ∧
      (∀ Ξ : DirichletCharacter ℂ (4 * p₀), Ξ.conductor < p₀ → Ξ ≠ 1 →
        ∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀)) = 0) ∧
      ∑ a ∈ Ico 1 (4 * p₀), w a * w (4 * p₀ - a) = 0 ∧
      (1 / (((4 * p₀).totient : ℂ))) *
          ∑ Ξ ∈ (univ : Finset (DirichletCharacter ℂ (4 * p₀))).filter
              (fun Ξ => p₀ ≤ Ξ.conductor),
            Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        -(((4 * p₀).totient : ℝ) : ℂ) := by
  intro w
  have hp3 : 3 ≤ p₀ := by
    have h2 := hp₀.two_le
    rcases hmod8 with hm | hm <;> omega
  let q₈ : ℕ := (p₀ - 1) / 2
  have hq₈_pos : 1 ≤ q₈ := by dsimp only [q₈]; omega
  have h4p_eq : 4 * p₀ = 8 * q₈ + 4 := by dsimp only [q₈]; omega
  have htot_4p : (4 * p₀).totient = 4 * q₈ := by
    have hcop4p : Nat.Coprime 4 p₀ := by
      have h2 : Nat.Coprime 2 p₀ :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun ⟨c, hc⟩ => by rcases hmod8 with hm | hm <;> omega)
      simpa using h2.pow_left 2
    have htot4 : Nat.totient 4 = 2 := by
      have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 2)
      norm_num at h; exact h
    rw [Nat.totient_mul hcop4p, htot4, Nat.totient_prime hp₀]
    dsimp only [q₈]; omega
  -- Odd integers in `Ico 1 (4 * p₀)` are coprime to `4 * p₀` iff `n ≠ p₀ ∧ n ≠ 3 * p₀`.
  have hcop4p_odd_iff : ∀ n ∈ Ico 1 (4 * p₀), n % 2 = 1 →
      (n.Coprime (4 * p₀) ↔ n ≠ p₀ ∧ n ≠ 3 * p₀) := by
    intro n hn hodd_n
    obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hn
    rw [Nat.coprime_mul_iff_right]
    have hcop4 : n.Coprime 4 := by
      have h2 : n.Coprime 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun ⟨c, hc⟩ => by omega)).symm
      simpa using h2.pow_right 2
    simp only [hcop4, true_and]
    constructor
    · intro hcp
      refine ⟨?_, ?_⟩
      · rintro rfl; rw [Nat.coprime_self] at hcp; omega
      · intro h3p
        have hp_dvd : p₀ ∣ Nat.gcd n p₀ := Nat.dvd_gcd ⟨3, by linarith⟩ (dvd_refl p₀)
        rw [hcp.gcd_eq_one] at hp_dvd
        have hple1 := Nat.le_of_dvd one_pos hp_dvd
        omega
    · rintro ⟨hne1, hne3⟩
      apply Nat.Coprime.symm
      refine (Nat.Prime.coprime_iff_not_dvd hp₀).mpr ?_
      rintro ⟨k, rfl⟩
      have hk_odd : k % 2 = 1 := by
        by_contra hke
        have h2n : (p₀ * k) % 2 = 0 := by omega
        omega
      have hk_pos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst hkz; omega
      have hk_lt4 : k < 4 := by
        by_contra hk4
        have hge : p₀ * 4 ≤ p₀ * k := Nat.mul_le_mul_left p₀ (by omega)
        omega
      rcases (show k = 1 ∨ k = 3 by omega) with rfl | rfl
      · exact hne1 (mul_one p₀)
      · exact hne3 (mul_comm p₀ 3)
  let B₁ := (Ico 1 (4 * p₀)).filter (fun n => n.Coprime (4 * p₀) ∧ n % 8 = 1)
  let B₇ := (Ico 1 (4 * p₀)).filter (fun n => n.Coprime (4 * p₀) ∧ n % 8 = 7)
  have hB₁_card : B₁.card = q₈ := by
    let t_bad : ℕ := if p₀ % 8 = 1 then p₀ / 8 else (3 * p₀) / 8
    have ht_bad_mem : t_bad ∈ range (q₈ + 1) := by
      rw [mem_range]
      dsimp only [t_bad, q₈]
      rcases hmod8 with hm | hm
      · rw [if_pos hm]; omega
      · rw [if_neg (by omega)]; omega
    have hB₁_eq : B₁ = ((range (q₈ + 1)).erase t_bad).image (fun t => 8 * t + 1) := by
      ext n
      simp only [B₁, mem_filter, mem_image, mem_erase, mem_range]
      constructor
      · rintro ⟨hn_ico, hcop, hm8⟩
        obtain ⟨hn_lo, hn_hi⟩ := mem_Ico.mp hn_ico
        obtain ⟨hne1, hne3⟩ := (hcop4p_odd_iff n hn_ico (by omega)).mp hcop
        refine ⟨n / 8, ⟨?_, by omega⟩, by omega⟩
        intro heq_t
        dsimp only [t_bad] at heq_t
        rcases hmod8 with hm | hm
        · rw [if_pos hm] at heq_t; apply hne1; omega
        · rw [if_neg (by omega)] at heq_t; apply hne3; omega
      · rintro ⟨t, ⟨ht_ne, ht_lt⟩, rfl⟩
        have hn_ico : 8 * t + 1 ∈ Ico 1 (4 * p₀) := mem_Ico.mpr ⟨by omega, by omega⟩
        refine ⟨hn_ico, (hcop4p_odd_iff _ hn_ico (by omega)).mpr ⟨?_, ?_⟩, by omega⟩
        · intro heq1
          apply ht_ne
          dsimp only [t_bad]
          rcases hmod8 with hm | hm
          · rw [if_pos hm]; omega
          · exfalso; omega
        · intro heq3
          apply ht_ne
          dsimp only [t_bad]
          rcases hmod8 with hm | hm
          · exfalso; omega
          · rw [if_neg (by omega)]; omega
    rw [hB₁_eq, card_image_of_injective _ (fun t₁ t₂ h => by omega),
      card_erase_of_mem ht_bad_mem, card_range]
    omega
  have hB₇_card : B₇.card = q₈ := by
    have hB₇_eq : B₇ = (range q₈).image (fun t => 8 * t + 7) := by
      ext n
      simp only [B₇, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hn_ico, _, hm8⟩
        obtain ⟨_, hn_hi⟩ := mem_Ico.mp hn_ico
        exact ⟨n / 8, by omega, by omega⟩
      · rintro ⟨t, ht_lt, rfl⟩
        have hn_ico : 8 * t + 7 ∈ Ico 1 (4 * p₀) := mem_Ico.mpr ⟨by omega, by omega⟩
        refine ⟨hn_ico, (hcop4p_odd_iff _ hn_ico (by omega)).mpr ⟨?_, ?_⟩, by omega⟩
        · rcases hmod8 with hm | hm <;> omega
        · rcases hmod8 with hm | hm <;> omega
    rw [hB₇_eq, card_image_of_injective _ (fun t₁ t₂ h => by omega), card_range]
  have hB_disj : Disjoint B₁ B₇ := by
    rw [disjoint_left]
    intro n h1 h7
    have hm1 := (mem_filter.mp h1).2.2
    have hm7 := (mem_filter.mp h7).2.2
    omega
  have hw_supp : (Ico 1 (4 * p₀)).filter
      (fun n => n.Coprime (4 * p₀) ∧ (n % 8 = 1 ∨ n % 8 = 7)) = B₁ ∪ B₇ := by
    ext n
    simp only [B₁, B₇, mem_union, mem_filter]
    tauto
  have hprin_sum :
      ∑ n ∈ Ico 1 (4 * p₀),
          (w n : ℂ) * (1 : DirichletCharacter ℂ (4 * p₀)) (n : ZMod (4 * p₀)) =
        ((4 * p₀).totient : ℂ) := by
    have hterm : ∀ n ∈ Ico 1 (4 * p₀),
        (w n : ℂ) * (1 : DirichletCharacter ℂ (4 * p₀)) (n : ZMod (4 * p₀)) =
          if n ∈ B₁ ∪ B₇ then (2 : ℂ) else 0 := by
      intro n hn
      by_cases hmem : n ∈ B₁ ∪ B₇
      · rw [if_pos hmem]
        have hfilt : n ∈ (Ico 1 (4 * p₀)).filter
            (fun m => m.Coprime (4 * p₀) ∧ (m % 8 = 1 ∨ m % 8 = 7)) := by
          rwa [hw_supp]
        obtain ⟨_, hc4p, hm8⟩ := mem_filter.mp hfilt
        dsimp only [w, modEightEvadingProfile]
        rw [if_pos ⟨hn, hc4p, hm8⟩,
          MulChar.one_apply ((ZMod.isUnit_iff_coprime n (4 * p₀)).mpr hc4p)]
        norm_num
      · rw [if_neg hmem]
        have hnot : ¬ (n.Coprime (4 * p₀) ∧ (n % 8 = 1 ∨ n % 8 = 7)) := by
          intro hc
          apply hmem
          rw [← hw_supp]
          exact mem_filter.mpr ⟨hn, hc⟩
        dsimp only [w, modEightEvadingProfile]
        rw [if_neg (fun h => hnot h.2)]
        simp
    have hsub : B₁ ∪ B₇ ⊆ Ico 1 (4 * p₀) := by
      rw [← hw_supp]; exact filter_subset _ _
    rw [sum_congr rfl hterm, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub,
      sum_const, card_union_of_disjoint hB_disj, hB₁_card, hB₇_card, nsmul_eq_mul, htot_4p]
    push_cast; ring
  have hchi4_sum :
      ∀ Ξ : DirichletCharacter ℂ (4 * p₀), Ξ.conductor < p₀ → Ξ ≠ 1 →
        ∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀)) = 0 := by
    intro Ξ hlt hne1
    have hΞ_chi4 :
        Ξ = (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)).changeLevel (dvd_mul_right 4 p₀) :=
      (conductor_lt_prime_four_mul_prime_eq hp₀ hp3 hlt).resolve_left hne1
    rw [hΞ_chi4]
    let χ4_lift : DirichletCharacter ℂ (4 * p₀) :=
      (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)).changeLevel (dvd_mul_right 4 p₀)
    have hterm : ∀ n ∈ Ico 1 (4 * p₀),
        (w n : ℂ) * χ4_lift (n : ZMod (4 * p₀)) =
          (if n ∈ B₁ then (2 : ℂ) else 0) + (if n ∈ B₇ then (-2 : ℂ) else 0) := by
      intro n hn
      by_cases h1 : n ∈ B₁
      · have hnot7 : n ∉ B₇ := Finset.disjoint_left.mp hB_disj h1
        obtain ⟨_, hc4p, hm8_1⟩ := mem_filter.mp h1
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n (4 * p₀)).mpr hc4p
        have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd
          (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (dvd_mul_right 4 p₀) u
        rw [hu, ZMod.cast_natCast (dvd_mul_right 4 p₀)] at hc
        dsimp only [w, modEightEvadingProfile, χ4_lift]
        rw [if_pos ⟨hn, hc4p, Or.inl hm8_1⟩, if_pos h1, if_neg hnot7, hc,
          MulChar.ringHomComp_apply, ZMod.χ₄_nat_one_mod_four (by omega : n % 4 = 1)]
        norm_num
      · by_cases h7 : n ∈ B₇
        · obtain ⟨_, hc4p, hm8_7⟩ := mem_filter.mp h7
          obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n (4 * p₀)).mpr hc4p
          have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd
            (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) (dvd_mul_right 4 p₀) u
          rw [hu, ZMod.cast_natCast (dvd_mul_right 4 p₀)] at hc
          dsimp only [w, modEightEvadingProfile, χ4_lift]
          rw [if_pos ⟨hn, hc4p, Or.inr hm8_7⟩, if_neg h1, if_pos h7, hc,
            MulChar.ringHomComp_apply, ZMod.χ₄_nat_three_mod_four (by omega : n % 4 = 3)]
          norm_num
        · have hnot : ¬ (n.Coprime (4 * p₀) ∧ (n % 8 = 1 ∨ n % 8 = 7)) := by
            intro hc
            have hmem : n ∈ B₁ ∪ B₇ := by rw [← hw_supp]; exact mem_filter.mpr ⟨hn, hc⟩
            rcases mem_union.mp hmem with hb1 | hb7
            · exact h1 hb1
            · exact h7 hb7
          dsimp only [w, modEightEvadingProfile]
          rw [if_neg (fun h => hnot h.2), if_neg h1, if_neg h7]
          simp
    have hsub1 : B₁ ⊆ Ico 1 (4 * p₀) := filter_subset _ _
    have hsub7 : B₇ ⊆ Ico 1 (4 * p₀) := filter_subset _ _
    change ∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * χ4_lift (n : ZMod (4 * p₀)) = 0
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_filter, ← sum_filter,
      filter_mem_eq_inter, filter_mem_eq_inter, inter_eq_right.mpr hsub1,
      inter_eq_right.mpr hsub7, sum_const, sum_const, hB₁_card, hB₇_card,
      nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hgold_zero : ∑ a ∈ Ico 1 (4 * p₀), w a * w (4 * p₀ - a) = 0 := by
    refine sum_eq_zero fun a _ => ?_
    dsimp only [w, modEightEvadingProfile]
    by_cases ha : a ∈ Ico 1 (4 * p₀) ∧ a.Coprime (4 * p₀) ∧ (a % 8 = 1 ∨ a % 8 = 7)
    · rw [if_pos ha, if_neg]
      · ring
      · rintro ⟨_, _, hp_mod8⟩
        have ha_lt : a < 4 * p₀ := (mem_Ico.mp ha.1).2
        rcases ha.2.2 with hm1 | hm7 <;> rcases hp_mod8 with hp1 | hp7 <;> omega
    · rw [if_neg ha, zero_mul]
  refine ⟨hprin_sum, hchi4_sum, hgold_zero, ?_⟩
  have hcop_w : ∀ n ∈ Ico 1 (4 * p₀), w n ≠ 0 → n.Coprime (4 * p₀) := by
    intro n _ hwn
    dsimp only [w, modEightEvadingProfile] at hwn
    by_cases h : n ∈ Ico 1 (4 * p₀) ∧ n.Coprime (4 * p₀) ∧ (n % 8 = 1 ∨ n % 8 = 7)
    · exact h.2.1
    · exfalso; exact hwn (if_neg h)
  have htot_mom := parity_weighted_character_moment_eq_goldbach (by omega : 2 ≤ 4 * p₀) hcop_w
  rw [hgold_zero, Complex.ofReal_zero, mul_zero] at htot_mom
  have hsplit := sum_filter_add_sum_filter_not
    (univ : Finset (DirichletCharacter ℂ (4 * p₀)))
    (fun Ξ => p₀ ≤ Ξ.conductor)
    (fun Ξ => Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀))‖ ^ 2 : ℝ) : ℂ))
  have hlow_sum :
      ∑ Ξ ∈ (univ : Finset (DirichletCharacter ℂ (4 * p₀))).filter (fun Ξ => ¬ p₀ ≤ Ξ.conductor),
          Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        ((((4 * p₀).totient : ℝ) ^ 2 : ℝ) : ℂ) := by
    have h1_mem : (1 : DirichletCharacter ℂ (4 * p₀)) ∈
        (univ : Finset (DirichletCharacter ℂ (4 * p₀))).filter (fun Ξ => ¬ p₀ ≤ Ξ.conductor) := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hc1 : (1 : DirichletCharacter ℂ (4 * p₀)).conductor = 1 :=
        DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl
      omega
    rw [← add_sum_erase _ _ h1_mem]
    have herase_zero :
        ∑ Ξ ∈ ((univ : Finset (DirichletCharacter ℂ (4 * p₀))).filter
            (fun Ξ => ¬ p₀ ≤ Ξ.conductor)).erase 1,
          Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀))‖ ^ 2 : ℝ) : ℂ) = 0 := by
      refine sum_eq_zero fun Ξ hΞ => ?_
      have hne1 : Ξ ≠ 1 := ne_of_mem_erase hΞ
      have hlt : Ξ.conductor < p₀ :=
        Nat.lt_of_not_le (mem_filter.mp (mem_of_mem_erase hΞ)).2
      rw [hchi4_sum Ξ hlt hne1, norm_zero]
      simp
    rw [herase_zero, add_zero, map_one, one_mul, hprin_sum, Complex.norm_natCast]
    push_cast; rfl
  rw [← hsplit, hlow_sum] at htot_mom
  have hφ_ne : (((4 * p₀).totient : ℂ)) ≠ 0 := by
    rw [htot_4p]; exact_mod_cast (show 4 * q₈ ≠ 0 by omega)
  have hhigh_eq :
      ∑ Ξ ∈ (univ : Finset (DirichletCharacter ℂ (4 * p₀))).filter (fun Ξ => p₀ ≤ Ξ.conductor),
          Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * p₀), (w n : ℂ) * Ξ (n : ZMod (4 * p₀))‖ ^ 2 : ℝ) : ℂ) =
        (((4 * p₀).totient : ℂ)) * -(((4 * p₀).totient : ℝ) : ℂ) := by
    have hid :
        (((4 * p₀).totient : ℂ)) * -(((4 * p₀).totient : ℝ) : ℂ) +
          ((((4 * p₀).totient : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    linear_combination htot_mom + hid
  rw [hhigh_eq, one_div, inv_mul_cancel_left₀ hφ_ne]

/-! ## §3. Auxiliary Enlarged-Circle Target Cancellation and Coprime CRT De-Aliasing -/

/-- **Auxiliary enlarged-circle target-cancellation identity (`Q₀ ≥ 2`, `M ≥ 2`):**
on `ℤ/(Q₀ M)ℤ`, the target `M` cancels completely from `e(-M r / (Q₀ M)) = e(-r / Q₀)`. -/
theorem auxiliary_enlarged_circle_target_cancellation_eq {Q₀ M : ℕ}
    (hQ₀ : 2 ≤ Q₀) (hM : 2 ≤ M) (u : ℕ → ℝ) :
    ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) =
      (1 / (((Q₀ * M : ℕ) : ℂ))) *
        ∑ r ∈ range (Q₀ * M),
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ)))) ^ 2 *
            ex (-((r : ℝ) / (Q₀ : ℝ))) := by
  have hQM_pos : 0 < Q₀ * M := Nat.mul_pos (by omega) (by omega)
  have hQMc : (((Q₀ * M : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hQM_pos.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hexp : ∀ r ∈ range (Q₀ * M),
      (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ)))) ^ 2 *
          ex (-((r : ℝ) / (Q₀ : ℝ))) =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) := by
    intro r _
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) *
            ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) *
            ex (-((r : ℝ) / (Q₀ : ℝ))) =
          ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      have h1 : -((r : ℝ) / (Q₀ : ℝ)) = -((M : ℝ) * (r : ℝ) / ((Q₀ : ℝ) * (M : ℝ))) := by
        rw [mul_comm (Q₀ : ℝ) (M : ℝ), mul_div_mul_left _ _ hMr]
      rw [h1]
      ring
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ)))) *
          ex (-((r : ℝ) / (Q₀ : ℝ)))
        = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            (ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) *
              ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) *
              ex (-((r : ℝ) / (Q₀ : ℝ)))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) := by
          rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 M,
      ∑ r ∈ range (Q₀ * M), ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) =
        (((Q₀ * M : ℕ) : ℂ)) * ((u n₁ * u (M - n₁) : ℝ) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ r ∈ range (Q₀ * M),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * M : ℕ) : ℝ))) =
          if n₂ = M - n₁ then (((Q₀ * M : ℕ) : ℂ)) * ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
      intro n₂ hn₂
      obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂
      rw [← mul_sum]
      have hM_le_QM : M ≤ Q₀ * M := Nat.le_mul_of_pos_left M (by omega)
      have hd : |(((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ))| < ((Q₀ * M : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [sum_ex_mul_div hQM_pos hd]
      by_cases heq : n₂ = M - n₁
      · have hz0 : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
        rw [if_pos hz0, if_pos heq, mul_comm]
      · have hzne : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero]
    rw [sum_congr rfl hrow, sum_ite_eq' (Ico 1 M) (M - n₁),
      if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
  rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hQMc, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

/-- **Exact coprime CRT de-aliased Goldbach identity (`Q₀ ≥ 2`, `M ≥ 2`, `Q₀.Coprime M`):**
reindexing `r ∈ range (Q₀ * M)` via `(Q₀ * x + M * y) % (Q₀ * M)` decouples the auxiliary modulus
`Q₀` from the target circle `ℤ/Mℤ` with zero target phase on `x ∈ range M`. -/
theorem auxiliary_crt_dealiased_goldbach_eq {Q₀ M : ℕ}
    (hQ₀ : 2 ≤ Q₀) (hM : 2 ≤ M) (hcop : Q₀.Coprime M) (u : ℕ → ℝ) :
    ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) =
      (1 / (Q₀ : ℂ)) *
        ∑ y ∈ range Q₀,
          ex (-((M : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
            ((1 / (M : ℂ)) *
              ∑ x ∈ range M,
                (∑ n ∈ Ico 1 M,
                  (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
                    ex ((n : ℝ) * (x : ℝ) / (M : ℝ))) ^ 2) := by
  have hQ0 : 0 < Q₀ := by omega
  have hM0 : 0 < M := by omega
  have hQM0 : 0 < Q₀ * M := mul_pos hQ0 hM0
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  letI : NeZero Q₀ := ⟨hQ0.ne'⟩
  letI : NeZero M := ⟨hM0.ne'⟩
  rw [auxiliary_enlarged_circle_target_cancellation_eq hQ₀ hM u]
  let S := range M ×ˢ range Q₀
  let crtMap : ℕ × ℕ → ℕ := fun p => (Q₀ * p.1 + M * p.2) % (Q₀ * M)
  have hinj : Set.InjOn crtMap (S : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_coe, S, mem_product, mem_range] at hp₁ hp₂
    dsimp only [crtMap] at heq
    have hmod_M :
        (((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod M)) = (((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod M)) := by
      have h1 : ((((Q₀ * p₁.1 + M * p₁.2) % (Q₀ * M) : ℕ) : ZMod M)) =
          (((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod M)) := by
        rw [← ZMod.cast_natCast (dvd_mul_left M Q₀), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_left M Q₀)]
      have h2 : ((((Q₀ * p₂.1 + M * p₂.2) % (Q₀ * M) : ℕ) : ZMod M)) =
          (((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod M)) := by
        rw [← ZMod.cast_natCast (dvd_mul_left M Q₀), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_left M Q₀)]
      rw [← h1, heq, h2]
    have hx_eq : p₁.1 = p₂.1 := by
      have h1 : ((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod M) = (Q₀ : ZMod M) * (p₁.1 : ZMod M) := by
        push_cast; rw [ZMod.natCast_self M, zero_mul, add_zero]
      have h2 : ((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod M) = (Q₀ : ZMod M) * (p₂.1 : ZMod M) := by
        push_cast; rw [ZMod.natCast_self M, zero_mul, add_zero]
      rw [h1, h2] at hmod_M
      let uQ : (ZMod M)ˣ := ZMod.unitOfCoprime Q₀ hcop
      have huQ : (uQ : ZMod M) = (Q₀ : ZMod M) := ZMod.coe_unitOfCoprime Q₀ hcop
      rw [← huQ] at hmod_M
      have hcast : (p₁.1 : ZMod M) = (p₂.1 : ZMod M) := by
        have hm := congrArg (fun z : ZMod M => ((uQ⁻¹ : (ZMod M)ˣ) : ZMod M) * z) hmod_M
        have hinv : (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M) * (uQ : ZMod M)) = 1 := by
          exact_mod_cast Units.inv_mul uQ
        rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hm
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hp₁.1, ZMod.val_natCast_of_lt hp₂.1] at hv
    have hmod_Q :
        (((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod Q₀)) =
          (((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod Q₀)) := by
      have h1 : ((((Q₀ * p₁.1 + M * p₁.2) % (Q₀ * M) : ℕ) : ZMod Q₀)) =
          (((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod Q₀)) := by
        rw [← ZMod.cast_natCast (dvd_mul_right Q₀ M), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_right Q₀ M)]
      have h2 : ((((Q₀ * p₂.1 + M * p₂.2) % (Q₀ * M) : ℕ) : ZMod Q₀)) =
          (((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod Q₀)) := by
        rw [← ZMod.cast_natCast (dvd_mul_right Q₀ M), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_right Q₀ M)]
      rw [← h1, heq, h2]
    have hy_eq : p₁.2 = p₂.2 := by
      have h1 : ((Q₀ * p₁.1 + M * p₁.2 : ℕ) : ZMod Q₀) = (M : ZMod Q₀) * (p₁.2 : ZMod Q₀) := by
        push_cast; rw [ZMod.natCast_self Q₀, zero_mul, zero_add]
      have h2 : ((Q₀ * p₂.1 + M * p₂.2 : ℕ) : ZMod Q₀) = (M : ZMod Q₀) * (p₂.2 : ZMod Q₀) := by
        push_cast; rw [ZMod.natCast_self Q₀, zero_mul, zero_add]
      rw [h1, h2] at hmod_Q
      let uM : (ZMod Q₀)ˣ := ZMod.unitOfCoprime M hcop.symm
      have huM : (uM : ZMod Q₀) = (M : ZMod Q₀) := ZMod.coe_unitOfCoprime M hcop.symm
      rw [← huM] at hmod_Q
      have hcast : (p₁.2 : ZMod Q₀) = (p₂.2 : ZMod Q₀) := by
        have hm := congrArg (fun z : ZMod Q₀ => ((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * z) hmod_Q
        have hinv : (((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (uM : ZMod Q₀)) = 1 := by
          exact_mod_cast Units.inv_mul uM
        rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hm
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hp₁.2, ZMod.val_natCast_of_lt hp₂.2] at hv
    exact Prod.ext hx_eq hy_eq
  have himg_eq : S.image crtMap = range (Q₀ * M) := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨_, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hQM0)
    · rw [card_image_of_injOn hinj, card_range]
      dsimp only [S]
      rw [card_product, card_range, card_range, mul_comm]
  rw [← himg_eq, sum_image hinj]
  dsimp only [S]
  rw [sum_product_right]
  have hpoint : ∀ y ∈ range Q₀, ∀ x ∈ range M,
      (∑ n ∈ Ico 1 M,
          (u n : ℂ) * ex ((n : ℝ) * ((crtMap (x, y) : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ)))) ^ 2 *
        ex (-(((crtMap (x, y) : ℕ) : ℝ) / (Q₀ : ℝ))) =
      ex (-((M : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
        (∑ n ∈ Ico 1 M,
          (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
            ex ((n : ℝ) * (x : ℝ) / (M : ℝ))) ^ 2 := by
    intro y _ x _
    let m := Q₀ * x + M * y
    let q := m / (Q₀ * M)
    have hdiv : (Q₀ * M) * q + crtMap (x, y) = m := Nat.div_add_mod m (Q₀ * M)
    have hdiv_r : (((Q₀ * M : ℕ) : ℝ)) * (q : ℝ) + ((crtMap (x, y) : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast hdiv
    have hfour_n : ∀ n ∈ Ico 1 M,
        (u n : ℂ) * ex ((n : ℝ) * ((crtMap (x, y) : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ))) =
          (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
            ex ((n : ℝ) * (x : ℝ) / (M : ℝ)) := by
      intro n _
      rw [mul_assoc, ← ex_add]
      congr 1
      have harg :
          (n : ℝ) * ((crtMap (x, y) : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ)) =
            ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ) + (n : ℝ) * (x : ℝ) / (M : ℝ)) +
              (((-(n * q : ℕ) : ℤ) : ℝ)) := by
        have hm_eq : ((crtMap (x, y) : ℕ) : ℝ) =
            ((Q₀ : ℝ) * (x : ℝ) + (M : ℝ) * (y : ℝ)) - ((Q₀ : ℝ) * (M : ℝ)) * (q : ℝ) := by
          dsimp only [m] at hdiv_r
          push_cast at hdiv_r
          linarith
        push_cast
        rw [hm_eq]
        apply mul_right_cancel₀ (mul_ne_zero hQr hMr)
        rw [div_mul_cancel₀ _ (mul_ne_zero hQr hMr), add_mul, add_mul,
          div_mul_eq_mul_div, mul_div_mul_left _ _ hQr,
          div_mul_eq_mul_div, mul_comm (Q₀ : ℝ) (M : ℝ), mul_div_mul_left _ _ hMr]
        ring
      rw [harg, ex_add_int]
    have htarget :
        ex (-(((crtMap (x, y) : ℕ) : ℝ) / (Q₀ : ℝ))) =
          ex (-((M : ℝ) * (y : ℝ) / (Q₀ : ℝ))) := by
      have harg :
          -(((crtMap (x, y) : ℕ) : ℝ) / (Q₀ : ℝ)) =
            -((M : ℝ) * (y : ℝ) / (Q₀ : ℝ)) +
              (((M * q : ℕ) : ℤ) - (x : ℤ) : ℝ) := by
        have hm_eq : ((crtMap (x, y) : ℕ) : ℝ) =
            ((Q₀ : ℝ) * (x : ℝ) + (M : ℝ) * (y : ℝ)) - ((Q₀ : ℝ) * (M : ℝ)) * (q : ℝ) := by
          dsimp only [m] at hdiv_r
          push_cast at hdiv_r
          linarith
        push_cast
        rw [hm_eq]
        apply mul_right_cancel₀ hQr
        rw [neg_mul, div_mul_cancel₀ _ hQr, add_mul, neg_mul, div_mul_cancel₀ _ hQr]
        ring
      have hint : (((M * q : ℕ) : ℤ) - (x : ℤ) : ℝ) = ((((M * q : ℕ) : ℤ) - (x : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [harg, hint, ex_add_int]
    rw [sum_congr rfl hfour_n, htarget, mul_comm]
  have houter : ∀ y ∈ range Q₀,
      ∑ x ∈ range M,
          (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * ((crtMap (x, y) : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ)))) ^ 2 *
            ex (-(((crtMap (x, y) : ℕ) : ℝ) / (Q₀ : ℝ))) =
        ex (-((M : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
          ∑ x ∈ range M,
            (∑ n ∈ Ico 1 M,
              (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
                ex ((n : ℝ) * (x : ℝ) / (M : ℝ))) ^ 2 := by
    intro y hy
    rw [sum_congr rfl (fun x hx => hpoint y hy x hx), ← mul_sum]
  rw [sum_congr rfl houter]
  have hpre : (1 / (((Q₀ * M : ℕ) : ℂ))) = (1 / (Q₀ : ℂ)) * (1 / (M : ℂ)) := by
    push_cast; rw [one_div_mul_one_div]
  rw [hpre, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  ring

#print axioms conductor_ge_prime_of_ne_one_two_mul_prime
#print axioms modThreeSievedUnitProfile_euler_deficit_aliases_to_high_conductors
#print axioms conductor_lt_prime_four_mul_prime_eq
#print axioms modEightEvadingProfile_complete_aliasing_to_high_conductors
#print axioms auxiliary_enlarged_circle_target_cancellation_eq
#print axioms auxiliary_crt_dealiased_goldbach_eq

end
end GaloisForLFunctions.Goldbach.OddCharacters