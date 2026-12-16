import GaloisForLFunctions.goldbach.PrimePairCharacterMoment

/-!
# Mod-`4` `χ₄`-Parity Involution, Quarter-Modulus Polarized Cross-Channel Goldbach Identity, Unaliased Channel Parseval, and Antipodal Isospectral Annihilation

For every odd integer `K ≥ 1` (`M = 4 K`, so `M / 2 = 2 K` is composite whenever `K ≥ 3` and every
Goldbach prime pair `p + q = 4 K` consists of distinct odd primes coprime to `4 K`), the lifted
conductor-`4` odd Dirichlet character `liftedChi4 K` induces a fixed-point-free parity-flipping
involution on `DirichletCharacter ℂ (4 * K)` that collapses the modulo-`4 K` odd-vs-even character
deficit to a quarter-modulus cross-channel inner product over `DirichletCharacter ℂ K`:

1. **`χ₄`-parity involution and exact two-branch character decomposition
   (`liftedChi4_mul_self`, `liftedChi4_apply_neg_one`,
   `sum_characters_four_mul_odd_eq_two_branches`):**
   `liftedChi4 K * liftedChi4 K = 1`, `liftedChi4 K (-1) = -1`, and for odd `K` every character
   modulo `4 K` is uniquely either `χ.changeLevel (dvd_mul_left K 4)` or
   `liftedChi4 K * χ.changeLevel (dvd_mul_left K 4)` for `χ : DirichletCharacter ℂ K`.

2. **Quarter-modulus polarized cross-channel Goldbach identity
   (`polarized_mod_four_character_deficit_eq`, `polarized_mod_four_goldbach_eq`):**
   Pairing each lifted character `χ` with `liftedChi4 K * χ` cancels both self-energies
   `‖S₁(u, χ)‖²` and `‖S₃(u, χ)‖²` term-by-term across all `χ mod K`, leaving
   `G_u(4 K) = (2 / φ(K)) ∑_{χ mod K} χ(-1) Re(S₁(u, χ) * conj(S₃(u, χ)))`.

3. **Zero-aliasing CRT channel bijections, exact channel Parseval, and nonprincipal Cauchy–Schwarz
   (`card_mod_four_coprime_lifts_eq_totient`, `sum_norm_sq_mod_four_channel_eq_unaliased`,
   `nonprincipal_polarized_cross_cauchy_schwarz_le`):**
   Both `L₁ = {1 ≤ n < 4 K : n.Coprime K ∧ n % 4 = 1}` and
   `L₃ = {1 ≤ n < 4 K : n.Coprime K ∧ n % 4 = 3}` biject one-to-one onto `(ZMod K)ˣ`, yielding
   exact unaliased Parseval `∑_{χ mod K} ‖S_r(u, χ)‖² = φ(K) ∑_{n ∈ L_r} u(n)²` for `r ∈ {1, 3}`.

4. **Antipodal phase-aligned isospectral zero-Goldbach obstruction
   (`exists_antipodal_phase_aligned_polarized_zero_goldbach`):**
   For every odd `K ≥ 3`, the `{0, 1}`-valued antipodal half-profile `u` on `2 * (n % K) < K` has
   positive half-totient mass `φ(K) / 2` in both mod-`4` channels and satisfies `S₃(u, χ) = S₁(u, χ)`
   identically at every `χ mod K` (`Re(S₁ * conj(S₃)) = ‖S₁‖² ≥ 0` everywhere), yet has
   `∑_{1 ≤ a < 4 K} u(a) u(4 K - a) = 0` identically.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Complex
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Fixed-Point-Free `χ₄`-Parity Involution and Two-Branch Character Decomposition -/

/-- The primitive odd Dirichlet character `χ₄` of modulus `4` valued in `ℂ`. -/
def modFourOddChar : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Lift of `modFourOddChar` to modulus `4 * K`. -/
def liftedChi4 (K : ℕ) [NeZero (4 * K)] : DirichletCharacter ℂ (4 * K) :=
  modFourOddChar.changeLevel (dvd_mul_right 4 K)

private lemma coprime_four_of_odd {K : ℕ} (hodd : K % 2 = 1) : Nat.Coprime 4 K := by
  have h2 : Nat.Coprime 2 K :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun ⟨c, hc⟩ => by omega)
  simpa using h2.pow_left 2

private lemma coprime_four_of_odd_right {n : ℕ} (hodd : n % 2 = 1) : n.Coprime 4 :=
  (coprime_four_of_odd hodd).symm

private lemma totient_four_eq_two : Nat.totient 4 = 2 := by
  have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 2)
  norm_num at h
  exact h

private lemma totient_four_mul_odd {K : ℕ} (hodd : K % 2 = 1) :
    Nat.totient (4 * K) = 2 * Nat.totient K := by
  rw [Nat.totient_mul (coprime_four_of_odd hodd), totient_four_eq_two]

private lemma modFourOddChar_natCast (n : ℕ) :
    modFourOddChar (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  simp [modFourOddChar, MulChar.ringHomComp_apply]

private lemma liftedChi4_natCast_of_coprime {K : ℕ} [NeZero (4 * K)] {n : ℕ}
    (hcop : n.Coprime (4 * K)) :
    liftedChi4 K (n : ZMod (4 * K)) =
      if n % 4 = 1 then 1 else -1 := by
  have hu : IsUnit (n : ZMod (4 * K)) := (ZMod.isUnit_iff_coprime n (4 * K)).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd modFourOddChar (dvd_mul_right 4 K) u
  rw [hu_eq, ZMod.cast_natCast (dvd_mul_right 4 K)] at hc
  unfold liftedChi4
  rw [hc, modFourOddChar_natCast]
  have hcop4 : n.Coprime 4 := hcop.coprime_dvd_right (dvd_mul_right 4 K)
  have hn_odd : n % 2 = 1 := by
    by_contra hne
    have h2n : 2 ∣ n := ⟨n / 2, by omega⟩
    have h24 : 2 ∣ 4 := ⟨2, rfl⟩
    have h21 : 2 ∣ Nat.gcd n 4 := Nat.dvd_gcd h2n h24
    rw [hcop4.gcd_eq_one] at h21
    omega
  by_cases h1 : n % 4 = 1
  · rw [if_pos h1, ZMod.χ₄_nat_one_mod_four h1]
    norm_num
  · have h3 : n % 4 = 3 := by omega
    rw [if_neg h1, ZMod.χ₄_nat_three_mod_four h3]
    norm_num

/-- `liftedChi4 K` is an order-`2` involution on `DirichletCharacter ℂ (4 * K)`. -/
theorem liftedChi4_mul_self (K : ℕ) [NeZero (4 * K)] :
    liftedChi4 K * liftedChi4 K = 1 := by
  apply MulChar.ext'
  intro x
  by_cases hx : IsUnit x
  · let a := x.val
    have hax : (a : ZMod (4 * K)) = x := ZMod.natCast_zmod_val x
    have hcop : a.Coprime (4 * K) :=
      (ZMod.isUnit_iff_coprime a (4 * K)).mp (by rwa [hax])
    rw [MulChar.mul_apply, MulChar.one_apply hx, ← hax, liftedChi4_natCast_of_coprime hcop]
    split_ifs <;> norm_num
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]

/-- `liftedChi4 K` is an odd character (`liftedChi4 K (-1) = -1`), so multiplying by `liftedChi4 K`
flips parity `Ξ(-1) ↦ -Ξ(-1)`. -/
theorem liftedChi4_apply_neg_one (K : ℕ) [NeZero K] [NeZero (4 * K)] :
    liftedChi4 K (-1) = -1 := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  let a : ℕ := 4 * K - 1
  have ha_cast : (a : ZMod (4 * K)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hadd : (a : ZMod (4 * K)) + 1 = ((a + 1 : ℕ) : ZMod (4 * K)) := by push_cast; rfl
    rw [hadd, show a + 1 = 4 * K by dsimp only [a]; omega, ZMod.natCast_self]
  have ha_cop : a.Coprime (4 * K) := by
    simp only [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    have hd1 := Nat.gcd_dvd_left a (4 * K)
    have hd2 := Nat.gcd_dvd_right a (4 * K)
    have hsub := Nat.dvd_sub hd2 hd1
    rwa [show 4 * K - a = 1 by dsimp only [a]; omega] at hsub
  have ha_mod4 : a % 4 = 3 := by dsimp only [a]; omega
  have ha_ne1 : a % 4 ≠ 1 := by omega
  rw [← ha_cast, liftedChi4_natCast_of_coprime ha_cop, if_neg ha_ne1]

private lemma changeLevel_apply_natCast_of_coprime {m N : ℕ} [NeZero N] (h : m ∣ N)
    (χ : DirichletCharacter ℂ m) {n : ℕ} (hcop : n.Coprime N) :
    χ.changeLevel h (n : ZMod N) = χ (n : ZMod m) := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n N).mpr hcop
  have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h u
  rwa [hu, ZMod.cast_natCast h] at hc

/-- **Exact two-branch character decomposition of `DirichletCharacter ℂ (4 * K)` for odd `K`:**
summing over `Ξ : DirichletCharacter ℂ (4 * K)` equals summing over `χ : DirichletCharacter ℂ K`
across the lifted branch `χ.changeLevel _` and the `χ₄`-twisted branch `liftedChi4 K * χ.changeLevel _`. -/
theorem sum_characters_four_mul_odd_eq_two_branches {K : ℕ} [NeZero K] [NeZero (4 * K)]
    (hodd : K % 2 = 1) (F : DirichletCharacter ℂ (4 * K) → ℂ) :
    ∑ Ξ : DirichletCharacter ℂ (4 * K), F Ξ =
      ∑ χ : DirichletCharacter ℂ K,
        (F (χ.changeLevel (dvd_mul_left K 4)) +
          F (liftedChi4 K * χ.changeLevel (dvd_mul_left K 4))) := by
  let embed : Bool × DirichletCharacter ℂ K → DirichletCharacter ℂ (4 * K) := fun p =>
    if p.1 then liftedChi4 K * p.2.changeLevel (dvd_mul_left K 4)
    else p.2.changeLevel (dvd_mul_left K 4)
  have hc_cop : (2 * K + 1).Coprime (4 * K) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨coprime_four_of_odd_right (by omega), ?_⟩
    simp only [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    have hd1 := Nat.gcd_dvd_left (2 * K + 1) K
    have hd2 := Nat.gcd_dvd_right (2 * K + 1) K
    have hsub := Nat.dvd_sub hd1 (dvd_mul_of_dvd_right hd2 2)
    rwa [show 2 * K + 1 - 2 * K = 1 by omega] at hsub
  have hc_cast_K : ((2 * K + 1 : ℕ) : ZMod K) = 1 := by
    push_cast
    rw [ZMod.natCast_self K, mul_zero, zero_add]
  have hlift_at_c : ∀ χ : DirichletCharacter ℂ K,
      χ.changeLevel (dvd_mul_left K 4) ((2 * K + 1 : ℕ) : ZMod (4 * K)) = 1 := fun χ => by
    rw [changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ hc_cop, hc_cast_K, map_one]
  have hchi4_at_c : liftedChi4 K ((2 * K + 1 : ℕ) : ZMod (4 * K)) = -1 := by
    rw [liftedChi4_natCast_of_coprime hc_cop, if_neg (by omega : (2 * K + 1) % 4 ≠ 1)]
  have hembed_at_c : ∀ p : Bool × DirichletCharacter ℂ K,
      embed p ((2 * K + 1 : ℕ) : ZMod (4 * K)) = if p.1 then -1 else 1 := by
    rintro ⟨b, χ⟩
    dsimp only [embed]
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, hlift_at_c χ]
    · rw [if_pos rfl, if_pos rfl, MulChar.mul_apply, hchi4_at_c, hlift_at_c χ, mul_one]
  have hlift_inj : Function.Injective
      (fun χ : DirichletCharacter ℂ K => χ.changeLevel (dvd_mul_left K 4)) := by
    intro χ₁ χ₂ heq
    apply MulChar.ext'
    intro x
    by_cases hx : IsUnit x
    · let a := x.val
      have hax : (a : ZMod K) = x := ZMod.natCast_zmod_val x
      let m : ℕ := if a % 2 = 1 then a else a + K
      have hm_odd : m % 2 = 1 := by dsimp only [m]; split_ifs <;> omega
      have hm_castK : (m : ZMod K) = x := by
        dsimp only [m]
        split_ifs
        · exact hax
        · push_cast; rw [hax, ZMod.natCast_self K, add_zero]
      have hm_cop4K : m.Coprime (4 * K) := by
        rw [Nat.coprime_mul_iff_right]
        refine ⟨coprime_four_of_odd_right hm_odd, ?_⟩
        apply (ZMod.isUnit_iff_coprime m K).mp
        rwa [hm_castK]
      have hval := congrArg (fun Ξ : DirichletCharacter ℂ (4 * K) => Ξ (m : ZMod (4 * K))) heq
      rwa [changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ₁ hm_cop4K,
        changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ₂ hm_cop4K,
        hm_castK] at hval
    · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx]
  have hinj :
      Set.InjOn embed
        (((univ : Finset (Bool × DirichletCharacter ℂ K)) :
          Set (Bool × DirichletCharacter ℂ K))) := by
    rintro ⟨b₁, χ₁⟩ _ ⟨b₂, χ₂⟩ _ heq
    have hb_eq : b₁ = b₂ := by
      have hc_eq := congrArg (fun Ξ : DirichletCharacter ℂ (4 * K) =>
        Ξ ((2 * K + 1 : ℕ) : ZMod (4 * K))) heq
      rw [hembed_at_c (b₁, χ₁), hembed_at_c (b₂, χ₂)] at hc_eq
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; norm_num at hc_eq
      · exfalso; norm_num at hc_eq
      · rfl
    subst hb_eq
    refine Prod.ext rfl (hlift_inj ?_)
    dsimp only [embed] at heq
    cases b₁
    · simpa using heq
    · simp only [ite_true] at heq
      have hmul := congrArg (fun Ξ => liftedChi4 K * Ξ) heq
      rwa [← mul_assoc, ← mul_assoc, liftedChi4_mul_self K, one_mul, one_mul] at hmul
  have himg : (univ : Finset (Bool × DirichletCharacter ℂ K)).image embed = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hinj]
    have hcard4K : (univ : Finset (DirichletCharacter ℂ (4 * K))).card = (4 * K).totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (4 * K)]
    have hcardK : (univ : Finset (DirichletCharacter ℂ K)).card = K.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ K]
    have hprod_card :
        (univ : Finset (Bool × DirichletCharacter ℂ K)).card = 2 * K.totient := by
      rw [← univ_product_univ, card_product, ← hcardK]
      have hb : (univ : Finset Bool).card = 2 := rfl
      rw [hb]
    rw [hcard4K, hprod_card, totient_four_mul_odd hodd]
  rw [← himg, sum_image hinj, ← univ_product_univ, sum_product_right]
  refine sum_congr rfl fun χ _ => ?_
  have hbool : (univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  rw [hbool, sum_pair (by intro h; cases h)]
  dsimp only [embed]
  simp

/-! ## §2. Quarter-Modulus Polarized Cross-Channel Goldbach Identity -/

/-- Mod-`4` channel character sum `S_r(u, χ) = ∑_{1 ≤ n < 4 K, n.Coprime K ∧ n % 4 = r} u(n) χ(n)`
at quarter-modulus `K`. -/
def modFourChannelCharSum (K r : ℕ) (u : ℕ → ℝ) (χ : DirichletCharacter ℂ K) : ℂ :=
  ∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r),
    (u n : ℂ) * χ (n : ZMod K)

private lemma norm_sq_add_sub_norm_sq_sub (z w : ℂ) :
    ((‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 : ℝ) : ℂ) =
      4 * (((z * (starRingEnd ℂ) w).re : ℝ) : ℂ) := by
  have h : ‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * (z * (starRingEnd ℂ) w).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  push_cast
  rfl

private lemma lifted_sum_eq_add_and_sub_channels {K : ℕ} [NeZero K] [NeZero (4 * K)]
    {u : ℕ → ℝ} (hcop : ∀ n ∈ Ico 1 (4 * K), u n ≠ 0 → n.Coprime (4 * K))
    (χ : DirichletCharacter ℂ K) :
    (∑ n ∈ Ico 1 (4 * K),
        (u n : ℂ) * (χ.changeLevel (dvd_mul_left K 4)) (n : ZMod (4 * K))) =
      modFourChannelCharSum K 1 u χ + modFourChannelCharSum K 3 u χ ∧
    (∑ n ∈ Ico 1 (4 * K),
        (u n : ℂ) *
          (liftedChi4 K * χ.changeLevel (dvd_mul_left K 4)) (n : ZMod (4 * K))) =
      modFourChannelCharSum K 1 u χ - modFourChannelCharSum K 3 u χ := by
  unfold modFourChannelCharSum
  have hcop4K_iff : ∀ n : ℕ, n.Coprime (4 * K) ↔ n.Coprime K ∧ (n % 4 = 1 ∨ n % 4 = 3) := by
    intro n
    rw [Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨hc4, hcK⟩ => ⟨hcK, ?_⟩, fun ⟨hcK, hmod⟩ => ⟨?_, hcK⟩⟩
    · have hodd_n : n % 2 = 1 := by
        by_contra hne
        have h21 : 2 ∣ Nat.gcd n 4 := Nat.dvd_gcd ⟨n / 2, by omega⟩ ⟨2, rfl⟩
        rw [hc4.gcd_eq_one] at h21
        omega
      omega
    · exact coprime_four_of_odd_right (by omega)
  constructor
  · rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hun : u n = 0
    · simp [hun]
    · have hc4K := hcop n hn hun
      obtain ⟨hcK, hmod⟩ := (hcop4K_iff n).mp hc4K
      rw [changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ hc4K]
      rcases hmod with h1 | h3
      · simp [hcK, h1]
      · simp [hcK, h3]
  · rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hun : u n = 0
    · simp [hun]
    · have hc4K := hcop n hn hun
      obtain ⟨hcK, hmod⟩ := (hcop4K_iff n).mp hc4K
      rw [MulChar.mul_apply, liftedChi4_natCast_of_coprime hc4K,
        changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ hc4K]
      rcases hmod with h1 | h3
      · simp [hcK, h1]
      · simp [hcK, h3]

/-- **Polarized mod-`4` character deficit identity at quarter-modulus `K` (`K` odd):**
pairing each character modulo `4 K` with its `liftedChi4 K`-twist cancels both self-energies
`‖S₁‖²` and `‖S₃‖²` identically at every `χ : DirichletCharacter ℂ K`. -/
theorem polarized_mod_four_character_deficit_eq {K : ℕ} [NeZero K] [NeZero (4 * K)]
    (hodd : K % 2 = 1) {u : ℕ → ℝ}
    (hcop : ∀ n ∈ Ico 1 (4 * K), u n ≠ 0 → n.Coprime (4 * K)) :
    ∑ Ξ : DirichletCharacter ℂ (4 * K),
        Ξ (-1) *
          ((‖∑ n ∈ Ico 1 (4 * K), (u n : ℂ) * Ξ (n : ZMod (4 * K))‖ ^ 2 : ℝ) : ℂ) =
      4 * ∑ χ : DirichletCharacter ℂ K,
        χ (-1) *
          ((((modFourChannelCharSum K 1 u χ *
              (starRingEnd ℂ) (modFourChannelCharSum K 3 u χ)).re : ℝ)) : ℂ) := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [sum_characters_four_mul_odd_eq_two_branches hodd, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  obtain ⟨hadd, hsub⟩ := lifted_sum_eq_add_and_sub_channels hcop χ
  have hneg1_lift : (χ.changeLevel (dvd_mul_left K 4)) (-1) = χ (-1) := by
    let a : ℕ := 4 * K - 1
    have ha_cast4K : (a : ZMod (4 * K)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have h1 : (a : ZMod (4 * K)) + 1 = ((a + 1 : ℕ) : ZMod (4 * K)) := by push_cast; rfl
      rw [h1, show a + 1 = 4 * K by dsimp only [a]; omega, ZMod.natCast_self]
    have ha_castK : (a : ZMod K) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have h1 : (a : ZMod K) + 1 = ((a + 1 : ℕ) : ZMod K) := by push_cast; rfl
      have h4K0 : ((4 * K : ℕ) : ZMod K) = 0 := by
        push_cast; rw [ZMod.natCast_self K, mul_zero]
      rw [h1, show a + 1 = 4 * K by dsimp only [a]; omega, h4K0]
    have ha_cop : a.Coprime (4 * K) := by
      simp only [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      have hd1 := Nat.gcd_dvd_left a (4 * K)
      have hd2 := Nat.gcd_dvd_right a (4 * K)
      have hsub_d := Nat.dvd_sub hd2 hd1
      rwa [show 4 * K - a = 1 by dsimp only [a]; omega] at hsub_d
    rw [← ha_cast4K, changeLevel_apply_natCast_of_coprime (dvd_mul_left K 4) χ ha_cop, ha_castK]
  have hneg1_twist :
      (liftedChi4 K * χ.changeLevel (dvd_mul_left K 4)) (-1) = -χ (-1) := by
    rw [MulChar.mul_apply, liftedChi4_apply_neg_one K, hneg1_lift]
    ring
  rw [hadd, hsub, hneg1_lift, hneg1_twist]
  have hdiff :
      χ (-1) * ((‖modFourChannelCharSum K 1 u χ + modFourChannelCharSum K 3 u χ‖ ^ 2 : ℝ) : ℂ) +
          (-χ (-1)) *
            ((‖modFourChannelCharSum K 1 u χ - modFourChannelCharSum K 3 u χ‖ ^ 2 : ℝ) : ℂ) =
        χ (-1) *
          (((‖modFourChannelCharSum K 1 u χ + modFourChannelCharSum K 3 u χ‖ ^ 2 -
              ‖modFourChannelCharSum K 1 u χ - modFourChannelCharSum K 3 u χ‖ ^ 2 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hdiff, norm_sq_add_sub_norm_sq_sub]
  ring

/-- **Exact quarter-modulus polarized cross-channel Binary Goldbach identity (`M = 4 K`, `K` odd):**
for any weight `u` on `Ico 1 (4 * K)` supported on integers coprime to `4 K`,
`∑_{1 ≤ a < 4 K} u(a) u(4 K - a) = (2 / φ(K)) ∑_{χ mod K} χ(-1) Re(S₁(u, χ) * conj(S₃(u, χ)))`. -/
theorem polarized_mod_four_goldbach_eq {K : ℕ} [NeZero K] [NeZero (4 * K)]
    (hodd : K % 2 = 1) {u : ℕ → ℝ}
    (hcop : ∀ n ∈ Ico 1 (4 * K), u n ≠ 0 → n.Coprime (4 * K)) :
    ((∑ a ∈ Ico 1 (4 * K), u a * u (4 * K - a) : ℝ) : ℂ) =
      ((2 : ℂ) / (K.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ K,
          χ (-1) *
            ((((modFourChannelCharSum K 1 u χ *
                (starRingEnd ℂ) (modFourChannelCharSum K 3 u χ)).re : ℝ)) : ℂ) := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hφK_ne : (K.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hK0).ne'
  -- Evaluate `∑_{Ξ mod 4 K} Ξ(-1) ‖S_{4 K}(u, Ξ)‖²` directly by character orthogonality on `(ZMod (4 * K))ˣ`.
  have horth_4K :
      ∑ Ξ : DirichletCharacter ℂ (4 * K),
          Ξ (-1) *
            ((‖∑ n ∈ Ico 1 (4 * K), (u n : ℂ) * Ξ (n : ZMod (4 * K))‖ ^ 2 : ℝ) : ℂ) =
        (((4 * K).totient : ℂ)) *
          ((∑ a ∈ Ico 1 (4 * K), u a * u (4 * K - a) : ℝ) : ℂ) := by
    let S_cop := (Ico 1 (4 * K)).filter (fun n => n.Coprime (4 * K))
    have htrim : ∀ Ξ : DirichletCharacter ℂ (4 * K),
        ∑ n ∈ Ico 1 (4 * K), (u n : ℂ) * Ξ (n : ZMod (4 * K)) =
          ∑ n ∈ S_cop, (u n : ℂ) * Ξ (n : ZMod (4 * K)) := fun Ξ => by
      dsimp only [S_cop]
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      by_cases hc : n.Coprime (4 * K)
      · rw [if_pos hc]
      · rw [if_neg hc]
        have hu0 : u n = 0 := by by_contra hne; exact hc (hcop n hn hne)
        simp [hu0]
    have hterm_Ξ : ∀ Ξ : DirichletCharacter ℂ (4 * K),
        Ξ (-1) * ((‖∑ n ∈ Ico 1 (4 * K), (u n : ℂ) * Ξ (n : ZMod (4 * K))‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ S_cop, ∑ n₂ ∈ S_cop,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              (Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                star (Ξ (n₂ : ZMod (4 * K)))) := by
      intro Ξ
      rw [htrim Ξ]
      have hnsq :
          ((‖∑ n ∈ S_cop, (u n : ℂ) * Ξ (n : ZMod (4 * K))‖ ^ 2 : ℝ) : ℂ) =
            (∑ n₁ ∈ S_cop, (u n₁ : ℂ) * Ξ (n₁ : ZMod (4 * K))) *
              star (∑ n₂ ∈ S_cop, (u n₂ : ℂ) * Ξ (n₂ : ZMod (4 * K))) := by
        change _ = _ * (starRingEnd ℂ) _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hnsq, star_sum, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun n₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun n₂ _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Complex.ofReal_mul, map_mul]
      ring
    rw [sum_congr rfl (fun Ξ _ => hterm_Ξ Ξ), sum_comm]
    have hcomm2 :
        (∑ n₁ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ (4 * K), ∑ n₂ ∈ S_cop,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              (Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                star (Ξ (n₂ : ZMod (4 * K))))) =
          ∑ n₁ ∈ S_cop, ∑ n₂ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ (4 * K),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              (Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                star (Ξ (n₂ : ZMod (4 * K)))) :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hcomm2]
    have hrow : ∀ n₁ ∈ S_cop,
        ∑ n₂ ∈ S_cop, ∑ Ξ : DirichletCharacter ℂ (4 * K),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              (Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                star (Ξ (n₂ : ZMod (4 * K)))) =
          (((4 * K).totient : ℂ)) * ((u n₁ * u (4 * K - n₁) : ℝ) : ℂ) := by
      intro n₁ hn₁
      obtain ⟨hn1_ico, hn1_cop⟩ := mem_filter.mp hn₁
      obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn1_ico
      let u₁ : (ZMod (4 * K))ˣ := ZMod.unitOfCoprime n₁ hn1_cop
      have hpartner_cop : (4 * K - n₁).Coprime (4 * K) := by
        simp only [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        rw [← hn1_cop.gcd_eq_one]
        have hd1 := Nat.gcd_dvd_left (4 * K - n₁) (4 * K)
        have hd2 := Nat.gcd_dvd_right (4 * K - n₁) (4 * K)
        have hsub := Nat.dvd_sub hd2 hd1
        rw [show 4 * K - (4 * K - n₁) = n₁ by omega] at hsub
        exact Nat.dvd_gcd hsub hd2
      have hpartner_mem : (4 * K - n₁) ∈ S_cop :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hpartner_cop⟩
      have hcol : ∀ n₂ ∈ S_cop,
          ∑ Ξ : DirichletCharacter ℂ (4 * K),
              ((u n₁ * u n₂ : ℝ) : ℂ) *
                (Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                  star (Ξ (n₂ : ZMod (4 * K)))) =
            if n₂ = 4 * K - n₁ then
              (((4 * K).totient : ℂ)) * ((u n₁ * u n₂ : ℝ) : ℂ)
            else 0 := by
        intro n₂ hn₂
        obtain ⟨hn2_ico, hn2_cop⟩ := mem_filter.mp hn₂
        obtain ⟨_, h2_hi⟩ := mem_Ico.mp hn2_ico
        let u₂ : (ZMod (4 * K))ˣ := ZMod.unitOfCoprime n₂ hn2_cop
        rw [← mul_sum]
        have horth_pair :
            (∑ Ξ : DirichletCharacter ℂ (4 * K),
                Ξ ((-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K))) *
                  star (Ξ (n₂ : ZMod (4 * K)))) =
              if (-u₁ : (ZMod (4 * K))ˣ) = u₂ then (((4 * K).totient : ℂ)) else 0 := by
          have hneg_u1 : ((-u₁ : (ZMod (4 * K))ˣ) : ZMod (4 * K)) =
              (-1 : ZMod (4 * K)) * (n₁ : ZMod (4 * K)) := by
            rw [Units.val_neg, ZMod.coe_unitOfCoprime, neg_one_mul]
          have hu2_coe : (u₂ : ZMod (4 * K)) = (n₂ : ZMod (4 * K)) :=
            ZMod.coe_unitOfCoprime n₂ hn2_cop
          simp_rw [← hneg_u1, ← hu2_coe, MulChar.star_apply', MulChar.inv_apply,
            Ring.inverse_unit, ← map_mul]
          rw [DirichletCharacter.sum_characters_eq]
          have heq_u :
              ((((-u₁ : (ZMod (4 * K))ˣ) : ZMod (4 * K)) *
                (((u₂⁻¹ : (ZMod (4 * K))ˣ) : ZMod (4 * K)))) = 1) ↔
                (-u₁ : (ZMod (4 * K))ˣ) = u₂ := by
            change Units.val ((-u₁) * u₂⁻¹) = Units.val (1 : (ZMod (4 * K))ˣ) ↔ _
            rw [Units.val_inj, mul_inv_eq_one]
          simp only [heq_u]
        rw [horth_pair]
        have hu_iff : ((-u₁ : (ZMod (4 * K))ˣ) = u₂) ↔ (n₂ = 4 * K - n₁) := by
          rw [← Units.val_inj, Units.val_neg, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
          constructor
          · intro hcast
            have hpartner_cast : ((4 * K - n₁ : ℕ) : ZMod (4 * K)) = -(n₁ : ZMod (4 * K)) := by
              apply eq_neg_of_add_eq_zero_left
              have h1 : ((4 * K - n₁ : ℕ) : ZMod (4 * K)) + (n₁ : ZMod (4 * K)) =
                  (((4 * K - n₁) + n₁ : ℕ) : ZMod (4 * K)) := (Nat.cast_add _ _).symm
              rw [h1, show 4 * K - n₁ + n₁ = 4 * K by omega, ZMod.natCast_self]
            rw [← hpartner_cast] at hcast
            have hv := congrArg ZMod.val hcast.symm
            rwa [ZMod.val_natCast_of_lt h2_hi,
              ZMod.val_natCast_of_lt (by omega : 4 * K - n₁ < 4 * K)] at hv
          · rintro rfl
            symm
            apply eq_neg_of_add_eq_zero_left
            have h1 : ((4 * K - n₁ : ℕ) : ZMod (4 * K)) + (n₁ : ZMod (4 * K)) =
                (((4 * K - n₁) + n₁ : ℕ) : ZMod (4 * K)) := (Nat.cast_add _ _).symm
            rw [h1, show 4 * K - n₁ + n₁ = 4 * K by omega, ZMod.natCast_self]
        by_cases heq2 : n₂ = 4 * K - n₁
        · rw [if_pos (hu_iff.mpr heq2), if_pos heq2, mul_comm]
        · rw [if_neg (fun h => heq2 (hu_iff.mp h)), if_neg heq2, mul_zero]
      rw [sum_congr rfl hcol, sum_ite_eq' S_cop (4 * K - n₁), if_pos hpartner_mem]
    rw [sum_congr rfl hrow, ← mul_sum]
    congr 1
    dsimp only [S_cop]
    rw [sum_filter]
    have hfull :
        ∑ a ∈ Ico 1 (4 * K),
            (if a.Coprime (4 * K) then ((u a * u (4 * K - a) : ℝ) : ℂ) else 0) =
          ∑ a ∈ Ico 1 (4 * K), ((u a * u (4 * K - a) : ℝ) : ℂ) := by
      refine sum_congr rfl fun a ha => ?_
      by_cases hc : a.Coprime (4 * K)
      · rw [if_pos hc]
      · rw [if_neg hc]
        have hu0 : u a = 0 := by by_contra hne; exact hc (hcop a ha hne)
        simp [hu0]
    rw [hfull, Complex.ofReal_sum]
  rw [polarized_mod_four_character_deficit_eq hodd hcop, totient_four_mul_odd hodd] at horth_4K
  push_cast at horth_4K
  have hdiv := congrArg (fun z : ℂ => ((2 * (K.totient : ℂ))⁻¹) * z) horth_4K.symm
  have h2φ_ne : (2 : ℂ) * (K.totient : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hφK_ne
  rw [inv_mul_cancel_left₀ h2φ_ne] at hdiv
  push_cast
  rw [hdiv, ← mul_assoc]
  congr 1
  exact (eq_div_iff hφK_ne).mpr (mul_left_cancel₀ h2φ_ne (by
    calc
      (2 * (K.totient : ℂ)) * ((2 * (K.totient : ℂ))⁻¹ * 4 * (K.totient : ℂ))
        = ((2 * (K.totient : ℂ)) * (2 * (K.totient : ℂ))⁻¹) * (4 * (K.totient : ℂ)) := by ring
      _ = (2 * (K.totient : ℂ)) * 2 := by rw [mul_inv_cancel₀ h2φ_ne]; ring))

/-! ## §3. Zero-Aliasing CRT Channel Bijections, Unaliased Parseval, and Nonprincipal Cauchy–Schwarz -/

private lemma injOn_unitOfCoprime_mod_four {K r : ℕ} (hodd : K % 2 = 1) :
    Set.InjOn (fun n : ℕ => (n : ZMod K))
      (((Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r)) : Set ℕ) := by
  intro n₁ hn₁ n₂ hn₂ hcast
  change (n₁ : ZMod K) = (n₂ : ZMod K) at hcast
  simp only [mem_coe, mem_filter, mem_Ico] at hn₁ hn₂
  by_contra hne
  have hcop4K : Nat.Coprime 4 K := coprime_four_of_odd hodd
  let d : ℕ := if n₁ < n₂ then n₂ - n₁ else n₁ - n₂
  have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
  have hd_lt : d < 4 * K := by dsimp only [d]; split_ifs <;> omega
  have hd4 : 4 ∣ d := by
    dsimp only [d]
    split_ifs with hlt
    · exact ⟨(n₂ - n₁) / 4, by omega⟩
    · exact ⟨(n₁ - n₂) / 4, by omega⟩
  have hdK : K ∣ d := by
    have hzero : (d : ZMod K) = 0 := by
      dsimp only [d]
      split_ifs with hlt
      · rw [Nat.cast_sub hlt.le, hcast, sub_self]
      · have hle : n₂ ≤ n₁ := by omega
        rw [Nat.cast_sub hle, hcast, sub_self]
    have hmod0 : d % K = 0 := by
      have hv := congrArg ZMod.val hzero
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.dvd_of_mod_eq_zero hmod0
  have hd4K : 4 * K ∣ d := hcop4K.mul_dvd_of_dvd_of_dvd hd4 hdK
  have hge : 4 * K ≤ d := Nat.le_of_dvd hd_pos hd4K
  omega

/-- **Zero-aliasing CRT channel cardinality identity (`K` odd, `r ∈ {1, 3}`):**
each mod-`4` reduced lift channel `{1 ≤ n < 4 K : n.Coprime K ∧ n % 4 = r}` has cardinality `φ(K)`
and bijects one-to-one onto `(ZMod K)ˣ`. -/
theorem card_mod_four_coprime_lifts_eq_totient {K r : ℕ} [NeZero K]
    (hodd : K % 2 = 1) (hr : r = 1 ∨ r = 3) :
    ((Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r)).card = K.totient := by
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  let L1 := (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 1)
  let L3 := (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 3)
  have hle_φ : ∀ s : ℕ,
      ((Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = s)).card ≤ K.totient := by
    intro s
    let Ls := (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = s)
    let toVal : ℕ → ℕ := fun n => n % K
    have hmaps : ∀ n ∈ Ls, toVal n ∈ (range K).filter (·.Coprime K) := by
      intro n hn
      obtain ⟨_, hcK, _⟩ := mem_filter.mp hn
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt n hK0, ?_⟩
      dsimp only [toVal]
      rw [Nat.Coprime, ← Nat.gcd_rec K n, Nat.gcd_comm]
      exact hcK
    have hinj_val : Set.InjOn toVal (Ls : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hmod
      dsimp only [toVal] at hmod
      refine injOn_unitOfCoprime_mod_four hodd hn₁ hn₂ ?_
      change (n₁ : ZMod K) = (n₂ : ZMod K)
      rw [← ZMod.natCast_mod n₁ K, ← ZMod.natCast_mod n₂ K, hmod]
    calc
      Ls.card ≤ ((range K).filter (·.Coprime K)).card := card_le_card_of_injOn toVal hmaps hinj_val
      _ = K.totient := by
          rw [Nat.totient]
          congr 1
          exact filter_congr fun _ _ => Nat.coprime_comm
  have hL1_le : L1.card ≤ K.totient := hle_φ 1
  have hL3_le : L3.card ≤ K.totient := hle_φ 3
  have hunion : L1 ∪ L3 = (range (4 * K)).filter (fun n => (4 * K).Coprime n) := by
    ext n
    simp only [L1, L3, mem_union, mem_filter, mem_Ico, mem_range]
    constructor
    · rintro (⟨⟨h1, h2⟩, hcK, hm1⟩ | ⟨⟨h1, h2⟩, hcK, hm3⟩)
      · exact ⟨h2, Nat.coprime_comm.mp
          (Nat.coprime_mul_iff_right.mpr ⟨coprime_four_of_odd_right (by omega), hcK⟩)⟩
      · exact ⟨h2, Nat.coprime_comm.mp
          (Nat.coprime_mul_iff_right.mpr ⟨coprime_four_of_odd_right (by omega), hcK⟩)⟩
    · rintro ⟨hlt, hcop⟩
      have hn0 : 1 ≤ n := by
        by_contra h0
        have hnz : n = 0 := by omega
        subst hnz
        rw [Nat.coprime_zero_right] at hcop
        omega
      have hc4K := hcop.symm
      obtain ⟨hc4, hcK⟩ := Nat.coprime_mul_iff_right.mp hc4K
      have hodd_n : n % 2 = 1 := by
        by_contra hne
        have h21 : 2 ∣ Nat.gcd n 4 := Nat.dvd_gcd ⟨n / 2, by omega⟩ ⟨2, rfl⟩
        rw [hc4.gcd_eq_one] at h21
        omega
      by_cases hm1 : n % 4 = 1
      · exact Or.inl ⟨⟨hn0, hlt⟩, hcK, hm1⟩
      · exact Or.inr ⟨⟨hn0, hlt⟩, hcK, by omega⟩
  have hdisj : Disjoint L1 L3 := by
    rw [disjoint_left]
    intro n h1 h3
    have hm1 := (mem_filter.mp h1).2.2
    have hm3 := (mem_filter.mp h3).2.2
    omega
  have hsum_card : L1.card + L3.card = 2 * K.totient := by
    rw [← card_union_of_disjoint hdisj, hunion, ← Nat.totient, totient_four_mul_odd hodd]
  rcases hr with rfl | rfl
  · change L1.card = K.totient; omega
  · change L3.card = K.totient; omega

/-- **Exact unaliased quarter-modulus Parseval identity on `[1, 4 K)` (`K` odd, `r ∈ {1, 3}`):**
`∑_{χ mod K} ‖S_r(u, χ)‖² = φ(K) ∑_{1 ≤ n < 4 K, n.Coprime K ∧ n % 4 = r} u(n)²`. -/
theorem sum_norm_sq_mod_four_channel_eq_unaliased {K r : ℕ} [NeZero K]
    (hodd : K % 2 = 1) (_hr : r = 1 ∨ r = 3) (u : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ K, ‖modFourChannelCharSum K r u χ‖ ^ 2 =
      (K.totient : ℝ) *
        ∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), (u n) ^ 2 := by
  let Lr := (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r)
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ χ : DirichletCharacter ℂ K,
      ((‖modFourChannelCharSum K r u χ‖ : ℂ) ^ 2) =
        ∑ n₁ ∈ Lr, ∑ n₂ ∈ Lr,
          ((u n₁ * u n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K))) := by
    intro χ
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold modFourChannelCharSum
    rw [← Complex.star_def, star_sum, sum_mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
    ring
  rw [sum_congr rfl fun χ _ => hterm χ, sum_comm]
  have hcomm2 :
      (∑ n₁ ∈ Lr, ∑ χ : DirichletCharacter ℂ K, ∑ n₂ ∈ Lr,
          ((u n₁ * u n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K)))) =
        ∑ n₁ ∈ Lr, ∑ n₂ ∈ Lr, ∑ χ : DirichletCharacter ℂ K,
          ((u n₁ * u n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K))) :=
    sum_congr rfl fun _ _ => sum_comm
  rw [hcomm2]
  have hrow : ∀ n₁ ∈ Lr,
      ∑ n₂ ∈ Lr, ∑ χ : DirichletCharacter ℂ K,
          ((u n₁ * u n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K))) =
        (K.totient : ℂ) * ((u n₁ ^ 2 : ℝ) : ℂ) := by
    intro n₁ hn₁
    have hc1 : n₁.Coprime K := (mem_filter.mp hn₁).2.1
    let v₁ : (ZMod K)ˣ := ZMod.unitOfCoprime n₁ hc1
    have hcol : ∀ n₂ ∈ Lr,
        ∑ χ : DirichletCharacter ℂ K,
            ((u n₁ * u n₂ : ℝ) : ℂ) * (χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K))) =
          if n₂ = n₁ then (K.totient : ℂ) * ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
      intro n₂ hn₂
      have hc2 : n₂.Coprime K := (mem_filter.mp hn₂).2.1
      let v₂ : (ZMod K)ˣ := ZMod.unitOfCoprime n₂ hc2
      rw [← mul_sum]
      have horth :
          (∑ χ : DirichletCharacter ℂ K, χ (n₁ : ZMod K) * star (χ (n₂ : ZMod K))) =
            if v₁ = v₂ then (K.totient : ℂ) else 0 := by
        have hv1 : (v₁ : ZMod K) = (n₁ : ZMod K) := ZMod.coe_unitOfCoprime n₁ hc1
        have hv2 : (v₂ : ZMod K) = (n₂ : ZMod K) := ZMod.coe_unitOfCoprime n₂ hc2
        simp_rw [← hv1, ← hv2, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
          ← map_mul]
        rw [DirichletCharacter.sum_characters_eq]
        have heq_v :
            (((v₁ : ZMod K) * ((v₂⁻¹ : (ZMod K)ˣ) : ZMod K)) = 1) ↔ v₁ = v₂ := by
          change Units.val (v₁ * v₂⁻¹) = Units.val (1 : (ZMod K)ˣ) ↔ v₁ = v₂
          rw [Units.val_inj, mul_inv_eq_one]
        simp only [heq_v]
      rw [horth]
      have hv_iff : (v₁ = v₂) ↔ (n₂ = n₁) := by
        rw [← Units.val_inj, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
        exact ⟨fun h => (injOn_unitOfCoprime_mod_four hodd hn₁ hn₂ h).symm,
          fun h => by rw [h]⟩
      by_cases heq2 : n₂ = n₁
      · rw [if_pos (hv_iff.mpr heq2), if_pos heq2, mul_comm]
      · rw [if_neg (fun h => heq2 (hv_iff.mp h)), if_neg heq2, mul_zero]
    rw [sum_congr rfl hcol, sum_ite_eq' Lr n₁, if_pos hn₁, sq]
  rw [sum_congr rfl hrow, ← mul_sum]
  push_cast
  rfl

/-- **Nonprincipal polarized cross-channel Cauchy–Schwarz inequality (`K` odd):**
the squared nonprincipal cross-sum is bounded by the product of the two centered channel variances. -/
theorem nonprincipal_polarized_cross_cauchy_schwarz_le {K : ℕ} [NeZero K]
    (hodd : K % 2 = 1) (u : ℕ → ℝ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
        |(modFourChannelCharSum K 1 u χ *
            (starRingEnd ℂ) (modFourChannelCharSum K 3 u χ)).re|) ^ 2 ≤
      ((K.totient : ℝ) *
          (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 1), (u n) ^ 2) -
        (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 1), u n) ^ 2) *
      ((K.totient : ℝ) *
          (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 3), (u n) ^ 2) -
        (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 3), u n) ^ 2) := by
  have hprin_sq : ∀ r : ℕ,
      ‖modFourChannelCharSum K r u 1‖ ^ 2 =
        (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), u n) ^ 2 := by
    intro r
    unfold modFourChannelCharSum
    have h1 : ∀ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r),
        (u n : ℂ) * (1 : DirichletCharacter ℂ K) (n : ZMod K) = (u n : ℂ) := by
      intro n hn
      have hu : IsUnit (n : ZMod K) :=
        (ZMod.isUnit_iff_coprime n K).mpr (mem_filter.mp hn).2.1
      rw [MulChar.one_apply hu, mul_one]
    rw [sum_congr rfl h1, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have herase_sq : ∀ r : ℕ, r = 1 ∨ r = 3 →
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
          ‖modFourChannelCharSum K r u χ‖ ^ 2 =
        (K.totient : ℝ) *
            (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), (u n) ^ 2) -
          (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), u n) ^ 2 := by
    intro r hr
    have htot := sum_norm_sq_mod_four_channel_eq_unaliased hodd hr u
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ K)), hprin_sq r] at htot
    linarith
  have hpt : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
      |(modFourChannelCharSum K 1 u χ *
          (starRingEnd ℂ) (modFourChannelCharSum K 3 u χ)).re| ≤
        ‖modFourChannelCharSum K 1 u χ‖ * ‖modFourChannelCharSum K 3 u χ‖ := by
    intro χ _
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, RingHomIsometric.norm_map]
  calc
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
        |(modFourChannelCharSum K 1 u χ *
            (starRingEnd ℂ) (modFourChannelCharSum K 3 u χ)).re|) ^ 2
      ≤ (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
          ‖modFourChannelCharSum K 1 u χ‖ * ‖modFourChannelCharSum K 3 u χ‖) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (sum_le_sum hpt) 2
    _ ≤ (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
          ‖modFourChannelCharSum K 1 u χ‖ ^ 2) *
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ K)).erase 1,
          ‖modFourChannelCharSum K 3 u χ‖ ^ 2) :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [herase_sq 1 (Or.inl rfl), herase_sq 3 (Or.inr rfl)]

/-! ## §4. Exact Antipodal Phase-Aligned Isospectral Zero-Goldbach Obstruction -/

/-- `{0, 1}`-valued antipodal half-profile on `[1, 4 K)` supported on reduced residues with
`2 * (n % K) < K`. -/
def antipodalHalfProfile (K n : ℕ) : ℝ :=
  if n ∈ Ico 1 (4 * K) ∧ n.Coprime (4 * K) ∧ 2 * (n % K) < K then 1 else 0

/-- **Antipodal phase-aligned isospectral zero-Goldbach obstruction (`K ≥ 3` odd):**
`antipodalHalfProfile K` takes values in `{0, 1}` on integers coprime to `4 K`, has positive
half-totient mass `φ(K) / 2` in both mod-`4` channels, satisfies `S₃(u, χ) = S₁(u, χ)` identically
at every `χ : DirichletCharacter ℂ K` (`Re(S₁ * conj(S₃)) = ‖S₁‖² ≥ 0` everywhere), yet has
`∑_{1 ≤ a < 4 K} u(a) u(4 K - a) = 0` identically. -/
theorem exists_antipodal_phase_aligned_polarized_zero_goldbach {K : ℕ} [NeZero K]
    (hK3 : 3 ≤ K) (hodd : K % 2 = 1) :
    let u := antipodalHalfProfile K
    (∀ n : ℕ, (u n = 0 ∨ u n = 1) ∧ (u n ≠ 0 → n.Coprime (4 * K))) ∧
      (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 1), u n =
          (K.totient : ℝ) / 2 ∧
        ∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = 3), u n =
          (K.totient : ℝ) / 2 ∧
        0 < (K.totient : ℝ) / 2) ∧
      (∀ χ : DirichletCharacter ℂ K,
        modFourChannelCharSum K 3 u χ = modFourChannelCharSum K 1 u χ) ∧
      ∑ a ∈ Ico 1 (4 * K), u a * u (4 * K - a) = 0 := by
  intro u
  have hK0 : 0 < K := by omega
  let H_K := ((range K).filter (·.Coprime K)).filter (fun b => 2 * b < K)
  have hH_card : 2 * H_K.card = K.totient := by
    let C_K := (range K).filter (·.Coprime K)
    let U_K := C_K.filter (fun b => ¬ 2 * b < K)
    have hsplit : H_K.card + U_K.card = K.totient := by
      dsimp only [H_K, U_K, C_K]
      rw [card_filter_add_card_filter_not, Nat.totient]
      congr 1
      exact filter_congr fun _ _ => Nat.coprime_comm
    have hbij_ant : H_K.card = U_K.card := by
      refine card_bij' (fun b _ => K - b) (fun b _ => K - b)
        (fun b hb => ?_) (fun b hb => ?_)
        (fun b hb => ?_) (fun b hb => ?_)
      · obtain ⟨hbC, hlt⟩ := mem_filter.mp hb
        obtain ⟨hb_rng, hcop_b⟩ := mem_filter.mp hbC
        have hb_lt := mem_range.mp hb_rng
        have hb_pos : 0 < b := by
          by_contra h0; have hbz : b = 0 := by omega
          subst hbz; rw [Nat.coprime_zero_left] at hcop_b; omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        simp only [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        rw [← hcop_b.gcd_eq_one]
        have hd1 := Nat.gcd_dvd_left (K - b) K
        have hd2 := Nat.gcd_dvd_right (K - b) K
        have hsub := Nat.dvd_sub hd2 hd1
        rw [show K - (K - b) = b by omega] at hsub
        exact Nat.dvd_gcd hsub hd2
      · obtain ⟨hbC, hge⟩ := mem_filter.mp hb
        obtain ⟨hb_rng, hcop_b⟩ := mem_filter.mp hbC
        have hb_lt := mem_range.mp hb_rng
        have hgt : K < 2 * b := by omega
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        simp only [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        rw [← hcop_b.gcd_eq_one]
        have hd1 := Nat.gcd_dvd_left (K - b) K
        have hd2 := Nat.gcd_dvd_right (K - b) K
        have hsub := Nat.dvd_sub hd2 hd1
        rw [show K - (K - b) = b by omega] at hsub
        exact Nat.dvd_gcd hsub hd2
      · have hb_lt := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
        omega
      · have hb_lt := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
        omega
    omega
  have hchannel_char_eq : ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ χ : DirichletCharacter ℂ K,
      modFourChannelCharSum K r u χ = ∑ b ∈ H_K, χ (b : ZMod K) := by
    intro r hr χ
    let Lr := (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r)
    let C_K := (range K).filter (·.Coprime K)
    let modMap : ℕ → ℕ := fun n => n % K
    have hinj_mod : Set.InjOn modMap (Lr : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hmod
      dsimp only [modMap] at hmod
      refine injOn_unitOfCoprime_mod_four hodd hn₁ hn₂ ?_
      change (n₁ : ZMod K) = (n₂ : ZMod K)
      rw [← ZMod.natCast_mod n₁ K, ← ZMod.natCast_mod n₂ K, hmod]
    have himg_Lr : Lr.image modMap = C_K := by
      apply eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
        have hcK := (mem_filter.mp hn).2.1
        rw [mem_filter, mem_range]
        refine ⟨Nat.mod_lt n hK0, ?_⟩
        dsimp only [modMap]
        rw [Nat.Coprime, ← Nat.gcd_rec K n, Nat.gcd_comm]
        exact hcK
      · rw [card_image_of_injOn hinj_mod]
        have hCK : C_K.card = K.totient := by
          dsimp only [C_K]; rw [Nat.totient]; congr 1
          exact filter_congr fun _ _ => Nat.coprime_comm
        rw [hCK, card_mod_four_coprime_lifts_eq_totient hodd hr]
    unfold modFourChannelCharSum
    have hu_on_Lr : ∀ n ∈ Lr,
        (u n : ℂ) * χ (n : ZMod K) =
          if 2 * (n % K) < K then χ ((n % K : ℕ) : ZMod K) else 0 := by
      intro n hn
      obtain ⟨hn_ico, hcK, hmod4⟩ := mem_filter.mp hn
      have hc4K : n.Coprime (4 * K) := by
        rw [Nat.coprime_mul_iff_right]
        exact ⟨coprime_four_of_odd_right (by rcases hr with rfl | rfl <;> omega), hcK⟩
      dsimp only [u, antipodalHalfProfile]
      rw [ZMod.natCast_mod n K]
      by_cases hlt : 2 * (n % K) < K
      · rw [if_pos ⟨hn_ico, hc4K, hlt⟩, if_pos hlt]
        simp
      · rw [if_neg (fun h => hlt h.2.2), if_neg hlt]
        simp
    change ∑ n ∈ Lr, (u n : ℂ) * χ (n : ZMod K) = _
    rw [sum_congr rfl hu_on_Lr]
    have hpull_img :
        ∑ n ∈ Lr, (if 2 * (n % K) < K then χ ((n % K : ℕ) : ZMod K) else 0) =
          ∑ b ∈ Lr.image modMap, (if 2 * b < K then χ (b : ZMod K) else 0) :=
      (sum_image (f := fun b => if 2 * b < K then χ (b : ZMod K) else 0) hinj_mod).symm
    rw [hpull_img, himg_Lr, ← sum_filter]
  have hmass_eq : ∀ r : ℕ, r = 1 ∨ r = 3 →
      ∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), u n =
        (K.totient : ℝ) / 2 := by
    intro r hr
    have h1 := congrArg Complex.re (hchannel_char_eq r hr 1)
    unfold modFourChannelCharSum at h1
    have hlhs :
        (∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r),
          (u n : ℂ) * (1 : DirichletCharacter ℂ K) (n : ZMod K)).re =
        ∑ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r), u n := by
      have hunit : ∀ n ∈ (Ico 1 (4 * K)).filter (fun n => n.Coprime K ∧ n % 4 = r),
          (u n : ℂ) * (1 : DirichletCharacter ℂ K) (n : ZMod K) = (u n : ℂ) := by
        intro n hn
        rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n K).mpr (mem_filter.mp hn).2.1), mul_one]
      rw [sum_congr rfl hunit, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hrhs :
        (∑ b ∈ H_K, (1 : DirichletCharacter ℂ K) (b : ZMod K)).re = (H_K.card : ℝ) := by
      have hunit : ∀ b ∈ H_K, (1 : DirichletCharacter ℂ K) (b : ZMod K) = 1 := by
        intro b hb
        exact MulChar.one_apply
          ((ZMod.isUnit_iff_coprime b K).mpr (mem_filter.mp (mem_filter.mp hb).1).2)
      rw [sum_congr rfl hunit, sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
    rw [hlhs, hrhs] at h1
    have h2card : (2 : ℝ) * (H_K.card : ℝ) = (K.totient : ℝ) := by exact_mod_cast hH_card
    linarith
  refine ⟨?_, ⟨hmass_eq 1 (Or.inl rfl), hmass_eq 3 (Or.inr rfl), ?_⟩, ?_, ?_⟩
  · intro n
    dsimp only [u, antipodalHalfProfile]
    split_ifs with h
    · exact ⟨Or.inr rfl, fun _ => h.2.1⟩
    · exact ⟨Or.inl rfl, fun h0 => False.elim (h0 rfl)⟩
  · have hφ_pos : (0 : ℝ) < (K.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hK0
    linarith
  · intro χ
    rw [hchannel_char_eq 3 (Or.inr rfl) χ, hchannel_char_eq 1 (Or.inl rfl) χ]
  · refine sum_eq_zero fun a _ => ?_
    dsimp only [u, antipodalHalfProfile]
    by_cases ha : a ∈ Ico 1 (4 * K) ∧ a.Coprime (4 * K) ∧ 2 * (a % K) < K
    · rw [if_pos ha, one_mul, if_neg]
      rintro ⟨_, _, hpartner_lt⟩
      have hcK : a.Coprime K := (Nat.coprime_mul_iff_right.mp ha.2.1).2
      have hrem_pos : 0 < a % K := by
        by_contra h0
        have hz : a % K = 0 := by omega
        have hdvd : K ∣ a := Nat.dvd_of_mod_eq_zero hz
        have hK1 : K ∣ Nat.gcd a K := Nat.dvd_gcd hdvd (dvd_refl K)
        rw [hcK.gcd_eq_one] at hK1
        have hKle1 := Nat.le_of_dvd one_pos hK1
        omega
      have hrem_lt : a % K < K := Nat.mod_lt a hK0
      have hpartner_mod : (4 * K - a) % K = K - a % K := by
        have hdiv := Nat.div_add_mod a K
        have ha_lt : a < K * 4 := by rw [mul_comm]; exact (mem_Ico.mp ha.1).2
        have hq_lt : a / K < 4 := Nat.div_lt_of_lt_mul ha_lt
        have hq_le : a / K ≤ 3 := by omega
        have hKm_le : K * (a / K) ≤ 3 * K := by
          simpa only [mul_comm K 3] using Nat.mul_le_mul_left K hq_le
        have hmul_sub : K * (3 - a / K) = 3 * K - K * (a / K) := by
          rw [Nat.mul_sub_left_distrib, mul_comm K 3]
        have hsplit_4K : 4 * K - a = (K - a % K) + K * (3 - a / K) := by
          rw [hmul_sub]; omega
        rw [hsplit_4K, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : K - a % K < K)]
      rw [hpartner_mod] at hpartner_lt
      omega
    · rw [if_neg ha, zero_mul]

#print axioms liftedChi4_mul_self
#print axioms liftedChi4_apply_neg_one
#print axioms sum_characters_four_mul_odd_eq_two_branches
#print axioms polarized_mod_four_character_deficit_eq
#print axioms polarized_mod_four_goldbach_eq
#print axioms card_mod_four_coprime_lifts_eq_totient
#print axioms sum_norm_sq_mod_four_channel_eq_unaliased
#print axioms nonprincipal_polarized_cross_cauchy_schwarz_le
#print axioms exists_antipodal_phase_aligned_polarized_zero_goldbach

end
end GaloisForLFunctions.Goldbach.OddCharacters