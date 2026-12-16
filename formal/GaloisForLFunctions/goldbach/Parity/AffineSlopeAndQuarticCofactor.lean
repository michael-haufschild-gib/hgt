import GaloisForLFunctions.goldbach.AffineProgressionConductor
import GaloisForLFunctions.goldbach.Parity.PowerSavingMoebiusProgressions
import Mathlib.NumberTheory.Bertrand

/-!
# Quartic-rough cofactor trichotomy, Bertrand triprime family, and slope-retaining affine Möbius bounds

1. `quartic_rough_cofactor_trichotomy` and `quartic_rough_cofactor_unit_or_prime_of_lt`:
   for any `z ≥ 2`, any `z`-rough integer `1 ≤ n < z ^ 4`, and any prime factor `p ∣ n`, the cofactor
   `u = n / p` satisfies `u < z ^ 3` and is `1`, a prime `≥ z`, or a semiprime `q * r` with primes
   `z ≤ q ≤ r` (`q < r` when `Squarefree n`). Under `n < p * z ^ 2`, the semiprime branch is excluded;
   conversely, any rough semiprime cofactor forces `p * z ^ 2 ≤ n`.
2. `exists_primitive_affine_bertrand_triprime`:
   for every odd prime `p ≥ 3`, Bertrand primes `2 * p < q < 4 * p < r < 8 * p` and `k ∈ {1, 2}`
   produce a primitive affine form `a * b = n + T` (`n = p * q * r`, `a = p + 2`, `b = q * r + 2 * k`)
   with `T > 0` even, `gcd(b, T) = gcd(b, n) = 1`, `¬ (p ∣ T)`, `Squarefree n`, `n.minFac = p`,
   `n < 32 * p ^ 3`, and composite semiprime cofactor `n / p = q * r` exceeding `√n`.
3. `exists_abs_sum_moebius_arbitrary_progression_le`:
   unconditional Stage-2 coprime Möbius progression bound for *arbitrary* residue classes `n ≡ c [MOD m]`
   (with no `Coprime c m` premise) and quotient-shortened height `(M / gcd(c, m) + 1)^(139987 / 160000 + ε)`.
4. `exists_abs_sum_forward_affine_moebius_le`, `exists_abs_sum_reflected_affine_moebius_le`, and
   `exists_power_saving_reflected_affine_moebius_le`:
   retaining the exact full progression modulus `b * m` of `AffineProgressionConductor` yields
   unconditional Stage-2 power-saving bounds `(b * A₂ - T + 1)^(139987 / 160000 + ε)` and
   `(N - b * A₁ + 1)^(139987 / 160000 + ε)`, saving `(N + 1)^(-1 / 160000)` below the physical
   progression count `N / (b * m)` across `b * m ≤ (N + 1)^(1 / 8)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators

noncomputable section
set_option autoImplicit false

/-! ## Quartic-rough cofactor trichotomy and sharp `n < p * z ^ 2` threshold -/

/-- **Quartic-rough cofactor trichotomy:** for `z ≥ 2`, `1 ≤ n < z ^ 4` with all prime factors `≥ z`,
and any prime divisor `p ∣ n`, the cofactor `u = n / p` is `1`, a prime `≥ z`, or a semiprime `q * r`
with primes `z ≤ q ≤ r`. -/
theorem quartic_rough_cofactor_trichotomy {n z p : ℕ} (hz : 2 ≤ z) (hn1 : 1 ≤ n)
    (hn4 : n < z ^ 4) (hrough : ∀ q : ℕ, q.Prime → q ∣ n → z ≤ q)
    (hp : p.Prime) (hpn : p ∣ n) :
    let u := n / p
    u = 1 ∨ (u.Prime ∧ z ≤ u) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ z ≤ q ∧ q ≤ r ∧ u = q * r := by
  dsimp only
  set u := n / p
  have hpu : p * u = n := Nat.mul_div_cancel' hpn
  have hpz : z ≤ p := hrough p hp hpn
  have hu_pos : 1 ≤ u := by
    have : 0 < p * u := by omega
    exact Nat.pos_of_mul_pos_left this
  have hu3 : u < z ^ 3 := by
    by_contra! hge
    have hmul : z * z ^ 3 ≤ p * u := Nat.mul_le_mul hpz hge
    have hz4 : z * z ^ 3 = z ^ 4 := by ring
    omega
  have hu_rough : ∀ q : ℕ, q.Prime → q ∣ u → z ≤ q := fun q hq hqu =>
    hrough q hq (hpu ▸ dvd_mul_of_dvd_right hqu p)
  rcases eq_or_ne u 1 with hu1 | hu1
  · exact Or.inl hu1
  by_cases hu_prime : u.Prime
  · exact Or.inr (Or.inl ⟨hu_prime, hu_rough u hu_prime dvd_rfl⟩)
  · right; right
    set q := u.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hu1
    have hqu : q ∣ u := Nat.minFac_dvd u
    have hqz : z ≤ q := hu_rough q hq_prime hqu
    set r := u / q
    have hqr : q * r = u := Nat.mul_div_cancel' hqu
    have hr1 : r ≠ 1 := by
      intro hr_one
      rw [hr_one, mul_one] at hqr
      exact hu_prime (hqr ▸ hq_prime)
    have hr_pos : 0 < r := by
      have : 0 < q * r := by omega
      exact Nat.pos_of_mul_pos_left this
    have hq_le_rmin : q ≤ r.minFac := by
      have hrmin_prime : r.minFac.Prime := Nat.minFac_prime hr1
      have hrmin_u : r.minFac ∣ u := hqr ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd r) q
      exact Nat.minFac_le_of_dvd hrmin_prime.two_le hrmin_u
    have hq_le_r : q ≤ r := hq_le_rmin.trans (Nat.minFac_le hr_pos)
    have hr_prime : r.Prime := by
      by_contra hr_not_prime
      have hsq : r.minFac ^ 2 ≤ r :=
        Nat.minFac_sq_le_self hr_pos hr_not_prime
      have hzrmin : z ≤ r.minFac := hqz.trans hq_le_rmin
      have hz2_le_r : z ^ 2 ≤ r := (Nat.pow_le_pow_left hzrmin 2).trans hsq
      have hz3_le_u : z * z ^ 2 ≤ q * r := Nat.mul_le_mul hqz hz2_le_r
      have hz3_eq : z * z ^ 2 = z ^ 3 := by ring
      omega
    exact ⟨q, r, hq_prime, hr_prime, hqz, hq_le_r, hqr.symm⟩

/-- On squarefree `z`-rough `n < z ^ 4`, the semiprime cofactor branch has strictly distinct primes `q < r`. -/
theorem quartic_rough_squarefree_cofactor_trichotomy {n z p : ℕ} (hz : 2 ≤ z) (hn1 : 1 ≤ n)
    (hn4 : n < z ^ 4) (hsf : Squarefree n) (hrough : ∀ q : ℕ, q.Prime → q ∣ n → z ≤ q)
    (hp : p.Prime) (hpn : p ∣ n) :
    let u := n / p
    u = 1 ∨ (u.Prime ∧ z ≤ u) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ z ≤ q ∧ q < r ∧ u = q * r := by
  dsimp only
  rcases quartic_rough_cofactor_trichotomy hz hn1 hn4 hrough hp hpn with h1 | h2 | ⟨q, r, hq, hr, hzq, hqr, hu⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right; right
    have hu_sf : Squarefree (n / p) :=
      hsf.squarefree_of_dvd ⟨p, (Nat.mul_div_cancel' hpn).symm⟩
    have hne : q ≠ r := by
      intro heq
      subst heq
      rw [hu] at hu_sf
      exact hq.not_unit (hu_sf q dvd_rfl)
    exact ⟨q, r, hq, hr, hzq, lt_of_le_of_ne hqr hne, hu⟩

/-- **Sharp `n < p * z ^ 2` exclusion of semiprime cofactors:** on `z`-rough `n`, `n < p * z ^ 2`
forces `n / p` to be `1` or prime, whereas any semiprime cofactor `q * r` (`z ≤ q ≤ r`) forces
`p * z ^ 2 ≤ n`. -/
theorem quartic_rough_cofactor_unit_or_prime_of_lt {n z p : ℕ} (_hz : 2 ≤ z) (hn1 : 1 ≤ n)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ n → z ≤ q) (hp : p.Prime) (hpn : p ∣ n)
    (hlt : n < p * z ^ 2) :
    n / p = 1 ∨ (n / p).Prime := by
  set u := n / p
  have hpu : p * u = n := Nat.mul_div_cancel' hpn
  have hu2 : u < z ^ 2 := by
    by_contra! hge
    have : p * z ^ 2 ≤ p * u := Nat.mul_le_mul_left p hge
    omega
  rcases eq_or_ne u 1 with hu1 | hu1
  · exact Or.inl hu1
  · right
    have hu_pos : 0 < u := by
      have : 0 < p * u := by omega
      exact Nat.pos_of_mul_pos_left this
    by_contra hu_not_prime
    have hsq : u.minFac ^ 2 ≤ u := Nat.minFac_sq_le_self hu_pos hu_not_prime
    have hmin_prime : u.minFac.Prime := Nat.minFac_prime hu1
    have hmin_z : z ≤ u.minFac :=
      hrough u.minFac hmin_prime (hpu ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd u) p)
    have : z ^ 2 ≤ u := (Nat.pow_le_pow_left hmin_z 2).trans hsq
    omega

theorem semiprime_cofactor_forces_ge_mul_sq {n z p q r : ℕ} (hpn : p ∣ n)
    (hzq : z ≤ q) (hqr : q ≤ r) (hu : n / p = q * r) :
    p * z ^ 2 ≤ n := by
  have hpu : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hzr : z ≤ r := hzq.trans hqr
  have hz2 : z ^ 2 ≤ q * r := by
    rw [sq]
    exact Nat.mul_le_mul hzq hzr
  calc
    p * z ^ 2 ≤ p * (q * r) := Nat.mul_le_mul_left p hz2
    _ = n := by rw [← hu, hpu]

/-! ## Unconditional Bertrand primitive affine triprime family -/

/-- **Unconditional Bertrand primitive affine triprime counterexample family:** for every odd prime
`p ≥ 3`, there exist primes `2 * p < q < 4 * p < r < 8 * p` and `k ∈ {1, 2}` such that
`n = p * q * r`, `a = p + 2`, `b = q * r + 2 * k`, `T = a * b - n` define an even positive primitive
affine form (`gcd(b, T) = gcd(b, n) = 1`, `¬ (p ∣ T)`) on squarefree `n` with `n.minFac = p` and
`n < 32 * p ^ 3`, whose cofactor `n / p = q * r` is composite and satisfies `n < (n / p) ^ 2`. -/
theorem exists_primitive_affine_bertrand_triprime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ q r k : ℕ,
      q.Prime ∧ r.Prime ∧
      2 * p < q ∧ q < 4 * p ∧ 4 * p < r ∧ r < 8 * p ∧
      (k = 1 ∨ k = 2) ∧
      let n := p * q * r
      let a := p + 2
      let b := q * r + 2 * k
      let T := a * b - n
      0 < T ∧ Even T ∧ a * b = n + T ∧
      Nat.Coprime b T ∧ Nat.Coprime b n ∧ ¬ (p ∣ T) ∧
      Squarefree n ∧ n.minFac = p ∧ n < 32 * p ^ 3 ∧
      ¬ (n / p).Prime ∧ n / p ≠ 1 ∧ n < (n / p) ^ 2 := by
  obtain ⟨q, hq_prime, h2p_lt_q, hq_le_4p⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * p) (by omega)
  rw [show 2 * (2 * p) = 4 * p by ring] at hq_le_4p
  have h4p_not_prime : ¬ (4 * p).Prime :=
    Nat.not_prime_mul (by norm_num : 4 ≠ 1) (by omega : p ≠ 1)
  have hq_lt_4p : q < 4 * p :=
    lt_of_le_of_ne hq_le_4p fun he => h4p_not_prime (he ▸ hq_prime)
  obtain ⟨r, hr_prime, h4p_lt_r, hr_le_8p⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4 * p) (by omega)
  rw [show 2 * (4 * p) = 8 * p by ring] at hr_le_8p
  have h8p_not_prime : ¬ (8 * p).Prime :=
    Nat.not_prime_mul (by norm_num : 8 ≠ 1) (by omega : p ≠ 1)
  have hr_lt_8p : r < 8 * p :=
    lt_of_le_of_ne hr_le_8p fun he => h8p_not_prime (he ▸ hr_prime)
  have hp_odd : ¬ (p ∣ 2) := by
    intro hd2
    have hle2 : p ≤ 2 := Nat.le_of_dvd two_pos hd2
    omega
  have hk_exists : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ ¬ (p ∣ q * r + 2 * k) := by
    by_cases h1 : p ∣ q * r + 2 * 1
    · refine ⟨2, Or.inr rfl, fun h2 => hp_odd ?_⟩
      have hsub : p ∣ (q * r + 2 * 2) - (q * r + 2 * 1) := Nat.dvd_sub h2 h1
      have hdiff : (q * r + 2 * 2) - (q * r + 2 * 1) = 2 := by omega
      rwa [hdiff] at hsub
    · exact ⟨1, Or.inl rfl, h1⟩
  obtain ⟨k, hk_mem, hpb_not⟩ := hk_exists
  refine ⟨q, r, k, hq_prime, hr_prime, h2p_lt_q, hq_lt_4p, h4p_lt_r, hr_lt_8p, hk_mem, ?_⟩
  dsimp only
  let n := p * q * r
  let a := p + 2
  let b := q * r + 2 * k
  let T := a * b - n
  have hk_bounds : 1 ≤ k ∧ k ≤ 2 := by rcases hk_mem with rfl | rfl <;> omega
  have hab_eq : a * b = n + (2 * (q * r + k * p + 2 * k)) := by
    dsimp only [a, b, n]; ring
  have hT_eq : T = 2 * (q * r + k * p + 2 * k) := by
    dsimp only [T]
    omega
  have hT_pos : 0 < T := by
    rw [hT_eq]
    have hqr_pos : 0 < q * r := Nat.mul_pos hq_prime.pos hr_prime.pos
    omega
  have hT_even : Even T := ⟨q * r + k * p + 2 * k, by rw [hT_eq]; ring⟩
  have hab_nT : a * b = n + T := by rw [hab_eq, hT_eq]
  have hqb_not : ¬ (q ∣ b) := by
    intro hqb
    have hq_2k : q ∣ 2 * k := by
      have hsub : q ∣ (q * r + 2 * k) - q * r := Nat.dvd_sub hqb (dvd_mul_right q r)
      rwa [Nat.add_sub_cancel_left] at hsub
    have h2k_pos : 0 < 2 * k := by omega
    have hq_le4 : q ≤ 2 * k := Nat.le_of_dvd h2k_pos hq_2k
    omega
  have hrb_not : ¬ (r ∣ b) := by
    intro hrb
    have hr_2k : r ∣ 2 * k := by
      have hsub : r ∣ (q * r + 2 * k) - q * r := Nat.dvd_sub hrb (dvd_mul_left r q)
      rwa [Nat.add_sub_cancel_left] at hsub
    have h2k_pos : 0 < 2 * k := by omega
    have hr_le4 : r ≤ 2 * k := Nat.le_of_dvd h2k_pos hr_2k
    omega
  have hcop_bp : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hpb_not).symm
  have hcop_bq : Nat.Coprime b q := (hq_prime.coprime_iff_not_dvd.mpr hqb_not).symm
  have hcop_br : Nat.Coprime b r := (hr_prime.coprime_iff_not_dvd.mpr hrb_not).symm
  have hcop_bn : Nat.Coprime b n := (hcop_bp.mul_right hcop_bq).mul_right hcop_br
  have hcop_bT : Nat.Coprime b T := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg_ne
    obtain ⟨t, ht_prime, htg⟩ := Nat.exists_prime_and_dvd hg_ne
    have htb : t ∣ b := dvd_trans htg (Nat.gcd_dvd_left b T)
    have htT : t ∣ T := dvd_trans htg (Nat.gcd_dvd_right b T)
    have htn : t ∣ n := by
      have h1 : t ∣ a * b := dvd_mul_of_dvd_right htb a
      have h2 : t ∣ (n + T) - T := Nat.dvd_sub (hab_nT ▸ h1) htT
      rwa [Nat.add_sub_cancel_right] at h2
    exact ht_prime.not_dvd_one (hcop_bn ▸ Nat.dvd_gcd htb htn)
  have hpT_not : ¬ (p ∣ T) := by
    intro hpT
    have hp_2b : p ∣ 2 * b := by
      have h2b : T + (p * (q * r - 2 * k)) = 2 * b := by
        rw [hT_eq]
        dsimp only [b]
        have hqr_ge : 2 * k ≤ q * r := by nlinarith [hp3, h2p_lt_q, h4p_lt_r, hk_bounds.2]
        zify [hqr_ge]
        ring
      rw [← h2b]
      exact dvd_add hpT (dvd_mul_right p _)
    rcases hp.dvd_mul.mp hp_2b with hp2 | hpb
    · exact hp_odd hp2
    · exact hpb_not hpb
  have hpq_lt : p < q := by omega
  have hqr_lt : q < r := by omega
  have hcop_pq : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hd => hpq_lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd)
  have hcop_pr : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr fun hd => (hpq_lt.trans hqr_lt).ne
      ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hd)
  have hcop_qr : Nat.Coprime q r :=
    hq_prime.coprime_iff_not_dvd.mpr fun hd => hqr_lt.ne
      ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hd)
  have hsf_pq : Squarefree (p * q) := (Nat.squarefree_mul hcop_pq).mpr ⟨hp.squarefree, hq_prime.squarefree⟩
  have hsf_n : Squarefree n :=
    (Nat.squarefree_mul (hcop_pr.mul_left hcop_qr)).mpr ⟨hsf_pq, hr_prime.squarefree⟩
  have hn_ne1 : n ≠ 1 := by
    dsimp only [n]
    have hqr_pos : 1 ≤ q * r := Nat.mul_pos hq_prime.pos hr_prime.pos
    nlinarith [hp3, hqr_pos]
  have hmin_n : n.minFac = p := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hp.two_le ⟨q * r, by dsimp only [n]; ring⟩
    · have hm_prime : n.minFac.Prime := Nat.minFac_prime hn_ne1
      have hm_dvd : n.minFac ∣ p * q * r := Nat.minFac_dvd n
      rcases hm_prime.dvd_mul.mp hm_dvd with hmpq | hmr
      · rcases hm_prime.dvd_mul.mp hmpq with hmp | hmq
        · exact ((Nat.prime_dvd_prime_iff_eq hm_prime hp).mp hmp).ge
        · exact hpq_lt.le.trans ((Nat.prime_dvd_prime_iff_eq hm_prime hq_prime).mp hmq).ge
      · exact (hpq_lt.trans hqr_lt).le.trans
          ((Nat.prime_dvd_prime_iff_eq hm_prime hr_prime).mp hmr).ge
  have hn_lt32 : n < 32 * p ^ 3 := by
    dsimp only [n]
    have hqr_lt32 : q * r < (4 * p) * (8 * p) :=
      Nat.mul_lt_mul'' hq_lt_4p hr_lt_8p
    calc
      p * q * r = p * (q * r) := by ring
      _ < p * ((4 * p) * (8 * p)) := Nat.mul_lt_mul_of_pos_left hqr_lt32 hp.pos
      _ = 32 * p ^ 3 := by ring
  have hdiv_eq : n / p = q * r := by
    dsimp only [n]
    rw [mul_assoc]
    exact Nat.mul_div_right (q * r) hp.pos
  have hu_not_prime : ¬ (n / p).Prime := by
    rw [hdiv_eq]
    exact Nat.not_prime_mul hq_prime.ne_one hr_prime.ne_one
  have hu_ne1 : n / p ≠ 1 := by
    rw [hdiv_eq]
    have := hq_prime.two_le
    have := hr_prime.two_le
    nlinarith
  have hn_lt_u2 : n < (n / p) ^ 2 := by
    rw [hdiv_eq]
    dsimp only [n]
    have hp_lt_qr : p < q * r := by nlinarith [hp3, h2p_lt_q, h4p_lt_r]
    have hqr_pos : 0 < q * r := Nat.mul_pos hq_prime.pos hr_prime.pos
    calc
      p * q * r = p * (q * r) := by ring
      _ < (q * r) * (q * r) := Nat.mul_lt_mul_of_pos_right hp_lt_qr hqr_pos
      _ = (q * r) ^ 2 := (sq (q * r)).symm
  exact ⟨hT_pos, hT_even, hab_nT, hcop_bT, hcop_bn, hpT_not, hsf_n, hmin_n, hn_lt32,
    hu_not_prime, hu_ne1, hn_lt_u2⟩

/-! ## Unrestricted quotient-shortened coprime Möbius progression bound -/

private lemma moebius_zero_of_not_squarefree_dvd {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n)
    (hμg : ArithmeticFunction.moebius g = 0) (hdvd : g ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  have hnot_sqf : ¬ Squarefree g := fun hsq =>
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq) hμg
  have hnot_sqf_n : ¬ Squarefree n := fun hsqn => hnot_sqf (hsqn.squarefree_of_dvd hdvd)
  by_contra hne
  exact hnot_sqf_n (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)

/-- **Unrestricted quotient-shortened coprime Möbius progression bound:** holds for *all*
moduli `m ≥ 1` and *all* residues `c ∈ ℕ` (with no `Coprime c m` premise), shortening the upper
scale from `M` to `M / gcd(c, m)`. -/
theorem exists_abs_sum_moebius_arbitrary_progression_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ (c : ℕ) {R : ℕ}, 1 ≤ R → ∀ M : ℕ,
      |∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
          (ArithmeticFunction.moebius n : ℝ)| ≤
        C * ((m * R : ℕ) : ℝ) ^ ε *
          (((M / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  obtain ⟨C, hC, hred⟩ := exists_uniform_abs_sum_coprime_moebius_progression_le hε
  refine ⟨C, hC, fun {m} hm c {R} hR M => ?_⟩
  set g := Nat.gcd c m
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right c hm
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_left c m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right c m
  have hRHS_nn : 0 ≤ C * ((m * R : ℕ) : ℝ) ^ ε *
      (((M / g : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    positivity
  have h_dvd_n : ∀ n : ℕ, n ≡ c [MOD m] → g ∣ n := by
    intro n hmod
    have hgm : n ≡ c [MOD g] := hmod.of_dvd hg_dvd_m
    exact (Nat.dvd_iff_mod_eq_zero).mpr (by
      rw [hgm, Nat.dvd_iff_mod_eq_zero.mp hg_dvd_c])
  by_cases hμg : ArithmeticFunction.moebius g = 0
  · have h0 : ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
        (ArithmeticFunction.moebius n : ℝ) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      obtain ⟨hnI, _, hmod⟩ := mem_filter.mp hn
      simp [moebius_zero_of_not_squarefree_dvd hg_pos (mem_Icc.mp hnI).1 hμg (h_dvd_n n hmod)]
    rw [h0, abs_zero]
    exact hRHS_nn
  by_cases hcop_gR : Nat.Coprime g R
  · set m' := m / g
    set c' := c / g
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd hm hg_dvd_m) hg_pos
    have hgm' : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
    have hgc' : g * c' = c := Nat.mul_div_cancel' hg_dvd_c
    have hcop_c'm' : Nat.Coprime c' m' := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp only [c', m', Nat.zero_div]
        have hgm_eq : g = m := by simp [g]
        have hm'1 : m / g = 1 := by rw [hgm_eq, Nat.div_self hm]
        rw [hm'1]
        exact Nat.coprime_zero_left 1
      · exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hsqf_g : Squarefree g := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμg
    have hsum_eq :
        ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ) =
          (ArithmeticFunction.moebius g : ℝ) *
            ∑ k ∈ (Icc 1 (M / g)).filter (fun k => Nat.Coprime k (g * R) ∧ k ≡ c' [MOD m']),
              (ArithmeticFunction.moebius k : ℝ) := by
      rw [Finset.mul_sum]
      let S_non0 := ((Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m])).filter
        (fun n => Nat.Coprime (n / g) g)
      have hdrop :
          ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ) =
            ∑ n ∈ S_non0, (ArithmeticFunction.moebius n : ℝ) := by
        symm
        refine sum_subset (filter_subset _ _) fun n hn hnot => ?_
        have hncop : ¬ Nat.Coprime (n / g) g := fun hc => hnot (mem_filter.mpr ⟨hn, hc⟩)
        obtain ⟨hnI, _, hmod⟩ := mem_filter.mp hn
        have hgn : g * (n / g) = n := Nat.mul_div_cancel' (h_dvd_n n hmod)
        obtain ⟨p, hp, hpg_dvd⟩ := Nat.exists_prime_and_dvd hncop
        have hp1 : p ∣ n / g := dvd_trans hpg_dvd (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ g := dvd_trans hpg_dvd (Nat.gcd_dvd_right _ _)
        have hp2_n : p * p ∣ n := by
          rw [← hgn]
          exact Nat.mul_dvd_mul hp2 hp1
        have hnsqf : ¬ Squarefree n := fun hs => hp.not_unit (hs p hp2_n)
        have hμ0 : ArithmeticFunction.moebius n = 0 := by
          by_contra h0
          exact hnsqf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp h0)
        simp [hμ0]
      rw [hdrop]
      symm
      refine sum_bij (fun k _ => g * k) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkI, hk_cop, hk_mod⟩ := mem_filter.mp hk
        obtain ⟨hk1, hkM⟩ := mem_Icc.mp hkI
        have hgk1 : 1 ≤ g * k := Nat.mul_pos hg_pos hk1
        have hgkM : g * k ≤ M := Nat.mul_le_of_le_div g k M hkM
        have hgk_R : Nat.Coprime (g * k) R :=
          hcop_gR.mul_left (hk_cop.coprime_mul_left_right)
        have hgk_mod : g * k ≡ c [MOD m] := by
          rw [← hgc', ← hgm']
          exact hk_mod.mul_left g
        have hdiv_gk : (g * k) / g = k := Nat.mul_div_right k hg_pos
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hgk1, hgkM⟩, hgk_R, hgk_mod⟩, ?_⟩
        rw [hdiv_gk]
        exact hk_cop.coprime_mul_right_right
      · intro k₁ _ k₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hg_pos heq
      · intro n hn
        obtain ⟨hnF, hcop_ng⟩ := mem_filter.mp hn
        obtain ⟨hnI, hnR, hmod⟩ := mem_filter.mp hnF
        obtain ⟨hn1, hnM⟩ := mem_Icc.mp hnI
        have hgn : g * (n / g) = n := Nat.mul_div_cancel' (h_dvd_n n hmod)
        set k := n / g
        have hk1 : 1 ≤ k := by
          have : 0 < g * k := by omega
          exact Nat.pos_of_mul_pos_left this
        have hkM : k ≤ M / g := Nat.div_le_div_right hnM
        have hk_R : Nat.Coprime k R :=
          Nat.Coprime.coprime_dvd_left ⟨g, by rw [mul_comm, hgn]⟩ hnR
        have hk_gR : Nat.Coprime k (g * R) := hcop_ng.mul_right hk_R
        have hk_mod : k ≡ c' [MOD m'] := by
          have hm0 : (g * k) % (g * m') = (g * c') % (g * m') := by
            change g * k ≡ g * c' [MOD g * m']
            rwa [hgn, hgc', hgm']
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hm0
          exact Nat.eq_of_mul_eq_mul_left hg_pos hm0
        exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkM⟩, hk_gR, hk_mod⟩, hgn⟩
      · intro k hk
        obtain ⟨_, hk_cop, _⟩ := mem_filter.mp hk
        have hcop_gk : Nat.Coprime g k := hk_cop.coprime_mul_right_right.symm
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_gk]
        push_cast
        rfl
    rw [hsum_eq, abs_mul]
    have habs_μg : |(ArithmeticFunction.moebius g : ℝ)| = 1 := by
      have hsq1 : ArithmeticFunction.moebius g ^ 2 = 1 :=
        ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsqf_g
      have hsq_r : ((ArithmeticFunction.moebius g : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq1
      exact sq_eq_one_iff.mp (by rw [sq_abs, hsq_r]) |>.resolve_right fun hneg => by
        linarith [abs_nonneg (ArithmeticFunction.moebius g : ℝ)]
    rw [habs_μg, one_mul]
    have hprod_eq : m' * (g * R) = m * R := by rw [← mul_assoc, mul_comm m' g, hgm']
    simpa only [hprod_eq] using hred hm'_pos hcop_c'm' (Nat.mul_pos hg_pos hR) (M / g)
  · have h0 : ∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
        (ArithmeticFunction.moebius n : ℝ) = 0 := by
      refine sum_eq_zero fun n hn => ?_
      exfalso
      obtain ⟨_, hnR, hmod⟩ := mem_filter.mp hn
      exact hcop_gR (Nat.Coprime.coprime_dvd_left (h_dvd_n n hmod) hnR)
    rw [h0, abs_zero]
    exact hRHS_nn

private lemma abs_sum_moebius_interval_progression_le {C ε : ℝ} (hε : 0 < ε)
    (hprog : ∀ {m : ℕ}, 1 ≤ m → ∀ (c : ℕ) {R : ℕ}, 1 ≤ R → ∀ M : ℕ,
      |∑ n ∈ (Icc 1 M).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
          (ArithmeticFunction.moebius n : ℝ)| ≤
        C * ((m * R : ℕ) : ℝ) ^ ε *
          (((M / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε))
    {m R H₁ H₂ : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hH₁ : 1 ≤ H₁) (c : ℕ) :
    |∑ n ∈ (Icc H₁ H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
        (ArithmeticFunction.moebius n : ℝ)| ≤
      2 * C * ((m * R : ℕ) : ℝ) ^ ε *
        (((H₂ / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
    unfold stage2MoebiusExponent; linarith only [hε]
  by_cases hle : H₁ ≤ H₂
  · have hsplit :
        (Icc 1 H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]) =
          (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]) ∪
            (Icc H₁ H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]) := by
      ext n
      simp only [mem_union, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hlt : n < H₁
        · exact Or.inl ⟨⟨h1, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint
        ((Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]))
        ((Icc H₁ H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m])) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have a := (mem_Icc.mp (mem_filter.mp hn1).1).2
      have b := (mem_Icc.mp (mem_filter.mp hn2).1).1
      omega
    have hsum_add :
        ∑ n ∈ (Icc 1 H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ) =
          (∑ n ∈ (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ)) +
            ∑ n ∈ (Icc H₁ H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ) := by
      rw [hsplit, sum_union hdisj]
    have hdiff_eq :
        ∑ n ∈ (Icc H₁ H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ) =
          (∑ n ∈ (Icc 1 H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ)) -
            ∑ n ∈ (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ) := by
      linarith only [hsum_add]
    have hb2 := hprog hm c hR H₂
    have hb1 := hprog hm c hR (H₁ - 1)
    have hdiv_le : ((H₁ - 1) / Nat.gcd c m : ℕ) ≤ H₂ / Nat.gcd c m :=
      Nat.div_le_div_right (by omega)
    have hrpow_le : ((((H₁ - 1) / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) ≤
        (((H₂ / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hdiv_le 1) hexp_nn
    have hC_nn : 0 ≤ C * ((m * R : ℕ) : ℝ) ^ ε := by
      have h0 := (abs_nonneg _).trans (hprog hm c hR 0)
      simp only [Nat.zero_div, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
      exact h0
    have hb1' :
        |∑ n ∈ (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ)| ≤
          C * ((m * R : ℕ) : ℝ) ^ ε *
            (((H₂ / Nat.gcd c m : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
      hb1.trans (mul_le_mul_of_nonneg_left hrpow_le hC_nn)
    rw [hdiff_eq]
    calc
      |(∑ n ∈ (Icc 1 H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ)) -
          ∑ n ∈ (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
            (ArithmeticFunction.moebius n : ℝ)|
        ≤ |∑ n ∈ (Icc 1 H₂).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ)| +
            |∑ n ∈ (Icc 1 (H₁ - 1)).filter (fun n => Nat.Coprime n R ∧ n ≡ c [MOD m]),
              (ArithmeticFunction.moebius n : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith only [hb2, hb1']
  · have hempty : Icc H₁ H₂ = ∅ := Icc_eq_empty hle
    rw [hempty, filter_empty, sum_empty, abs_zero]
    have hC_nn : 0 ≤ C * ((m * R : ℕ) : ℝ) ^ ε := by
      have h0 := (abs_nonneg _).trans (hprog hm c hR 0)
      simp only [Nat.zero_div, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
      exact h0
    exact mul_nonneg (by linarith only [hC_nn]) (by positivity)

/-! ## Slope-retaining forward and reflected affine Möbius progression bounds -/

/-- **Slope-retaining forward affine Möbius progression bound:** reindexing `h = b * a - T` via
`AffineProgressionConductor.mem_affineProgression_iff_modEq` retains the full progression step
`b * m` and bounds the affine Möbius sum unconditionally at `(b * A₂ - T + 1)^(139987 / 160000 + ε)`. -/
theorem exists_abs_sum_forward_affine_moebius_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m R : ℕ}, 1 ≤ b → 1 ≤ m → 1 ≤ R →
      ∀ (r T A₁ A₂ : ℕ), T < b * A₁ →
        |∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (b * a - T) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (b * a - T) : ℝ)| ≤
          C * ((b * m * R : ℕ) : ℝ) ^ ε *
            (((b * A₂ - T : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  obtain ⟨C₀, hC₀, hprog⟩ := exists_abs_sum_moebius_arbitrary_progression_le hε
  refine ⟨2 * C₀, by positivity, fun {b m R} hb hm hR r T A₁ A₂ hTA₁ => ?_⟩
  by_cases hleA : A₁ ≤ A₂
  · set M_mod : ℕ := b * m
    have hM_mod : 1 ≤ M_mod := Nat.mul_pos hb hm
    have hM_mod_z : (0 : ℤ) < (M_mod : ℤ) := by exact_mod_cast hM_mod
    set z₀ : ℤ := (b : ℤ) * (r : ℤ) - (T : ℤ)
    set c₀ : ℕ := (z₀ % (M_mod : ℤ)).toNat
    have hc₀_z : (c₀ : ℤ) = z₀ % (M_mod : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z₀ hM_mod_z.ne')
    have hbij_eq :
        ∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (b * a - T) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (b * a - T) : ℝ) =
          ∑ h ∈ (Icc (b * A₁ - T) (b * A₂ - T)).filter
              (fun h => Nat.Coprime h R ∧ h ≡ c₀ [MOD M_mod]),
            (ArithmeticFunction.moebius h : ℝ) := by
      refine sum_bij (fun a _ => b * a - T) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        obtain ⟨haI, haR, hamod⟩ := mem_filter.mp ha
        obtain ⟨ha1, ha2⟩ := mem_Icc.mp haI
        have hba1 : b * A₁ ≤ b * a := Nat.mul_le_mul_left b ha1
        have hba2 : b * a ≤ b * A₂ := Nat.mul_le_mul_left b ha2
        have hmem_aff : ((b * a - T : ℕ) : ℤ) ∈
            affineProgression (b : ℤ) (m : ℤ) (r : ℤ) (T : ℤ) := by
          have hzmod : (a : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] :=
            (Int.natCast_modEq_iff).mpr hamod
          rcases Int.modEq_iff_dvd.mp hzmod.symm with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hcast : ((b * a - T : ℕ) : ℤ) = (b : ℤ) * (a : ℤ) - (T : ℤ) := by
            zify [show T ≤ b * a by omega]; ring
          rw [hcast]
          have ha_eq : (a : ℤ) = (r : ℤ) + (m : ℤ) * k := by linarith only [hk]
          rw [ha_eq]
        have hmod_z := (mem_affineProgression_iff_modEq (b : ℤ) (m : ℤ) (r : ℤ) (T : ℤ)
          ((b * a - T : ℕ) : ℤ)).mp hmem_aff
        have hmod_c₀ : ((b * a - T : ℕ) : ℤ) ≡ (c₀ : ℤ) [ZMOD (M_mod : ℤ)] := by
          rw [hc₀_z]
          have h1 : z₀ ≡ ((b * a - T : ℕ) : ℤ) [ZMOD (M_mod : ℤ)] := by
            simpa only [M_mod, z₀, Nat.cast_mul] using hmod_z
          exact h1.symm.trans (Int.mod_modEq z₀ (M_mod : ℤ)).symm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_le_sub_right hba1 T,
          Nat.sub_le_sub_right hba2 T⟩, haR, (Int.natCast_modEq_iff).mp hmod_c₀⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : b * A₁ ≤ b * a₁ := Nat.mul_le_mul_left b (mem_Icc.mp (mem_filter.mp ha₁).1).1
        have h2 : b * A₁ ≤ b * a₂ := Nat.mul_le_mul_left b (mem_Icc.mp (mem_filter.mp ha₂).1).1
        have hmul_eq : b * a₁ = b * a₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hb hmul_eq
      · intro h hh
        obtain ⟨hhI, hhR, hhmod⟩ := mem_filter.mp hh
        obtain ⟨hh1, hh2⟩ := mem_Icc.mp hhI
        have hhmod_z : (h : ℤ) ≡ z₀ [ZMOD ((b : ℤ) * (m : ℤ))] := by
          have h1 : (h : ℤ) ≡ (c₀ : ℤ) [ZMOD (M_mod : ℤ)] :=
            (Int.natCast_modEq_iff).mpr hhmod
          rw [hc₀_z] at h1
          have h2 := h1.trans (Int.mod_modEq z₀ (M_mod : ℤ))
          simpa only [M_mod, Nat.cast_mul] using h2
        obtain ⟨k, hk⟩ := (mem_affineProgression_iff_modEq (b : ℤ) (m : ℤ) (r : ℤ) (T : ℤ)
          (h : ℤ)).mpr hhmod_z.symm
        set az : ℤ := (r : ℤ) + (m : ℤ) * k
        have hbz_pos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
        have hlo_z : ((b * A₁ - T : ℕ) : ℤ) ≤ (b : ℤ) * az - (T : ℤ) := by
          rw [hk]; exact_mod_cast hh1
        have hhi_z : (b : ℤ) * az - (T : ℤ) ≤ ((b * A₂ - T : ℕ) : ℤ) := by
          rw [hk]; exact_mod_cast hh2
        have hcast1 : ((b * A₁ - T : ℕ) : ℤ) = (b : ℤ) * (A₁ : ℤ) - (T : ℤ) := by
          zify [hTA₁.le]; ring
        have hTA₂ : T ≤ b * A₂ := hTA₁.le.trans (Nat.mul_le_mul_left b hleA)
        have hcast2 : ((b * A₂ - T : ℕ) : ℤ) = (b : ℤ) * (A₂ : ℤ) - (T : ℤ) := by
          zify [hTA₂]; ring
        rw [hcast1] at hlo_z
        rw [hcast2] at hhi_z
        have haz_ge : (A₁ : ℤ) ≤ az := by
          have : (b : ℤ) * (A₁ : ℤ) ≤ (b : ℤ) * az := by linarith only [hlo_z]
          exact le_of_mul_le_mul_left this hbz_pos
        have haz_le : az ≤ (A₂ : ℤ) := by
          have : (b : ℤ) * az ≤ (b : ℤ) * (A₂ : ℤ) := by linarith only [hhi_z]
          exact le_of_mul_le_mul_left this hbz_pos
        have haz_nn : 0 ≤ az := (Nat.cast_nonneg A₁).trans haz_ge
        set a : ℕ := az.toNat
        have ha_cast : (a : ℤ) = az := Int.toNat_of_nonneg haz_nn
        have ha1 : A₁ ≤ a := by exact_mod_cast (ha_cast ▸ haz_ge)
        have ha2 : a ≤ A₂ := by exact_mod_cast (ha_cast ▸ haz_le)
        have hamod_z : (a : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-k, by rw [ha_cast]; dsimp [az]; ring⟩
        have hba_eq : b * a - T = h := by
          have hTA_a : T ≤ b * a := hTA₁.le.trans (Nat.mul_le_mul_left b ha1)
          have h_z : ((b * a - T : ℕ) : ℤ) = (h : ℤ) := by
            zify [hTA_a]
            rw [ha_cast]
            exact hk
          exact_mod_cast h_z
        refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, ha2⟩, ?_,
          (Int.natCast_modEq_iff).mp hamod_z⟩, hba_eq⟩
        rwa [hba_eq]
    rw [hbij_eq]
    have hH₁ : 1 ≤ b * A₁ - T := by omega
    have hb_int := abs_sum_moebius_interval_progression_le hε hprog hM_mod hR hH₁ c₀
    have hdiv_le : ((b * A₂ - T) / Nat.gcd c₀ M_mod : ℕ) ≤ b * A₂ - T := Nat.div_le_self _ _
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    have hrpow_le :
        ((((b * A₂ - T) / Nat.gcd c₀ M_mod : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) ≤
          (((b * A₂ - T : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hdiv_le 1) hexp_nn
    calc
      |∑ h ∈ (Icc (b * A₁ - T) (b * A₂ - T)).filter
            (fun h => Nat.Coprime h R ∧ h ≡ c₀ [MOD M_mod]),
          (ArithmeticFunction.moebius h : ℝ)|
        ≤ 2 * C₀ * ((M_mod * R : ℕ) : ℝ) ^ ε *
            ((((b * A₂ - T) / Nat.gcd c₀ M_mod : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
          hb_int
      _ ≤ 2 * C₀ * ((b * m * R : ℕ) : ℝ) ^ ε *
            (((b * A₂ - T : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  · rw [Icc_eq_empty hleA, filter_empty, sum_empty, abs_zero]
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    positivity

/-- **Slope-retaining reflected Goldbach affine Möbius progression bound:** reindexing `h = N - b * a`
onto its exact residue class modulo `b * m` yields unconditional Stage-2 cancellation at exponent
`139987 / 160000 + ε`. -/
theorem exists_abs_sum_reflected_affine_moebius_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m R : ℕ}, 1 ≤ b → 1 ≤ m → 1 ≤ R →
      ∀ (r N A₁ A₂ : ℕ), b * A₂ < N →
        |∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (N - b * a) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (N - b * a) : ℝ)| ≤
          C * ((b * m * R : ℕ) : ℝ) ^ ε *
            (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  obtain ⟨C₀, hC₀, hprog⟩ := exists_abs_sum_moebius_arbitrary_progression_le hε
  refine ⟨2 * C₀, by positivity, fun {b m R} hb hm hR r N A₁ A₂ hbN => ?_⟩
  by_cases hleA : A₁ ≤ A₂
  · set M_mod : ℕ := b * m
    have hM_mod : 1 ≤ M_mod := Nat.mul_pos hb hm
    have hM_mod_z : (0 : ℤ) < (M_mod : ℤ) := by exact_mod_cast hM_mod
    set z₁ : ℤ := (N : ℤ) - (b : ℤ) * (r : ℤ)
    set c₁ : ℕ := (z₁ % (M_mod : ℤ)).toNat
    have hc₁_z : (c₁ : ℤ) = z₁ % (M_mod : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z₁ hM_mod_z.ne')
    have hbij_eq :
        ∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (N - b * a) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (N - b * a) : ℝ) =
          ∑ h ∈ (Icc (N - b * A₂) (N - b * A₁)).filter
              (fun h => Nat.Coprime h R ∧ h ≡ c₁ [MOD M_mod]),
            (ArithmeticFunction.moebius h : ℝ) := by
      refine sum_bij (fun a _ => N - b * a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        obtain ⟨haI, haR, hamod⟩ := mem_filter.mp ha
        obtain ⟨ha1, ha2⟩ := mem_Icc.mp haI
        have hba1 : b * A₁ ≤ b * a := Nat.mul_le_mul_left b ha1
        have hba2 : b * a ≤ b * A₂ := Nat.mul_le_mul_left b ha2
        have hzmod : (a : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] :=
          (Int.natCast_modEq_iff).mpr hamod
        rcases Int.modEq_iff_dvd.mp hzmod.symm with ⟨k, hk⟩
        have hmod_z : ((N - b * a : ℕ) : ℤ) ≡ z₁ [ZMOD (M_mod : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨k, ?_⟩
          have hcast : ((N - b * a : ℕ) : ℤ) = (N : ℤ) - (b : ℤ) * (a : ℤ) := by
            zify [show b * a ≤ N by omega]; ring
          rw [hcast]
          have ha_eq : (a : ℤ) = (r : ℤ) + (m : ℤ) * k := by linarith only [hk]
          rw [ha_eq]
          dsimp only [z₁, M_mod]
          push_cast
          ring
        have hmod_c₁ : ((N - b * a : ℕ) : ℤ) ≡ (c₁ : ℤ) [ZMOD (M_mod : ℤ)] := by
          rw [hc₁_z]
          exact hmod_z.trans (Int.mod_modEq z₁ (M_mod : ℤ)).symm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_le_sub_left hba2 N,
          Nat.sub_le_sub_left hba1 N⟩, haR, (Int.natCast_modEq_iff).mp hmod_c₁⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : b * a₁ < N := lt_of_le_of_lt
          (Nat.mul_le_mul_left b (mem_Icc.mp (mem_filter.mp ha₁).1).2) hbN
        have h2 : b * a₂ < N := lt_of_le_of_lt
          (Nat.mul_le_mul_left b (mem_Icc.mp (mem_filter.mp ha₂).1).2) hbN
        have hmul_eq : b * a₁ = b * a₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hb hmul_eq
      · intro h hh
        obtain ⟨hhI, hhR, hhmod⟩ := mem_filter.mp hh
        obtain ⟨hh1, hh2⟩ := mem_Icc.mp hhI
        have hhmod_z : (h : ℤ) ≡ z₁ [ZMOD (M_mod : ℤ)] := by
          have h1 : (h : ℤ) ≡ (c₁ : ℤ) [ZMOD (M_mod : ℤ)] :=
            (Int.natCast_modEq_iff).mpr hhmod
          rw [hc₁_z] at h1
          exact h1.trans (Int.mod_modEq z₁ (M_mod : ℤ))
        rcases Int.modEq_iff_dvd.mp hhmod_z with ⟨k, hk⟩
        set az : ℤ := (r : ℤ) + (m : ℤ) * k
        have h_eq_z : (h : ℤ) = (N : ℤ) - (b : ℤ) * az := by
          have hm_cast : (M_mod : ℤ) = (b : ℤ) * (m : ℤ) := by simp [M_mod]
          rw [hm_cast] at hk
          dsimp only [z₁, az] at hk ⊢
          linarith only [hk]
        have hbz_pos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
        have hbA₁_le : b * A₁ ≤ N := (Nat.mul_le_mul_left b hleA).trans hbN.le
        have hlo_z : ((N - b * A₂ : ℕ) : ℤ) ≤ (N : ℤ) - (b : ℤ) * az := by
          rw [← h_eq_z]; exact_mod_cast hh1
        have hhi_z : (N : ℤ) - (b : ℤ) * az ≤ ((N - b * A₁ : ℕ) : ℤ) := by
          rw [← h_eq_z]; exact_mod_cast hh2
        have hcast1 : ((N - b * A₂ : ℕ) : ℤ) = (N : ℤ) - (b : ℤ) * (A₂ : ℤ) := by
          zify [hbN.le]; ring
        have hcast2 : ((N - b * A₁ : ℕ) : ℤ) = (N : ℤ) - (b : ℤ) * (A₁ : ℤ) := by
          zify [hbA₁_le]; ring
        rw [hcast1] at hlo_z
        rw [hcast2] at hhi_z
        have haz_ge : (A₁ : ℤ) ≤ az := by
          have : (b : ℤ) * (A₁ : ℤ) ≤ (b : ℤ) * az := by linarith only [hhi_z]
          exact le_of_mul_le_mul_left this hbz_pos
        have haz_le : az ≤ (A₂ : ℤ) := by
          have : (b : ℤ) * az ≤ (b : ℤ) * (A₂ : ℤ) := by linarith only [hlo_z]
          exact le_of_mul_le_mul_left this hbz_pos
        have haz_nn : 0 ≤ az := (Nat.cast_nonneg A₁).trans haz_ge
        set a : ℕ := az.toNat
        have ha_cast : (a : ℤ) = az := Int.toNat_of_nonneg haz_nn
        have ha1 : A₁ ≤ a := by exact_mod_cast (ha_cast ▸ haz_ge)
        have ha2 : a ≤ A₂ := by exact_mod_cast (ha_cast ▸ haz_le)
        have hamod_z : (a : ℤ) ≡ (r : ℤ) [ZMOD (m : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-k, by rw [ha_cast]; dsimp [az]; ring⟩
        have hba_eq : N - b * a = h := by
          have hba_le : b * a ≤ N := (Nat.mul_le_mul_left b ha2).trans hbN.le
          have h_z : ((N - b * a : ℕ) : ℤ) = (h : ℤ) := by
            zify [hba_le]
            rw [ha_cast, h_eq_z]
          exact_mod_cast h_z
        refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, ha2⟩, ?_,
          (Int.natCast_modEq_iff).mp hamod_z⟩, hba_eq⟩
        rwa [hba_eq]
    rw [hbij_eq]
    have hH₁ : 1 ≤ N - b * A₂ := by omega
    have hb_int := abs_sum_moebius_interval_progression_le hε hprog hM_mod hR hH₁ c₁
    have hdiv_le : ((N - b * A₁) / Nat.gcd c₁ M_mod : ℕ) ≤ N - b * A₁ := Nat.div_le_self _ _
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    have hrpow_le :
        ((((N - b * A₁) / Nat.gcd c₁ M_mod : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) ≤
          (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
      Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hdiv_le 1) hexp_nn
    calc
      |∑ h ∈ (Icc (N - b * A₂) (N - b * A₁)).filter
            (fun h => Nat.Coprime h R ∧ h ≡ c₁ [MOD M_mod]),
          (ArithmeticFunction.moebius h : ℝ)|
        ≤ 2 * C₀ * ((M_mod * R : ℕ) : ℝ) ^ ε *
            ((((N - b * A₁) / Nat.gcd c₁ M_mod : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
          hb_int
      _ ≤ 2 * C₀ * ((b * m * R : ℕ) : ℝ) ^ ε *
            (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  · rw [Icc_eq_empty hleA, filter_empty, sum_empty, abs_zero]
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    positivity

/-- **Concrete power-saving cancellation below the physical progression count `N / (b * m)`** across
all moderate affine slopes `b * m ≤ (N + 1)^(1 / 8)` and coprimality masks `R ≤ (N + 1)^C₀`. -/
theorem exists_power_saving_reflected_affine_moebius_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m R N : ℕ}, 1 ≤ b → 1 ≤ m → 1 ≤ R →
      ((b * m : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ (1 / 8 : ℝ) →
      (R : ℝ) ≤ ((N : ℝ) + 1) ^ C₀ →
      ∀ (r A₁ A₂ : ℕ), b * A₂ < N →
        |∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (N - b * a) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (N - b * a) : ℝ)| ≤
          C * (((N : ℝ) + 1) / ((b * m : ℕ) : ℝ)) * ((N : ℝ) + 1) ^ (-1 / 160000 : ℝ) := by
  let ε : ℝ := 12 / (160000 * (C₀ + 3))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, hrefl⟩ := exists_abs_sum_reflected_affine_moebius_le hε
  refine ⟨C, hC, fun {b m R N} hb hm hR hbm hRN r A₁ A₂ hbN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hNpos : 0 < (N : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hN1
  have hbm_pos : (0 : ℝ) < (b * m : ℕ) := by exact_mod_cast Nat.mul_pos hb hm
  have hbm_pow : ((b * m : ℕ) : ℝ) ^ (1 + ε) ≤ ((N : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) := by
    calc
      ((b * m : ℕ) : ℝ) ^ (1 + ε) ≤ (((N : ℝ) + 1) ^ (1 / 8 : ℝ)) ^ (1 + ε) :=
        Real.rpow_le_rpow hbm_pos.le hbm (by positivity)
      _ = ((N : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) :=
        (Real.rpow_mul hNpos.le _ _).symm
  have hR_pow : (R : ℝ) ^ ε ≤ ((N : ℝ) + 1) ^ (C₀ * ε) := by
    calc
      (R : ℝ) ^ ε ≤ (((N : ℝ) + 1) ^ C₀) ^ ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg R) hRN hε.le
      _ = ((N : ℝ) + 1) ^ (C₀ * ε) :=
        (Real.rpow_mul hNpos.le _ _).symm
  have hsub_le : (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) ≤
      ((N : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
    have hexp_nn : 0 ≤ stage2MoebiusExponent + ε := by
      unfold stage2MoebiusExponent; linarith only [hε]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le N (b * A₁)) 1) hexp_nn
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
  have hmul_bm :
      ((b * m : ℕ) : ℝ) *
        |∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (N - b * a) R ∧ a ≡ r [MOD m]),
            (ArithmeticFunction.moebius (N - b * a) : ℝ)| ≤
        C * ((N : ℝ) + 1) ^ (1 - 1 / 160000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (hrefl hb hm hR r N A₁ A₂ hbN) hbm_pos.le
    have hsplit_bmR : ((b * m * R : ℕ) : ℝ) ^ ε =
        ((b * m : ℕ) : ℝ) ^ ε * (R : ℝ) ^ ε := by
      rw [Nat.cast_mul (b * m) R]
      exact Real.mul_rpow hbm_pos.le (Nat.cast_nonneg R)
    have hbm1 : ((b * m : ℕ) : ℝ) * ((b * m : ℕ) : ℝ) ^ ε =
        ((b * m : ℕ) : ℝ) ^ (1 + ε) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((b * m : ℕ) : ℝ)]
      exact (Real.rpow_add hbm_pos 1 ε).symm
    calc
      ((b * m : ℕ) : ℝ) *
          |∑ a ∈ (Icc A₁ A₂).filter (fun a => Nat.Coprime (N - b * a) R ∧ a ≡ r [MOD m]),
              (ArithmeticFunction.moebius (N - b * a) : ℝ)|
        ≤ ((b * m : ℕ) : ℝ) *
            (C * ((b * m * R : ℕ) : ℝ) ^ ε *
              (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε)) := h1
      _ = C * (((b * m : ℕ) : ℝ) * ((b * m : ℕ) : ℝ) ^ ε) * (R : ℝ) ^ ε *
            (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
            rw [hsplit_bmR]; ring
      _ = C * ((b * m : ℕ) : ℝ) ^ (1 + ε) * (R : ℝ) ^ ε *
            (((N - b * A₁ : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by rw [hbm1]
      _ ≤ C * ((N : ℝ) + 1) ^ ((1 / 8 : ℝ) * (1 + ε)) * ((N : ℝ) + 1) ^ (C₀ * ε) *
            ((N : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
            gcongr
      _ = C * ((N : ℝ) + 1) ^
            ((1 / 8 : ℝ) * (1 + ε) + C₀ * ε + (stage2MoebiusExponent + ε)) := by
            rw [mul_assoc C, mul_assoc C, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            ring
      _ ≤ C * ((N : ℝ) + 1) ^ (1 - 1 / 160000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le) hC.le
  rw [show C * (((N : ℝ) + 1) / ((b * m : ℕ) : ℝ)) * ((N : ℝ) + 1) ^ (-1 / 160000 : ℝ) =
      (C * (((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (-1 / 160000 : ℝ))) / ((b * m : ℕ) : ℝ) by ring,
    le_div_iff₀ hbm_pos, mul_comm _ ((b * m : ℕ) : ℝ)]
  have hrpow_split : ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (-1 / 160000 : ℝ) =
      ((N : ℝ) + 1) ^ (1 - 1 / 160000 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ((N : ℝ) + 1)]
    rw [← Real.rpow_add hNpos, show (1 : ℝ) + (-1 / 160000) = 1 - 1 / 160000 by ring]
  rwa [hrpow_split]

end

end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.quartic_rough_cofactor_trichotomy
#print axioms GaloisForLFunctions.Goldbach.Parity.quartic_rough_squarefree_cofactor_trichotomy
#print axioms GaloisForLFunctions.Goldbach.Parity.quartic_rough_cofactor_unit_or_prime_of_lt
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_primitive_affine_bertrand_triprime
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_abs_sum_moebius_arbitrary_progression_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_abs_sum_forward_affine_moebius_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_abs_sum_reflected_affine_moebius_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_power_saving_reflected_affine_moebius_le