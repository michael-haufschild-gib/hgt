import GaloisForLFunctions.PrimeExponentialSums.MajorArcs

/-!
# CRT Principal-Slice `1 / Q₀` Dilution, Bezout Teleportation, Torsion-Centered Congruence Wavepackets, and Nyquist-Compressed De-Aliasing

Following the auxiliary enlarged-circle target-cancellation and coprime CRT de-aliasing identities
on `ℤ/(Q₀ M)ℤ`, truncating the target-circle coordinate `x ∈ range M` in CRT coordinates encounters
two exact obstructions whose resolution yields both the universal torsion-centered congruence
wavepacket decomposition and the Nyquist-compressed auxiliary circle `ℤ/(Q₀ R')ℤ`:

1. **Exact `1 / Q₀` CRT principal-slice dilution and Bezout Archimedean teleportation
   (`crt_zero_slice_eq_div_modTargetCollision`,
   `crt_principal_pair_slice_eq_div_modTargetCollision`,
   `crt_principal_pair_prime_dilution_eq`,
   `crt_archimedean_offset_bezout_teleportation`,
   `crt_neg_one_offset_at_one_mod`):**
   - The `x = 0` CRT slice on `ℤ/(Q₀ M)ℤ` evaluates to `(1 / M) C_M^{≡ M}(Q₀, u)`, and for `M = 2 m`
     with odd-supported `u` (`∀ j, u (2 * j) = 0`), the principal pair `x ∈ {0, m}` evaluates to
     `(1 / m) C_{2 m}^{≡ 2 m}(Q₀, u)`.
   - For any odd prime `q ≥ 3` with `¬ (q ∣ 2 * m)` and any odd-supported weight equidistributed on
     reduced residues modulo `q` (total mass `Σ_u`), the `{0, m}` CRT slice equals
     `(1 / q) (1 - 1 / (q - 1)²) (Σ_u² / m)` — diluted by `1 / q`.
   - In CRT coordinates `r ≡ Q₀ x + M y (mod Q₀ M)`, an Archimedean major-arc offset `δ ∈ ℤ` around
     `M b` is teleported to `x ≡ Q₀⁻¹ δ (mod M)` while shifting `y ≡ b + M⁻¹ δ (mod Q₀)` (at
     `δ = -1` when `M % Q₀ = 1`, `x = (M - 1) / Q₀`).

2. **Universal torsion-centered Archimedean major-arc partition and congruence-wavepacket collapse
   (`torsion_archimedean_majorArc_goldbach_eq`,
   `torsion_congruence_wavepacket_goldbach_eq`):**
   For **every** `Q₀ ≥ 2` and `m ≥ 1` (requiring **no** coprimality `gcd(Q₀, 2 m) = 1`), partitioning
   `ℤ/(2 m Q₀)ℤ` into `(b, δ) ∈ range Q₀ ×ˢ Ico (-m) m` around `2 m b` eliminates Bezout
   teleportation and collapses the `b`-sum at every individual `δ` into congruent residue-class
   wavepackets `(a₁ + a₂) % Q₀ = (2 * m) % Q₀`.

3. **Nyquist-compressed auxiliary circle `ℤ/(Q₀ R')ℤ` and exact periodic sieve recovery
   (`nyquist_compressed_enlarged_circle_goldbach_eq`,
   `nyquist_subgrid_eq_div_modTargetCollision`,
   `periodic_zero_at_zero_fourier_vanishes_off_subgrid`,
   `nyquist_subgrid_exact_recovery_of_periodic`):**
   Replacing `Q₀ M` by `Q₀ R'` for any `Q₀, R' ≥ 1` with `M - 1 ≤ Q₀ R'` (`Q₀ R' ≍ M`, with **no**
   coprimality condition on `gcd(Q₀, M)`) recovers `G_u(M)` identically, evaluates the `Q₀`-point
   `R'`-subgrid `{R' b : b < Q₀}` to `(1 / R') C_M^{≡ M}(Q₀, u)` without `1 / Q₀` dilution, and has
   identically zero off-subgrid Fourier modes for every `Q₀`-periodic sieve profile vanishing at
   `0 mod Q₀`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Complex
open GaloisForLFunctions.LogarithmicChowla
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-! ## §1. Nyquist-Compressed Auxiliary Circle `ℤ/(Q₀ R')ℤ` and `R'`-Subgrid Congruence Law -/

/-- Modulo-`Q₀` target-congruent pair weight on `Ico 1 M`:
`C_M^{≡ M}(Q₀, u) = ∑_{1 ≤ n₁, n₂ < M, (n₁ + n₂) % Q₀ = M % Q₀} u(n₁) u(n₂)`. -/
def modTargetCollision (M Q₀ : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ n₁ ∈ Ico 1 M,
    ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀), u n₁ * u n₂

private lemma int_dvd_sub_iff_mod_eq {Q₀ : ℕ} (hQ₀ : 0 < Q₀) (A M : ℕ) :
    ((Q₀ : ℤ) ∣ ((A : ℤ) - (M : ℤ))) ↔ A % Q₀ = M % Q₀ := by
  have hA : A = Q₀ * (A / Q₀) + A % Q₀ := (Nat.div_add_mod A Q₀).symm
  have hM : M = Q₀ * (M / Q₀) + M % Q₀ := (Nat.div_add_mod M Q₀).symm
  have hAz : (A : ℤ) = (Q₀ : ℤ) * ((A / Q₀ : ℕ) : ℤ) + ((A % Q₀ : ℕ) : ℤ) := by
    exact_mod_cast hA
  have hMz : (M : ℤ) = (Q₀ : ℤ) * ((M / Q₀ : ℕ) : ℤ) + ((M % Q₀ : ℕ) : ℤ) := by
    exact_mod_cast hM
  have hAr_lt : A % Q₀ < Q₀ := Nat.mod_lt A hQ₀
  have hMr_lt : M % Q₀ < Q₀ := Nat.mod_lt M hQ₀
  constructor
  · rintro ⟨k, hk⟩
    have hrem_dvd :
        ((A % Q₀ : ℕ) : ℤ) - ((M % Q₀ : ℕ) : ℤ) =
          (Q₀ : ℤ) * (k - (((A / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ))) := by
      linarith
    set t : ℤ := k - (((A / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ))
    have ht0 : t = 0 := by
      have hlo : -((Q₀ : ℤ)) < (Q₀ : ℤ) * t := by
        rw [← hrem_dvd]; omega
      have hhi : (Q₀ : ℤ) * t < (Q₀ : ℤ) := by
        rw [← hrem_dvd]; omega
      have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ₀
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : t ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ t := by omega
        nlinarith
    rw [ht0, mul_zero] at hrem_dvd
    omega
  · intro heq
    refine ⟨((A / Q₀ : ℕ) : ℤ) - ((M / Q₀ : ℕ) : ℤ), ?_⟩
    rw [hAz, hMz, heq]
    ring

private lemma sum_ex_diff_mod_eq {Q₀ : ℕ} (hQ₀ : 0 < Q₀) (A M : ℕ) :
    ∑ b ∈ range Q₀, ex ((((A : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
      if A % Q₀ = M % Q₀ then (Q₀ : ℂ) else 0 := by
  have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ₀
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ₀.ne'
  let d : ℤ := (A : ℤ) - (M : ℤ)
  let r : ℤ := d % (Q₀ : ℤ)
  let q : ℤ := d / (Q₀ : ℤ)
  have hr_lo : 0 ≤ r := Int.emod_nonneg d hQz.ne'
  have hr_hi : r < (Q₀ : ℤ) := Int.emod_lt_of_pos d hQz
  have hd_eq : d = r + (Q₀ : ℤ) * q := (Int.emod_add_mul_ediv d (Q₀ : ℤ)).symm
  have hterm : ∀ b : ℕ,
      ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = ex ((r : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := fun b => by
    have harg : (d : ℝ) * (b : ℝ) / (Q₀ : ℝ) =
        (r : ℝ) * (b : ℝ) / (Q₀ : ℝ) + (((q * (b : ℤ) : ℤ) : ℝ)) := by
      have hdc : (d : ℝ) = (r : ℝ) + (Q₀ : ℝ) * (q : ℝ) := by exact_mod_cast hd_eq
      rw [hdc]
      push_cast
      apply mul_right_cancel₀ hQr
      rw [div_mul_cancel₀ _ hQr, add_mul, div_mul_cancel₀ _ hQr]
      ring
    rw [harg, ex_add_int]
  change ∑ b ∈ range Q₀, ex ((d : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = _
  simp_rw [hterm]
  have hd_abs : |r| < (Q₀ : ℤ) := abs_lt.mpr ⟨by linarith only [hr_lo, hQz], hr_hi⟩
  rw [sum_ex_mul_div hQ₀ hd_abs]
  have hr_iff : (r = 0) ↔ A % Q₀ = M % Q₀ := by
    rw [← Int.dvd_iff_emod_eq_zero]
    exact int_dvd_sub_iff_mod_eq hQ₀ A M
  by_cases hmod : A % Q₀ = M % Q₀
  · rw [if_pos (hr_iff.mpr hmod), if_pos hmod]
  · rw [if_neg (fun h => hmod (hr_iff.mp h)), if_neg hmod]

/-- **Nyquist-compressed auxiliary circle Goldbach identity (`M ≥ 2`, `M - 1 ≤ Q₀ * R'`):**
on `ℤ/(Q₀ R')ℤ`, no coprimality between `Q₀` and `M` is required and `Q₀ R'` need only satisfy the
anti-aliasing bound `M - 1 ≤ Q₀ R'` (`Q₀ R' ≍ M`) to recover `G_u(M)` identically. -/
theorem nyquist_compressed_enlarged_circle_goldbach_eq {Q₀ R' M : ℕ}
    (hM : 2 ≤ M) (hnyq : M - 1 ≤ Q₀ * R') (u : ℕ → ℝ) :
    ((∑ a ∈ Ico 1 M, u a * u (M - a) : ℝ) : ℂ) =
      (1 / (((Q₀ * R' : ℕ) : ℂ))) *
        ∑ r ∈ range (Q₀ * R'),
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
            ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) := by
  have hQR_pos : 0 < Q₀ * R' := by omega
  have hQRc : (((Q₀ * R' : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hQR_pos.ne'
  have hexp : ∀ r ∈ range (Q₀ * R'),
      (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
          ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) := by
    intro r _
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
            ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
            ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
          ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) *
          ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))
        = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            (ex ((n₁ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
              ex ((n₂ : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
              ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) := by
          rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 M,
      ∑ r ∈ range (Q₀ * R'), ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
        (((Q₀ * R' : ℕ) : ℂ)) * ((u n₁ * u (M - n₁) : ℝ) : ℂ) := by
    intro n₁ hn₁
    obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ r ∈ range (Q₀ * R'),
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex ((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
          if n₂ = M - n₁ then (((Q₀ * R' : ℕ) : ℂ)) * ((u n₁ * u n₂ : ℝ) : ℂ) else 0 := by
      intro n₂ hn₂
      obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn₂
      rw [← mul_sum]
      have hd : |(((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ))| < ((Q₀ * R' : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [sum_ex_mul_div hQR_pos hd]
      by_cases heq : n₂ = M - n₁
      · have hz0 : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) = 0 := by omega
        rw [if_pos hz0, if_pos heq, mul_comm]
      · have hzne : (((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ)) ≠ 0 := by omega
        rw [if_neg hzne, if_neg heq, mul_zero]
    rw [sum_congr rfl hrow, sum_ite_eq' (Ico 1 M) (M - n₁),
      if_pos (mem_Ico.mpr ⟨by omega, by omega⟩)]
  rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hQRc, Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

/-- **Dilution-free `Q₀`-point `R'`-subgrid identity on `ℤ/(Q₀ R')ℤ` (`Q₀, R' ≥ 1`):**
summing over `{r < Q₀ R' : R' ∣ r} = {R' b : b < Q₀}` cancels `R'` from both phases and evaluates
to `(1 / R') C_M^{≡ M}(Q₀, u)`. -/
theorem nyquist_subgrid_eq_div_modTargetCollision {Q₀ R' M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (u : ℕ → ℝ) :
    (1 / (((Q₀ * R' : ℕ) : ℂ))) *
        ∑ r ∈ (range (Q₀ * R')).filter (fun r => R' ∣ r),
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
            ex (-((M : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
      (((1 / (R' : ℝ)) * modTargetCollision M Q₀ u : ℝ) : ℂ) := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hQc : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hRr : (R' : ℝ) ≠ 0 := by exact_mod_cast hR0.ne'
  have himg : (range (Q₀ * R')).filter (fun r => R' ∣ r) = (range Q₀).image (fun b => R' * b) := by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr_lt, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [mul_comm Q₀ R'] at hr_lt
      exact (Nat.mul_lt_mul_left hR0).mp hr_lt
    · rintro ⟨b, hb_lt, rfl⟩
      refine ⟨?_, ⟨b, rfl⟩⟩
      rw [mul_comm Q₀ R']
      exact (Nat.mul_lt_mul_left hR0).mpr hb_lt
  rw [himg, sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_left hR0 h)]
  have hexp : ∀ b ∈ range Q₀,
      (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
          ex (-((M : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
    intro b _
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
            ex ((n₂ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
            ex (-((M : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
          ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      have hc : ∀ x : ℝ, x * ((R' : ℝ) * (b : ℝ)) / ((Q₀ : ℝ) * (R' : ℝ)) =
          x * (b : ℝ) / (Q₀ : ℝ) := fun x => by
        rw [show x * ((R' : ℝ) * (b : ℝ)) = (R' : ℝ) * (x * (b : ℝ)) by ring,
          mul_comm (Q₀ : ℝ) (R' : ℝ), mul_div_mul_left _ _ hRr]
      rw [hc (n₁ : ℝ), hc (n₂ : ℝ), hc (M : ℝ)]
      ring
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) *
          ex (-((M : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))
        = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            (ex ((n₁ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
              ex ((n₂ : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) *
              ex (-((M : ℝ) * ((R' * b : ℕ) : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
          rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 M,
      ∑ b ∈ range Q₀, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) *
            ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
        (Q₀ : ℂ) *
          ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % Q₀ = M % Q₀),
            ((u n₁ * u n₂ : ℝ) : ℂ) := by
    intro n₁ _
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ b ∈ range Q₀,
            ((u n₁ * u n₂ : ℝ) : ℂ) *
              ex (((((n₁ + n₂ : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
          (Q₀ : ℂ) *
            (if (n₁ + n₂) % Q₀ = M % Q₀ then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) := by
      intro n₂ _
      rw [← mul_sum, sum_ex_diff_mod_eq hQ0 (n₁ + n₂) M]
      by_cases hm : (n₁ + n₂) % Q₀ = M % Q₀
      · rw [if_pos hm, if_pos hm, mul_comm]
      · rw [if_neg hm, if_neg hm, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hinner, ← mul_sum]
  have hpre : (1 / (((Q₀ * R' : ℕ) : ℂ))) * (Q₀ : ℂ) = 1 / (R' : ℂ) := by
    push_cast
    rw [one_div_mul_one_div, mul_comm (1 / (Q₀ : ℂ)), mul_assoc, one_div_mul_cancel hQc, mul_one]
  rw [← mul_assoc, hpre]
  unfold modTargetCollision
  push_cast
  rfl

/-! ## §2. Exact `1 / Q₀` CRT Principal-Slice Dilution and Bezout Archimedean Teleportation -/

/-- **Exact `x = 0` CRT zero-slice congruence identity on `ℤ/(Q₀ M)ℤ` (`Q₀ ≥ 1`, `M ≥ 1`):**
the `x = 0` slice of the CRT de-aliased Goldbach sum evaluates to `(1 / M) C_M^{≡ M}(Q₀, u)`. -/
theorem crt_zero_slice_eq_div_modTargetCollision {Q₀ M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hM : 1 ≤ M) (u : ℕ → ℝ) :
    (1 / (Q₀ : ℂ)) *
        ∑ y ∈ range Q₀,
          ex (-((M : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
            ((1 / (M : ℂ)) *
              (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ))) ^ 2) =
      (((1 / (M : ℝ)) * modTargetCollision M Q₀ u : ℝ) : ℂ) := by
  have hM0 : 0 < M := by omega
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hsub := nyquist_subgrid_eq_div_modTargetCollision hQ₀ hM u
  have himg : (range (Q₀ * M)).filter (fun r => M ∣ r) = (range Q₀).image (fun y => M * y) := by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr_lt, y, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [mul_comm Q₀ M] at hr_lt
      exact (Nat.mul_lt_mul_left hM0).mp hr_lt
    · rintro ⟨y, hy_lt, rfl⟩
      exact ⟨by rw [mul_comm Q₀ M]; exact (Nat.mul_lt_mul_left hM0).mpr hy_lt, ⟨y, rfl⟩⟩
  rw [himg, sum_image (fun y₁ _ y₂ _ h => Nat.eq_of_mul_eq_mul_left hM0 h)] at hsub
  rw [← hsub]
  have hpre : (1 / (((Q₀ * M : ℕ) : ℂ))) = (1 / (Q₀ : ℂ)) * (1 / (M : ℂ)) := by
    push_cast; rw [one_div_mul_one_div]
  rw [hpre, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hc : ∀ z : ℝ, z * ((M * y : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ)) = z * (y : ℝ) / (Q₀ : ℝ) :=
    fun z => by
      push_cast
      rw [show z * ((M : ℝ) * (y : ℝ)) = (M : ℝ) * (z * (y : ℝ)) by ring,
        mul_comm (Q₀ : ℝ) (M : ℝ), mul_div_mul_left _ _ hMr]
  have hf :
      ∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * ((M * y : ℕ) : ℝ) / (((Q₀ * M : ℕ) : ℝ))) =
        ∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) := by
    refine sum_congr rfl fun n _ => ?_
    rw [hc (n : ℝ)]
  rw [hf, hc (M : ℝ)]
  ring

private lemma ex_half_eq_neg_one : ex (1 / 2 : ℝ) = -1 := by
  rw [ex]
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- **Exact `{0, m}` CRT principal-pair congruence identity (`M = 2 m`, `u` odd-supported):**
for odd-supported `u` (`∀ j, u (2 * j) = 0`), `e(n m / (2 m)) = -1` on `supp u`, so the two-point
CRT principal slice `x ∈ {0, m}` evaluates to `(1 / m) C_{2 m}^{≡ 2 m}(Q₀, u)`. -/
theorem crt_principal_pair_slice_eq_div_modTargetCollision {Q₀ m : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hm : 1 ≤ m) {u : ℕ → ℝ} (hu_even : ∀ j : ℕ, u (2 * j) = 0) :
    (1 / (Q₀ : ℂ)) *
        ∑ y ∈ range Q₀,
          ex (-(((2 * m : ℕ) : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
            ((1 / (((2 * m : ℕ) : ℂ))) *
              ∑ x ∈ ({0, m} : Finset ℕ),
                (∑ n ∈ Ico 1 (2 * m),
                  (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
                    ex ((n : ℝ) * (x : ℝ) / (((2 * m : ℕ) : ℝ)))) ^ 2) =
      (((1 / (m : ℝ)) * modTargetCollision (2 * m) Q₀ u : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hpair : ∀ y ∈ range Q₀,
      ((1 / (((2 * m : ℕ) : ℂ))) *
          ∑ x ∈ ({0, m} : Finset ℕ),
            (∑ n ∈ Ico 1 (2 * m),
              (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
                ex ((n : ℝ) * (x : ℝ) / (((2 * m : ℕ) : ℝ)))) ^ 2) =
        2 * ((1 / (((2 * m : ℕ) : ℂ))) *
          (∑ n ∈ Ico 1 (2 * m), (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ))) ^ 2) := by
    intro y _
    rw [sum_pair (by omega : (0 : ℕ) ≠ m)]
    have hx0 :
        ∑ n ∈ Ico 1 (2 * m),
            (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
              ex ((n : ℝ) * ((0 : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ))) =
          ∑ n ∈ Ico 1 (2 * m), (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) := by
      refine sum_congr rfl fun n _ => ?_
      simp [ex_zero]
    have hxm :
        ∑ n ∈ Ico 1 (2 * m),
            (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
              ex ((n : ℝ) * (m : ℝ) / (((2 * m : ℕ) : ℝ))) =
          -(∑ n ∈ Ico 1 (2 * m), (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun n _ => ?_
      by_cases hodd : n % 2 = 1
      · let k : ℕ := n / 2
        have hnk : n = 2 * k + 1 := by dsimp only [k]; omega
        have harg : (n : ℝ) * (m : ℝ) / (((2 * m : ℕ) : ℝ)) =
            (1 / 2 : ℝ) + ((k : ℤ) : ℝ) := by
          have hnc : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hnk
          rw [hnc]
          push_cast
          apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hmr)
          rw [div_mul_cancel₀ _ (mul_ne_zero (two_ne_zero' ℝ) hmr)]
          ring
        rw [harg, ex_add_int, ex_half_eq_neg_one]
        ring
      · have hev : n = 2 * (n / 2) := by omega
        have hu0 : u n = 0 := by rw [hev, hu_even]
        simp [hu0]
    rw [hx0, hxm, neg_sq]
    ring
  have houter : ∀ y ∈ range Q₀,
      ex (-(((2 * m : ℕ) : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
          ((1 / (((2 * m : ℕ) : ℂ))) *
            ∑ x ∈ ({0, m} : Finset ℕ),
              (∑ n ∈ Ico 1 (2 * m),
                (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ)) *
                  ex ((n : ℝ) * (x : ℝ) / (((2 * m : ℕ) : ℝ)))) ^ 2) =
        2 * (ex (-(((2 * m : ℕ) : ℝ) * (y : ℝ) / (Q₀ : ℝ))) *
          ((1 / (((2 * m : ℕ) : ℂ))) *
            (∑ n ∈ Ico 1 (2 * m), (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (Q₀ : ℝ))) ^ 2)) := by
    intro y hy
    rw [hpair y hy]
    ring
  rw [sum_congr rfl houter, ← mul_sum, ← mul_assoc, mul_comm (1 / (Q₀ : ℂ)) (2 : ℂ), mul_assoc,
    crt_zero_slice_eq_div_modTargetCollision hQ₀ (by omega : 1 ≤ 2 * m) u]
  push_cast
  have h2_cancel : (2 : ℂ) * ((1 / (2 * (m : ℂ))) * (modTargetCollision (2 * m) Q₀ u : ℂ)) =
      (1 / (m : ℂ)) * (modTargetCollision (2 * m) Q₀ u : ℂ) := by
    rw [← mul_assoc]
    congr 1
    rw [one_div_mul_one_div, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  exact h2_cancel

/-- **Exact `1 / q` Hardy–Littlewood singular-series dilution of the `{0, m}` CRT principal slice:**
for every prime `q ≥ 3` not dividing `2 m` and every odd-supported weight `u` on `Ico 1 (2 * m)`
vanishing on `q ∣ n` and equidistributed across `1 ≤ a < q` (`∑_{n % q = a} u(n) = Σ_u / (q - 1)`),
the `{0, m}` CRT principal slice evaluates to `(1 / q) (1 - 1 / (q - 1)²) (Σ_u² / m)`. -/
theorem crt_principal_pair_prime_dilution_eq {q m : ℕ}
    (_hq : q.Prime) (hq3 : 3 ≤ q) (hm : 1 ≤ m) (hndvd : ¬ (q ∣ 2 * m))
    {u : ℕ → ℝ} (hu_even : ∀ j : ℕ, u (2 * j) = 0)
    (hzero : ∑ n ∈ (Ico 1 (2 * m)).filter (fun n => n % q = 0), u n = 0)
    (hequi : ∀ a ∈ Ico 1 q,
      ∑ n ∈ (Ico 1 (2 * m)).filter (fun n => n % q = a), u n =
        (∑ n ∈ Ico 1 (2 * m), u n) / ((q : ℝ) - 1)) :
    (1 / (q : ℂ)) *
        ∑ y ∈ range q,
          ex (-(((2 * m : ℕ) : ℝ) * (y : ℝ) / (q : ℝ))) *
            ((1 / (((2 * m : ℕ) : ℂ))) *
              ∑ x ∈ ({0, m} : Finset ℕ),
                (∑ n ∈ Ico 1 (2 * m),
                  (u n : ℂ) * ex ((n : ℝ) * (y : ℝ) / (q : ℝ)) *
                    ex ((n : ℝ) * (x : ℝ) / (((2 * m : ℕ) : ℝ)))) ^ 2) =
      ((((1 / (q : ℝ)) * (1 - 1 / ((q : ℝ) - 1) ^ 2) *
          ((∑ n ∈ Ico 1 (2 * m), u n) ^ 2 / (m : ℝ)) : ℝ)) : ℂ) := by
  rw [crt_principal_pair_slice_eq_div_modTargetCollision (by omega : 1 ≤ q) hm hu_even]
  congr 1
  let Σu : ℝ := ∑ n ∈ Ico 1 (2 * m), u n
  let U : ℕ → ℝ := fun a => ∑ n ∈ (Ico 1 (2 * m)).filter (fun n => n % q = a), u n
  let r₀ : ℕ := (2 * m) % q
  have hr₀_pos : 0 < r₀ := by
    by_contra h0
    have hz : r₀ = 0 := by omega
    exact hndvd (Nat.dvd_of_mod_eq_zero hz)
  have hr₀_lt : r₀ < q := Nat.mod_lt (2 * m) (by omega)
  have hr₀_mem : r₀ ∈ Ico 1 q := mem_Ico.mpr ⟨hr₀_pos, hr₀_lt⟩
  -- Partition `modTargetCollision (2 * m) q u` by `a₁ = n₁ % q ∈ range q`.
  have hcoll_eq :
      modTargetCollision (2 * m) q u =
        ∑ a₁ ∈ range q, U a₁ * U ((r₀ + q - a₁) % q) := by
    unfold modTargetCollision
    have hpart1 :
        ∑ n₁ ∈ Ico 1 (2 * m),
            ∑ n₂ ∈ (Ico 1 (2 * m)).filter (fun n₂ => (n₁ + n₂) % q = r₀), u n₁ * u n₂ =
          ∑ a₁ ∈ range q,
            ∑ n₁ ∈ (Ico 1 (2 * m)).filter (fun n₁ => n₁ % q = a₁),
              ∑ n₂ ∈ (Ico 1 (2 * m)).filter (fun n₂ => (n₁ + n₂) % q = r₀), u n₁ * u n₂ := by
      rw [← sum_biUnion]
      · congr 1
        ext n₁
        simp only [mem_biUnion, mem_range, mem_filter]
        exact ⟨fun h => ⟨n₁ % q, Nat.mod_lt n₁ (by omega), h, rfl⟩,
          fun ⟨_, _, h, _⟩ => h⟩
      · intro a₁ _ a₂ _ hne
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    change ∑ n₁ ∈ Ico 1 (2 * m),
        ∑ n₂ ∈ (Ico 1 (2 * m)).filter (fun n₂ => (n₁ + n₂) % q = r₀), u n₁ * u n₂ = _
    rw [hpart1]
    refine sum_congr rfl fun a₁ ha₁ => ?_
    have ha₁_lt : a₁ < q := mem_range.mp ha₁
    have hpartner_iff : ∀ n₁ n₂ : ℕ, n₁ % q = a₁ →
        ((n₁ + n₂) % q = r₀ ↔ n₂ % q = (r₀ + q - a₁) % q) := by
      intro n₁ n₂ hm₁
      rw [Nat.add_mod, hm₁]
      constructor
      · intro hsum
        have h1 : (a₁ + n₂ % q) % q = r₀ := hsum
        have h2 : n₂ % q < q := Nat.mod_lt n₂ (by omega)
        by_cases hle : a₁ ≤ r₀
        · have hsub_lt : r₀ - a₁ < q := by omega
          have hrhs : (r₀ + q - a₁) % q = r₀ - a₁ := by
            calc
              (r₀ + q - a₁) % q = ((r₀ - a₁) + q) % q := by congr 1; omega
              _ = r₀ - a₁ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
          rw [hrhs]
          have hsum_bound : a₁ + n₂ % q < 2 * q := by omega
          by_cases hwrap : a₁ + n₂ % q < q
          · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
          · have hmod2 : (a₁ + n₂ % q) % q = a₁ + n₂ % q - q := by
              calc
                (a₁ + n₂ % q) % q = ((a₁ + n₂ % q - q) + q) % q := by congr 1; omega
                _ = a₁ + n₂ % q - q := by
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod2] at h1; omega
        · have hrhs : (r₀ + q - a₁) % q = r₀ + q - a₁ :=
            Nat.mod_eq_of_lt (by omega)
          rw [hrhs]
          by_cases hwrap : a₁ + n₂ % q < q
          · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
          · have hmod2 : (a₁ + n₂ % q) % q = a₁ + n₂ % q - q := by
              calc
                (a₁ + n₂ % q) % q = ((a₁ + n₂ % q - q) + q) % q := by congr 1; omega
                _ = a₁ + n₂ % q - q := by
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod2] at h1; omega
      · intro hm₂
        rw [hm₂]
        by_cases hle : a₁ ≤ r₀
        · have hrhs : (r₀ + q - a₁) % q = r₀ - a₁ := by
            calc
              (r₀ + q - a₁) % q = ((r₀ - a₁) + q) % q := by congr 1; omega
              _ = r₀ - a₁ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrhs, show a₁ + (r₀ - a₁) = r₀ by omega, Nat.mod_eq_of_lt hr₀_lt]
        · have hrhs : (r₀ + q - a₁) % q = r₀ + q - a₁ := Nat.mod_eq_of_lt (by omega)
          rw [hrhs, show a₁ + (r₀ + q - a₁) = r₀ + q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]
    have hrow : ∀ n₁ ∈ (Ico 1 (2 * m)).filter (fun n₁ => n₁ % q = a₁),
        ∑ n₂ ∈ (Ico 1 (2 * m)).filter (fun n₂ => (n₁ + n₂) % q = r₀), u n₁ * u n₂ =
          u n₁ * U ((r₀ + q - a₁) % q) := by
      intro n₁ hn₁
      have hm₁ := (mem_filter.mp hn₁).2
      have hf_eq :
          (Ico 1 (2 * m)).filter (fun n₂ => (n₁ + n₂) % q = r₀) =
            (Ico 1 (2 * m)).filter (fun n₂ => n₂ % q = (r₀ + q - a₁) % q) :=
        filter_congr fun n₂ _ => hpartner_iff n₁ n₂ hm₁
      rw [hf_eq, ← mul_sum]
    rw [sum_congr rfl hrow, ← sum_mul]
  rw [hcoll_eq]
  have hrange_split : range q = insert 0 (Ico 1 q) := by
    ext a
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [hrange_split, sum_insert (by simp)]
  have hU0 : U 0 = 0 := hzero
  rw [hU0, zero_mul, zero_add, ← add_sum_erase _ _ hr₀_mem]
  have hpartner_r0 : (r₀ + q - r₀) % q = 0 := by
    rw [show r₀ + q - r₀ = q by omega, Nat.mod_self]
  rw [hpartner_r0, hU0, mul_zero, zero_add]
  have herase_term : ∀ a₁ ∈ (Ico 1 q).erase r₀,
      U a₁ * U ((r₀ + q - a₁) % q) = (Σu / ((q : ℝ) - 1)) ^ 2 := by
    intro a₁ ha₁
    have hne_r0 : a₁ ≠ r₀ := ne_of_mem_erase ha₁
    have ha₁_mem : a₁ ∈ Ico 1 q := mem_of_mem_erase ha₁
    obtain ⟨ha₁_lo, ha₁_hi⟩ := mem_Ico.mp ha₁_mem
    have hp_mem : (r₀ + q - a₁) % q ∈ Ico 1 q := by
      rw [mem_Ico]
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_cases hle : a₁ ≤ r₀
      · have hlt : a₁ < r₀ := by omega
        have hrhs : (r₀ + q - a₁) % q = r₀ - a₁ := by
          calc
            (r₀ + q - a₁) % q = ((r₀ - a₁) + q) % q := by congr 1; omega
            _ = r₀ - a₁ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hrhs]; omega
      · have hrhs : (r₀ + q - a₁) % q = r₀ + q - a₁ := Nat.mod_eq_of_lt (by omega)
        rw [hrhs]; omega
    rw [hequi a₁ ha₁_mem, hequi _ hp_mem, sq]
  rw [sum_congr rfl herase_term, sum_const, card_erase_of_mem hr₀_mem, Nat.card_Ico,
    nsmul_eq_mul]
  have hcard_eq : (((q - 1 - 1 : ℕ) : ℝ)) = (q : ℝ) - 2 := by
    have hq2 : 2 ≤ q := by omega
    rw [show q - 1 - 1 = q - 2 by omega, Nat.cast_sub hq2]
    norm_num
  rw [hcard_eq]
  have hqr_ne : (q : ℝ) ≠ 0 := by positivity
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  have hrat :
      ((q : ℝ) - 2) * (Σu / ((q : ℝ) - 1)) ^ 2 =
        (1 / (q : ℝ)) * (1 - 1 / ((q : ℝ) - 1) ^ 2) * Σu ^ 2 := by
    apply mul_right_cancel₀ (mul_ne_zero hqr_ne (pow_ne_zero 2 hqm1_ne))
    have h1 : ((q : ℝ) - 2) * (Σu / ((q : ℝ) - 1)) ^ 2 * ((q : ℝ) * ((q : ℝ) - 1) ^ 2) =
        ((q : ℝ) - 2) * (q : ℝ) * Σu ^ 2 := by
      rw [div_pow]
      calc
        ((q : ℝ) - 2) * (Σu ^ 2 / ((q : ℝ) - 1) ^ 2) * ((q : ℝ) * ((q : ℝ) - 1) ^ 2)
          = ((q : ℝ) - 2) * (q : ℝ) * ((Σu ^ 2 / ((q : ℝ) - 1) ^ 2) * ((q : ℝ) - 1) ^ 2) := by
              ring
        _ = ((q : ℝ) - 2) * (q : ℝ) * Σu ^ 2 := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hqm1_ne)]
    have h2 :
        (1 / (q : ℝ)) * (1 - 1 / ((q : ℝ) - 1) ^ 2) * Σu ^ 2 * ((q : ℝ) * ((q : ℝ) - 1) ^ 2) =
          (((q : ℝ) - 1) ^ 2 - 1) * Σu ^ 2 := by
      calc
        (1 / (q : ℝ)) * (1 - 1 / ((q : ℝ) - 1) ^ 2) * Σu ^ 2 * ((q : ℝ) * ((q : ℝ) - 1) ^ 2)
          = ((1 / (q : ℝ)) * (q : ℝ)) *
              ((1 - 1 / ((q : ℝ) - 1) ^ 2) * ((q : ℝ) - 1) ^ 2) * Σu ^ 2 := by ring
        _ = 1 * (((q : ℝ) - 1) ^ 2 - 1) * Σu ^ 2 := by
              rw [one_div_mul_cancel hqr_ne, sub_mul, one_mul,
                one_div_mul_cancel (pow_ne_zero 2 hqm1_ne)]
        _ = (((q : ℝ) - 1) ^ 2 - 1) * Σu ^ 2 := by ring
    rw [h1, h2]
    ring
  dsimp only [Σu] at hrat ⊢
  rw [hrat]
  ring

/-- **Bezout Archimedean teleportation and torsion-shift law in CRT coordinates (`Q₀.Coprime M`):**
in `ℤ/(Q₀ M)ℤ`, `Q₀ x + M y ≡ M b + δ (mod Q₀ M)` holds iff `x ≡ Q₀⁻¹ δ (mod M)` and
`y ≡ b + M⁻¹ δ (mod Q₀)`. -/
theorem crt_archimedean_offset_bezout_teleportation {Q₀ M : ℕ}
    [NeZero Q₀] [NeZero M] [NeZero (Q₀ * M)] (hcop : Q₀.Coprime M)
    (x y b : ℕ) (δ : ℤ) :
    (((Q₀ * x + M * y : ℕ) : ZMod (Q₀ * M)) =
        ((M * b : ℕ) : ZMod (Q₀ * M)) + (δ : ZMod (Q₀ * M))) ↔
      ((x : ZMod M) =
          (((ZMod.unitOfCoprime Q₀ hcop)⁻¹ : (ZMod M)ˣ) : ZMod M) * (δ : ZMod M) ∧
        (y : ZMod Q₀) =
          (b : ZMod Q₀) +
            (((ZMod.unitOfCoprime M hcop.symm)⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (δ : ZMod Q₀)) := by
  let uQ : (ZMod M)ˣ := ZMod.unitOfCoprime Q₀ hcop
  let uM : (ZMod Q₀)ˣ := ZMod.unitOfCoprime M hcop.symm
  have huQ : (uQ : ZMod M) = (Q₀ : ZMod M) := ZMod.coe_unitOfCoprime Q₀ hcop
  have huM : (uM : ZMod Q₀) = (M : ZMod Q₀) := ZMod.coe_unitOfCoprime M hcop.symm
  let πM : ZMod (Q₀ * M) →+* ZMod M := ZMod.castHom (dvd_mul_left M Q₀) (ZMod M)
  let πQ : ZMod (Q₀ * M) →+* ZMod Q₀ := ZMod.castHom (dvd_mul_right Q₀ M) (ZMod Q₀)
  have hπM_lhs : πM ((Q₀ * x + M * y : ℕ) : ZMod (Q₀ * M)) = (Q₀ : ZMod M) * (x : ZMod M) := by
    rw [map_natCast]
    push_cast
    rw [ZMod.natCast_self M, zero_mul, add_zero]
  have hπM_rhs : πM (((M * b : ℕ) : ZMod (Q₀ * M)) + (δ : ZMod (Q₀ * M))) = (δ : ZMod M) := by
    rw [map_add, map_natCast, map_intCast]
    push_cast
    rw [ZMod.natCast_self M, zero_mul, zero_add]
  have hπQ_lhs : πQ ((Q₀ * x + M * y : ℕ) : ZMod (Q₀ * M)) = (M : ZMod Q₀) * (y : ZMod Q₀) := by
    rw [map_natCast]
    push_cast
    rw [ZMod.natCast_self Q₀, zero_mul, zero_add]
  have hπQ_rhs : πQ (((M * b : ℕ) : ZMod (Q₀ * M)) + (δ : ZMod (Q₀ * M))) =
      (M : ZMod Q₀) * (b : ZMod Q₀) + (δ : ZMod Q₀) := by
    rw [map_add, map_natCast, map_intCast]
    push_cast
    rfl
  constructor
  · intro heq
    have hm := congrArg πM heq
    rw [hπM_lhs, hπM_rhs, ← huQ] at hm
    have hx_eq : (x : ZMod M) = (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M)) * (δ : ZMod M) := by
      have hmul := congrArg (fun z : ZMod M => (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M)) * z) hm
      have hinv : (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M) * (uQ : ZMod M)) = 1 := by
        exact_mod_cast Units.inv_mul uQ
      rwa [← mul_assoc, hinv, one_mul] at hmul
    have hq := congrArg πQ heq
    rw [hπQ_lhs, hπQ_rhs, ← huM] at hq
    have hy_eq : (y : ZMod Q₀) =
        (b : ZMod Q₀) + (((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀)) * (δ : ZMod Q₀) := by
      have hmul := congrArg (fun z : ZMod Q₀ => (((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀)) * z) hq
      have hinv : (((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀) * (uM : ZMod Q₀)) = 1 := by
        exact_mod_cast Units.inv_mul uM
      rw [← mul_assoc, hinv, one_mul, mul_add, ← mul_assoc, hinv, one_mul] at hmul
      exact hmul
    exact ⟨hx_eq, hy_eq⟩
  · rintro ⟨hx_eq, hy_eq⟩
    let diff : ZMod (Q₀ * M) :=
      ((Q₀ * x + M * y : ℕ) : ZMod (Q₀ * M)) -
        (((M * b : ℕ) : ZMod (Q₀ * M)) + (δ : ZMod (Q₀ * M)))
    suffices hdiff0 : diff = 0 by exact sub_eq_zero.mp hdiff0
    have hdiff_M : πM diff = 0 := by
      dsimp only [diff]
      rw [map_sub, hπM_lhs, hπM_rhs, ← huQ, hx_eq, ← mul_assoc]
      have hmul : ((uQ : ZMod M) * (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M))) = 1 := by
        exact_mod_cast Units.mul_inv uQ
      rw [hmul, one_mul, sub_self]
    have hdiff_Q : πQ diff = 0 := by
      dsimp only [diff]
      rw [map_sub, hπQ_lhs, hπQ_rhs, ← huM, hy_eq, mul_add, ← mul_assoc]
      have hmul : ((uM : ZMod Q₀) * (((uM⁻¹ : (ZMod Q₀)ˣ) : ZMod Q₀))) = 1 := by
        exact_mod_cast Units.mul_inv uM
      rw [hmul, one_mul, sub_self]
    have hval_cast : ((diff.val : ℕ) : ZMod (Q₀ * M)) = diff := ZMod.natCast_zmod_val diff
    have hM_dvd : M ∣ diff.val := by
      have hz : ((diff.val : ℕ) : ZMod M) = 0 := by
        rw [← map_natCast πM, hval_cast, hdiff_M]
      have hm0 : diff.val % M = 0 := by
        have hv := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hm0
    have hQ_dvd : Q₀ ∣ diff.val := by
      have hz : ((diff.val : ℕ) : ZMod Q₀) = 0 := by
        rw [← map_natCast πQ, hval_cast, hdiff_Q]
      have hm0 : diff.val % Q₀ = 0 := by
        have hv := congrArg ZMod.val hz
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      exact Nat.dvd_of_mod_eq_zero hm0
    have hQM_dvd : Q₀ * M ∣ diff.val := hcop.mul_dvd_of_dvd_of_dvd hQ_dvd hM_dvd
    rw [← hval_cast]
    obtain ⟨c, hc⟩ := hQM_dvd
    rw [hc]
    push_cast
    rw [ZMod.natCast_self (Q₀ * M), zero_mul]

/-- **Explicit macroscopic Bezout teleportation at `δ = -1` when `M % Q₀ = 1`:**
the unique CRT target coordinate `x ∈ range M` corresponding to the nearest-neighbor Archimedean
offset `δ = -1` is `x = (M - 1) / Q₀`. -/
theorem crt_neg_one_offset_at_one_mod {Q₀ M : ℕ} [NeZero M]
    (hQ₀ : 2 ≤ Q₀) (hM : 2 ≤ M) (hmod : M % Q₀ = 1) :
    ∃ hcop : Q₀.Coprime M,
      ((M - 1) / Q₀ : ℕ) < M ∧
        (((M - 1) / Q₀ : ℕ) : ZMod M) =
          (((ZMod.unitOfCoprime Q₀ hcop)⁻¹ : (ZMod M)ˣ) : ZMod M) * (-1 : ZMod M) := by
  have hQ_mul : Q₀ * ((M - 1) / Q₀) = M - 1 := by
    have hdiv := Nat.div_add_mod M Q₀
    rw [hmod] at hdiv
    have hdiv2 : Q₀ ∣ (M - 1) := ⟨M / Q₀, by omega⟩
    exact Nat.mul_div_cancel' hdiv2
  have hcop : Q₀.Coprime M := by
    simp only [Nat.Coprime]
    apply Nat.eq_one_of_dvd_one
    have hd1 := Nat.gcd_dvd_left Q₀ M
    have hd2 := Nat.gcd_dvd_right Q₀ M
    have hsub := Nat.dvd_sub hd2 (dvd_mul_of_dvd_left hd1 ((M - 1) / Q₀))
    rwa [hQ_mul, show M - (M - 1) = 1 by omega] at hsub
  refine ⟨hcop, ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by nlinarith)
  · let uQ : (ZMod M)ˣ := ZMod.unitOfCoprime Q₀ hcop
    have huQ : (uQ : ZMod M) = (Q₀ : ZMod M) := ZMod.coe_unitOfCoprime Q₀ hcop
    have hprod : (uQ : ZMod M) * (((M - 1) / Q₀ : ℕ) : ZMod M) = (-1 : ZMod M) := by
      rw [huQ]
      have h1 : (Q₀ : ZMod M) * (((M - 1) / Q₀ : ℕ) : ZMod M) =
          (((Q₀ * ((M - 1) / Q₀) : ℕ) : ZMod M)) := (Nat.cast_mul _ _).symm
      rw [h1, hQ_mul]
      apply eq_neg_of_add_eq_zero_left
      have h2 : ((M - 1 : ℕ) : ZMod M) + 1 = (((M - 1) + 1 : ℕ) : ZMod M) := by push_cast; rfl
      rw [h2, show M - 1 + 1 = M by omega, ZMod.natCast_self]
    have hmul := congrArg (fun z : ZMod M => (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M)) * z) hprod
    have hinv : (((uQ⁻¹ : (ZMod M)ˣ) : ZMod M) * (uQ : ZMod M)) = 1 := by
      exact_mod_cast Units.inv_mul uQ
    rwa [← mul_assoc, hinv, one_mul] at hmul

/-! ## §3. Universal Torsion-Centered Archimedean Major-Arc Partition and Congruence Wavepackets -/

/-- Modulo-`Q₀` residue-class Archimedean wavepacket on `Ico 1 (2 * m)`:
`A_u(Q₀, m, a, δ) = ∑_{1 ≤ n < 2 m, n % Q₀ = a} u(n) e(n δ / (2 m Q₀))`. -/
def residueArchWavepacket (Q₀ m a : ℕ) (u : ℕ → ℝ) (δ : ℤ) : ℂ :=
  ∑ n ∈ (Ico 1 (2 * m)).filter (fun n => n % Q₀ = a),
    (u n : ℂ) * ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ)))

/-- **Universal torsion-centered Archimedean major-arc Goldbach identity (`Q₀ ≥ 2`, `m ≥ 1`):**
without any coprimality assumption on `gcd(Q₀, 2 m)`, partitioning `ℤ/(2 m Q₀)ℤ` into signed
offsets `δ ∈ Ico (-m) m` around the `Q₀` torsion centers `2 m b` (`b ∈ range Q₀`) eliminates
Bezout teleportation and decouples the torsion phase `e(-2 m b / Q₀)` from the Archimedean kernel
`e(-δ / Q₀)`. -/
theorem torsion_archimedean_majorArc_goldbach_eq {Q₀ m : ℕ}
    (hQ₀ : 2 ≤ Q₀) (hm : 1 ≤ m) (u : ℕ → ℝ) :
    ((∑ a ∈ Ico 1 (2 * m), u a * u (2 * m - a) : ℝ) : ℂ) =
      (1 / (Q₀ : ℂ)) *
        ∑ b ∈ range Q₀,
          ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
            ((1 / (((2 * m : ℕ) : ℂ))) *
              ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
                ex (-((δ : ℝ) / (Q₀ : ℝ))) *
                  (∑ n ∈ Ico 1 (2 * m),
                    (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
                      ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ)))) ^ 2) := by
  have h2m : 2 ≤ 2 * m := by omega
  have hQ0 : 0 < Q₀ := by omega
  have h2m0 : 0 < 2 * m := by omega
  have hQM0 : 0 < Q₀ * (2 * m) := mul_pos hQ0 h2m0
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have h2mr : (((2 * m : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast h2m0.ne'
  have hnyq : 2 * m - 1 ≤ Q₀ * (2 * m) := by nlinarith
  rw [nyquist_compressed_enlarged_circle_goldbach_eq h2m hnyq u]
  let N : ℕ := Q₀ * (2 * m)
  let S : Finset (ℕ × ℤ) := range Q₀ ×ˢ Ico (-(m : ℤ)) (m : ℤ)
  let torMap : ℕ × ℤ → ℕ := fun p =>
    ((((2 * m : ℕ) : ℤ) * (p.1 : ℤ) + p.2 + (N : ℤ)).toNat) % N
  have hnonneg : ∀ p ∈ S, 0 ≤ (((2 * m : ℕ) : ℤ) * (p.1 : ℤ) + p.2 + (N : ℤ)) := by
    intro p hp
    obtain ⟨_, hδ⟩ := mem_product.mp hp
    have hδ_lo : -(m : ℤ) ≤ p.2 := (mem_Ico.mp hδ).1
    have hN_ge : (4 * (m : ℤ)) ≤ (N : ℤ) := by
      dsimp only [N]
      have h1 : 4 * m ≤ Q₀ * (2 * m) := by nlinarith
      exact_mod_cast h1
    have hbm_nonneg : (0 : ℤ) ≤ ((2 * m : ℕ) : ℤ) * (p.1 : ℤ) := by positivity
    linarith
  have hinj : Set.InjOn torMap (S : Set (ℕ × ℤ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp1S : p₁ ∈ S := hp₁
    have hp2S : p₂ ∈ S := hp₂
    obtain ⟨hb₁_rng, hδ₁_ico⟩ := mem_product.mp hp1S
    obtain ⟨hb₂_rng, hδ₂_ico⟩ := mem_product.mp hp2S
    have hb₁_lt : p₁.1 < Q₀ := mem_range.mp hb₁_rng
    have hb₂_lt : p₂.1 < Q₀ := mem_range.mp hb₂_rng
    obtain ⟨hδ₁_lo, hδ₁_hi⟩ := mem_Ico.mp hδ₁_ico
    obtain ⟨hδ₂_lo, hδ₂_hi⟩ := mem_Ico.mp hδ₂_ico
    let z₁ : ℤ := ((2 * m : ℕ) : ℤ) * (p₁.1 : ℤ) + p₁.2 + (N : ℤ)
    let z₂ : ℤ := ((2 * m : ℕ) : ℤ) * (p₂.1 : ℤ) + p₂.2 + (N : ℤ)
    have hz₁_nn : 0 ≤ z₁ := hnonneg p₁ hp1S
    have hz₂_nn : 0 ≤ z₂ := hnonneg p₂ hp2S
    have hmod_eq : z₁ % (N : ℤ) = z₂ % (N : ℤ) := by
      have h1 : (((z₁.toNat % N : ℕ) : ℤ)) = (z₁.toNat : ℤ) % (N : ℤ) := Int.natCast_emod _ _
      have h2 : (((z₂.toNat % N : ℕ) : ℤ)) = (z₂.toNat : ℤ) % (N : ℤ) := Int.natCast_emod _ _
      have heq_z : (((torMap p₁ : ℕ) : ℤ)) = (((torMap p₂ : ℕ) : ℤ)) := by exact_mod_cast heq
      dsimp only [torMap] at heq_z
      change (((z₁.toNat % N : ℕ) : ℤ)) = (((z₂.toNat % N : ℕ) : ℤ)) at heq_z
      rw [h1, h2, Int.toNat_of_nonneg hz₁_nn, Int.toNat_of_nonneg hz₂_nn] at heq_z
      exact heq_z
    have hN_dvd : (N : ℤ) ∣ (z₁ - z₂) := by
      have hd1 := Int.emod_add_mul_ediv z₁ (N : ℤ)
      have hd2 := Int.emod_add_mul_ediv z₂ (N : ℤ)
      refine ⟨z₁ / (N : ℤ) - z₂ / (N : ℤ), ?_⟩
      linarith
    obtain ⟨k, hk⟩ := hN_dvd
    have hdiff_eq :
        ((2 * m : ℕ) : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ)) + (p₁.2 - p₂.2) =
          ((2 * m : ℕ) : ℤ) * ((Q₀ : ℤ) * k) := by
      have hNz : (N : ℤ) = ((2 * m : ℕ) : ℤ) * (Q₀ : ℤ) := by
        dsimp only [N]; push_cast; ring
      dsimp only [z₁, z₂] at hk
      rw [hNz] at hk
      linarith
    have h2m_dvd_δ : ((2 * m : ℕ) : ℤ) ∣ (p₁.2 - p₂.2) := by
      refine ⟨(Q₀ : ℤ) * k - ((p₁.1 : ℤ) - (p₂.1 : ℤ)), ?_⟩
      linarith
    obtain ⟨t, ht⟩ := h2m_dvd_δ
    have ht0 : t = 0 := by
      have hlo : -(((2 * m : ℕ) : ℤ)) < ((2 * m : ℕ) : ℤ) * t := by rw [← ht]; omega
      have hhi : ((2 * m : ℕ) : ℤ) * t < ((2 * m : ℕ) : ℤ) := by rw [← ht]; omega
      have h2mz : (0 : ℤ) < ((2 * m : ℕ) : ℤ) := by exact_mod_cast h2m0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : t ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ t := by omega
        nlinarith
    have hδ_eq : p₁.2 = p₂.2 := by rw [ht0, mul_zero] at ht; linarith
    have hb_mul : ((2 * m : ℕ) : ℤ) * ((p₁.1 : ℤ) - (p₂.1 : ℤ) - (Q₀ : ℤ) * k) = 0 := by
      linarith
    have h2mz_ne : (((2 * m : ℕ) : ℤ)) ≠ 0 := by exact_mod_cast h2m0.ne'
    have hb_dvd : (p₁.1 : ℤ) - (p₂.1 : ℤ) = (Q₀ : ℤ) * k := by
      have hz0 := (mul_eq_zero.mp hb_mul).resolve_left h2mz_ne
      linarith
    have hk0 : k = 0 := by
      have hQz : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ0
      have hlo : -(Q₀ : ℤ) < (Q₀ : ℤ) * k := by rw [← hb_dvd]; omega
      have hhi : (Q₀ : ℤ) * k < (Q₀ : ℤ) := by rw [← hb_dvd]; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : k ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ k := by omega
        nlinarith
    have hb_eq : p₁.1 = p₂.1 := by rw [hk0, mul_zero] at hb_dvd; omega
    exact Prod.ext hb_eq hδ_eq
  have himg : S.image torMap = range N := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨_, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hQM0)
    · rw [card_image_of_injOn hinj, card_range]
      dsimp only [S, N]
      rw [card_product, card_range, Int.card_Ico]
      have htoNat : ((m : ℤ) - -(m : ℤ)).toNat = 2 * m := by omega
      rw [htoNat]
  change (1 / ((N : ℕ) : ℂ)) * ∑ r ∈ range N, _ = _
  rw [← himg, sum_image hinj]
  dsimp only [S]
  rw [sum_product]
  have hpoint : ∀ b ∈ range Q₀, ∀ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
      (∑ n ∈ Ico 1 (2 * m),
          (u n : ℂ) * ex ((n : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ))) ^ 2 *
        ex (-(((2 * m : ℕ) : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ))) =
      ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
        (ex (-((δ : ℝ) / (Q₀ : ℝ))) *
          (∑ n ∈ Ico 1 (2 * m),
            (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ)))) ^ 2) := by
    intro b hb δ hδ
    let zNat : ℕ := (((2 * m : ℕ) : ℤ) * (b : ℤ) + δ + (N : ℤ)).toNat
    let q : ℕ := zNat / N
    have hnn : 0 ≤ ((2 * m : ℕ) : ℤ) * (b : ℤ) + δ + (N : ℤ) :=
      hnonneg (b, δ) (mem_product.mpr ⟨hb, hδ⟩)
    have hzNat_cast : (zNat : ℤ) = ((2 * m : ℕ) : ℤ) * (b : ℤ) + δ + (N : ℤ) :=
      Int.toNat_of_nonneg hnn
    have hdiv_nat : N * q + torMap (b, δ) = zNat := Nat.div_add_mod zNat N
    have htor_real :
        ((torMap (b, δ) : ℕ) : ℝ) =
          (((2 * m : ℕ) : ℝ) * (b : ℝ) + (δ : ℝ)) + ((N : ℝ) * (1 - (q : ℝ))) := by
      have h1 : (N : ℤ) * (q : ℤ) + ((torMap (b, δ) : ℕ) : ℤ) = (zNat : ℤ) := by
        exact_mod_cast hdiv_nat
      rw [hzNat_cast] at h1
      have h1r : (N : ℝ) * (q : ℝ) + ((torMap (b, δ) : ℕ) : ℝ) =
          (((2 * m : ℕ) : ℝ) * (b : ℝ) + (δ : ℝ) + (N : ℝ)) := by exact_mod_cast h1
      linarith
    have hNr : (N : ℝ) = (Q₀ : ℝ) * (((2 * m : ℕ) : ℝ)) := by
      dsimp only [N]; push_cast; rfl
    have hNr_ne : (N : ℝ) ≠ 0 := by rw [hNr]; exact mul_ne_zero hQr h2mr
    have hfour_n : ∀ n ∈ Ico 1 (2 * m),
        (u n : ℂ) * ex ((n : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ)) =
          (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ))) := by
      intro n _
      rw [mul_assoc, ← ex_add]
      congr 1
      have harg :
          (n : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / (N : ℝ) =
            ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ) + (n : ℝ) * (δ : ℝ) / (N : ℝ)) +
              ((((n : ℤ) * ((1 : ℤ) - (q : ℤ)) : ℤ) : ℝ)) := by
        rw [htor_real]
        push_cast
        apply mul_right_cancel₀ hNr_ne
        rw [div_mul_cancel₀ _ hNr_ne, add_mul, add_mul, div_mul_cancel₀ _ hNr_ne]
        rw [hNr, div_mul_eq_mul_div, mul_div_mul_left _ _ hQr]
        ring
      dsimp only [N] at harg ⊢
      rw [harg, ex_add_int]
    have htarget :
        ex (-(((2 * m : ℕ) : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ))) =
          ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) * ex (-((δ : ℝ) / (Q₀ : ℝ))) := by
      rw [← ex_add]
      have harg :
          -(((2 * m : ℕ) : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / (N : ℝ)) =
            (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) + -((δ : ℝ) / (Q₀ : ℝ))) +
              (((((2 * m : ℕ) : ℤ) * ((q : ℤ) - 1) : ℤ) : ℝ)) := by
        rw [htor_real]
        push_cast
        have h2mr' : 2 * (m : ℝ) ≠ 0 := by exact_mod_cast h2m0.ne'
        have hNr' : (N : ℝ) = (Q₀ : ℝ) * (2 * (m : ℝ)) := by exact_mod_cast hNr
        rw [hNr']
        apply mul_right_cancel₀ (mul_ne_zero hQr h2mr')
        rw [neg_mul, div_mul_cancel₀ _ (mul_ne_zero hQr h2mr'), add_mul, add_mul,
          neg_mul, neg_mul, div_mul_eq_mul_div, mul_div_mul_left _ _ hQr,
          div_mul_eq_mul_div, mul_div_mul_left _ _ hQr]
        ring
      rw [harg, ex_add_int]
    rw [sum_congr rfl hfour_n, htarget]
    ring
  have houter : ∀ b ∈ range Q₀,
      ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
          (∑ n ∈ Ico 1 (2 * m),
              (u n : ℂ) * ex ((n : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ))) ^ 2 *
            ex (-(((2 * m : ℕ) : ℝ) * ((torMap (b, δ) : ℕ) : ℝ) / ((N : ℕ) : ℝ))) =
        ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
          ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
            ex (-((δ : ℝ) / (Q₀ : ℝ))) *
              (∑ n ∈ Ico 1 (2 * m),
                (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
                  ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ)))) ^ 2 := by
    intro b hb
    rw [sum_congr rfl (fun δ hδ => hpoint b hb δ hδ), ← mul_sum]
  rw [sum_congr rfl houter]
  have hpre : (1 / ((N : ℕ) : ℂ)) = (1 / (Q₀ : ℂ)) * (1 / (((2 * m : ℕ) : ℂ))) := by
    dsimp only [N]; push_cast; rw [one_div_mul_one_div]
  rw [hpre, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  ring

/-- **Exact torsion congruence-wavepacket Goldbach decomposition (`Q₀ ≥ 2`, `m ≥ 1`):**
evaluating the `b ∈ range Q₀` torsion sum in closed form at every Archimedean offset
`δ ∈ Ico (-m) m` collapses `G_u(2 m)` into congruent residue-class wavepacket products
`A_u(a₁, δ) * A_u(a₂, δ)` with `(a₁ + a₂) % Q₀ = (2 * m) % Q₀`. -/
theorem torsion_congruence_wavepacket_goldbach_eq {Q₀ m : ℕ}
    (hQ₀ : 2 ≤ Q₀) (hm : 1 ≤ m) (u : ℕ → ℝ) :
    ((∑ a ∈ Ico 1 (2 * m), u a * u (2 * m - a) : ℝ) : ℂ) =
      ∑ a₁ ∈ range Q₀,
        ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
          (1 / (((2 * m : ℕ) : ℂ))) *
            ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
              ex (-((δ : ℝ) / (Q₀ : ℝ))) *
                residueArchWavepacket Q₀ m a₁ u δ *
                residueArchWavepacket Q₀ m a₂ u δ := by
  have hQ0 : 0 < Q₀ := by omega
  have hQc : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  rw [torsion_archimedean_majorArc_goldbach_eq hQ₀ hm u]
  -- Decompose the `n`-sum into `a ∈ range Q₀` residue wavepackets independent of `b`.
  have hres_split : ∀ b ∈ range Q₀, ∀ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
      ∑ n ∈ Ico 1 (2 * m),
          (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
            ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ))) =
        ∑ a ∈ range Q₀, ex ((a : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a u δ := by
    intro b _ δ _
    have hbiu :
        Ico 1 (2 * m) =
          (range Q₀).biUnion (fun a => (Ico 1 (2 * m)).filter (fun n => n % Q₀ = a)) := by
      ext n
      simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨fun hn => ⟨n % Q₀, Nat.mod_lt n hQ0, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
    conv_lhs => rw [hbiu]
    rw [sum_biUnion]
    · refine sum_congr rfl fun a _ => ?_
      unfold residueArchWavepacket
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hm_n : n % Q₀ = a := (mem_filter.mp hn).2
      let qn : ℕ := n / Q₀
      have hdiv_n : Q₀ * qn + a = n := by rw [← hm_n]; exact Nat.div_add_mod n Q₀
      have hex_nb :
          ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) = ex ((a : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
        have harg : (n : ℝ) * (b : ℝ) / (Q₀ : ℝ) =
            (a : ℝ) * (b : ℝ) / (Q₀ : ℝ) + (((qn * b : ℕ) : ℤ) : ℝ) := by
          have hc : (Q₀ : ℝ) * (qn : ℝ) + (a : ℝ) = (n : ℝ) := by exact_mod_cast hdiv_n
          rw [← hc]
          push_cast
          apply mul_right_cancel₀ hQr
          rw [div_mul_cancel₀ _ hQr, add_mul, div_mul_cancel₀ _ hQr]
          ring
        rw [harg, ex_add_int]
      rw [hex_nb]
      ring
    · intro a₁ _ a₂ _ hne
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hrewrite_b : ∀ b ∈ range Q₀,
      ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
          ((1 / (((2 * m : ℕ) : ℂ))) *
            ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
              ex (-((δ : ℝ) / (Q₀ : ℝ))) *
                (∑ n ∈ Ico 1 (2 * m),
                  (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
                    ex ((n : ℝ) * (δ : ℝ) / (((Q₀ * (2 * m) : ℕ) : ℝ)))) ^ 2) =
        ∑ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
          (1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ))) *
            (ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
              (∑ a ∈ range Q₀,
                ex ((a : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a u δ) ^ 2) := by
    intro b hb
    rw [mul_comm (ex _), mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun δ hδ => ?_
    rw [hres_split b hb δ hδ]
    ring
  rw [sum_congr rfl hrewrite_b, sum_comm, mul_sum]
  have hδ_eval : ∀ δ ∈ Ico (-(m : ℤ)) (m : ℤ),
      (1 / (Q₀ : ℂ)) *
          ∑ b ∈ range Q₀,
            (1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ))) *
              (ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
                (∑ a ∈ range Q₀,
                  ex ((a : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a u δ) ^ 2) =
        ∑ a₁ ∈ range Q₀,
          ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
            (1 / (((2 * m : ℕ) : ℂ))) *
              (ex (-((δ : ℝ) / (Q₀ : ℝ))) *
                residueArchWavepacket Q₀ m a₁ u δ *
                residueArchWavepacket Q₀ m a₂ u δ) := by
    intro δ _
    rw [← mul_sum]
    have hsq_b : ∀ b ∈ range Q₀,
        ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
            (∑ a ∈ range Q₀,
              ex ((a : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a u δ) ^ 2 =
          ∑ a₁ ∈ range Q₀, ∑ a₂ ∈ range Q₀,
            (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) *
              ex (((((a₁ + a₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
      intro b _
      rw [sq, sum_mul, mul_sum]
      refine sum_congr rfl fun a₁ _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun a₂ _ => ?_
      have hph :
          ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
              ex ((a₁ : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
              ex ((a₂ : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
            ex (((((a₁ + a₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
        rw [← ex_add, ← ex_add]
        congr 1
        push_cast
        ring
      calc
        ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
            (ex ((a₁ : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a₁ u δ *
              (ex ((a₂ : ℝ) * (b : ℝ) / (Q₀ : ℝ)) * residueArchWavepacket Q₀ m a₂ u δ))
          = (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) *
              (ex (-(((2 * m : ℕ) : ℝ) * (b : ℝ) / (Q₀ : ℝ))) *
                ex ((a₁ : ℝ) * (b : ℝ) / (Q₀ : ℝ)) *
                ex ((a₂ : ℝ) * (b : ℝ) / (Q₀ : ℝ))) := by ring
        _ = (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) *
              ex (((((a₁ + a₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) := by
            rw [hph]
    rw [sum_congr rfl hsq_b, sum_comm]
    have hinner : ∀ a₁ ∈ range Q₀,
        ∑ b ∈ range Q₀, ∑ a₂ ∈ range Q₀,
            (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) *
              ex (((((a₁ + a₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
          (Q₀ : ℂ) *
            ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
              (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) := by
      intro a₁ _
      rw [sum_comm]
      have hrow : ∀ a₂ ∈ range Q₀,
          ∑ b ∈ range Q₀,
              (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) *
                ex (((((a₁ + a₂ : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * (b : ℝ) / (Q₀ : ℝ)) =
            (Q₀ : ℂ) *
              (if (a₁ + a₂) % Q₀ = (2 * m) % Q₀ then
                residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ
               else 0) := by
        intro a₂ _
        rw [← mul_sum, sum_ex_diff_mod_eq hQ0 (a₁ + a₂) (2 * m)]
        by_cases hm_a : (a₁ + a₂) % Q₀ = (2 * m) % Q₀
        · rw [if_pos hm_a, if_pos hm_a, mul_comm]
        · rw [if_neg hm_a, if_neg hm_a, mul_zero, mul_zero]
      rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
    rw [sum_congr rfl hinner, ← mul_sum]
    have hcancel_Q :
        (1 / (Q₀ : ℂ)) *
            (((1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ)))) *
              ((Q₀ : ℂ) *
                ∑ a₁ ∈ range Q₀,
                  ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
                    (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ))) =
          ((1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ)))) *
            ∑ a₁ ∈ range Q₀,
              ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
                (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ) := by
      calc
        (1 / (Q₀ : ℂ)) *
            (((1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ)))) *
              ((Q₀ : ℂ) *
                ∑ a₁ ∈ range Q₀,
                  ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
                    (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ)))
          = ((1 / (Q₀ : ℂ)) * (Q₀ : ℂ)) *
              (((1 / (((2 * m : ℕ) : ℂ))) * ex (-((δ : ℝ) / (Q₀ : ℝ)))) *
                ∑ a₁ ∈ range Q₀,
                  ∑ a₂ ∈ (range Q₀).filter (fun a₂ => (a₁ + a₂) % Q₀ = (2 * m) % Q₀),
                    (residueArchWavepacket Q₀ m a₁ u δ * residueArchWavepacket Q₀ m a₂ u δ)) := by
              ring
        _ = _ := by rw [one_div_mul_cancel hQc, one_mul]
    rw [hcancel_Q, mul_sum]
    refine sum_congr rfl fun a₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a₂ _ => ?_
    ring
  rw [sum_congr rfl hδ_eval, sum_comm]
  refine sum_congr rfl fun a₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a₂ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun δ _ => ?_
  ring

/-! ## §4. Exact Off-Subgrid Vanishing and `100%` Subgrid Recovery for `Q₀`-Periodic Sieve Profiles -/

/-- **Exact off-subgrid Fourier vanishing on `ℤ/(Q₀ R')ℤ` for `Q₀`-periodic profiles (`α 0 = 0`):**
for any `α : ℕ → ℝ` with `α 0 = 0`, `∑_{1 ≤ n < Q₀ R'} α(n % Q₀) e(n r / (Q₀ R')) = 0` at every
frequency `r ∈ range (Q₀ * R')` not divisible by `R'`. -/
theorem periodic_zero_at_zero_fourier_vanishes_off_subgrid {Q₀ R' : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (α : ℕ → ℝ) (hα0 : α 0 = 0)
    {r : ℕ} (_hr : r ∈ range (Q₀ * R')) (hndvd : ¬ (R' ∣ r)) :
    ∑ n ∈ Ico 1 (Q₀ * R'),
        (α (n % Q₀) : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) = 0 := by
  have hQ0 : 0 < Q₀ := by omega
  have hR0 : 0 < R' := by omega
  have hQR0 : 0 < Q₀ * R' := mul_pos hQ0 hR0
  have hQr : (Q₀ : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hadd0 :
      ∑ n ∈ Ico 1 (Q₀ * R'),
          (α (n % Q₀) : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
        ∑ n ∈ range (Q₀ * R'),
          (α (n % Q₀) : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) := by
    have hsplit : range (Q₀ * R') = insert 0 (Ico 1 (Q₀ * R')) := by
      ext n; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp), Nat.zero_mod, hα0]
    simp
  rw [hadd0]
  have hprod :
      ∑ n ∈ range (Q₀ * R'),
          (α (n % Q₀) : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))) =
        ∑ a ∈ range Q₀, ∑ t ∈ range R',
          (α ((a + Q₀ * t) % Q₀) : ℂ) *
            ex ((((a + Q₀ * t : ℕ) : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) := by
    rw [← sum_product']
    refine sum_bij'
      (fun n _ => (n % Q₀, n / Q₀))
      (fun p _ => p.1 + Q₀ * p.2)
      (fun n hn => by
        have hlt := mem_range.mp hn
        rw [mem_product, mem_range, mem_range]
        exact ⟨Nat.mod_lt n hQ0, (Nat.div_lt_iff_lt_mul hQ0).mpr (by rw [mul_comm]; exact hlt)⟩)
      (fun p hp => by
        obtain ⟨ha, ht⟩ := mem_product.mp hp
        have ha_lt := mem_range.mp ha
        have ht_lt := mem_range.mp ht
        rw [mem_range]
        nlinarith)
      (fun n _ => Nat.mod_add_div n Q₀)
      (fun p hp => by
        obtain ⟨ha, _⟩ := mem_product.mp hp
        have ha_lt := mem_range.mp ha
        ext
        · dsimp only
          rw [mul_comm Q₀ p.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
        · dsimp only
          rw [mul_comm Q₀ p.2, Nat.add_mul_div_right _ _ hQ0, Nat.div_eq_of_lt ha_lt, zero_add])
      (fun n _ => by rw [Nat.mod_add_div n Q₀])
  rw [hprod]
  refine sum_eq_zero fun a ha => ?_
  have ha_lt := mem_range.mp ha
  have hterm : ∀ t ∈ range R',
      (α ((a + Q₀ * t) % Q₀) : ℂ) *
          ex ((((a + Q₀ * t : ℕ) : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) =
        ((α a : ℂ) * ex ((a : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) *
          ex ((((r : ℤ) - (0 : ℤ) : ℤ) : ℝ) * (t : ℝ) / (R' : ℝ)) := by
    intro t _
    have hmod_a : (a + Q₀ * t) % Q₀ = a := by
      rw [mul_comm Q₀ t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
    rw [hmod_a, mul_assoc, ← ex_add]
    congr 2
    push_cast
    rw [add_mul, add_div]
    congr 1
    rw [mul_assoc (Q₀ : ℝ), mul_div_mul_left _ _ hQr]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_ex_diff_mod_eq hR0 r 0, Nat.zero_mod]
  have hrmod : r % R' ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  rw [if_neg hrmod, mul_zero]

/-- **Exact `100%` `Q₀`-point subgrid recovery of `G_u(Q₀ R')` for `Q₀`-periodic sieve models:**
for any `Q₀, R' ≥ 1` with `2 ≤ Q₀ * R'` and any `α : ℕ → ℝ` with `α 0 = 0`, setting
`u(n) = α(n % Q₀)` yields `G_u(Q₀ R') = (1 / R') C_{Q₀ R'}^{≡ 0}(Q₀, u)` identically with zero
off-subgrid remainder. -/
theorem nyquist_subgrid_exact_recovery_of_periodic {Q₀ R' : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hR' : 1 ≤ R') (hQR : 2 ≤ Q₀ * R') (α : ℕ → ℝ) (hα0 : α 0 = 0) :
    let u : ℕ → ℝ := fun n => α (n % Q₀)
    ∑ a ∈ Ico 1 (Q₀ * R'), u a * u (Q₀ * R' - a) =
      (1 / (R' : ℝ)) * modTargetCollision (Q₀ * R') Q₀ u := by
  intro u
  apply Complex.ofReal_injective
  rw [nyquist_compressed_enlarged_circle_goldbach_eq hQR (by omega : Q₀ * R' - 1 ≤ Q₀ * R') u]
  have hsplit := (sum_filter_add_sum_filter_not (range (Q₀ * R')) (fun r => R' ∣ r)
    (fun r =>
      (∑ n ∈ Ico 1 (Q₀ * R'), (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
        ex (-((((Q₀ * R' : ℕ) : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))))).symm
  rw [hsplit, mul_add, nyquist_subgrid_eq_div_modTargetCollision hQ₀ hR' u]
  have hoff_zero :
      ∑ r ∈ (range (Q₀ * R')).filter (fun r => ¬ (R' ∣ r)),
          (∑ n ∈ Ico 1 (Q₀ * R'), (u n : ℂ) * ex ((n : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ)))) ^ 2 *
            ex (-((((Q₀ * R' : ℕ) : ℝ) * (r : ℝ) / (((Q₀ * R' : ℕ) : ℝ))))) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨hr_rng, hndvd⟩ := mem_filter.mp hr
    dsimp only [u]
    rw [periodic_zero_at_zero_fourier_vanishes_off_subgrid hQ₀ hR' α hα0 hr_rng hndvd]
    simp
  rw [hoff_zero, mul_zero, add_zero]

#print axioms nyquist_compressed_enlarged_circle_goldbach_eq
#print axioms nyquist_subgrid_eq_div_modTargetCollision
#print axioms crt_zero_slice_eq_div_modTargetCollision
#print axioms crt_principal_pair_slice_eq_div_modTargetCollision
#print axioms crt_principal_pair_prime_dilution_eq
#print axioms crt_archimedean_offset_bezout_teleportation
#print axioms crt_neg_one_offset_at_one_mod
#print axioms torsion_archimedean_majorArc_goldbach_eq
#print axioms torsion_congruence_wavepacket_goldbach_eq
#print axioms periodic_zero_at_zero_fourier_vanishes_off_subgrid
#print axioms nyquist_subgrid_exact_recovery_of_periodic

end
end GaloisForLFunctions.Goldbach.OddCharacters
