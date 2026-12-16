import GaloisForLFunctions.PrimeExponentialSums.PrimesOffMajorArcs
import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes

/-!
# Modulus-Isospectral Half-Frequency Phase Barrier, Ternary-vs-Binary Power-Saving Dichotomy, and Midpoint Cosine-vs-Sine Minor-Arc Criterion

On any discrete circle `ℤ/Rℤ` (`R ≥ 1`) partitioned into major arcs `M` and minor arcs `m`:

1. **Universal half-frequency modulus-isospectral binary saturation
   (`halfFreqCoherentSpectrum`, `norm_halfFreqCoherentSpectrum`,
   `halfFreqCoherentSpectrum_sq_mul_ex`,
   `exists_modulus_isospectral_binary_minorArc_saturation`):**
   For any complex spectrum `S : ℕ → ℂ` and integer target `M`, the half-frequency coherent twist
   `h_M(r) = ‖S(r)‖ e(M r / (2 R))` has identical pointwise modulus `‖h_M(r)‖ = ‖S(r)‖` everywhere
   (preserving Parseval `L²` mass, every `L^p` moment, every level set, and every minor-arc
   sup-norm bound), while `h_M(r)² e(-M r / R) = ‖S(r)‖²` saturates the full minor-arc `L²` energy.

2. **Unconditional ternary-vs-binary modulus-isospectral dichotomy
   (`norm_ternary_minorArc_of_modulus_isospectral_le`,
   `exists_power_saving_ternary_minorArc_le_unconditional`,
   `exists_small_sup_modulus_isospectral_binary_blowup`):**
   For `k = 3`, every modulus-isospectral spectrum `h` on `range (5 N) \ majorArcGrid N` has
   unconditional power-saving ternary minor-arc sum `≤ 2 N^{11999/6000} (log 2N)² = o(N²)`.
   For `k = 2`, even under arbitrarily small relative minor-arc sup-norm `‖h_M(r)‖ ≤ η #P_N`
   (`0 < η ≤ 1`) outside a bounded-cardinality major-arc set `|M_N| ≤ C_maj(η)`, the
   modulus-isospectral witness `h_M` produces binary minor-arc real part `≥ (1 / 2) #P_N` and
   `≥ (5 / 3) (log N) ((#P_N)² / (5 N))`.

3. **Midpoint-centered cosine-vs-sine energy decomposition and counterexample sine-dominance law
   (`midpointCenteredSpectrum`, `norm_sq_eq_midpoint_cosine_add_sine`,
   `re_sq_mul_ex_eq_midpoint_cosine_sub_sine`, `midpointCosine_dyadicPrime_even_eq`,
   `midpointSine_dyadicPrime_even_eq`,
   `dyadicGoldbachWeight_eq_zero_iff_midpoint_cosine_eq_sine_energy`,
   `exists_minorArc_midpoint_sine_sub_cosine_ge_div_twelve_of_no_prime_pair`):**
   Centering `Z(r) = S(r) e(-M r / (2 R)) = C(r) + i A(r)` splits `‖S(r)‖² = C(r)² + A(r)²` and
   `Re(S(r)² e(-M r / R)) = C(r)² - A(r)²` into midpoint-even cosine and midpoint-odd sine prime
   profiles. Unconditionally, any even dyadic Goldbach counterexample `M ∈ [5N/2, 7N/2]` forces
   exact global equipartition `∑_{r < 5N} C(r)² = ∑_{r < 5N} A(r)²` together with strict minor-arc
   midpoint-sine dominance `(1 / 5N) ∑_{r ∉ majorArcGrid N} (A(r)² - C(r)²) ≥ N / 12`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod

open Finset Complex Filter
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.Goldbach.MajorArcs
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Universal Half-Frequency Modulus-Isospectral Binary Saturation -/

/-- Half-frequency coherent-phase twist `h_M(r) = ‖S(r)‖ e(M r / (2 R))` at target `M` on `ℤ/Rℤ`. -/
def halfFreqCoherentSpectrum (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) : ℂ :=
  (‖S r‖ : ℂ) * ex ((M : ℝ) * (r : ℝ) / (2 * (R : ℝ)))

/-- Pointwise modulus isometry `‖halfFreqCoherentSpectrum R M S r‖ = ‖S r‖` at every index `r`. -/
theorem norm_halfFreqCoherentSpectrum (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) :
    ‖halfFreqCoherentSpectrum R M S r‖ = ‖S r‖ := by
  rw [halfFreqCoherentSpectrum, norm_mul, norm_ex, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- Exact binary phase cancellation `h_M(r)² e(-M r / R) = ‖S(r)‖²` (`R ≥ 1`). -/
theorem halfFreqCoherentSpectrum_sq_mul_ex {R : ℕ} (_hR : 0 < R) (M : ℕ) (S : ℕ → ℂ) (r : ℕ) :
    halfFreqCoherentSpectrum R M S r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) =
      ((‖S r‖ : ℂ) ^ 2) := by
  unfold halfFreqCoherentSpectrum
  rw [mul_pow, mul_assoc, sq (ex _), ← ex_add, ← ex_add]
  have hzero :
      (M : ℝ) * (r : ℝ) / (2 * (R : ℝ)) + (M : ℝ) * (r : ℝ) / (2 * (R : ℝ)) +
        -((M : ℝ) * (r : ℝ) / (R : ℝ)) = 0 := by
    rw [div_mul_eq_div_div]
    ring
  rw [hzero, ex_zero, mul_one]

/-- **Universal modulus-isospectral binary minor-arc saturation:**
for every `R ≥ 1`, every target `M : ℕ`, every minor-arc set `m : Finset ℕ`, and every spectrum
`S : ℕ → ℂ`, there exists `h : ℕ → ℂ` having identical pointwise modulus `‖h(r)‖ = ‖S(r)‖` everywhere
(hence identical `L^p` moments for all `p : ℝ` and identical sup-norm bounds on `m`), whose binary
minor-arc Fourier transform at target `M` equals `(1 / R) ∑_{r ∈ m} ‖S(r)‖²`. -/
theorem exists_modulus_isospectral_binary_minorArc_saturation {R : ℕ} (hR : 0 < R)
    (M : ℕ) (m : Finset ℕ) (S : ℕ → ℂ) :
    ∃ h : ℕ → ℂ,
      (∀ r : ℕ, ‖h r‖ = ‖S r‖) ∧
      (∀ p : ℝ, ∑ r ∈ m, ‖h r‖ ^ p = ∑ r ∈ m, ‖S r‖ ^ p) ∧
      (∀ B : ℝ, (∀ r ∈ m, ‖S r‖ ≤ B) → ∀ r ∈ m, ‖h r‖ ≤ B) ∧
      ((1 / (R : ℂ)) * ∑ r ∈ m, h r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re =
        (1 / (R : ℝ)) * ∑ r ∈ m, ‖S r‖ ^ 2 := by
  refine ⟨halfFreqCoherentSpectrum R M S, norm_halfFreqCoherentSpectrum R M S, ?_, ?_, ?_⟩
  · intro p
    exact sum_congr rfl fun r _ => by rw [norm_halfFreqCoherentSpectrum]
  · intro B hB r hr
    rw [norm_halfFreqCoherentSpectrum]
    exact hB r hr
  · have hsum :
        ∑ r ∈ m, halfFreqCoherentSpectrum R M S r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) =
          ((∑ r ∈ m, ‖S r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [halfFreqCoherentSpectrum_sq_mul_ex hR M S r, Complex.ofReal_pow]
    have hpre : (1 / (R : ℂ)) = ((1 / (R : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum, hpre, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ## §2. Unconditional Ternary-vs-Binary Modulus-Isospectral Dichotomy -/

/-- **General ternary modulus sufficiency (`k = 3`):**
any spectrum `h` modulus-isospectral to `S` on `m ⊆ range R` with `‖S(r)‖ ≤ B` on `m` has ternary
minor-arc Fourier transform bounded by `B * ((1 / R) ∑_{r < R} ‖S(r)‖²)`. -/
theorem norm_ternary_minorArc_of_modulus_isospectral_le {R : ℕ} (_hR : 0 < R)
    {m : Finset ℕ} (hm : m ⊆ range R) (S h : ℕ → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hiso : ∀ r ∈ m, ‖h r‖ = ‖S r‖) (hsup : ∀ r ∈ m, ‖S r‖ ≤ B) (M : ℕ) :
    ‖(1 / (R : ℂ)) * ∑ r ∈ m, h r ^ 3 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))‖ ≤
      B * ((1 / (R : ℝ)) * ∑ r ∈ range R, ‖S r‖ ^ 2) := by
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    (1 / (R : ℝ)) * ‖∑ r ∈ m, h r ^ 3 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))‖
      ≤ (1 / (R : ℝ)) * ∑ r ∈ m, ‖h r ^ 3 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ m, B * ‖S r‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
        rw [norm_mul, norm_pow, norm_ex, mul_one, hiso r hr]
        calc
          ‖S r‖ ^ 3 = ‖S r‖ * ‖S r‖ ^ 2 := by ring
          _ ≤ B * ‖S r‖ ^ 2 := mul_le_mul_of_nonneg_right (hsup r hr) (sq_nonneg _)
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ range R, B * ‖S r‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => mul_nonneg hB0 (sq_nonneg _))
          (by positivity)
    _ = B * ((1 / (R : ℝ)) * ∑ r ∈ range R, ‖S r‖ ^ 2) := by
        rw [← mul_sum]
        ring

/-- **Unconditional power-saving ternary minor-arc bound across all modulus-isospectral spectra:**
for all `N ≥ N_ter`, every `h : ℕ → ℂ` satisfying `∀ r, ‖h r‖ = ‖dyadicPrimeGridSum (5 * N) N r‖`
and every target `M : ℕ` satisfy
`‖(1 / (5 N)) ∑_{r ∉ majorArcGrid N} h(r)³ e(-M r / (5 N))‖ ≤ 2 N^{11999/6000} (log (2 N))²`. -/
theorem exists_power_saving_ternary_minorArc_le_unconditional :
    ∃ N_ter : ℕ, 1 ≤ N_ter ∧ ∀ N : ℕ, N_ter ≤ N →
      ∀ h : ℕ → ℂ, (∀ r : ℕ, ‖h r‖ = ‖dyadicPrimeGridSum (5 * N) N r‖) →
      ∀ M : ℕ,
        ‖(1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              h r ^ 3 * ex (-((M : ℝ) * (r : ℝ) / ((5 * N : ℕ) : ℝ)))‖ ≤
          2 * (N : ℝ) ^ (11999 / 6000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
  obtain ⟨N_sup, hsup_minor⟩ :=
    exists_norm_dyadicPrimeGridSum_minor_le exists_norm_sum_primeLog_majorArc_sub_le
  refine ⟨max N_sup 1, le_max_right _ _, fun N hN h hiso M => ?_⟩
  have hN_sup : N_sup ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h5N_pos : 0 < 5 * N := by omega
  have h5Nr_ne : ((5 * N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h5N_pos.ne'
  set m : Finset ℕ := (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N)
  have hter := norm_ternary_minorArc_of_modulus_isospectral_le h5N_pos
    (filter_subset _ (range (5 * N))) (dyadicPrimeGridSum (5 * N) N) h
    (B := 2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) (by positivity)
    (fun r _ => hiso r) (fun r hr => hsup_minor N hN_sup r hr) M
  have hpars :
      (1 / ((5 * N : ℕ) : ℝ)) * ∑ r ∈ range (5 * N), ‖dyadicPrimeGridSum (5 * N) N r‖ ^ 2 =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := by
    rw [sum_norm_sq_dyadicPrimeGridSum (by omega : 2 * N < 5 * N), one_div,
      inv_mul_cancel_left₀ h5Nr_ne]
  have hlog_sq_le :
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 ≤
        (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
    calc
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2
        ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) ^ 2 := by
          refine (sum_le_sum fun p hp => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
          have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          exact pow_le_pow_left₀ (Real.log_nonneg hp_1) (Real.log_le_log hp_pos hp_le) 2
      _ = (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * N - N = N by omega]
  rw [hpars] at hter
  calc
    ‖(1 / ((5 * N : ℕ) : ℂ)) *
        ∑ r ∈ m, h r ^ 3 * ex (-((M : ℝ) * (r : ℝ) / ((5 * N : ℕ) : ℝ)))‖
      ≤ (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) *
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (Real.log p) ^ 2 := hter
    _ ≤ (2 * (N : ℝ) ^ (5999 / 6000 : ℝ)) * ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
    _ = 2 * ((N : ℝ) ^ (5999 / 6000 : ℝ) * (N : ℝ) ^ (1 : ℝ)) *
          Real.log (2 * (N : ℝ)) ^ 2 := by
        rw [Real.rpow_one]
        ring
    _ = 2 * (N : ℝ) ^ (11999 / 6000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
        rw [← Real.rpow_add hNpos]
        norm_num

/-- Unweighted dyadic prime exponential sum `U_{R, N}(r) = ∑_{N < p ≤ 2 N} e(p r / R)`. -/
def unweightedPrimeGridSum (R N r : ℕ) : ℂ :=
  ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, ex ((p : ℝ) * (r : ℝ) / (R : ℝ))

private lemma norm_unweightedPrimeGridSum_le (R N r : ℕ) :
    ‖unweightedPrimeGridSum R N r‖ ≤ (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
  unfold unweightedPrimeGridSum
  calc
    ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, ex ((p : ℝ) * (r : ℝ) / (R : ℝ))‖
      ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, ‖ex ((p : ℝ) * (r : ℝ) / (R : ℝ))‖ :=
        norm_sum_le _ _
    _ = (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
        simp [norm_ex]

private lemma sum_norm_sq_unweightedPrimeGridSum {R N : ℕ} (hRN : 2 * N < R) :
    ∑ r ∈ range R, ‖unweightedPrimeGridSum R N r‖ ^ 2 =
      (R : ℝ) * (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
  have hR0 : 0 < R := by omega
  have h2N_le : 2 * N + 1 ≤ R := by omega
  set c : ℕ → ℂ := fun s => if N < s ∧ s.Prime then 1 else 0
  have hset : (Ioc N (2 * N)).filter Nat.Prime =
      (range (2 * N + 1)).filter (fun s => N < s ∧ s.Prime) := by
    ext s
    simp only [mem_filter, mem_Ioc, mem_range]
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, hp⟩,
      fun ⟨h1, h2, hp⟩ => ⟨⟨h2, by omega⟩, hp⟩⟩
  have hrew : ∀ r : ℕ, unweightedPrimeGridSum R N r =
      ∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * (r : ℝ) / (R : ℝ)) := by
    intro r
    unfold unweightedPrimeGridSum
    rw [hset, sum_filter]
    exact sum_congr rfl fun s _ => by dsimp [c]; split_ifs <;> simp
  have hpars := sum_normSq_eq hR0 h2N_le c
  have hlhs : ∑ r ∈ range R, ‖unweightedPrimeGridSum R N r‖ ^ 2 =
      ∑ r ∈ range R,
        Complex.normSq (∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * (r : ℝ) / (R : ℝ))) :=
    sum_congr rfl fun r _ => by rw [hrew r, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) =
      (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) := by
    rw [hset]
    have hterm : ∀ s ∈ range (2 * N + 1),
        Complex.normSq (c s) = if N < s ∧ s.Prime then (1 : ℝ) else 0 := by
      intro s _
      dsimp [c]
      by_cases hs : N < s ∧ s.Prime
      · simp [hs]
      · simp [hs]
    rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, hpars, hrhs]

/-- **Unconditional binary modulus-isospectral blowup under arbitrarily small minor-arc sup-norm:**
for every `η ∈ (0, 1]`, there exists `C_maj : ℕ` such that eventually for all `N : ℕ`, there is a
major-arc predicate `P_maj` on `range (5 * N)` of cardinality `≤ C_maj` such that for every target
`M : ℕ`, a modulus-isospectral spectrum `h_M` (`∀ r, ‖h_M r‖ = ‖U_{5N, N}(r)‖`) satisfies
`‖h_M r‖ ≤ η #P_N` at every minor-arc frequency `r ∈ (range (5 * N)).filter (¬ P_maj ·)`, yet has
binary minor-arc real part `≥ (1 / 2) #P_N` and `≥ (5 / 3) (log N) ((#P_N)² / (5 N))`. -/
theorem exists_small_sup_modulus_isospectral_binary_blowup {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C_maj : ℕ, ∀ᶠ N : ℕ in atTop, ∃ P_maj : ℕ → Prop,
      ((range (5 * N)).filter P_maj).card ≤ C_maj ∧
      ∀ M : ℕ, ∃ h_M : ℕ → ℂ,
        (∀ r : ℕ, ‖h_M r‖ = ‖unweightedPrimeGridSum (5 * N) N r‖) ∧
        (∀ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
          ‖h_M r‖ ≤ η * (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ)) ∧
        (1 / 2 : ℝ) * (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ≤
          ((1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
              h_M r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / ((5 * N : ℕ) : ℝ)))).re ∧
        (5 / 3 : ℝ) * Real.log (N : ℝ) *
            ((((Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ^ 2 / (5 * (N : ℝ))) ≤
          ((1 / ((5 * N : ℕ) : ℂ)) *
            ∑ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
              h_M r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / ((5 * N : ℕ) : ℝ)))).re := by
  obtain ⟨Q₀, W, _hW0, hoff⟩ := exists_off_major_arcs hη hη1
  obtain ⟨Cθ, hCθ0, Tθ, hTθ3, hθ_bound⟩ := _root_.RHTower.PrimeCells.exists_abs_theta_sub_le 1
  set W_nat : ℕ := ⌈W⌉₊
  set C_maj : ℕ := Q₀ * (3 * Q₀ + 1) * (10 * W_nat + 1)
  refine ⟨C_maj, ?_⟩
  filter_upwards [hoff,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop Tθ,
    tendsto_log_nat.eventually_ge_atTop (max (8 * Cθ + 1) ((C_maj : ℝ) + 1)),
    eventually_ge_atTop (max 4 (W_nat + 3))]
    with N hN_off hNTθ hL_max hN_ge
  have hL_Cθ : 8 * Cθ + 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL_max
  have hL_Cmaj : (C_maj : ℝ) + 1 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL_max
  have hN4 : 4 ≤ N := (le_max_left 4 (W_nat + 3)).trans hN_ge
  have hNW : W_nat + 3 ≤ N := (le_max_right 4 (W_nat + 3)).trans hN_ge
  have hWN : W ≤ (N : ℝ) := (Nat.le_ceil W).trans (by exact_mod_cast (show W_nat ≤ N by omega))
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h5N_pos : 0 < 5 * N := by omega
  have h5Nr_pos : (0 : ℝ) < ((5 * N : ℕ) : ℝ) := by exact_mod_cast h5N_pos
  set cnt : ℝ := (((Ioc N (2 * N)).filter Nat.Prime).card : ℝ)
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  set P_maj : ℕ → Prop := fun r =>
    ∃ q ∈ Icc 1 Q₀, ∃ a : ℤ,
      |(r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)| ≤ W / (N : ℝ)
  have hcard_maj : ((range (5 * N)).filter P_maj).card ≤ C_maj := by
    let Aset : Finset ℤ := Icc (-(Q₀ : ℤ)) (2 * (Q₀ : ℤ))
    let NatBox : ℕ × ℤ → Finset ℕ := fun qa =>
      let c : ℝ := ((5 * N : ℕ) : ℝ) * (qa.2 : ℝ) / (qa.1 : ℝ)
      Icc (⌊c - 5 * (W_nat : ℝ)⌋₊) (⌊c + 5 * (W_nat : ℝ)⌋₊)
    have hsub_boxes :
        (range (5 * N)).filter P_maj ⊆ ((Icc 1 Q₀) ×ˢ Aset).biUnion NatBox := by
      intro r hr
      obtain ⟨hr_range, q, hq_icc, a, hdist⟩ := mem_filter.mp hr
      have hr_lt : r < 5 * N := mem_range.mp hr_range
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq_icc
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hWN1 : W / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr hWN
      have hrat_lo : 0 ≤ (r : ℝ) / ((5 * N : ℕ) : ℝ) := by positivity
      have hrat_hi : (r : ℝ) / ((5 * N : ℕ) : ℝ) ≤ 1 :=
        (div_le_one h5Nr_pos).mpr (by exact_mod_cast hr_lt.le)
      obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
      have ha_mem : a ∈ Aset := by
        have haq_lo : -(1 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by linarith
        have haq_hi : (a : ℝ) / (q : ℝ) ≤ 2 := by linarith
        rw [le_div_iff₀ hq0] at haq_lo
        rw [div_le_iff₀ hq0] at haq_hi
        have hqQ_r : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ
        have ha_lo : -((Q₀ : ℤ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
        have ha_hi : (a : ℝ) ≤ ((2 * (Q₀ : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact mem_Icc.mpr ⟨by exact_mod_cast ha_lo, by exact_mod_cast ha_hi⟩
      rw [mem_biUnion]
      refine ⟨(q, a), mem_product.mpr ⟨hq_icc, ha_mem⟩, ?_⟩
      dsimp only [NatBox]
      set c : ℝ := ((5 * N : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)
      have hrc_abs : |(r : ℝ) - c| ≤ 5 * (W_nat : ℝ) := by
        have heq_rc :
            (r : ℝ) - c =
              ((5 * N : ℕ) : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)) := by
          dsimp only [c]
          field_simp [h5Nr_pos.ne', hq0.ne']
        rw [heq_rc, abs_mul, abs_of_pos h5Nr_pos]
        have h5N_eq : ((5 * N : ℕ) : ℝ) = 5 * (N : ℝ) := by push_cast; ring
        have hWW : W ≤ (W_nat : ℝ) := Nat.le_ceil W
        calc
          ((5 * N : ℕ) : ℝ) * |(r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)|
            ≤ (5 * (N : ℝ)) * (W / (N : ℝ)) := by
                rw [h5N_eq]
                exact mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = 5 * W := by field_simp [hN0.ne']
          _ ≤ 5 * (W_nat : ℝ) := by linarith
      obtain ⟨hrc1, hrc2⟩ := abs_le.mp hrc_abs
      rw [mem_Icc]
      refine ⟨?_, ?_⟩
      · by_cases hpos_lo : 0 ≤ c - 5 * (W_nat : ℝ)
        · have hfl : (⌊c - 5 * (W_nat : ℝ)⌋₊ : ℝ) ≤ c - 5 * (W_nat : ℝ) := Nat.floor_le hpos_lo
          have hle_r : (⌊c - 5 * (W_nat : ℝ)⌋₊ : ℝ) ≤ (r : ℝ) := by linarith
          exact_mod_cast hle_r
        · rw [Nat.floor_eq_zero.mpr (by linarith)]
          exact Nat.zero_le r
      · have hr_nn : 0 ≤ c + 5 * (W_nat : ℝ) := by
          have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        exact Nat.le_floor (by linarith)
    have hbox_card : ∀ qa ∈ (Icc 1 Q₀) ×ˢ Aset, (NatBox qa).card ≤ 10 * W_nat + 1 := by
      intro qa _
      dsimp only [NatBox]
      set c : ℝ := ((5 * N : ℕ) : ℝ) * (qa.2 : ℝ) / (qa.1 : ℝ)
      rw [Nat.card_Icc]
      by_cases hhi : 0 ≤ c + 5 * (W_nat : ℝ)
      · by_cases hlo : 0 ≤ c - 5 * (W_nat : ℝ)
        · have h1 : (⌊c + 5 * (W_nat : ℝ)⌋₊ : ℝ) ≤ c + 5 * (W_nat : ℝ) := Nat.floor_le hhi
          have h2 : c - 5 * (W_nat : ℝ) < (⌊c - 5 * (W_nat : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hdiff :
              (⌊c + 5 * (W_nat : ℝ)⌋₊ : ℝ) <
                (⌊c - 5 * (W_nat : ℝ)⌋₊ : ℝ) + (10 * (W_nat : ℝ) + 1) := by linarith
          have hdiff_nat :
              ⌊c + 5 * (W_nat : ℝ)⌋₊ < ⌊c - 5 * (W_nat : ℝ)⌋₊ + (10 * W_nat + 1) := by
            exact_mod_cast hdiff
          omega
        · rw [Nat.floor_eq_zero.mpr (by linarith)]
          have hc_le : c + 5 * (W_nat : ℝ) < 10 * (W_nat : ℝ) := by linarith
          have hfl : (⌊c + 5 * (W_nat : ℝ)⌋₊ : ℝ) ≤ c + 5 * (W_nat : ℝ) := Nat.floor_le hhi
          have hlt : (⌊c + 5 * (W_nat : ℝ)⌋₊ : ℝ) < (10 * W_nat : ℕ) := by
            push_cast; linarith
          have hlt_nat : ⌊c + 5 * (W_nat : ℝ)⌋₊ < 10 * W_nat := by exact_mod_cast hlt
          omega
      · rw [Nat.floor_eq_zero.mpr (by linarith),
          Nat.floor_eq_zero.mpr (by linarith : ¬ 0 ≤ c - 5 * (W_nat : ℝ))]
        omega
    have hA_card : Aset.card = 3 * Q₀ + 1 := by
      dsimp only [Aset]
      rw [Int.card_Icc]
      omega
    have hQ_card : (Icc 1 Q₀).card = Q₀ := by
      rw [Nat.card_Icc]
      omega
    calc
      ((range (5 * N)).filter P_maj).card
        ≤ (((Icc 1 Q₀) ×ˢ Aset).biUnion NatBox).card := card_le_card hsub_boxes
      _ ≤ ∑ qa ∈ (Icc 1 Q₀) ×ˢ Aset, (NatBox qa).card := card_biUnion_le
      _ ≤ ∑ _qa ∈ (Icc 1 Q₀) ×ˢ Aset, (10 * W_nat + 1) := sum_le_sum hbox_card
      _ = C_maj := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), card_product, hQ_card, hA_card]
  have hcnt_log_le : cnt * Real.log (N : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hNN : (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
    have hinc := _root_.RHTower.PrimeCells.abs_theta_increment_le hCθ0.le hTθ3 hθ_bound hNTθ hNN
    have hsum : Chebyshev.theta ((2 * N : ℕ) : ℝ) - Chebyshev.theta (N : ℝ) =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [← sum_Ioc_primeLog_eq (by omega : N ≤ 2 * N), sum_filter]
    have hc2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hsum, pow_one, hc2] at hinc
    have hhi_theta :
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) := by
      have h2 := (abs_le.mp hinc).2
      have herr : 2 * Cθ * (2 * (N : ℝ)) / Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
        rw [div_le_iff₀ hL0]
        nlinarith
      linarith
    have hlo_sum :
        cnt * Real.log (N : ℝ) ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
      dsimp only [cnt]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      have hp_gt : N < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact Real.log_le_log hN0 (by exact_mod_cast hp_gt.le)
    exact hlo_sum.trans hhi_theta
  have hminor_l2_ge :
      (1 / 2 : ℝ) * cnt ≤
        (1 / ((5 * N : ℕ) : ℝ)) *
          ∑ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
            ‖unweightedPrimeGridSum (5 * N) N r‖ ^ 2 := by
    have hCmaj_cnt : (C_maj : ℝ) * cnt ≤ (5 / 2 : ℝ) * (N : ℝ) := by
      have h1 : (C_maj : ℝ) * cnt ≤ Real.log (N : ℝ) * cnt :=
        mul_le_mul_of_nonneg_right (by linarith) hcnt0
      linarith [hcnt_log_le]
    have hmaj_l2_le :
        ∑ r ∈ (range (5 * N)).filter P_maj, ‖unweightedPrimeGridSum (5 * N) N r‖ ^ 2 ≤
          (5 / 2 : ℝ) * (N : ℝ) * cnt := by
      have hcard_r : (((range (5 * N)).filter P_maj).card : ℝ) ≤ (C_maj : ℝ) := by
        exact_mod_cast hcard_maj
      calc
        ∑ r ∈ (range (5 * N)).filter P_maj, ‖unweightedPrimeGridSum (5 * N) N r‖ ^ 2
          ≤ ∑ _r ∈ (range (5 * N)).filter P_maj, cnt ^ 2 :=
            sum_le_sum fun r _ =>
              pow_le_pow_left₀ (norm_nonneg _) (norm_unweightedPrimeGridSum_le (5 * N) N r) 2
        _ = (((range (5 * N)).filter P_maj).card : ℝ) * cnt ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (C_maj : ℝ) * cnt ^ 2 := mul_le_mul_of_nonneg_right hcard_r (sq_nonneg _)
        _ = ((C_maj : ℝ) * cnt) * cnt := by ring
        _ ≤ ((5 / 2 : ℝ) * (N : ℝ)) * cnt := mul_le_mul_of_nonneg_right hCmaj_cnt hcnt0
        _ = (5 / 2 : ℝ) * (N : ℝ) * cnt := by ring
    have hsplit := sum_filter_add_sum_filter_not (range (5 * N)) P_maj
      (fun r => ‖unweightedPrimeGridSum (5 * N) N r‖ ^ 2)
    rw [sum_norm_sq_unweightedPrimeGridSum (by omega : 2 * N < 5 * N)] at hsplit
    have h5N_eq : ((5 * N : ℕ) : ℝ) = 5 * (N : ℝ) := by push_cast; ring
    have hmin_raw :
        (5 / 2 : ℝ) * (N : ℝ) * cnt ≤
          ∑ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
            ‖unweightedPrimeGridSum (5 * N) N r‖ ^ 2 := by
      linarith
    rw [h5N_eq, le_mul_inv_iff₀' (by positivity : (0 : ℝ) < 5 * (N : ℝ))]
    linarith
  have hmain_ratio :
      (5 / 3 : ℝ) * Real.log (N : ℝ) * (cnt ^ 2 / (5 * (N : ℝ))) ≤ (1 / 2 : ℝ) * cnt := by
    have hrw :
        (5 / 3 : ℝ) * Real.log (N : ℝ) * (cnt ^ 2 / (5 * (N : ℝ))) =
          ((cnt * Real.log (N : ℝ)) * cnt) / (3 * (N : ℝ)) := by
      have h1 : (5 / 3 : ℝ) * Real.log (N : ℝ) * (cnt ^ 2 / (5 * (N : ℝ))) =
          (5 * Real.log (N : ℝ) * cnt ^ 2) / (15 * (N : ℝ)) := by ring
      rw [h1]
      exact (div_eq_div_iff (by positivity) (by positivity)).mpr (by ring)
    rw [hrw, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    calc
      (cnt * Real.log (N : ℝ)) * cnt ≤ ((3 / 2 : ℝ) * (N : ℝ)) * cnt :=
        mul_le_mul_of_nonneg_right hcnt_log_le hcnt0
      _ = (1 / 2 : ℝ) * cnt * (3 * (N : ℝ)) := by ring
  refine ⟨P_maj, hcard_maj, fun M => ?_⟩
  obtain ⟨h_M, hiso, _, hsup_trans, hre_eq⟩ :=
    exists_modulus_isospectral_binary_minorArc_saturation h5N_pos M
      ((range (5 * N)).filter (fun r => ¬ P_maj r)) (unweightedPrimeGridSum (5 * N) N)
  have hsup_U :
      ∀ r ∈ (range (5 * N)).filter (fun r => ¬ P_maj r),
        ‖unweightedPrimeGridSum (5 * N) N r‖ ≤ η * cnt := by
    intro r hr
    have hnot : ¬ P_maj r := (mem_filter.mp hr).2
    have hoff_r :
        ∀ q ∈ Icc 1 Q₀, ∀ a : ℤ,
          W / (N : ℝ) < |(r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / (q : ℝ)| := by
      intro q hq a
      by_contra hle
      push Not at hle
      exact hnot ⟨q, hq, a, hle⟩
    have hbound := hN_off ((r : ℝ) / ((5 * N : ℕ) : ℝ)) hoff_r
    have heq_sum :
        unweightedPrimeGridSum (5 * N) N r =
          ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            ex ((p : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ))) := by
      unfold unweightedPrimeGridSum
      exact sum_congr rfl fun p _ => by rw [mul_div_assoc]
    rw [heq_sum]
    exact hbound
  refine ⟨h_M, hiso, hsup_trans (η * cnt) hsup_U, ?_, ?_⟩
  · rw [hre_eq]
    exact hminor_l2_ge
  · rw [hre_eq]
    exact hmain_ratio.trans hminor_l2_ge

/-! ## §3. Midpoint-Centered Cosine-vs-Sine Energy Decomposition and Counterexample Criterion -/

private lemma ex_im (x : ℝ) : (ex x).im = Real.sin (2 * Real.pi * x) := by
  rw [ex, show (2 * (Real.pi : ℂ) * I * x) = ((2 * Real.pi * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- Midpoint-centered complex spectrum `Z_{R, M}(S, r) = S(r) e(-M r / (2 R))`. -/
def midpointCenteredSpectrum (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) : ℂ :=
  S r * ex (-((M : ℝ) * (r : ℝ) / (2 * (R : ℝ))))

/-- Real (midpoint-even cosine) component `C_{R, M}(S, r) = Re(S(r) e(-M r / (2 R)))`. -/
def midpointCosine (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) : ℝ :=
  (midpointCenteredSpectrum R M S r).re

/-- Imaginary (midpoint-odd sine) component `A_{R, M}(S, r) = Im(S(r) e(-M r / (2 R)))`. -/
def midpointSine (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) : ℝ :=
  (midpointCenteredSpectrum R M S r).im

/-- **Local midpoint `L²` sum identity:** `‖S(r)‖² = C_{R, M}(S, r)² + A_{R, M}(S, r)²`. -/
theorem norm_sq_eq_midpoint_cosine_add_sine (R M : ℕ) (S : ℕ → ℂ) (r : ℕ) :
    ‖S r‖ ^ 2 = midpointCosine R M S r ^ 2 + midpointSine R M S r ^ 2 := by
  have hnorm : ‖midpointCenteredSpectrum R M S r‖ = ‖S r‖ := by
    rw [midpointCenteredSpectrum, norm_mul, norm_ex, mul_one]
  rw [← hnorm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold midpointCosine midpointSine
  ring

/-- **Local binary Fourier difference identity:**
`Re(S(r)² e(-M r / R)) = C_{R, M}(S, r)² - A_{R, M}(S, r)²` (`R ≥ 1`). -/
theorem re_sq_mul_ex_eq_midpoint_cosine_sub_sine {R : ℕ} (_hR : 0 < R) (M : ℕ)
    (S : ℕ → ℂ) (r : ℕ) :
    (S r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re =
      midpointCosine R M S r ^ 2 - midpointSine R M S r ^ 2 := by
  have hsq :
      midpointCenteredSpectrum R M S r ^ 2 =
        S r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ))) := by
    unfold midpointCenteredSpectrum
    rw [mul_pow, sq (ex _), ← ex_add]
    congr 2
    rw [div_mul_eq_div_div]
    ring
  rw [← hsq, sq, Complex.mul_re]
  unfold midpointCosine midpointSine
  ring

/-- Subset binary Fourier real part as midpoint cosine-minus-sine `L²` energy (`R ≥ 1`). -/
theorem re_binary_fourier_eq_midpoint_cosine_sub_sine {R : ℕ} (hR : 0 < R) (M : ℕ)
    (S : ℕ → ℂ) (B : Finset ℕ) :
    ((1 / (R : ℂ)) * ∑ r ∈ B, S r ^ 2 * ex (-((M : ℝ) * (r : ℝ) / (R : ℝ)))).re =
      (1 / (R : ℝ)) *
        ∑ r ∈ B, (midpointCosine R M S r ^ 2 - midpointSine R M S r ^ 2) := by
  have hpre : (1 / (R : ℂ)) = ((1 / (R : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hpre]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1
  exact sum_congr rfl fun r _ => re_sq_mul_ex_eq_midpoint_cosine_sub_sine hR M S r

/-- Explicit midpoint-even prime cosine sum for even targets `M = 2 m` (`R ≥ 1`). -/
theorem midpointCosine_dyadicPrime_even_eq {R : ℕ} (_hR : 0 < R) (N m r : ℕ) :
    midpointCosine R (2 * m) (dyadicPrimeGridSum R N) r =
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
        Real.log (p : ℝ) * Real.cos (2 * Real.pi * (((p : ℝ) - (m : ℝ)) * (r : ℝ) / (R : ℝ))) := by
  unfold midpointCosine midpointCenteredSpectrum dyadicPrimeGridSum
  rw [sum_mul, Complex.re_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_assoc, ← ex_add]
  have harg :
      (p : ℝ) * (r : ℝ) / (R : ℝ) + -(((2 * m : ℕ) : ℝ) * (r : ℝ) / (2 * (R : ℝ))) =
        ((p : ℝ) - (m : ℝ)) * (r : ℝ) / (R : ℝ) := by
    push_cast
    rw [mul_assoc (2 : ℝ), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [harg]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ex_re]

/-- Explicit midpoint-odd prime sine sum for even targets `M = 2 m` (`R ≥ 1`). -/
theorem midpointSine_dyadicPrime_even_eq {R : ℕ} (_hR : 0 < R) (N m r : ℕ) :
    midpointSine R (2 * m) (dyadicPrimeGridSum R N) r =
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
        Real.log (p : ℝ) * Real.sin (2 * Real.pi * (((p : ℝ) - (m : ℝ)) * (r : ℝ) / (R : ℝ))) := by
  unfold midpointSine midpointCenteredSpectrum dyadicPrimeGridSum
  rw [sum_mul, Complex.im_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_assoc, ← ex_add]
  have harg :
      (p : ℝ) * (r : ℝ) / (R : ℝ) + -(((2 * m : ℕ) : ℝ) * (r : ℝ) / (2 * (R : ℝ))) =
        ((p : ℝ) - (m : ℝ)) * (r : ℝ) / (R : ℝ) := by
    push_cast
    rw [mul_assoc (2 : ℝ), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [harg]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ex_im]

/-- **Exact global midpoint equipartition characterization of vanishing dyadic Goldbach weight:**
for `4 N < R` and `M < R`, `dyadicGoldbachWeight N M = 0` if and only if the global midpoint-cosine
and midpoint-sine `L²` energies across `range R` are identically equal. -/
theorem dyadicGoldbachWeight_eq_zero_iff_midpoint_cosine_eq_sine_energy {R N M : ℕ}
    (hRN : 4 * N < R) (hMR : M < R) :
    dyadicGoldbachWeight N M = 0 ↔
      ∑ r ∈ range R, midpointCosine R M (dyadicPrimeGridSum R N) r ^ 2 =
        ∑ r ∈ range R, midpointSine R M (dyadicPrimeGridSum R N) r ^ 2 := by
  have hR0 : 0 < R := by omega
  have hRr_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR0
  have hfour := congrArg Complex.re (dyadicGoldbach_eq_grid_fourier hRN hMR)
  rw [Complex.ofReal_re,
    re_binary_fourier_eq_midpoint_cosine_sub_sine hR0 M (dyadicPrimeGridSum R N) (range R),
    sum_sub_distrib] at hfour
  rw [hfour, mul_eq_zero]
  have hinv_ne : (1 / (R : ℝ)) ≠ 0 := one_div_ne_zero hRr_pos.ne'
  simp only [hinv_ne, false_or, sub_eq_zero]

private lemma dyadicGoldbachWeight_nonneg (N M : ℕ) : 0 ≤ dyadicGoldbachWeight N M := by
  unfold dyadicGoldbachWeight
  refine sum_nonneg fun p₁ hp₁ => sum_nonneg fun p₂ hp₂ => ?_
  have hp₁_1 : (1 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (mem_filter.mp hp₁).2.one_lt.le
  have hp₂_1 : (1 : ℝ) ≤ (p₂ : ℝ) := by
    exact_mod_cast (mem_filter.mp (mem_filter.mp hp₂).1).2.one_lt.le
  exact mul_nonneg (Real.log_nonneg hp₁_1) (Real.log_nonneg hp₂_1)

/-- **Unconditional minor-arc midpoint-sine dominance criterion for dyadic Goldbach counterexamples:**
there exists `N_maj ≥ 1` such that for every `N ≥ N_maj` and every even target `M` with
`5 N ≤ 2 M ≤ 7 N`, if `M` is not a sum of two primes, then:
1. globally across `range (5 N)`, the midpoint-cosine and midpoint-sine `L²` energies of
   `dyadicPrimeGridSum (5 N) N` are identically equal; and
2. across the minor arcs `(range (5 N)).filter (· ∉ majorArcGrid N)`, the midpoint-odd sine `L²`
   energy strictly exceeds the midpoint-even cosine `L²` energy by at least `N / 12`. -/
theorem exists_minorArc_midpoint_sine_sub_cosine_ge_div_twelve_of_no_prime_pair :
    ∃ N_maj : ℕ, 1 ≤ N_maj ∧ ∀ N : ℕ, N_maj ≤ N →
      ∀ M : ℕ, Even M → 5 * N ≤ 2 * M → 2 * M ≤ 7 * N →
      (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = M) →
        (∑ r ∈ range (5 * N),
            midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 =
          ∑ r ∈ range (5 * N),
            midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2) ∧
        (N : ℝ) / 12 ≤
          (1 / (5 * (N : ℝ))) *
            ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              (midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
                midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2) := by
  obtain ⟨N₀, hmaj_ge⟩ :=
    exists_majorArc_re_ge_div_twelve exists_norm_sum_primeLog_majorArc_sub_le
  refine ⟨max N₀ 1, le_max_right _ _, fun N hN M hEven hlo hhi hnopair => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have h4N : 4 * N < 5 * N := by omega
  have hM_lt : M < 5 * N := by omega
  have h5N_pos : 0 < 5 * N := by omega
  have hgw_zero : dyadicGoldbachWeight N M = 0 := by
    by_contra hne
    have hpos : 0 < dyadicGoldbachWeight N M :=
      lt_of_le_of_ne (dyadicGoldbachWeight_nonneg N M) (Ne.symm hne)
    exact hnopair (dyadicGoldbachWeight_pos_imp_exists_prime_pair hpos)
  have hglob_eq :
      ∑ r ∈ range (5 * N),
          midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 =
        ∑ r ∈ range (5 * N),
          midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 :=
    (dyadicGoldbachWeight_eq_zero_iff_midpoint_cosine_eq_sine_energy h4N hM_lt).mp hgw_zero
  refine ⟨hglob_eq, ?_⟩
  have hmaj_lb := hmaj_ge N hN0 M hEven hlo hhi
  have hmaj_eq_cs :=
    re_binary_fourier_eq_midpoint_cosine_sub_sine h5N_pos M
      (dyadicPrimeGridSum (5 * N) N) (majorArcGrid N)
  rw [hmaj_eq_cs] at hmaj_lb
  have hfilter_maj :
      (range (5 * N)).filter (fun r : ℕ => r ∈ majorArcGrid N) = majorArcGrid N := by
    ext r
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨majorArcGrid_subset N h, h⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (range (5 * N))
    (fun r : ℕ => r ∈ majorArcGrid N)
    (fun r : ℕ =>
      midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
        midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2)
  rw [hfilter_maj, sum_sub_distrib, hglob_eq, sub_self] at hsplit
  have hneg_minor :
      ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
          (midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
            midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2) =
        ∑ r ∈ majorArcGrid N,
          (midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
            midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2) := by
    have hflip :
        ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
            (midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
              midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2) =
          -(∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              (midpointCosine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2 -
                midpointSine (5 * N) M (dyadicPrimeGridSum (5 * N) N) r ^ 2)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hflip]
    linarith
  have h5N_cast : ((5 * N : ℕ) : ℝ) = 5 * (N : ℝ) := by push_cast; ring
  rw [hneg_minor, ← h5N_cast]
  exact hmaj_lb

#print axioms halfFreqCoherentSpectrum_sq_mul_ex
#print axioms exists_modulus_isospectral_binary_minorArc_saturation
#print axioms norm_ternary_minorArc_of_modulus_isospectral_le
#print axioms exists_power_saving_ternary_minorArc_le_unconditional
#print axioms exists_small_sup_modulus_isospectral_binary_blowup
#print axioms re_binary_fourier_eq_midpoint_cosine_sub_sine
#print axioms midpointCosine_dyadicPrime_even_eq
#print axioms midpointSine_dyadicPrime_even_eq
#print axioms dyadicGoldbachWeight_eq_zero_iff_midpoint_cosine_eq_sine_energy
#print axioms exists_minorArc_midpoint_sine_sub_cosine_ge_div_twelve_of_no_prime_pair

end
end GaloisForLFunctions.Goldbach.CircleMethod
