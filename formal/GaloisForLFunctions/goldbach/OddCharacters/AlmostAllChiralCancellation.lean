import GaloisForLFunctions.goldbach.OddCharacters.ChiralPolarization
import GaloisForLFunctions.goldbach.OddCharacters.OffDiagonalPowerSavingHS
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingCharacterPrimes
import GaloisForLFunctions.goldbach.CircleMethod.GoldbachExceptionalSetEngine
import GaloisForLFunctions.goldbach.LiLiu.RepresentationBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unconditional Smoothed Hardy–Littlewood Asymptotic, Almost-All Chiral Cancellation, and Central Prime-Pair Count

Bridging the unconditional Stage-2 discrete circle method (`PowerSavingCharacterPrimes`,
`TruncatedSingularSeries`, `MinorArcL2Obstruction`, `GoldbachExceptionalSetEngine`) with the
unconditional Li–Liu chiral Hardy-operator polarization (`ChiralPolarization`) and prime-power
removal (`LiLiu.RepresentationBound`) removes `eventualDirichletGRH`, `hypothesisS`, and
`hypothesisR` on almost all even moduli with polynomial power saving in both the error threshold and
the exceptional-set size:

1. **Exact singular-series identification and power-saving Ramanujan truncation**
   (`singularSeries_eq_hardyLittlewoodSingularSeries`,
   `exists_abs_truncatedRamanujan_sub_singularSeries_le`):
   for every even integer `M ≥ 2`, `LiLiu.singularSeries M` coincides with the infinite Ramanujan
   series `BezoutValuationIncidence.hardyLittlewoodSingularSeries M`, and truncating at
   `Q = ⌊N^(1 / 3000)⌋₊` approximates `LiLiu.singularSeries M` to within `N^(-1 / 35000)` uniformly
   across all even `2 ≤ M ≤ 4 N`.

2. **Unconditional power-saving smoothed Hardy–Littlewood asymptotic**
   (`exists_smoothed_goldbach_asymptotic_exceptional_set`):
   for every `φ : TestWeight`, there exists `C_φ > 0` such that for all `X ≥ 1`,
   `#{M ∈ [4, X] : Even M ∧ |correlation φ M - φ.mass * singularSeries M| > M^(-1 / 40000)}
     ≤ C_φ * X^(9999 / 10000)`.

3. **Unconditional almost-all chiral spectral cancellation for `unconditionalHardyOperator`**
   (`exists_almost_all_chiral_cancellation`):
   for every left-chiral `ψ : CentralProfile` (`∃ x, ψ x ≠ 0`) and closed Stage-2 substrip
   `[a, b] ⊂ (59987 / 160000, 1 / 2)`, all even `4 ≤ M ≤ X` outside at most `C_ψ * X^(9999 / 10000)`
   exceptions satisfy
   `|2 * (⟪chiralHardyVector ψ M _ hab, unconditionalHardyOperator _ ha hab.le hb
       (chiralHardyVector ψ.reflect M _ hab)⟫_ℂ).re| ≤ (M : ℝ) ^ (-(1 / 40000 : ℝ))`.

4. **Unconditional quantitative central prime-pair count on almost all even targets**
   (`exists_centralPrimePairs_count_exceptional_set`):
   for every `φ : TestWeight`, all even `4 ≤ M ≤ X` outside at most `C'_φ * X^(9999 / 10000)`
   exceptions satisfy
   `φ.mass / 4 * singularSeries M * M / (Real.log M) ^ 2 ≤ (centralPrimePairs M).card`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Filter MeasureTheory ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open GaloisForLFunctions.BezoutValuationIncidence
open GaloisForLFunctions.BiScaleUncertainty
open GaloisForLFunctions.TransHorizonIncidenceMechanics
open GaloisForLFunctions.Goldbach.LiLiu
open GaloisForLFunctions.Goldbach.MajorArcs
open GaloisForLFunctions.Goldbach.CircleMethod
open scoped BigOperators Classical Topology ContDiff InnerProductSpace NNReal

noncomputable section
set_option autoImplicit false

/-! ## §1. Exact Singular-Series Identity and Power-Saving Ramanujan Truncation -/

/-- For every even integer `M ≥ 1`, the Euler-product Goldbach singular series
`LiLiu.singularSeries M = 2 C₂ ∏_{p ∣ M, p > 2} (p - 1) / (p - 2)` coincides identically with the
infinite Ramanujan series `hardyLittlewoodSingularSeries M = ∑' q, μ(q)² c_q(M) / φ(q)²`. -/
theorem singularSeries_eq_hardyLittlewoodSingularSeries {M : ℕ} (hM : 1 ≤ M) (heven : Even M) :
    singularSeries M = hardyLittlewoodSingularSeries M := by
  let twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hC2 : HasProd twinPrimeFactor twinPrimeConstant := by
    simpa only [twinPrimeConstant_eq_singularSeries] using hasProd_twinPrimeFactor
  have hp_odd : ∀ p : {p // p ∈ oddFactors M}, p.1.Prime := fun p => by
    have hm : p.1 ∈ M.primeFactors.filter (2 < ·) := p.2
    exact (Nat.mem_primeFactors.mp (mem_filter.mp hm).1).1
  let emb : {p // p ∈ oddFactors M} ↪ Nat.Primes :=
    ⟨fun p => ⟨p.1, hp_odd p⟩,
     fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  let sM : Finset Nat.Primes := (oddFactors M).attach.map emb
  let oddMult : Nat.Primes → ℝ := fun p =>
    if (p : ℕ) ∈ oddFactors M then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
  have hnot_sM : ∀ p : Nat.Primes, p ∉ sM → oddMult p = 1 := by
    intro p hp
    dsimp only [oddMult]
    rw [if_neg]
    intro hmem
    exact hp (mem_map.mpr ⟨⟨p.1, hmem⟩, mem_attach _ _, Subtype.ext rfl⟩)
  have hprod_sM : ∏ p ∈ sM, oddMult p = ∏ p ∈ oddFactors M, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp only [sM]
    rw [prod_map]
    calc
      ∏ x ∈ (oddFactors M).attach, oddMult (emb x)
        = ∏ x ∈ (oddFactors M).attach, (((x.1 : ℝ) - 1) / ((x.1 : ℝ) - 2)) := by
            refine prod_congr rfl fun x _ => ?_
            simp only [oddMult, emb, Function.Embedding.coeFn_mk, if_pos x.2]
      _ = ∏ p ∈ oddFactors M, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
            prod_attach (oddFactors M) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hOdd : HasProd oddMult (∏ p ∈ oddFactors M, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    rw [← hprod_sM]
    exact hasProd_prod_of_ne_finset_one hnot_sM
  have hcomb :
      HasProd (fun p : Nat.Primes =>
          ((if p = twoPrime then (2 : ℝ) else 1) * twinPrimeFactor p) * oddMult p)
        (singularSeries M) := by
    unfold singularSeries
    exact ((hasProd_ite_eq twoPrime (2 : ℝ)).mul hC2).mul hOdd
  refine (hcomb.congr_fun ?_).unique (hasProd_hardyLittlewoodSingularSeries hM)
  intro p
  have h2dvd : 2 ∣ M := even_iff_two_dvd.mp heven
  by_cases hp2 : p = twoPrime
  · subst hp2
    have h2not : (2 : ℕ) ∉ oddFactors M := by
      simp [oddFactors]
    dsimp only [oddMult, twinPrimeFactor, twoPrime]
    rw [if_pos rfl, if_pos rfl, if_neg h2not,
      GaloisForLFunctions.BiScaleUncertainty.ramanujanLagWeight_prime Nat.prime_two, if_pos h2dvd]
    norm_num
  · have hp_ne2 : (p : ℕ) ≠ 2 := fun h => hp2 (Subtype.ext h)
    have hp_gt2 : 2 < (p : ℕ) := lt_of_le_of_ne p.prop.two_le (Ne.symm hp_ne2)
    have hpr_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith only [hpr_gt2]
    have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith only [hpr_gt2]
    dsimp only [oddMult, twinPrimeFactor]
    rw [if_neg hp2, if_neg hp_ne2, one_mul,
      GaloisForLFunctions.BiScaleUncertainty.ramanujanLagWeight_prime p.prop]
    by_cases hdiv : (p : ℕ) ∣ M
    · have hmem : (p : ℕ) ∈ oddFactors M :=
        mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p.prop, hdiv, by omega⟩, hp_gt2⟩
      rw [if_pos hmem, if_pos hdiv]
      field_simp [hp1_ne, hp2_ne]
      ring
    · have hnot : (p : ℕ) ∉ oddFactors M := fun hm =>
        hdiv (Nat.dvd_of_mem_primeFactors (mem_filter.mp hm).1)
      rw [if_neg hnot, if_neg hdiv]
      field_simp [hp1_ne]
      ring

private lemma ramanujanTerm_re_eq_singularSeriesTerm {q : ℕ} (hq : 1 ≤ q) (M : ℕ) :
    ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ramanujanSum q M).re =
      singularSeriesTerm M q := by
  have hq0 : 0 < q := by omega
  have hreal :
      ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ramanujanSum q M) =
        (((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          (ramanujanInt q M : ℝ) : ℝ) : ℂ) := by
    rw [ramanujanSum_eq_ramanujanInt hq0 M]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_re]
  unfold singularSeriesTerm
  have hram : (ramanujanInt q M : ℝ) = ramanujanLagWeight M q := by
    rw [ramanujanLagWeight_eq_ramanujanLagCoefficient, ramanujanLagCoefficient_eq_gcd_divisor_sum,
      Nat.gcd_comm]
    unfold ramanujanInt
    push_cast
    refine sum_congr rfl fun d _ => ?_
    rfl
  rw [hram, mul_comm]
  congr 1
  rw [RHTower.Sieve.sqfreeTotientInv_apply]
  by_cases hsq : Squarefree q
  · rw [if_pos hsq]
    have hmu : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    rw [hmu, sq, div_div]
  · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma sum_sqrt_div_sub_one_sq_le_four (Q : ℕ) :
    ∑ n ∈ Icc 3 Q, Real.sqrt (n : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ 4 := by
  have haux : ∀ m : ℕ,
      ∑ n ∈ Icc 3 (m + 2), Real.sqrt (n : ℝ) / ((n : ℝ) - 1) ^ 2 ≤
        4 - 4 / Real.sqrt ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero =>
        rw [Icc_eq_empty (by omega), sum_empty]
        simp
    | succ m ih =>
        have hnotMem : m + 3 ∉ Icc 3 (m + 2) := by simp only [mem_Icc]; omega
        have hIcc : Icc 3 (m + 1 + 2) = insert (m + 3) (Icc 3 (m + 2)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert hnotMem]
        set a : ℝ := (m : ℝ) + 1
        have ha1 : 1 ≤ a := by dsimp only [a]; linarith only [Nat.cast_nonneg (α := ℝ) m]
        have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
        have ha1_pos : 0 < a + 1 := by linarith only [ha0]
        have hcast3 : ((m + 3 : ℕ) : ℝ) = a + 2 := by dsimp only [a]; push_cast; ring
        have hcast2 : (((m + 1 : ℕ) : ℝ) + 1) = a + 1 := by dsimp only [a]; push_cast; ring
        rw [hcast3, hcast2, show (a + 2) - 1 = a + 1 by ring]
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
        have hsa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1_pos
        have hdiff_eq : 4 / Real.sqrt a - 4 / Real.sqrt (a + 1) =
            4 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) := by
          have hden : 0 < Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a) := by
            positivity
          rw [div_sub_div _ _ hsa.ne' hsa1.ne',
            div_eq_div_iff (mul_ne_zero hsa.ne' hsa1.ne') hden.ne']
          have hsq_diff :
              (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
            calc
              (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)
                = Real.sqrt (a + 1) ^ 2 - Real.sqrt a ^ 2 := by ring
              _ = (a + 1) - a := by rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0.le]
              _ = 1 := by ring
          calc
            (4 * Real.sqrt (a + 1) - Real.sqrt a * 4) *
                (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))
              = 4 * ((Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)) *
                  (Real.sqrt a * Real.sqrt (a + 1)) := by ring
            _ = 4 * (Real.sqrt a * Real.sqrt (a + 1)) := by rw [hsq_diff]; ring
        have hstep : Real.sqrt (a + 2) / (a + 1) ^ 2 ≤
            4 / Real.sqrt a - 4 / Real.sqrt (a + 1) := by
          rw [hdiff_eq,
            div_le_div_iff₀ (sq_pos_of_pos ha1_pos)
              (by positivity :
                0 < Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))]
          have hle_s : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith only [ha0])
          have hb1 : Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a) ≤ 2 * (a + 1) := by
            calc
              Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a)
                ≤ Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt (a + 1)) :=
                  mul_le_mul hle_s (by linarith only [hle_s]) (by positivity) hsa1.le
              _ = 2 * Real.sqrt (a + 1) ^ 2 := by ring
              _ = 2 * (a + 1) := by rw [Real.sq_sqrt ha1_pos.le]
          have hb2 : Real.sqrt (a + 2) * Real.sqrt (a + 1) ≤ 2 * (a + 1) := by
            rw [← Real.sqrt_mul (by linarith only [ha0])]
            refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
            nlinarith only [ha1]
          calc
            Real.sqrt (a + 2) *
                (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))
              = (Real.sqrt (a + 2) * Real.sqrt (a + 1)) *
                  (Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a)) := by ring
            _ ≤ (2 * (a + 1)) * (2 * (a + 1)) :=
                mul_le_mul hb2 hb1 (by positivity) (by positivity)
            _ = 4 * (a + 1) ^ 2 := by ring
        linarith only [ih, hstep]
  by_cases hQ2 : 2 ≤ Q
  · have hQm : Q = (Q - 2) + 2 := by omega
    rw [hQm]
    have htel := haux (Q - 2)
    have hpos : 0 ≤ 4 / Real.sqrt (((Q - 2 : ℕ) : ℝ) + 1) :=
      div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith only [htel, hpos]
  · rw [Icc_eq_empty (by omega), sum_empty]
    norm_num

private lemma abs_singularSeriesTerm_eq_prod_primes {M q : ℕ} (hsq : Squarefree q) :
    |singularSeriesTerm M q| =
      ∏ p ∈ q.primeFactors,
        (if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero hsq.ne_zero
  have hprod_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
  have hind : ∀ (t : Finset ℕ), (∀ p ∈ t, p.Prime) →
      |singularSeriesTerm M (∏ p ∈ t, p)| =
        ∏ p ∈ t, (if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp [singularSeriesTerm_one]
    | @insert p s hp_notMem ih =>
        intro hs
        have hp : p.Prime := hs p (mem_insert_self p s)
        have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
        have hnp : ¬ p ∣ ∏ r ∈ s, r := by
          rw [hp.prime.dvd_finsetProd_iff]
          rintro ⟨r, hr, hpr⟩
          exact hp_notMem (((hs' r hr).dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
        have hcop : p.Coprime (∏ r ∈ s, r) := hp.coprime_iff_not_dvd.mpr hnp
        rw [prod_insert hp_notMem, prod_insert hp_notMem,
          singularSeriesTerm_mul_of_coprime M hcop, abs_mul, ih hs']
        congr 1
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          linarith only [this]
        unfold singularSeriesTerm
        rw [GaloisForLFunctions.BiScaleUncertainty.ramanujanLagWeight_prime hp,
          RHTower.Sieve.sqfreeTotientInv_apply,
          if_pos hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        by_cases hpM : p ∣ M
        · rw [if_pos hpM, if_pos hpM]
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
          have hval : ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1) / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) := by
            field_simp [hp1_ne]
          rw [hval, abs_of_pos (one_div_pos.mpr hp1_pos)]
        · rw [if_neg hpM, if_neg hpM]
          have hval : (-1 : ℝ) * (1 / ((p : ℝ) - 1) / ((p : ℝ) - 1)) =
              -(1 / ((p : ℝ) - 1) ^ 2) := by
            rw [div_div, ← sq]; ring
          rw [hval, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hp1_pos))]
  conv_lhs => rw [← hprod_eq]
  exact hind q.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)

private lemma prod_dvd_of_primes_dvd_local (M : ℕ) :
    ∀ (U : Finset ℕ), (∀ p ∈ U, p.Prime ∧ p ∣ M) → (∏ p ∈ U, p) ∣ M := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hp_notMem ih =>
      intro hU
      have hp : p.Prime := (hU p (mem_insert_self p s)).1
      have hpM : p ∣ M := (hU p (mem_insert_self p s)).2
      have hs : ∀ r ∈ s, r.Prime ∧ r ∣ M := fun r hr => hU r (mem_insert_of_mem hr)
      have hnp : ¬ p ∣ ∏ r ∈ s, r := by
        rw [hp.prime.dvd_finsetProd_iff]
        rintro ⟨r, hr, hpr⟩
        exact hp_notMem (((hs r hr).1.dvd_iff_eq hp.ne_one).mp hpr ▸ hr)
      rw [prod_insert hp_notMem]
      exact (hp.coprime_iff_not_dvd.mpr hnp).mul_dvd_of_dvd_of_dvd hpM (ih hs)

/-- **Uniform power-saving convergence of the truncated Ramanujan singular series to
`LiLiu.singularSeries`:** for all sufficiently large `N` and all even `2 ≤ M ≤ 4 N`,
truncating `∑_{1 ≤ q ≤ ⌊N^(1/3000)⌋₊} (μ(q)² / φ(q)²) c_q(M)` differs from `singularSeries M` by
at most `N^(-1 / 35000)`. -/
theorem exists_abs_truncatedRamanujan_sub_singularSeries_le :
    ∃ N_ss : ℕ, ∀ N : ℕ, N_ss ≤ N → ∀ M : ℕ, Even M → 2 ≤ M → M ≤ 4 * N →
      |(∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M).re -
        singularSeries M| ≤
        (N : ℝ) ^ (-(1 / 35000 : ℝ)) := by
  have hlim : ∀ᶠ N : ℕ in atTop,
      2 ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ ∧
        Real.exp 15000 + 1 ≤ Real.log (N : ℝ) / 30000 ∧
          ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
              Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤
            (N : ℝ) ^ (-(1 / 35000 : ℝ)) := by
    have ht_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 3000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hevQ : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
      ht_rpow.eventually_ge_atTop 4
    have hev_log : ∀ᶠ N : ℕ in atTop, Real.exp 15000 + 1 ≤ Real.log (N : ℝ) / 30000 := by
      have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [ht_log.eventually_ge_atTop (30000 * (Real.exp 15000 + 1))] with N hN
      linarith only [hN]
    have ht_grow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 210000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hev_small : ∀ᶠ N : ℕ in atTop,
        (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2 ≤
          (N : ℝ) ^ (1 / 210000 : ℝ) :=
      ht_grow.eventually_ge_atTop ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2)
    filter_upwards [hevQ, hev_log, hev_small, eventually_ge_atTop 1] with N hQ4 hlogK hsm hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    have hQ2 : 2 ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ :=
      (show 2 = ⌊(2 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono (by linarith only [hQ4])
    refine ⟨hQ2, hlogK, ?_⟩
    have hQ_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3000 : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 3000 : ℝ))
      linarith only [hlt, hQ4]
    have hsqrtQ :
        (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) := by
      have hsq_eq : Real.sqrt ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 3000 : ℝ)) =
          (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_eq_rpow ((N : ℝ) ^ (1 / 3000 : ℝ)), ← Real.rpow_mul hNr.le]
        norm_num
        ring
      rw [← hsq_eq]
      exact Real.sqrt_le_sqrt hQ_half
    have hC0_nn : 0 ≤ 3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 4).le)
        (Real.rpow_nonneg (by norm_num) _)
    calc
      ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
          Real.sqrt (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ)
        ≤ ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ)) /
            ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hC0_nn (Real.rpow_nonneg hNr.le _))
            (div_pos (Real.rpow_pos_of_pos hNr _) (Real.sqrt_pos.mpr zero_lt_two)) hsqrtQ
      _ = ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2) *
            ((N : ℝ) ^ (2 / 15000 : ℝ) / (N : ℝ) ^ (1 / 6000 : ℝ)) := by
          rw [div_div_eq_mul_div]
          ring
      _ = ((3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * Real.sqrt 2) *
            (N : ℝ) ^ (-(1 / 30000 : ℝ)) := by
          rw [← Real.rpow_sub hNr]
          congr 2
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 210000 : ℝ) * (N : ℝ) ^ (-(1 / 30000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsm (Real.rpow_nonneg hNr.le _)
      _ = (N : ℝ) ^ (-(1 / 35000 : ℝ)) := by
          rw [← Real.rpow_add hNr]
          congr 1
          norm_num
  obtain ⟨N_ss, hN_ss⟩ := eventually_atTop.mp hlim
  refine ⟨max N_ss 1, fun N hN M hMeven hM2 hM4N => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hQ2, hlogK, htail_le⟩ := hN_ss N ((le_max_left _ _).trans hN)
  set Q : ℕ := ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊
  have hQr_pos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hsqrtQ_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQr_pos
  rw [singularSeries_eq_hardyLittlewoodSingularSeries hM1 hMeven]
  have hre_sum :
      (∑ q ∈ Icc 1 Q,
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
            ramanujanSum q M).re =
        ∑ q ∈ range (Q + 1), singularSeriesTerm M q := by
    rw [Complex.re_sum]
    have hIcc : ∑ q ∈ Icc 1 Q,
        ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
          ramanujanSum q M).re =
        ∑ q ∈ Icc 1 Q, singularSeriesTerm M q :=
      sum_congr rfl fun q hq => ramanujanTerm_re_eq_singularSeriesTerm (mem_Icc.mp hq).1 M
    rw [hIcc]
    have hrange : range (Q + 1) = insert 0 (Icc 1 Q) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp), singularSeriesTerm_zero, zero_add]
  rw [hre_sum]
  have hsum_norm : Summable (fun q => ‖singularSeriesTerm M q‖) :=
    summable_singularSeriesTerm hM1
  have hsum_term : Summable (singularSeriesTerm M) := hsum_norm.of_norm
  have hlow : HasSum (fun q : ℕ => if q ≤ Q then singularSeriesTerm M q else 0)
      (∑ q ∈ range (Q + 1), singularSeriesTerm M q) := by
    have h1 : HasSum (fun q : ℕ => if q ≤ Q then singularSeriesTerm M q else 0)
        (∑ q ∈ range (Q + 1), if q ≤ Q then singularSeriesTerm M q else 0) :=
      hasSum_sum_of_ne_finset_zero fun q hq =>
        if_neg (by simp only [mem_range] at hq; omega)
    have h2 : (∑ q ∈ range (Q + 1), if q ≤ Q then singularSeriesTerm M q else 0) =
        ∑ q ∈ range (Q + 1), singularSeriesTerm M q :=
      sum_congr rfl fun q hq => if_pos (by simp only [mem_range] at hq; omega)
    rwa [h2] at h1
  have hrem : HasSum (fun q : ℕ => if Q < q then singularSeriesTerm M q else 0)
      (hardyLittlewoodSingularSeries M - ∑ q ∈ range (Q + 1), singularSeriesTerm M q) := by
    refine (hsum_term.hasSum.sub hlow).congr_fun fun q => ?_
    by_cases hq : q ≤ Q
    · simp [hq, not_lt.mpr hq]
    · simp [hq, lt_of_not_ge hq]
  rw [abs_sub_comm]
  refine (le_of_tendsto' hrem.abs fun F => (abs_sum_le_sum_abs _ _).trans ?_).trans htail_le
  have hite_abs :
      ∑ q ∈ F, |if Q < q then singularSeriesTerm M q else 0| =
        ∑ q ∈ F, if Q < q then |singularSeriesTerm M q| else 0 :=
    sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [hite_abs]
  set Q_max : ℕ := max Q (F.sup id)
  have hQ_max2 : 2 ≤ Q_max := hQ2.trans (le_max_left _ _)
  let fM : ℕ → ℝ := fun p => if p ∣ M then (1 : ℝ) / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2
  have hfM_nn : ∀ p : ℕ, 0 ≤ fM p := fun p => by
    rcases p with _ | _ | k
    · have h0not : ¬ (0 ∣ M) := by
        intro h; have := zero_dvd_iff.mp h; omega
      simp [fM, h0not]
    · dsimp only [fM]; split_ifs <;> norm_num
    · have hk : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      dsimp only [fM]; split_ifs <;> positivity
  have hF_le :
      ∑ q ∈ F, (if Q < q then |singularSeriesTerm M q| else 0) ≤
        ∑ q ∈ (Icc 1 Q_max).filter (fun q => Q < q ∧ Squarefree q),
          |singularSeriesTerm M q| := by
    rw [← sum_filter]
    have hsplit_sq :
        ∑ q ∈ F.filter (fun q => Q < q), |singularSeriesTerm M q| =
          ∑ q ∈ F.filter (fun q => Q < q ∧ Squarefree q), |singularSeriesTerm M q| := by
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases hsq : Squarefree q
      · simp [hsq]
      · have hz : singularSeriesTerm M q = 0 := by
          unfold singularSeriesTerm
          rw [RHTower.Sieve.sqfreeTotientInv_apply, if_neg hsq, zero_div, mul_zero]
        simp [hsq, hz]
    rw [hsplit_sq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro q hq
    rcases mem_filter.mp hq with ⟨hqF, hqQ, hsq⟩
    have hq_le : q ≤ Q_max := (Finset.le_sup (f := id) hqF).trans (le_max_right _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hq_le⟩, hqQ, hsq⟩
  have hpow_le :
      ∑ q ∈ (Icc 1 Q_max).filter (fun q => Q < q ∧ Squarefree q),
          |singularSeriesTerm M q| ≤
        (∏ p ∈ (Icc 2 Q_max).filter Nat.Prime, (1 + Real.sqrt (p : ℝ) * fM p)) /
          Real.sqrt (Q : ℝ) := by
    set P_max := (Icc 2 Q_max).filter Nat.Prime
    rw [Finset.prod_one_add, sum_div]
    have hinj_pf :
        ∑ q ∈ (Icc 1 Q_max).filter (fun q => Q < q ∧ Squarefree q),
            |singularSeriesTerm M q| ≤
          ∑ t ∈ P_max.powerset.filter (fun t => Q < ∏ p ∈ t, p),
            ∏ p ∈ t, fM p := by
      let S_q := (Icc 1 Q_max).filter (fun q => Q < q ∧ Squarefree q)
      have h_eq : ∑ q ∈ S_q, |singularSeriesTerm M q| =
          ∑ q ∈ S_q, ∏ p ∈ q.primeFactors, fM p :=
        sum_congr rfl fun q hq => abs_singularSeriesTerm_eq_prod_primes (mem_filter.mp hq).2.2
      have h_inj : ∀ q₁ ∈ S_q, ∀ q₂ ∈ S_q, q₁.primeFactors = q₂.primeFactors → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        have hsq₁ := (mem_filter.mp hq₁).2.2
        have hsq₂ := (mem_filter.mp hq₂).2.2
        rw [← Nat.prod_primeFactors_of_squarefree hsq₁, heq,
          Nat.prod_primeFactors_of_squarefree hsq₂]
      have himg :
          ∑ t ∈ S_q.image Nat.primeFactors, (∏ p ∈ t, fM p) =
            ∑ q ∈ S_q, (∏ p ∈ q.primeFactors, fM p) := sum_image h_inj
      rw [h_eq, ← himg]
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ =>
        Finset.prod_nonneg fun p _ => hfM_nn p)
      rcases mem_image.mp ht with ⟨q, hq, rfl⟩
      rcases mem_filter.mp hq with ⟨hqI, hqQ, hsq⟩
      refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_, ?_⟩
      · rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le,
          (Nat.le_of_dvd (mem_Icc.mp hqI).1 hp_dvd).trans (mem_Icc.mp hqI).2⟩, hp_pr⟩
      · rwa [Nat.prod_primeFactors_of_squarefree hsq]
    refine hinj_pf.trans ((sum_le_sum fun t ht => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        div_nonneg (Finset.prod_nonneg fun p _ =>
          mul_nonneg (Real.sqrt_nonneg _) (hfM_nn p))
          hsqrtQ_pos.le))
    have ht_gt : (Q : ℝ) < ((∏ p ∈ t, p : ℕ) : ℝ) := by
      exact_mod_cast (mem_filter.mp ht).2
    have h1le_w : 1 ≤ (∏ p ∈ t, Real.sqrt (p : ℝ)) / Real.sqrt (Q : ℝ) := by
      rw [one_le_div hsqrtQ_pos]
      have hps : Real.sqrt (((∏ p ∈ t, p : ℕ) : ℝ)) = ∏ p ∈ t, Real.sqrt (p : ℝ) := by
        push_cast
        exact Finset.prod_hom_rel (s := t) (r := fun x y => Real.sqrt x = y) Real.sqrt_one
          (fun a b c hbc => by rw [← hbc, Real.sqrt_mul (Nat.cast_nonneg a)])
      rw [← hps]
      exact Real.sqrt_le_sqrt ht_gt.le
    rw [Finset.prod_mul_distrib]
    calc
      ∏ p ∈ t, fM p
        ≤ ((∏ p ∈ t, Real.sqrt (p : ℝ)) / Real.sqrt (Q : ℝ)) * ∏ p ∈ t, fM p :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => hfM_nn p) h1le_w
      _ = ((∏ p ∈ t, Real.sqrt (p : ℝ)) * ∏ p ∈ t, fM p) / Real.sqrt (Q : ℝ) := by ring
  set K : ℕ := ⌊Real.log (N : ℝ) / 30000⌋₊
  have hK_ge : Real.exp 15000 ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (N : ℝ) / 30000)
    linarith only [hlogK, hlt]
  have hK_le : (K : ℝ) ≤ Real.log (N : ℝ) / 30000 :=
    Nat.floor_le (le_trans (add_nonneg (Real.exp_pos 15000).le zero_le_one) hlogK)
  have hnon :
      ∏ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          (1 + Real.sqrt (p : ℝ) * fM p) ≤ 3 * Real.exp 4 := by
    have h2not : 2 ∉ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M) := by
      simp only [mem_filter]
      rintro ⟨_, h2M⟩
      exact h2M (even_iff_two_dvd.mp hMeven)
    have hsub_Icc : ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M) ⊆ Icc 3 Q_max := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpP, _⟩
      have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hpP).1).1
      have hpQ : p ≤ Q_max := (mem_Icc.mp (mem_filter.mp hpP).1).2
      have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp)
      exact mem_Icc.mpr ⟨by omega, hpQ⟩
    have hrw : ∀ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
        1 + Real.sqrt (p : ℝ) * fM p = 1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      intro p hp
      dsimp only [fM]
      rw [if_neg (mem_filter.mp hp).2, mul_one_div]
    have hexp_le :
        ∏ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
            (1 + Real.sqrt (p : ℝ) * fM p) ≤
          Real.exp (∑ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
            Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [prod_congr rfl hrw]
      refine (prod_le_prod
        (fun p _ => add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))
        fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _).trans_eq
        (Real.exp_sum _ _).symm
    have hsum4 :
        ∑ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
            Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 :=
      (sum_le_sum_of_subset_of_nonneg hsub_Icc
        fun _ _ _ => div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)).trans
        (sum_sqrt_div_sub_one_sq_le_four Q_max)
    have hexp4 := Real.exp_le_exp.mpr hsum4
    have hexp_pos := Real.exp_pos 4
    linarith only [hexp_le, hexp4, hexp_pos]
  have hsm :
      ∏ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
          (1 + Real.sqrt (p : ℝ) * fM p) ≤ (N : ℝ) ^ (1 / 15000 : ℝ) := by
    have hsub_K :
        (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K) ⊆
          Icc 1 K := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hpK⟩
      have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpS).1).1).1
      exact mem_Icc.mpr ⟨by omega, hpK⟩
    have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp 2; linarith only [h]
    have hfac : ∀ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter
        (fun p => p ≤ K),
        1 + Real.sqrt (p : ℝ) * fM p ≤ Real.exp 2 := by
      intro p hp
      rcases mem_filter.mp (mem_filter.mp hp).1 with ⟨hpP, hpM⟩
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpP).1).1
      have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp2]
      dsimp only [fM]
      rw [if_pos hpM, mul_one_div]
      have hdiv_le : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 2 :=
        (div_le_iff₀ hp1_pos).mpr ((Real.sqrt_le_iff).mpr ⟨by linarith only [hp1_pos],
          by nlinarith only [hp2]⟩)
      linarith only [hdiv_le, h3_exp]
    have hcard_K :
        ((((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter
          (fun p => p ≤ K)).card ≤ K := by
      simpa [Nat.card_Icc] using card_le_card hsub_K
    calc
      ∏ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
          (1 + Real.sqrt (p : ℝ) * fM p)
        ≤ ∏ _p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
            Real.exp 2 :=
          Finset.prod_le_prod (fun p _ => add_nonneg zero_le_one
            (mul_nonneg (Real.sqrt_nonneg _) (hfM_nn p))) hfac
      _ = (Real.exp 2) ^
            ((((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter
              (fun p => p ≤ K)).card := prod_const _
      _ ≤ (Real.exp 2) ^ K := pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) hcard_K
      _ = Real.exp ((K : ℝ) * 2) := (Real.exp_nat_mul 2 K).symm
      _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 15000 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith only [hK_le])
      _ = (N : ℝ) ^ (1 / 15000 : ℝ) := (Real.rpow_def_of_pos hNr _).symm
  have hlg :
      ∏ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => ¬ p ≤ K),
          (1 + Real.sqrt (p : ℝ) * fM p) ≤ (4 * (N : ℝ)) ^ (1 / 15000 : ℝ) := by
    have h5_exp : (5 : ℝ) ≤ Real.exp 15000 := by
      have h := Real.add_one_le_exp 15000; linarith only [h]
    have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp 1; linarith only [h]
    let S_lg := (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter
      (fun p => ¬ p ≤ K)
    have hfac : ∀ p ∈ S_lg, 1 + Real.sqrt (p : ℝ) * fM p ≤ Real.exp 1 := by
      intro p hp
      rcases mem_filter.mp hp with ⟨hpS, hpK⟩
      have hpM : p ∣ M := (mem_filter.mp hpS).2
      have hpr_gt : (K : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hpK)
      have hp5 : (5 : ℝ) ≤ p := by linarith only [h5_exp, hK_ge, hpr_gt]
      have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp5]
      dsimp only [fM]
      rw [if_pos hpM, mul_one_div]
      have hdiv_le : Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ≤ 1 :=
        (div_le_one hp1_pos).mpr ((Real.sqrt_le_iff).mpr ⟨hp1_pos.le, by nlinarith only [hp5]⟩)
      linarith only [hdiv_le, h2_exp]
    have hprod_dvd : (∏ p ∈ S_lg, p) ∣ M :=
      prod_dvd_of_primes_dvd_local M S_lg fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2,
         (mem_filter.mp (mem_filter.mp hp).1).2⟩
    have hexp_le_4N : Real.exp ((S_lg.card : ℝ) * 15000) ≤ 4 * (N : ℝ) := by
      have hnat_le : ∏ p ∈ S_lg, p ≤ 4 * N := (Nat.le_of_dvd (by omega) hprod_dvd).trans hM4N
      have hreal_le : ((∏ p ∈ S_lg, p : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hnat_le
      calc
        Real.exp ((S_lg.card : ℝ) * 15000)
          = (Real.exp 15000) ^ S_lg.card := Real.exp_nat_mul 15000 _
        _ = ∏ _p ∈ S_lg, Real.exp 15000 := (prod_const _).symm
        _ ≤ ∏ p ∈ S_lg, (p : ℝ) := by
            refine prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
            have hpr_gt : (K : ℝ) < (p : ℝ) := by
              exact_mod_cast (Nat.lt_of_not_ge (mem_filter.mp hp).2)
            linarith only [hK_ge, hpr_gt]
        _ = ((∏ p ∈ S_lg, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 4 * (N : ℝ) := hreal_le
    have hcard_log : (S_lg.card : ℝ) ≤ Real.log (4 * (N : ℝ)) * (1 / 15000 : ℝ) := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le_4N
      rw [Real.log_exp] at hlog
      linarith only [hlog]
    have h4N_pos : 0 < 4 * (N : ℝ) := by linarith only [hNr]
    calc
      ∏ p ∈ S_lg, (1 + Real.sqrt (p : ℝ) * fM p)
        ≤ ∏ _p ∈ S_lg, Real.exp 1 :=
          Finset.prod_le_prod (fun p _ => add_nonneg zero_le_one
            (mul_nonneg (Real.sqrt_nonneg _) (hfM_nn p))) hfac
      _ = (Real.exp 1) ^ S_lg.card := prod_const _
      _ = Real.exp ((S_lg.card : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
      _ ≤ Real.exp (Real.log (4 * (N : ℝ)) * (1 / 15000 : ℝ)) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr hcard_log
      _ = (4 * (N : ℝ)) ^ (1 / 15000 : ℝ) := (Real.rpow_def_of_pos h4N_pos _).symm
  have hprod_upper :
      ∏ p ∈ (Icc 2 Q_max).filter Nat.Prime, (1 + Real.sqrt (p : ℝ) * fM p) ≤
        (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ) := by
    rw [← prod_filter_mul_prod_filter_not ((Icc 2 Q_max).filter Nat.Prime) (fun p => p ∣ M),
      ← prod_filter_mul_prod_filter_not
        (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)) (fun p => p ≤ K)]
    have hSM := mul_le_mul hsm hlg
      (Finset.prod_nonneg fun p _ =>
        add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (hfM_nn p)))
      (Real.rpow_nonneg hNr.le _)
    have h4N_nn : 0 ≤ 4 * (N : ℝ) := by linarith only [hNr]
    calc
      ((∏ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter (fun p => p ≤ K),
          (1 + Real.sqrt (p : ℝ) * fM p)) *
        ∏ p ∈ (((Icc 2 Q_max).filter Nat.Prime).filter (fun p => p ∣ M)).filter
            (fun p => ¬ p ≤ K),
          (1 + Real.sqrt (p : ℝ) * fM p)) *
        ∏ p ∈ ((Icc 2 Q_max).filter Nat.Prime).filter (fun p => ¬ p ∣ M),
          (1 + Real.sqrt (p : ℝ) * fM p)
        ≤ ((N : ℝ) ^ (1 / 15000 : ℝ) * (4 * (N : ℝ)) ^ (1 / 15000 : ℝ)) * (3 * Real.exp 4) :=
          mul_le_mul hSM hnon
            (Finset.prod_nonneg fun p _ =>
              add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (hfM_nn p)))
            (mul_nonneg (Real.rpow_nonneg hNr.le _) (Real.rpow_nonneg h4N_nn _))
      _ = (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) *
            ((N : ℝ) ^ (1 / 15000 : ℝ) * (N : ℝ) ^ (1 / 15000 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hNr.le]
          ring
      _ = (3 * Real.exp 4 * (4 : ℝ) ^ (1 / 15000 : ℝ)) * (N : ℝ) ^ (2 / 15000 : ℝ) := by
          rw [← Real.rpow_add hNr]
          norm_num
  exact (hF_le.trans hpow_le).trans (div_le_div_of_nonneg_right hprod_upper hsqrtQ_pos.le)

/-! ## §2. Smooth TestWeight Lipschitz Regularity, Scale Freezing, and Riemann-Sum Mass Identity -/

/-- Every `φ : TestWeight` is globally Lipschitz on `ℝ`. -/
theorem exists_testWeight_lipschitz (φ : TestWeight) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y| := by
  have hc1 : ContDiff ℝ 1 φ := φ.smooth.of_le (by simp)
  have hd : Differentiable ℝ φ := hc1.differentiable one_ne_zero
  have hdc : Continuous (deriv φ) := hc1.continuous_deriv le_rfl
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc φ.supported
  obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support hcs.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hL := lipschitzWith_of_nnnorm_deriv_le (C := ⟨C, hC0⟩) hd fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hC x
  refine ⟨C, hC0, fun s t => ?_⟩
  have hdist := hL.dist_le_mul s t
  rwa [Real.dist_eq, Real.dist_eq] at hdist

private lemma testWeight_eq_zero_of_le_one_third (φ : TestWeight) {u : ℝ} (hu : u ≤ 1 / 3) :
    φ u = 0 := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact Function.notMem_support.mp fun h => by linarith only [(φ.supported h).1, hlt]
  · obtain ⟨L, hL0, hL⟩ := exists_testWeight_lipschitz φ
    by_contra hne
    have hpos : 0 < |φ (1 / 3)| := abs_pos.mpr hne
    set ε : ℝ := |φ (1 / 3)| / (2 * (L + 1))
    have hε : 0 < ε := div_pos hpos (by linarith only [hL0])
    have hz : φ (1 / 3 - ε) = 0 := Function.notMem_support.mp fun h => by
      linarith only [(φ.supported h).1, hε]
    have hlip := hL (1 / 3) (1 / 3 - ε)
    rw [hz, sub_zero, show (1 / 3 : ℝ) - (1 / 3 - ε) = ε by ring, abs_of_pos hε] at hlip
    have hlt : L * ε < |φ (1 / 3)| := by
      dsimp only [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hL0])]
      nlinarith only [hpos, hL0]
    linarith only [hlip, hlt]

private lemma testWeight_eq_zero_of_two_thirds_le (φ : TestWeight) {u : ℝ} (hu : 2 / 3 ≤ u) :
    φ u = 0 := by
  rw [← φ.symmetric u]
  exact testWeight_eq_zero_of_le_one_third φ (by linarith only [hu])

/-- Frozen-scale prime weight `1_{n ∈ (N, 2N], n prime} φ(n / (3N)) log n`, independent of `M`. -/
def frozenPrimeWeight (φ : ℝ → ℝ) (N n : ℕ) : ℝ :=
  if n ∈ Ioc N (2 * N) ∧ n.Prime then φ ((n : ℝ) / (3 * (N : ℝ))) * Real.log n else 0

/-- Additive convolution of `frozenPrimeWeight φ N` at target `M`. -/
def frozenPrimePairSum (φ : ℝ → ℝ) (N M : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal M, frozenPrimeWeight φ N p.1 * frozenPrimeWeight φ N p.2

/-- Frozen-scale integer tent sum `∑_{n₁, n₂ ∈ (N, 2N], n₁ + n₂ = M} φ(n₁ / (3N)) φ(n₂ / (3N))`. -/
def frozenTentSum (φ : ℝ → ℝ) (N M : ℕ) : ℝ :=
  ∑ n₁ ∈ Ioc N (2 * N), ∑ n₂ ∈ Ioc N (2 * N),
    if n₁ + n₂ = M then φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) else 0

private lemma nat_sq_le_four_mul_two_pow (k : ℕ) : k ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases k with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · have hstep : (m + 4) ^ 2 ≤ 2 * (m + 3) ^ 2 := by
          have h1 : (m + 4) ^ 2 = m * m + 8 * m + 16 := by ring
          have h2 : 2 * (m + 3) ^ 2 = 2 * (m * m) + 12 * m + 18 := by ring
          omega
        have hpow : 4 * 2 ^ (m + 3 + 1) = 2 * (4 * 2 ^ (m + 3)) := by
          rw [pow_succ']
          ring
        rw [hpow]
        exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma card_primeFactors_le_two_mul_sqrt {M : ℕ} (hM : 1 ≤ M) :
    (M.primeFactors.card : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  have h2pow_le : 2 ^ M.primeFactors.card ≤ M := by
    calc
      2 ^ M.primeFactors.card
        = ∏ _p ∈ M.primeFactors, 2 := (prod_const 2).symm
      _ ≤ ∏ p ∈ M.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd M)
  have hsq_nat : M.primeFactors.card ^ 2 ≤ 4 * M :=
    (nat_sq_le_four_mul_two_pow M.primeFactors.card).trans (Nat.mul_le_mul_left 4 h2pow_le)
  have hsq_real : (M.primeFactors.card : ℝ) ^ 2 ≤ (2 * Real.sqrt (M : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    norm_num
    exact_mod_cast hsq_nat
  have hnn_l : (0 : ℝ) ≤ M.primeFactors.card := Nat.cast_nonneg _
  have hnn_r : 0 ≤ 2 * Real.sqrt (M : ℝ) := by positivity
  nlinarith only [hsq_real, hnn_l, hnn_r]

/-- Scale-freezing and proper-prime-power / coprimality discrepancy bound between `correlation φ M`
and `(1 / (3 * N)) * frozenPrimePairSum φ N M` across `M ∈ [3 * N, 3 * N + 3 * H]`. -/
theorem abs_correlation_sub_frozenPrimePairSum_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|)
    {N H M : ℕ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hHN : 3 * H ≤ N)
    (hM_lo : 3 * N ≤ M) (hM_hi : M ≤ 3 * N + 3 * H) :
    |correlation φ M - (1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M| ≤
      (16 + 12 * L) * Real.log (4 * (N : ℝ)) ^ 2 *
        ((H : ℝ) / (N : ℝ) + 1 / Real.sqrt (N : ℝ)) := by
  have hM1 : 1 ≤ M := by omega
  have hM4N : M ≤ 4 * N := by omega
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMr_ge : 3 * (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
  have hMr_le4N : (M : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hM4N
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hlog4N_ge : Real.log (M : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
    Real.log_le_log hMr_pos hMr_le4N
  have hlog4N_nn : 0 ≤ Real.log (4 * (N : ℝ)) := hlogM_nn.trans hlog4N_ge
  let rawPrimeTerm : ℕ × ℕ → ℝ := fun p =>
    if p.1.Prime ∧ p.2.Prime then
      (φ ((p.1 : ℝ) / (M : ℝ)) * Real.log p.1) * (φ ((p.2 : ℝ) / (M : ℝ)) * Real.log p.2)
    else 0
  let corrTerm : ℕ × ℕ → ℝ := fun p =>
    if p.1.Coprime M then coefficient φ M p.1 * coefficient φ M p.2 else 0
  -- Step 1: Remove coprimality guard and proper prime powers at scale `M`
  have hstep1 :
      |∑ p ∈ antidiagonal M, corrTerm p - ∑ p ∈ antidiagonal M, rawPrimeTerm p| ≤
        6 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ^ 2 := by
    rw [← sum_sub_distrib]
    let npw : ℕ → ℝ := fun n => if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
    have hnpw_nn : ∀ n : ℕ, 0 ≤ npw n := fun n => by
      dsimp only [npw]; split_ifs <;> positivity
    have hpt : ∀ p ∈ antidiagonal M,
        |corrTerm p - rawPrimeTerm p| ≤
          (if p.1 ∈ M.primeFactors then Real.log (M : ℝ) ^ 2 else 0) +
            (npw p.1 + npw p.2) * Real.log (M : ℝ) := by
      intro p hp
      have hp_sum : p.1 + p.2 = M := mem_antidiagonal.mp hp
      have h1_le_M : p.1 ≤ M := by omega
      have h2_le_M : p.2 ≤ M := by omega
      have hΛ_le : ∀ k : ℕ, k ≤ M → ArithmeticFunction.vonMangoldt k ≤ Real.log (M : ℝ) := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simpa using hlogM_nn
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hk))
      have hφ_b : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => φ.values x
      have hE_nn : 0 ≤ (npw p.1 + npw p.2) * Real.log (M : ℝ) :=
        mul_nonneg (add_nonneg (hnpw_nn p.1) (hnpw_nn p.2)) hlogM_nn
      have hP_nn : 0 ≤ (if p.1 ∈ M.primeFactors then Real.log (M : ℝ) ^ 2 else 0) := by
        split_ifs <;> positivity
      by_cases hpr : p.1.Prime ∧ p.2.Prime
      · by_cases hcop : p.1.Coprime M
        · have heq : corrTerm p = rawPrimeTerm p := by
            dsimp only [corrTerm, rawPrimeTerm, coefficient]
            rw [if_pos hcop, if_pos hpr,
              ArithmeticFunction.vonMangoldt_apply_prime hpr.1,
              ArithmeticFunction.vonMangoldt_apply_prime hpr.2]
            ring
          rw [heq, sub_self, abs_zero]
          exact add_nonneg hP_nn hE_nn
        · have hdvd : p.1 ∣ M := by
            by_contra hnd
            exact hcop (hpr.1.coprime_iff_not_dvd.mpr hnd)
          have hmem_pf : p.1 ∈ M.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpr.1, hdvd, by omega⟩
          have hc0 : corrTerm p = 0 := by dsimp only [corrTerm]; rw [if_neg hcop]
          have hr_nn : 0 ≤ rawPrimeTerm p := by
            dsimp only [rawPrimeTerm]
            rw [if_pos hpr]
            exact mul_nonneg
              (mul_nonneg (hφ_b _).1 (Real.log_nonneg (by exact_mod_cast hpr.1.one_lt.le)))
              (mul_nonneg (hφ_b _).1 (Real.log_nonneg (by exact_mod_cast hpr.2.one_lt.le)))
          have hr_le : rawPrimeTerm p ≤ Real.log (M : ℝ) ^ 2 := by
            dsimp only [rawPrimeTerm]
            rw [if_pos hpr, sq]
            have hl1 : Real.log (p.1 : ℝ) ≤ Real.log (M : ℝ) :=
              Real.log_le_log (by exact_mod_cast hpr.1.pos) (by exact_mod_cast h1_le_M)
            have hl2 : Real.log (p.2 : ℝ) ≤ Real.log (M : ℝ) :=
              Real.log_le_log (by exact_mod_cast hpr.2.pos) (by exact_mod_cast h2_le_M)
            exact mul_le_mul
              ((mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpr.1.one_lt.le))
                (hφ_b _).2).trans hl1)
              ((mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpr.2.one_lt.le))
                (hφ_b _).2).trans hl2)
              (mul_nonneg (hφ_b _).1 (Real.log_nonneg (by exact_mod_cast hpr.2.one_lt.le)))
              hlogM_nn
          rw [hc0, zero_sub, abs_neg, abs_of_nonneg hr_nn, if_pos hmem_pf]
          exact hr_le.trans (le_add_of_nonneg_right hE_nn)
      · have hr0 : rawPrimeTerm p = 0 := by dsimp only [rawPrimeTerm]; rw [if_neg hpr]
        have hc_nn : 0 ≤ corrTerm p := by
          dsimp only [corrTerm, coefficient]
          split_ifs
          · exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).1)
              (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).1)
          · exact le_rfl
        have hc_le : corrTerm p ≤ (npw p.1 + npw p.2) * Real.log (M : ℝ) := by
          dsimp only [corrTerm, coefficient]
          split_ifs with hcop
          · have hc1 : ArithmeticFunction.vonMangoldt p.1 * φ ((p.1 : ℝ) / (M : ℝ)) ≤
                ArithmeticFunction.vonMangoldt p.1 :=
              mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).2
            have hc2 : ArithmeticFunction.vonMangoldt p.2 * φ ((p.2 : ℝ) / (M : ℝ)) ≤
                ArithmeticFunction.vonMangoldt p.2 :=
              mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).2
            by_cases hp1 : p.1.Prime
            · have hp2 : ¬ p.2.Prime := fun h2 => hpr ⟨hp1, h2⟩
              have hnp2 : npw p.1 + npw p.2 = ArithmeticFunction.vonMangoldt p.2 := by
                dsimp only [npw]; rw [if_pos hp1, if_neg hp2, zero_add]
              rw [hnp2, mul_comm (ArithmeticFunction.vonMangoldt p.2) (Real.log (M : ℝ))]
              exact mul_le_mul (hc1.trans (hΛ_le p.1 h1_le_M)) hc2
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).1) hlogM_nn
            · have hnp1 : ArithmeticFunction.vonMangoldt p.1 ≤ npw p.1 + npw p.2 := by
                dsimp only [npw]; rw [if_neg hp1]; exact le_add_of_nonneg_right (hnpw_nn p.2)
              exact mul_le_mul (hc1.trans hnp1) (hc2.trans (hΛ_le p.2 h2_le_M))
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hφ_b _).1)
                (add_nonneg (hnpw_nn p.1) (hnpw_nn p.2))
          · exact hE_nn
        rw [hr0, sub_zero, abs_of_nonneg hc_nn]
        exact hc_le.trans (le_add_of_nonneg_left hP_nn)
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt)).trans ?_
    rw [sum_add_distrib]
    have hpf_sum :
        ∑ p ∈ antidiagonal M, (if p.1 ∈ M.primeFactors then Real.log (M : ℝ) ^ 2 else 0) ≤
          2 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ^ 2 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun n _ => if n ∈ M.primeFactors then Real.log (M : ℝ) ^ 2 else 0),
        ← sum_filter, sum_const, nsmul_eq_mul]
      have hcard_le : ((range (M + 1)).filter (· ∈ M.primeFactors)).card ≤ M.primeFactors.card := by
        refine card_le_card fun q hq => (mem_filter.mp hq).2
      have hcr : (((range (M + 1)).filter (· ∈ M.primeFactors)).card : ℝ) ≤
          2 * Real.sqrt (M : ℝ) :=
        (show (((range (M + 1)).filter (· ∈ M.primeFactors)).card : ℝ) ≤ M.primeFactors.card by
          exact_mod_cast hcard_le).trans (card_primeFactors_le_two_mul_sqrt hM1)
      exact mul_le_mul_of_nonneg_right hcr (sq_nonneg _)
    have hnpw_sum :
        ∑ p ∈ antidiagonal M, (npw p.1 + npw p.2) * Real.log (M : ℝ) ≤
          4 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ^ 2 := by
      rw [← sum_mul, sum_add_distrib,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun n _ => npw n),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ m => npw m),
        sum_flip]
      have heq_psi : ∑ n ∈ range (M + 1), npw n = Chebyshev.psi M - Chebyshev.theta M := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
        have hr : range (M + 1) = Icc 0 M := by ext n; simp
        rw [hr, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le M)]
        simp [npw, ite_not]
      rw [heq_psi]
      have hpsi_le := Chebyshev.psi_sub_theta_le (x := (M : ℝ)) (by exact_mod_cast hM1)
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hpsi_le] :
        (Chebyshev.psi M - Chebyshev.theta M) + (Chebyshev.psi M - Chebyshev.theta M) ≤
          4 * Real.sqrt (M : ℝ) * Real.log (M : ℝ)) hlogM_nn
      linarith only [hmul]
    linarith only [hpf_sum, hnpw_sum]
  -- Step 2: Freeze scale `M ↦ 3 * N` and truncate to `Ioc N (2 * N)`
  have hstep2 :
      |∑ p ∈ antidiagonal M, rawPrimeTerm p - frozenPrimePairSum φ N M| ≤
        (5 + 24 * L) * (H : ℝ) * Real.log (M : ℝ) ^ 2 := by
    unfold frozenPrimePairSum
    rw [← sum_sub_distrib]
    have hpt2 : ∀ p ∈ antidiagonal M,
        |rawPrimeTerm p - frozenPrimeWeight φ N p.1 * frozenPrimeWeight φ N p.2| ≤
          (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨ p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then
            Real.log (M : ℝ) ^ 2
           else 0) +
          2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2 := by
      intro p hp
      have hp_sum : p.1 + p.2 = M := mem_antidiagonal.mp hp
      have h1_le_M : p.1 ≤ M := by omega
      have h2_le_M : p.2 ≤ M := by omega
      have hφ_b : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => φ.values x
      by_cases hpr : p.1.Prime ∧ p.2.Prime
      · have hl1_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.1.one_lt.le)
        have hl2_nn : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.2.one_lt.le)
        have hl1_le : Real.log (p.1 : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpr.1.pos) (by exact_mod_cast h1_le_M)
        have hl2_le : Real.log (p.2 : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpr.2.pos) (by exact_mod_cast h2_le_M)
        have hl_prod_le : Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) ≤ Real.log (M : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hl1_le hl2_le hl2_nn hlogM_nn
        by_cases hwin : p.1 ∈ Ioc N (2 * N) ∧ p.2 ∈ Ioc N (2 * N)
        · have hf1 : frozenPrimeWeight φ N p.1 =
              φ ((p.1 : ℝ) / (3 * (N : ℝ))) * Real.log p.1 := by
            unfold frozenPrimeWeight; rw [if_pos ⟨hwin.1, hpr.1⟩]
          have hf2 : frozenPrimeWeight φ N p.2 =
              φ ((p.2 : ℝ) / (3 * (N : ℝ))) * Real.log p.2 := by
            unfold frozenPrimeWeight; rw [if_pos ⟨hwin.2, hpr.2⟩]
          dsimp only [rawPrimeTerm]
          rw [if_pos hpr, hf1, hf2]
          have hdiff_factor :
              (φ ((p.1 : ℝ) / (M : ℝ)) * Real.log p.1) *
                  (φ ((p.2 : ℝ) / (M : ℝ)) * Real.log p.2) -
                (φ ((p.1 : ℝ) / (3 * (N : ℝ))) * Real.log p.1) *
                  (φ ((p.2 : ℝ) / (3 * (N : ℝ))) * Real.log p.2) =
              ((φ ((p.1 : ℝ) / (M : ℝ)) - φ ((p.1 : ℝ) / (3 * (N : ℝ)))) *
                  φ ((p.2 : ℝ) / (M : ℝ)) +
                φ ((p.1 : ℝ) / (3 * (N : ℝ))) *
                  (φ ((p.2 : ℝ) / (M : ℝ)) - φ ((p.2 : ℝ) / (3 * (N : ℝ))))) *
                (Real.log p.1 * Real.log p.2) := by
            ring
          have hrat_diff : ∀ k : ℕ, k ≤ M →
              |(k : ℝ) / (M : ℝ) - (k : ℝ) / (3 * (N : ℝ))| ≤ (H : ℝ) / (N : ℝ) := by
            intro k hk
            have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
            have hM_sub : (M : ℝ) - 3 * (N : ℝ) ≤ 3 * (H : ℝ) := by
              have hnat : M ≤ 3 * N + 3 * H := hM_hi
              have hr : (M : ℝ) ≤ 3 * (N : ℝ) + 3 * (H : ℝ) := by exact_mod_cast hnat
              linarith only [hr]
            have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
            rw [div_sub_div _ _ hMr_pos.ne' h3N_pos.ne', abs_div,
              abs_of_pos (mul_pos hMr_pos h3N_pos)]
            have hnum_neg : (k : ℝ) * (3 * (N : ℝ)) - (M : ℝ) * (k : ℝ) ≤ 0 := by
              nlinarith only [hMr_ge, Nat.cast_nonneg (α := ℝ) k]
            rw [abs_of_nonpos hnum_neg]
            have hrew : -((k : ℝ) * (3 * (N : ℝ)) - (M : ℝ) * (k : ℝ)) =
                (k : ℝ) * ((M : ℝ) - 3 * (N : ℝ)) := by ring
            rw [hrew, div_le_div_iff₀ (mul_pos hMr_pos h3N_pos) hNr_pos]
            have hm1 : (k : ℝ) * ((M : ℝ) - 3 * (N : ℝ)) ≤ (M : ℝ) * (3 * (H : ℝ)) :=
              mul_le_mul hk_le hM_sub (by linarith only [hMr_ge]) hMr_pos.le
            nlinarith only [hm1, hNr_pos]
          have hlip1 : |φ ((p.1 : ℝ) / (M : ℝ)) - φ ((p.1 : ℝ) / (3 * (N : ℝ)))| ≤
              L * ((H : ℝ) / (N : ℝ)) :=
            (hL _ _).trans (mul_le_mul_of_nonneg_left (hrat_diff p.1 h1_le_M) hL0)
          have hlip2 : |φ ((p.2 : ℝ) / (M : ℝ)) - φ ((p.2 : ℝ) / (3 * (N : ℝ)))| ≤
              L * ((H : ℝ) / (N : ℝ)) :=
            (hL _ _).trans (mul_le_mul_of_nonneg_left (hrat_diff p.2 h2_le_M) hL0)
          have hcomb_lip :
              |(φ ((p.1 : ℝ) / (M : ℝ)) - φ ((p.1 : ℝ) / (3 * (N : ℝ)))) *
                  φ ((p.2 : ℝ) / (M : ℝ)) +
                φ ((p.1 : ℝ) / (3 * (N : ℝ))) *
                  (φ ((p.2 : ℝ) / (M : ℝ)) - φ ((p.2 : ℝ) / (3 * (N : ℝ))))| ≤
              2 * L * ((H : ℝ) / (N : ℝ)) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hφ_b _).1, abs_of_nonneg (hφ_b _).1]
            have hb1 := mul_le_of_le_one_right
              (abs_nonneg (φ ((p.1 : ℝ) / (M : ℝ)) - φ ((p.1 : ℝ) / (3 * (N : ℝ)))))
              (hφ_b ((p.2 : ℝ) / (M : ℝ))).2
            have hb2 := mul_le_of_le_one_left
              (abs_nonneg (φ ((p.2 : ℝ) / (M : ℝ)) - φ ((p.2 : ℝ) / (3 * (N : ℝ)))))
              (hφ_b ((p.1 : ℝ) / (3 * (N : ℝ)))).2
            linarith only [hb1, hb2, hlip1, hlip2]
          rw [hdiff_factor, abs_mul, abs_of_nonneg (mul_nonneg hl1_nn hl2_nn)]
          have hprod_lip := mul_le_mul hcomb_lip hl_prod_le
            (mul_nonneg hl1_nn hl2_nn) (by positivity)
          have hI_nn : 0 ≤ (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨
              p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0) := by
            split_ifs <;> positivity
          linarith only [hprod_lip, hI_nn]
        · -- Outside `Ioc N (2 * N) × Ioc N (2 * N)`, `frozenPrimeWeight` vanishes on at least one side
          have hfz : frozenPrimeWeight φ N p.1 * frozenPrimeWeight φ N p.2 = 0 := by
            by_cases hw1 : p.1 ∈ Ioc N (2 * N)
            · have hw2 : p.2 ∉ Ioc N (2 * N) := fun h2 => hwin ⟨hw1, h2⟩
              have h2z : frozenPrimeWeight φ N p.2 = 0 := by
                unfold frozenPrimeWeight; exact if_neg (fun h => hw2 h.1)
              rw [h2z, mul_zero]
            · unfold frozenPrimeWeight
              rw [if_neg (fun h => hw1 h.1), zero_mul]
          rw [hfz, sub_zero]
          have hextra_nn : 0 ≤ 2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2 := by
            positivity
          -- If either `p.1 ≤ N` or `p.2 ≤ N` or `p.1 > 2N + 2H` or `p.2 > 2N + 2H`, `rawPrimeTerm p = 0`!
          by_cases hband : p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨ p.2 ∈ Ioc (2 * N) (2 * N + 2 * H)
          · rw [if_pos hband]
            dsimp only [rawPrimeTerm]
            rw [if_pos hpr, abs_of_nonneg
              (mul_nonneg (mul_nonneg (hφ_b _).1 hl1_nn) (mul_nonneg (hφ_b _).1 hl2_nn))]
            have hle_raw : (φ ((p.1 : ℝ) / (M : ℝ)) * Real.log p.1) *
                (φ ((p.2 : ℝ) / (M : ℝ)) * Real.log p.2) ≤ Real.log (M : ℝ) ^ 2 :=
              (mul_le_mul (mul_le_of_le_one_left hl1_nn (hφ_b _).2)
                (mul_le_of_le_one_left hl2_nn (hφ_b _).2)
                (mul_nonneg (hφ_b _).1 hl2_nn) hl1_nn).trans hl_prod_le
            linarith only [hle_raw, hextra_nn]
          · have hraw0 : rawPrimeTerm p = 0 := by
              dsimp only [rawPrimeTerm]
              rw [if_pos hpr]
              rw [not_or] at hband
              by_cases hw1 : p.1 ∈ Ioc N (2 * N)
              · have hw2 : p.2 ∉ Ioc N (2 * N) := fun h2 => hwin ⟨hw1, h2⟩
                rw [mem_Ioc, not_and_or, not_lt, not_le] at hw2
                rcases hw2 with hleN | _hgt2N
                · have hz : φ ((p.2 : ℝ) / (M : ℝ)) = 0 :=
                    testWeight_eq_zero_of_le_one_third φ (by
                      rw [div_le_div_iff₀ hMr_pos (by norm_num)]
                      have h2r : (p.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
                      linarith only [h2r, hMr_ge])
                  rw [hz, zero_mul, mul_zero]
                · have hgt2H : 2 * N + 2 * H < p.2 := by
                    have h := hband.2
                    rw [mem_Ioc] at h
                    omega
                  have hz : φ ((p.2 : ℝ) / (M : ℝ)) = 0 :=
                    testWeight_eq_zero_of_two_thirds_le φ (by
                      rw [div_le_div_iff₀ (by norm_num) hMr_pos]
                      have h2r : 2 * (N : ℝ) + 2 * (H : ℝ) ≤ (p.2 : ℝ) := by
                        exact_mod_cast hgt2H.le
                      have hMr_hi : (M : ℝ) ≤ 3 * (N : ℝ) + 3 * (H : ℝ) := by
                        exact_mod_cast hM_hi
                      linarith only [h2r, hMr_hi])
                  rw [hz, zero_mul, mul_zero]
              · rw [mem_Ioc, not_and_or, not_lt, not_le] at hw1
                rcases hw1 with hleN | _hgt2N
                · have hz : φ ((p.1 : ℝ) / (M : ℝ)) = 0 :=
                    testWeight_eq_zero_of_le_one_third φ (by
                      rw [div_le_div_iff₀ hMr_pos (by norm_num)]
                      have h1r : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
                      linarith only [h1r, hMr_ge])
                  rw [hz, zero_mul, zero_mul]
                · have hgt2H : 2 * N + 2 * H < p.1 := by
                    have h := hband.1
                    rw [mem_Ioc] at h
                    omega
                  have hz : φ ((p.1 : ℝ) / (M : ℝ)) = 0 :=
                    testWeight_eq_zero_of_two_thirds_le φ (by
                      rw [div_le_div_iff₀ (by norm_num) hMr_pos]
                      have h1r : 2 * (N : ℝ) + 2 * (H : ℝ) ≤ (p.1 : ℝ) := by
                        exact_mod_cast hgt2H.le
                      have hMr_hi : (M : ℝ) ≤ 3 * (N : ℝ) + 3 * (H : ℝ) := by
                        exact_mod_cast hM_hi
                      linarith only [h1r, hMr_hi])
                  rw [hz, zero_mul, zero_mul]
            rw [hraw0, abs_zero, if_neg hband, zero_add]
            exact hextra_nn
      · have hr0 : rawPrimeTerm p = 0 := by dsimp only [rawPrimeTerm]; rw [if_neg hpr]
        have hf0 : frozenPrimeWeight φ N p.1 * frozenPrimeWeight φ N p.2 = 0 := by
          by_cases hp1 : p.1.Prime
          · have hp2 : ¬ p.2.Prime := fun h2 => hpr ⟨hp1, h2⟩
            have h2z : frozenPrimeWeight φ N p.2 = 0 := by
              unfold frozenPrimeWeight; exact if_neg (fun h => hp2 h.2)
            rw [h2z, mul_zero]
          · unfold frozenPrimeWeight
            rw [if_neg (fun h => hp1 h.2), zero_mul]
        rw [hr0, hf0, sub_self, abs_zero]
        have hI_nn : 0 ≤ (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨
            p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0) := by
          split_ifs <;> positivity
        have hextra_nn : 0 ≤ 2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2 := by
          positivity
        linarith only [hI_nn, hextra_nn]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hpt2)).trans ?_
    rw [sum_add_distrib, sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    have hband_card :
        ∑ p ∈ antidiagonal M,
          (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨ p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then
            Real.log (M : ℝ) ^ 2
           else 0) ≤
          4 * (H : ℝ) * Real.log (M : ℝ) ^ 2 := by
      have hle_two : ∀ p ∈ antidiagonal M,
          (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) ∨ p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then
            Real.log (M : ℝ) ^ 2
           else 0) ≤
          (if p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0) +
          (if p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0) := by
        intro p _
        by_cases h1 : p.1 ∈ Ioc (2 * N) (2 * N + 2 * H) <;>
          by_cases h2 : p.2 ∈ Ioc (2 * N) (2 * N + 2 * H) <;>
          simp [h1, h2, sq_nonneg (Real.log (M : ℝ))]
      refine (sum_le_sum hle_two).trans ?_
      rw [sum_add_distrib,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun n _ => if n ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun _ m => if m ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0)]
      simp only [Nat.succ_eq_add_one]
      have hflip :
          (∑ k ∈ range (M + 1),
              if M - k ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0) =
            ∑ k ∈ range (M + 1),
              if k ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0 :=
        sum_flip (f := fun k => if k ∈ Ioc (2 * N) (2 * N + 2 * H) then Real.log (M : ℝ) ^ 2 else 0)
      rw [hflip, ← sum_filter, sum_const, nsmul_eq_mul]
      have hsub_band : (range (M + 1)).filter (· ∈ Ioc (2 * N) (2 * N + 2 * H)) ⊆
          Ioc (2 * N) (2 * N + 2 * H) := fun x hx => (mem_filter.mp hx).2
      have hcard_band :
          (((range (M + 1)).filter (· ∈ Ioc (2 * N) (2 * N + 2 * H))).card : ℝ) ≤
            2 * (H : ℝ) := by
        have hnat : ((range (M + 1)).filter (· ∈ Ioc (2 * N) (2 * N + 2 * H))).card ≤ 2 * H := by
          have hc := card_le_card hsub_band
          rw [Nat.card_Ioc] at hc
          omega
        exact_mod_cast hnat
      have hhalf := mul_le_mul_of_nonneg_right hcard_band (sq_nonneg (Real.log (M : ℝ)))
      linarith only [hhalf]
    have hM1_le12 : ((M + 1 : ℕ) : ℝ) ≤ 12 * (N : ℝ) := by
      have hnat : M + 1 ≤ 12 * N := by omega
      exact_mod_cast hnat
    have hlip_sum :
        ((M + 1 : ℕ) : ℝ) * (2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2) ≤
          (1 + 24 * L) * (H : ℝ) * Real.log (M : ℝ) ^ 2 := by
      have h1 : ((M + 1 : ℕ) : ℝ) * (2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2) ≤
          (12 * (N : ℝ)) * (2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hM1_le12 (by positivity)
      have h2 : (12 * (N : ℝ)) * (2 * L * ((H : ℝ) / (N : ℝ)) * Real.log (M : ℝ) ^ 2) =
          24 * L * (H : ℝ) * Real.log (M : ℝ) ^ 2 := by
        field_simp [hNr_pos.ne']
        ring
      have hH_log : 0 ≤ (H : ℝ) * Real.log (M : ℝ) ^ 2 := by positivity
      linarith only [h1, h2, hH_log]
    linarith only [hband_card, hlip_sum]
  -- Step 3: Combine and switch normalization `1 / M` to `1 / (3 * N)`
  have hfrozen_le : |frozenPrimePairSum φ N M| ≤ (N : ℝ) * Real.log (M : ℝ) ^ 2 := by
    unfold frozenPrimePairSum
    have hf_nn : ∀ n : ℕ, 0 ≤ frozenPrimeWeight φ N n := fun n => by
      unfold frozenPrimeWeight
      split_ifs with h
      · exact mul_nonneg (φ.values _).1 (Real.log_nonneg (by exact_mod_cast h.2.one_lt.le))
      · exact le_rfl
    rw [abs_of_nonneg (sum_nonneg fun p _ => mul_nonneg (hf_nn p.1) (hf_nn p.2))]
    have hsub_ant :
        ∑ p ∈ antidiagonal M, frozenPrimeWeight φ N p.1 * frozenPrimeWeight φ N p.2 ≤
          ∑ p ∈ (antidiagonal M).filter (fun p => p.1 ∈ Ioc N (2 * N)),
            Real.log (M : ℝ) ^ 2 := by
      rw [sum_filter]
      refine sum_le_sum fun p hp => ?_
      have hp_sum : p.1 + p.2 = M := mem_antidiagonal.mp hp
      by_cases hw1 : p.1 ∈ Ioc N (2 * N)
      · rw [if_pos hw1]
        have hf_le : ∀ k : ℕ, k ≤ M → frozenPrimeWeight φ N k ≤ Real.log (M : ℝ) := by
          intro k hk
          unfold frozenPrimeWeight
          split_ifs with h
          · exact (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast h.2.one_lt.le))
              (φ.values _).2).trans
              (Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast hk))
          · exact hlogM_nn
        rw [sq]
        exact mul_le_mul (hf_le p.1 (by omega)) (hf_le p.2 (by omega)) (hf_nn p.2) hlogM_nn
      · rw [if_neg hw1]
        unfold frozenPrimeWeight
        rw [if_neg (fun h => hw1 h.1), zero_mul]
    refine hsub_ant.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_ant : ((antidiagonal M).filter (fun p => p.1 ∈ Ioc N (2 * N))).card ≤ N := by
      have hinj :
          ((antidiagonal M).filter (fun p => p.1 ∈ Ioc N (2 * N))).card ≤
            (Ioc N (2 * N)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => (mem_filter.mp hp).2) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        have hs₁ := mem_antidiagonal.mp (mem_filter.mp hp₁).1
        have hs₂ := mem_antidiagonal.mp (mem_filter.mp hp₂).1
        exact Prod.ext heq (by omega)
      rw [Nat.card_Ioc] at hinj
      omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ant) (sq_nonneg _)
  have hnorm_split :
      correlation φ M - (1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M =
        (1 / (M : ℝ)) * (∑ p ∈ antidiagonal M, corrTerm p - ∑ p ∈ antidiagonal M, rawPrimeTerm p) +
        (1 / (M : ℝ)) * (∑ p ∈ antidiagonal M, rawPrimeTerm p - frozenPrimePairSum φ N M) +
        (1 / (M : ℝ) - 1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M := by
    unfold correlation
    dsimp only [corrTerm]
    ring
  rw [hnorm_split]
  have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
  have hinv_M : 1 / (M : ℝ) ≤ 1 / (3 * (N : ℝ)) := one_div_le_one_div_of_le h3N_pos hMr_ge
  have hb_a :
      |(1 / (M : ℝ)) * (∑ p ∈ antidiagonal M, corrTerm p - ∑ p ∈ antidiagonal M, rawPrimeTerm p)| ≤
        4 * Real.log (4 * (N : ℝ)) ^ 2 * (1 / Real.sqrt (N : ℝ)) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hMr_pos)]
    have hsqrtM : Real.sqrt (M : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hs := Real.sqrt_le_sqrt hMr_le4N
      rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
    calc
      (1 / (M : ℝ)) * |∑ p ∈ antidiagonal M, corrTerm p - ∑ p ∈ antidiagonal M, rawPrimeTerm p|
        ≤ (1 / (3 * (N : ℝ))) * (6 * Real.sqrt (M : ℝ) * Real.log (M : ℝ) ^ 2) :=
          mul_le_mul hinv_M hstep1 (abs_nonneg _) (by positivity)
      _ ≤ (1 / (3 * (N : ℝ))) * (6 * (2 * Real.sqrt (N : ℝ)) * Real.log (4 * (N : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (by linarith only [hsqrtM])
            (pow_le_pow_left₀ hlogM_nn hlog4N_ge 2) (sq_nonneg _) (by positivity)
      _ = 4 * Real.log (4 * (N : ℝ)) ^ 2 * (1 / Real.sqrt (N : ℝ)) := by
          have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNr_pos.le
          have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
          field_simp [hNr_pos.ne', hsN_ne]
          nlinarith only [hsqN]
  have hb_b :
      |(1 / (M : ℝ)) * (∑ p ∈ antidiagonal M, rawPrimeTerm p - frozenPrimePairSum φ N M)| ≤
        (2 + 8 * L) * Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hMr_pos)]
    calc
      (1 / (M : ℝ)) * |∑ p ∈ antidiagonal M, rawPrimeTerm p - frozenPrimePairSum φ N M|
        ≤ (1 / (3 * (N : ℝ))) * ((5 + 24 * L) * (H : ℝ) * Real.log (4 * (N : ℝ)) ^ 2) :=
          mul_le_mul hinv_M
            (hstep2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hlogM_nn hlog4N_ge 2) (by positivity)))
            (abs_nonneg _) (by positivity)
      _ = ((5 / 3 : ℝ) + 8 * L) * Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
          field_simp [hNr_pos.ne']
          ring
      _ ≤ (2 + 8 * L) * Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
          have hnn : 0 ≤ Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by positivity
          nlinarith only [hnn, hL0]
  have hb_c :
      |(1 / (M : ℝ) - 1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M| ≤
        Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
    rw [abs_mul]
    have hdiff_inv : |1 / (M : ℝ) - 1 / (3 * (N : ℝ))| ≤ (H : ℝ) / (3 * (N : ℝ) ^ 2) := by
      rw [div_sub_div _ _ hMr_pos.ne' h3N_pos.ne', one_mul, mul_one, abs_div,
        abs_of_pos (mul_pos hMr_pos h3N_pos), abs_of_nonpos (by linarith only [hMr_ge])]
      have hnum : -(3 * (N : ℝ) - (M : ℝ)) ≤ 3 * (H : ℝ) := by
        have hr : (M : ℝ) ≤ 3 * (N : ℝ) + 3 * (H : ℝ) := by exact_mod_cast hM_hi
        linarith only [hr]
      have hden : 9 * (N : ℝ) ^ 2 ≤ (M : ℝ) * (3 * (N : ℝ)) := by nlinarith only [hMr_ge, hNr_pos]
      calc
        -(3 * (N : ℝ) - (M : ℝ)) / ((M : ℝ) * (3 * (N : ℝ)))
          ≤ (3 * (H : ℝ)) / (9 * (N : ℝ) ^ 2) :=
            (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        _ = (H : ℝ) / (3 * (N : ℝ) ^ 2) := by ring
    calc
      |1 / (M : ℝ) - 1 / (3 * (N : ℝ))| * |frozenPrimePairSum φ N M|
        ≤ ((H : ℝ) / (3 * (N : ℝ) ^ 2)) * ((N : ℝ) * Real.log (4 * (N : ℝ)) ^ 2) :=
          mul_le_mul hdiff_inv
            (hfrozen_le.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hlogM_nn hlog4N_ge 2) hNr_pos.le))
            (abs_nonneg _) (by positivity)
      _ = (1 / 3 : ℝ) * Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
          field_simp [hNr_pos.ne']
      _ ≤ Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by
          have hnn : 0 ≤ Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by positivity
          linarith only [hnn]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have hHN_nn : 0 ≤ Real.log (4 * (N : ℝ)) ^ 2 * ((H : ℝ) / (N : ℝ)) := by positivity
  have hsN_nn : 0 ≤ Real.log (4 * (N : ℝ)) ^ 2 * (1 / Real.sqrt (N : ℝ)) := by positivity
  nlinarith only [hb_a, hb_b, hb_c, hHN_nn, hsN_nn, hL0]

/-- Riemann-sum and shift comparison between `(1 / (3 * N)) * frozenTentSum φ N M` and `φ.mass`
across `M ∈ [3 * N, 3 * N + 3 * H]`. -/
theorem abs_frozenTentSum_sub_mass_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|)
    {N H M : ℕ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hM_lo : 3 * N ≤ M) (hM_hi : M ≤ 3 * N + 3 * H) :
    |(1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass| ≤
      (4 + 3 * L) * ((H : ℝ) / (N : ℝ)) := by
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
  have h1_le_H : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hφ_b : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => φ.values x
  -- Step 1: Compare `frozenTentSum φ N M` with `∑_{n ∈ Ioc N (2*N)} φ(n / (3N))²`
  have htent_shift :
      |frozenTentSum φ N M - ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2| ≤
        (3 + L) * (H : ℝ) + 1 := by
    unfold frozenTentSum
    rw [← sum_sub_distrib]
    have hrow : ∀ n₁ ∈ Ioc N (2 * N),
        |(∑ n₂ ∈ Ioc N (2 * N),
            if n₁ + n₂ = M then
              φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ)))
            else 0) -
          φ ((n₁ : ℝ) / (3 * (N : ℝ))) ^ 2| ≤
        (if M - n₁ ∈ Ioc N (2 * N) then L * ((H : ℝ) / (N : ℝ)) else 1) := by
      intro n₁ hn₁
      have hn₁_le : n₁ ≤ M := by
        have := (mem_Ioc.mp hn₁).2
        omega
      by_cases hmem₂ : M - n₁ ∈ Ioc N (2 * N)
      · rw [if_pos hmem₂, sum_eq_single (M - n₁)]
        · rw [if_pos (by omega)]
          have hsq_sym : φ ((n₁ : ℝ) / (3 * (N : ℝ))) ^ 2 =
              φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ (1 - (n₁ : ℝ) / (3 * (N : ℝ))) := by
            rw [sq]; congr 1; exact (φ.symmetric _).symm
          rw [hsq_sym]
          have hsub :
              φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ (((M - n₁ : ℕ) : ℝ) / (3 * (N : ℝ))) -
                φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ (1 - (n₁ : ℝ) / (3 * (N : ℝ))) =
              φ ((n₁ : ℝ) / (3 * (N : ℝ))) *
                (φ (((M - n₁ : ℕ) : ℝ) / (3 * (N : ℝ))) -
                  φ (1 - (n₁ : ℝ) / (3 * (N : ℝ)))) := by
            ring
          rw [hsub, abs_mul, abs_of_nonneg (hφ_b _).1]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hφ_b _).2).trans ((hL _ _).trans ?_)
          refine mul_le_mul_of_nonneg_left ?_ hL0
          have harg_eq :
              (((M - n₁ : ℕ) : ℝ) / (3 * (N : ℝ))) - (1 - (n₁ : ℝ) / (3 * (N : ℝ))) =
                ((M : ℝ) - 3 * (N : ℝ)) / (3 * (N : ℝ)) := by
            rw [Nat.cast_sub hn₁_le]
            field_simp [h3N_pos.ne']
            ring
          rw [harg_eq, abs_div, abs_of_pos h3N_pos]
          have hMr_lo : 3 * (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_lo
          have hMr_hi : (M : ℝ) ≤ 3 * (N : ℝ) + 3 * (H : ℝ) := by exact_mod_cast hM_hi
          rw [abs_of_nonneg (by linarith only [hMr_lo]), div_le_div_iff₀ h3N_pos hNr_pos]
          nlinarith only [hMr_hi, hNr_pos]
        · intro n₂ _ hne
          rw [if_neg (by omega)]
        · intro hnot
          exact absurd hmem₂ hnot
      · rw [if_neg hmem₂]
        have hsum0 :
            (∑ n₂ ∈ Ioc N (2 * N),
              if n₁ + n₂ = M then
                φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ)))
              else 0) = 0 := by
          refine sum_eq_zero fun n₂ hn₂ => ?_
          rw [if_neg]
          intro heq
          exact hmem₂ (by rw [show M - n₁ = n₂ by omega]; exact hn₂)
        rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (hφ_b ((n₁ : ℝ) / (3 * (N : ℝ)))).1 (hφ_b ((n₁ : ℝ) / (3 * (N : ℝ)))).2
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hrow)).trans ?_
    have hsplit_ite :
        ∑ n₁ ∈ Ioc N (2 * N),
            (if M - n₁ ∈ Ioc N (2 * N) then L * ((H : ℝ) / (N : ℝ)) else 1) ≤
          ∑ _n₁ ∈ Ioc N (2 * N), L * ((H : ℝ) / (N : ℝ)) +
            ∑ n₁ ∈ (Ioc N (2 * N)).filter (fun n₁ => M - n₁ ∉ Ioc N (2 * N)), (1 : ℝ) := by
      rw [sum_filter]
      refine (sum_le_sum fun n₁ _ => ?_).trans_eq (sum_add_distrib)
      split_ifs <;> linarith [show 0 ≤ L * ((H : ℝ) / (N : ℝ)) by positivity]
    refine hsplit_ite.trans ?_
    rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul,
      sum_const, nsmul_eq_mul, mul_one]
    have hcancelN : (N : ℝ) * (L * ((H : ℝ) / (N : ℝ))) = L * (H : ℝ) := by
      field_simp [hNr_pos.ne']
    rw [hcancelN]
    have hbad_sub :
        (Ioc N (2 * N)).filter (fun n₁ => M - n₁ ∉ Ioc N (2 * N)) ⊆
          insert (2 * N) (Ioc N (N + 3 * H)) := by
      intro n₁ hn₁
      rcases mem_filter.mp hn₁ with ⟨hn₁I, hnot⟩
      rcases mem_Ioc.mp hn₁I with ⟨hgtN, hle2N⟩
      rw [mem_insert, mem_Ioc]
      rw [mem_Ioc] at hnot
      omega
    have hbad_card :
        (((Ioc N (2 * N)).filter (fun n₁ => M - n₁ ∉ Ioc N (2 * N))).card : ℝ) ≤
          3 * (H : ℝ) + 1 := by
      have hnat : ((Ioc N (2 * N)).filter (fun n₁ => M - n₁ ∉ Ioc N (2 * N))).card ≤ 3 * H + 1 := by
        refine (card_le_card hbad_sub).trans ((card_insert_le _ _).trans ?_)
        rw [Nat.card_Ioc]
        omega
      exact_mod_cast hnat
    linarith only [hbad_card]
  -- Step 2: Compare `(1 / (3 * N)) * ∑_{n ∈ Ioc N (2*N)} φ(n / (3N))²` with `φ.mass`
  have hriemann :
      |(1 / (3 * (N : ℝ))) * ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2 - φ.mass| ≤
        L / (3 * (N : ℝ)) := by
    have hmass_Ioc : φ.mass = ∫ u in (1 / 3 : ℝ)..(2 / 3), φ u ^ 2 := by
      unfold TestWeight.mass
      rw [intervalIntegral.integral_of_le (by norm_num)]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with hle | hgt
      · simp [testWeight_eq_zero_of_le_one_third φ hle]
      · simp [testWeight_eq_zero_of_two_thirds_le φ hgt.le]
    let a_grid : ℕ → ℝ := fun k => (k : ℝ) / (3 * (N : ℝ))
    have haN : a_grid N = 1 / 3 := by dsimp only [a_grid]; field_simp [hNr_pos.ne']
    have ha2N : a_grid (2 * N) = 2 / 3 := by
      dsimp only [a_grid]; push_cast; field_simp [hNr_pos.ne']
    have hadj :
        ∑ k ∈ Ico N (2 * N), ∫ u in a_grid k..a_grid (k + 1), φ u ^ 2 =
          ∫ u in (1 / 3 : ℝ)..(2 / 3), φ u ^ 2 := by
      rw [← haN, ← ha2N]
      exact intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega)
        (fun _ _ => (((continuous_pow 2).comp φ.smooth.continuous)).intervalIntegrable _ _)
    have hsum_reindex :
        (1 / (3 * (N : ℝ))) * ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2 =
          ∑ k ∈ Ico N (2 * N), (1 / (3 * (N : ℝ))) * φ (a_grid (k + 1)) ^ 2 := by
      rw [mul_sum]
      refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        rcases mem_Ioc.mp hn with ⟨h1, h2⟩
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := (mem_Ioc.mp hn₁).1
        have h2 := (mem_Ioc.mp hn₂).1
        omega
      · intro k hk
        rcases mem_Ico.mp hk with ⟨h1, h2⟩
        exact ⟨k + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have h1 := (mem_Ioc.mp hn).1
        have hsub : n - 1 + 1 = n := by omega
        dsimp only [a_grid]
        rw [hsub]
    rw [hmass_Ioc, ← hadj, hsum_reindex, ← sum_sub_distrib]
    have hcell : ∀ k ∈ Ico N (2 * N),
        |(1 / (3 * (N : ℝ))) * φ (a_grid (k + 1)) ^ 2 -
            ∫ u in a_grid k..a_grid (k + 1), φ u ^ 2| ≤
          L / (3 * (N : ℝ) ^ 2) := by
      intro k _
      have hlen : a_grid (k + 1) - a_grid k = 1 / (3 * (N : ℝ)) := by
        dsimp only [a_grid]; push_cast; ring
      have hle_a : a_grid k ≤ a_grid (k + 1) := by
        linarith only [hlen, one_div_pos.mpr h3N_pos]
      have hconst_int :
          (1 / (3 * (N : ℝ))) * φ (a_grid (k + 1)) ^ 2 =
            ∫ _u in a_grid k..a_grid (k + 1), φ (a_grid (k + 1)) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      have hint_sq : IntervalIntegrable (fun u : ℝ => φ u ^ 2) volume (a_grid k) (a_grid (k + 1)) :=
        ((continuous_pow 2).comp φ.smooth.continuous).intervalIntegrable _ _
      rw [hconst_int,
        ← intervalIntegral.integral_sub intervalIntegrable_const hint_sq]
      have hpt_cell : ∀ u ∈ Set.uIoc (a_grid k) (a_grid (k + 1)),
          ‖φ (a_grid (k + 1)) ^ 2 - φ u ^ 2‖ ≤ 2 * L * (1 / (3 * (N : ℝ))) := by
        intro u hu
        rw [Set.uIoc_of_le hle_a, Set.mem_Ioc] at hu
        rw [Real.norm_eq_abs, show φ (a_grid (k + 1)) ^ 2 - φ u ^ 2 =
          (φ (a_grid (k + 1)) + φ u) * (φ (a_grid (k + 1)) - φ u) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (hφ_b _).1 (hφ_b _).1)]
        have hsum_le2 : φ (a_grid (k + 1)) + φ u ≤ 2 := by
          linarith only [(hφ_b (a_grid (k + 1))).2, (hφ_b u).2]
        have hdiff_le : |a_grid (k + 1) - u| ≤ 1 / (3 * (N : ℝ)) := by
          rw [abs_of_nonneg (by linarith only [hu.2])]
          linarith only [hu.1, hlen]
        calc
          (φ (a_grid (k + 1)) + φ u) * |φ (a_grid (k + 1)) - φ u|
            ≤ 2 * (L * |a_grid (k + 1) - u|) :=
              mul_le_mul hsum_le2 (hL _ _) (abs_nonneg _) zero_le_two
          _ ≤ 2 * (L * (1 / (3 * (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le hL0) zero_le_two
          _ = 2 * L * (1 / (3 * (N : ℝ))) := by ring
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_cell
      rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.mpr h3N_pos)] at hint_bound
      refine hint_bound.trans ?_
      have heq_cell : 2 * L * (1 / (3 * (N : ℝ))) * (1 / (3 * (N : ℝ))) =
          (2 / 9 : ℝ) * (L / (N : ℝ) ^ 2) := by
        field_simp [hNr_pos.ne']
        ring
      rw [heq_cell]
      have hLN2 : 0 ≤ L / (N : ℝ) ^ 2 := by positivity
      have h29_13 : (2 / 9 : ℝ) * (L / (N : ℝ) ^ 2) ≤ (1 / 3 : ℝ) * (L / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hLN2
      have h13_eq : (1 / 3 : ℝ) * (L / (N : ℝ) ^ 2) = L / (3 * (N : ℝ) ^ 2) := by ring
      linarith only [h29_13, h13_eq]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hcell)).trans ?_
    rw [sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
    apply le_of_eq
    field_simp [hNr_pos.ne']
  have htri :
      |(1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass| ≤
        (1 / (3 * (N : ℝ))) *
            |frozenTentSum φ N M - ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2| +
          |(1 / (3 * (N : ℝ))) * ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2 - φ.mass| := by
    have hsplit :
        (1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass =
          (1 / (3 * (N : ℝ))) *
              (frozenTentSum φ N M - ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2) +
            ((1 / (3 * (N : ℝ))) * ∑ n ∈ Ioc N (2 * N), φ ((n : ℝ) / (3 * (N : ℝ))) ^ 2 - φ.mass) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (one_div_pos.mpr h3N_pos)])
  refine htri.trans ?_
  have h1 := mul_le_mul_of_nonneg_left htent_shift (one_div_pos.mpr h3N_pos).le
  have hdiv_rw :
      (1 / (3 * (N : ℝ))) * ((3 + L) * (H : ℝ) + 1) + L / (3 * (N : ℝ)) =
        (1 + L / 3) * ((H : ℝ) / (N : ℝ)) + (1 + L) / (3 * (N : ℝ)) := by
    field_simp [hNr_pos.ne']
    ring
  have h1N_le_HN : (1 + L) / (3 * (N : ℝ)) ≤ (1 + L) * ((H : ℝ) / (N : ℝ)) := by
    rw [div_eq_mul_one_div (1 + L), div_eq_mul_one_div (H : ℝ)]
    have h1 : 1 / (3 * (N : ℝ)) ≤ (H : ℝ) * (1 / (N : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ h3N_pos hNr_pos]
      nlinarith only [h1_le_H, hNr_pos]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hHN_nn : 0 ≤ (H : ℝ) / (N : ℝ) := by positivity
  have hLHN_nn : 0 ≤ L * ((H : ℝ) / (N : ℝ)) := mul_nonneg hL0 hHN_nn
  linarith only [h1, hriemann, hdiv_rw, h1N_le_HN, hHN_nn, hLHN_nn]

/-! ## §3. Smoothed Discrete Circle Method on `range (5 * N)` -/

/-- Frozen-scale smoothed prime exponential sum on `ℤ / R ℤ`. -/
def smoothedPrimeGridSum (φ : ℝ → ℝ) (R N r : ℕ) : ℂ :=
  ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
    ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) * ex ((p : ℝ) * r / R)

/-- Frozen-scale smoothed integer exponential sum `∑_{N < n ≤ 2N} φ(n / (3N)) e(n θ)`. -/
def smoothedIntervalGridSum (φ : ℝ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Ioc N (2 * N), (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n : ℝ) * θ)

theorem smoothedIntervalGridSum_sub_int (φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (m : ℤ) :
    smoothedIntervalGridSum φ N (x - m) = smoothedIntervalGridSum φ N x := by
  unfold smoothedIntervalGridSum
  refine sum_congr rfl fun n _ => ?_
  congr 1
  have hexp : (n : ℝ) * (x - (m : ℝ)) = (n : ℝ) * x + ((-(n * m : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hexp, ex_add_int]

theorem smoothedIntervalGridSum_circOffset (φ : ℝ → ℝ) (R q a r N : ℕ) :
    smoothedIntervalGridSum φ N (circOffset R q a r) =
      smoothedIntervalGridSum φ N ((r : ℝ) / R - (a : ℝ) / q) :=
  smoothedIntervalGridSum_sub_int φ N ((r : ℝ) / R - (a : ℝ) / q)
    ⌊(r : ℝ) / R - (a : ℝ) / q + 1 / 2⌋

theorem norm_smoothedIntervalGridSum_le (φ : TestWeight) (N : ℕ) (θ : ℝ) :
    ‖smoothedIntervalGridSum φ N θ‖ ≤ N := by
  unfold smoothedIntervalGridSum
  calc
    ‖∑ n ∈ Ioc N (2 * N), (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n : ℝ) * θ)‖
      ≤ ∑ _n ∈ Ioc N (2 * N), (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (φ.values _).1]
        exact (φ.values _).2
    _ = N := by
        rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul, mul_one]

private lemma testWeight_grid_variation_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) {N : ℕ} (hN : 1 ≤ N) :
    ‖(φ (((2 * N : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ)‖ +
      ∑ n ∈ Ico N (2 * N),
        ‖(φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) -
          (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)‖ ≤
      1 + L := by
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
  have hlast : ‖(φ (((2 * N : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (φ.values _).1]
    exact (φ.values _).2
  have hstep : ∀ n ∈ Ico N (2 * N),
      ‖(φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) -
          (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)‖ ≤
        L / (3 * (N : ℝ)) := by
    intro n _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hL _ _).trans ?_
    have hdiff :
        (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) - ((n : ℝ) / (3 * (N : ℝ))) =
          1 / (3 * (N : ℝ)) := by
      push_cast; ring
    rw [hdiff, abs_of_pos (one_div_pos.mpr h3N_pos), mul_one_div]
  calc
    ‖(φ (((2 * N : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ)‖ +
        ∑ n ∈ Ico N (2 * N),
          ‖(φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) -
            (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)‖
      ≤ 1 + ∑ _n ∈ Ico N (2 * N), (L / (3 * (N : ℝ))) :=
        add_le_add hlast (sum_le_sum hstep)
    _ = 1 + L / 3 := by
        rw [sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
        field_simp [hNr_pos.ne']
    _ ≤ 1 + L := by linarith only [hL0]

theorem norm_smoothedIntervalGridSum_le_inv_two_abs (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1 / 2) :
    ‖smoothedIntervalGridSum φ N θ‖ ≤ (1 + L) / (2 * |θ|) := by
  have hrw : smoothedIntervalGridSum φ N θ =
      ∑ n ∈ Ioc N (2 * N), ex ((n : ℝ) * θ) * (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [hrw]
  have hpart : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ m ∈ Ioc N t, ex ((m : ℝ) * θ)‖ ≤ 1 / (2 * |θ|) :=
    fun t hNt _ => norm_sum_Ioc_ex_le hθ0 hθ hNt
  refine (norm_sum_mul_le_of_partial (fun m => ex ((m : ℝ) * θ))
    (fun m => (φ ((m : ℝ) / (3 * (N : ℝ))) : ℂ)) (by omega : N ≤ 2 * N) hpart).trans ?_
  calc
    (1 / (2 * |θ|)) *
        (‖(φ (((2 * N : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ)‖ +
          ∑ n ∈ Ico N (2 * N),
            ‖(φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) -
              (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)‖)
      ≤ (1 / (2 * |θ|)) * (1 + L) :=
        mul_le_mul_of_nonneg_left (testWeight_grid_variation_le φ hL0 hL hN)
          (one_div_nonneg.mpr (mul_nonneg zero_le_two (abs_nonneg θ)))
    _ = (1 + L) / (2 * |θ|) := one_div_mul_eq_div _ _

/-- Exact discrete Fourier inversion for `frozenPrimePairSum φ N M` on `ℤ / R ℤ` (`4 N < R`,
`M < R`). -/
theorem frozenPrimePairSum_eq_grid_fourier (φ : ℝ → ℝ) {R N M : ℕ}
    (hRN : 4 * N < R) (hMR : M < R) :
    (1 / (R : ℂ)) *
        ∑ r ∈ range R,
          smoothedPrimeGridSum φ R N r ^ 2 * ex (-((M : ℝ) * r / R)) =
      (frozenPrimePairSum φ N M : ℂ) := by
  have hR0 : 0 < R := by omega
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set S := (Ioc N (2 * N)).filter Nat.Prime
  have hexp : ∀ r : ℕ,
      smoothedPrimeGridSum φ R N r ^ 2 * ex (-((M : ℝ) * r / R)) =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
            (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ) *
            ex (((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) * r / R) := by
    intro r
    unfold smoothedPrimeGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p₂ _ => ?_
    have hex_comb :
        ex ((p₁ : ℝ) * r / R) * ex ((p₂ : ℝ) * r / R) * ex (-((M : ℝ) * r / R)) =
          ex (((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) * r / R) := by
      rw [← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul (φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁), ← hex_comb]
    ring
  simp_rw [hexp]
  rw [sum_comm]
  have hinner : ∀ p₁ ∈ S, ∀ p₂ ∈ S,
      ∑ r ∈ range R,
          (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
            (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ) *
            ex (((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        if p₁ + p₂ = M then
          (R : ℂ) * (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
            (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ)
        else 0 := by
    intro p₁ hp₁ p₂ hp₂
    rw [← mul_sum]
    have h₁ : p₁ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₁).1).2
    have h₂ : p₂ ≤ 2 * N := (mem_Ioc.mp (mem_filter.mp hp₂).1).2
    have habs : |((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ)| < R := by
      rw [abs_lt]; constructor <;> omega
    rw [sum_ex_mul_div hR0 habs]
    by_cases heq : p₁ + p₂ = M
    · have h0 : ((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) = 0 := by omega
      rw [if_pos h0, if_pos heq]; ring
    · have h0 : ((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) ≠ 0 := by omega
      rw [if_neg h0, if_neg heq, mul_zero]
  have hsum2 :
      ∑ p₁ ∈ S, ∑ r ∈ range R, ∑ p₂ ∈ S,
          (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
            (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ) *
            ex (((p₁ + p₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if p₁ + p₂ = M then
            (R : ℂ) * (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
              (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ)
          else 0 := by
    refine sum_congr rfl fun p₁ hp₁ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun p₂ hp₂ => hinner p₁ hp₁ p₂ hp₂
  rw [hsum2, mul_sum]
  have hcancel :
      ∑ p₁ ∈ S, (1 / (R : ℂ)) * ∑ p₂ ∈ S,
          (if p₁ + p₂ = M then
            (R : ℂ) * (((φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
              (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂) : ℝ) : ℂ)
           else 0) =
        ((∑ p₁ ∈ S, ∑ p₂ ∈ S,
          if p₁ + p₂ = M then
            (φ ((p₁ : ℝ) / (3 * (N : ℝ))) * Real.log p₁) *
              (φ ((p₂ : ℝ) / (3 * (N : ℝ))) * Real.log p₂)
          else 0 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    refine sum_congr rfl fun p₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p₂ _ => ?_
    split_ifs
    · rw [← mul_assoc, one_div_mul_cancel hRne, one_mul]
    · simp
  rw [hcancel]
  congr 1
  unfold frozenPrimePairSum
  rw [← sum_product']
  symm
  refine sum_bij_ne_zero (fun p _ _ => p) ?_ ?_ ?_ ?_
  · intro p hp hne
    have hsum : p.1 + p.2 = M := mem_antidiagonal.mp hp
    have h1 : p.1 ∈ Ioc N (2 * N) ∧ p.1.Prime := by
      by_contra h
      unfold frozenPrimeWeight at hne
      rw [if_neg h, zero_mul] at hne
      exact hne rfl
    have h2 : p.2 ∈ Ioc N (2 * N) ∧ p.2.Prime := by
      by_contra h
      unfold frozenPrimeWeight at hne
      rw [if_neg h, mul_zero] at hne
      exact hne rfl
    exact mem_product.mpr ⟨mem_filter.mpr h1, mem_filter.mpr h2⟩
  · intro _ _ _ _ _ _ h; exact h
  · intro p hp hne
    by_cases heq : p.1 + p.2 = M
    · refine ⟨p, mem_antidiagonal.mpr heq, ?_, rfl⟩
      rcases mem_product.mp hp with ⟨hp₁, hp₂⟩
      rw [if_pos heq] at hne
      unfold frozenPrimeWeight
      rwa [if_pos (mem_filter.mp hp₁), if_pos (mem_filter.mp hp₂)]
    · rw [if_neg heq] at hne
      exact False.elim (hne rfl)
  · intro p hp hne
    have hsum : p.1 + p.2 = M := mem_antidiagonal.mp hp
    have h1 : p.1 ∈ Ioc N (2 * N) ∧ p.1.Prime := by
      by_contra h; unfold frozenPrimeWeight at hne; rw [if_neg h, zero_mul] at hne; exact hne rfl
    have h2 : p.2 ∈ Ioc N (2 * N) ∧ p.2.Prime := by
      by_contra h; unfold frozenPrimeWeight at hne; rw [if_neg h, mul_zero] at hne; exact hne rfl
    rw [if_pos hsum]
    unfold frozenPrimeWeight
    rw [if_pos h1, if_pos h2]

/-- Exact shift-invariant discrete Fourier identity for `smoothedIntervalGridSum φ N`. -/
theorem sum_smoothedIntervalGridSum_sq_eq (φ : ℝ → ℝ) {R N M : ℕ}
    (hRN : 4 * N < R) (hMR : M < R) (α₀ : ℝ) :
    (1 / (R : ℂ)) *
        ∑ r ∈ range R,
          smoothedIntervalGridSum φ N ((r : ℝ) / R - α₀) ^ 2 *
            ex (-((M : ℝ) * ((r : ℝ) / R - α₀))) =
      (frozenTentSum φ N M : ℂ) := by
  have hR0 : 0 < R := by omega
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set S := Ioc N (2 * N)
  have hexpand : ∀ r : ℕ,
      smoothedIntervalGridSum φ N ((r : ℝ) / R - α₀) ^ 2 *
          ex (-((M : ℝ) * ((r : ℝ) / R - α₀))) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℝ) : ℂ) *
            ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) := by
    intro r
    unfold smoothedIntervalGridSum
    rw [sq, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    have hex_comb :
        ex ((n₁ : ℝ) * ((r : ℝ) / R - α₀)) *
            ex ((n₂ : ℝ) * ((r : ℝ) / R - α₀)) *
            ex (-((M : ℝ) * ((r : ℝ) / R - α₀))) =
          ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) := by
      rw [← ex_add, ← ex_add, ← ex_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul (φ ((n₁ : ℝ) / (3 * (N : ℝ))))]
    calc
      ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n₁ : ℝ) * ((r : ℝ) / R - α₀))) *
          ((φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n₂ : ℝ) * ((r : ℝ) / R - α₀))) *
          ex (-((M : ℝ) * ((r : ℝ) / R - α₀)))
        = ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) : ℂ) * (φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℂ)) *
            (ex ((n₁ : ℝ) * ((r : ℝ) / R - α₀)) *
              ex ((n₂ : ℝ) * ((r : ℝ) / R - α₀)) *
              ex (-((M : ℝ) * ((r : ℝ) / R - α₀)))) := by ring
      _ = _ := by rw [hex_comb]; ring
  simp_rw [hexpand]
  rw [sum_comm]
  have hinner : ∀ n₁ ∈ S, ∀ n₂ ∈ S,
      ∑ r ∈ range R,
          ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℝ) : ℂ) *
            ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        if n₁ + n₂ = M then
          (R : ℂ) * ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℝ) : ℂ)
        else 0 := by
    intro n₁ hn₁ n₂ hn₂
    rw [← mul_sum]
    have h₁ : n₁ ≤ 2 * N := (mem_Ioc.mp hn₁).2
    have h₂ : n₂ ≤ 2 * N := (mem_Ioc.mp hn₂).2
    have habs : |((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ)| < R := by
      rw [abs_lt]; constructor <;> omega
    rw [sum_ex_mul_div hR0 habs]
    by_cases heq : n₁ + n₂ = M
    · have h0 : ((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) = 0 := by omega
      have hreal0 : (n₁ : ℝ) + n₂ - M = 0 := by
        have hcast : ((n₁ + n₂ : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast heq
        push_cast at hcast
        linarith only [hcast]
      rw [if_pos h0, if_pos heq, hreal0, zero_mul, neg_zero, ex_zero, mul_one, mul_comm]
    · have h0 : ((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) ≠ 0 := by omega
      rw [if_neg h0, if_neg heq, mul_zero]
  have hsum2 :
      ∑ n₁ ∈ S, ∑ r ∈ range R, ∑ n₂ ∈ S,
          ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℝ) : ℂ) *
            ex (-(((n₁ : ℝ) + n₂ - M) * α₀)) *
            ex (((n₁ + n₂ : ℕ) - (M : ℤ) : ℤ) * r / R) =
        ∑ n₁ ∈ S, ∑ n₂ ∈ S,
          if n₁ + n₂ = M then
            (R : ℂ) * ((φ ((n₁ : ℝ) / (3 * (N : ℝ))) * φ ((n₂ : ℝ) / (3 * (N : ℝ))) : ℝ) : ℂ)
          else 0 := by
    refine sum_congr rfl fun n₁ hn₁ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun n₂ hn₂ => hinner n₁ hn₁ n₂ hn₂
  rw [hsum2, mul_sum]
  unfold frozenTentSum
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n₂ _ => ?_
  split_ifs
  · rw [← mul_assoc, one_div_mul_cancel hRne, one_mul]
  · simp

private lemma sum_inv_sq_Icc_le_local {K R : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) := by
  have hstep_inv : ∀ {x : ℝ}, 2 ≤ x → (1 : ℝ) / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
    intro x hx
    have hx0 : 0 < x := by linarith only [hx]
    have hx1 : 0 < x - 1 := by linarith only [hx]
    rw [div_sub_div _ _ hx1.ne' hx0.ne', one_mul, mul_one, sub_sub_cancel,
      div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx1 hx0)]
    nlinarith only [hx]
  by_cases hKR : K ≤ R
  · have haux : ∀ m : ℕ, K ≤ m →
        ∑ k ∈ Icc K m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
          rw [Icc_self, sum_singleton]
          exact hstep_inv (by exact_mod_cast hK)
      | succ m _ ih =>
          have hnotMem : m + 1 ∉ Icc K m := by simp only [mem_Icc]; omega
          have hIcc : Icc K (m + 1) = insert (m + 1) (Icc K m) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert hnotMem]
          have hs := hstep_inv (show (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by
            exact_mod_cast (show 2 ≤ m + 1 by omega))
          rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring] at hs
          linarith only [ih, hs]
    have h1 := haux R hKR
    have hR0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith only [h1, hR0]
  · rw [Icc_eq_empty hKR, sum_empty]
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hpos : 0 < (K : ℝ) - 1 := by linarith only [hKr]
    positivity

/-- Grid `L²` tail bound for `smoothedIntervalGridSum φ N` outside `|fractSym| ≤ W / N`. -/
theorem sum_tail_smoothedIntervalGridSum_sq_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|)
    {R N : ℕ} {W : ℝ} (hR : R = 5 * N) (hN : 1 ≤ N) (hW : 1 ≤ W) (α₀ : ℝ) :
    (1 / (R : ℝ)) *
        ∑ r ∈ (range R).filter (fun r : ℕ => W / N < |fractSym ((r : ℝ) / R - α₀)|),
          ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      (1 + L) ^ 2 * ((N : ℝ) / W) := by
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have h1L_pos : 0 < 1 + L := by linarith only [hL0]
  set K : ℕ := ⌊5 * W⌋₊
  have hK5 : 5 ≤ K :=
    (show 5 = ⌊(5 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono (by linarith only [hW])
  have hK2 : 2 ≤ K := by omega
  set Spos := (range R).filter (fun r : ℕ => W / N < fractSym ((r : ℝ) / R - α₀))
  set Sneg := (range R).filter (fun r : ℕ => fractSym ((r : ℝ) / R - α₀) < -(W / N))
  have hsplit : (range R).filter (fun r : ℕ => W / N < |fractSym ((r : ℝ) / R - α₀)|) =
      Spos ∪ Sneg := by
    ext r
    simp only [Spos, Sneg, mem_filter, mem_union]
    constructor
    · rintro ⟨hr, habs⟩
      rcases lt_abs.mp habs with h1 | h2
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, by linarith only [h2]⟩
    · rintro (⟨hr, h1⟩ | ⟨hr, h2⟩)
      · exact ⟨hr, lt_abs.mpr (Or.inl h1)⟩
      · exact ⟨hr, lt_abs.mpr (Or.inr (by linarith only [h2]))⟩
  have hdisj_pn : Disjoint Spos Sneg := by
    rw [disjoint_left]
    intro r hr1 hr2
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    have hWN0 : 0 < W / N := div_pos hW0 hNr
    linarith only [h1, h2, hWN0]
  have hRN_eq : (R : ℝ) * (W / N) = 5 * W := by
    rw [hR]; push_cast; rw [mul_assoc, mul_div_cancel₀ _ hNr.ne']
  have hpos_le : ∑ r ∈ Spos,
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      ∑ k ∈ Icc K R, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    set fpos : ℕ → ℕ := fun r => ⌊(R : ℝ) * fractSym ((r : ℝ) / R - α₀)⌋₊
    have hmaps : Set.MapsTo fpos Spos (Icc K R) := by
      intro r hr
      have hθgt := (mem_filter.mp hr).2
      have hθle := (abs_le.mp (abs_fractSym_le ((r : ℝ) / R - α₀))).2
      rw [coe_Icc, Set.mem_Icc]
      refine ⟨Nat.floor_mono (by
          have := mul_lt_mul_of_pos_left hθgt hRr
          linarith only [this, hRN_eq]),
        (Nat.floor_mono (by
          calc
            (R : ℝ) * fractSym ((r : ℝ) / R - α₀)
              ≤ (R : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hθle hRr.le
            _ ≤ R := by linarith only [hRr])).trans (by simp)⟩
    have hinj : Set.InjOn fpos Spos := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hu₁ : 0 ≤ (R : ℝ) * fractSym ((r₁ : ℝ) / R - α₀) :=
        mul_nonneg hRr.le (lt_trans hWN0 (mem_filter.mp hr₁).2).le
      have hu₂ : 0 ≤ (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) :=
        mul_nonneg hRr.le (lt_trans hWN0 (mem_filter.mp hr₂).2).le
      have h1L := Nat.floor_le hu₁
      have h1U := Nat.lt_floor_add_one ((R : ℝ) * fractSym ((r₁ : ℝ) / R - α₀))
      have h2L : (fpos r₁ : ℝ) ≤ (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) := by
        rw [hfeq]; exact Nat.floor_le hu₂
      have h2U : (R : ℝ) * fractSym ((r₂ : ℝ) / R - α₀) < (fpos r₁ : ℝ) + 1 := by
        rw [hfeq]; exact Nat.lt_floor_add_one _
      have hd : |(R : ℝ) * (fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀))| < 1 := by
        rw [abs_lt]; constructor <;> linarith only [h1L, h1U, h2L, h2U]
      rw [abs_mul, abs_of_pos hRr] at hd
      exact grid_eq_of_abs_fractSym_sub_lt hR0
        (mem_range.mp (mem_filter.mp hr₁).1) (mem_range.mp (mem_filter.mp hr₂).1) α₀
        ((lt_div_iff₀ hRr).mpr (by linarith only [hd]))
    have hterm_pos : ∀ r ∈ Spos,
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
          (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fpos r : ℝ) ^ 2) := by
      intro r hr
      have hθgt := (mem_filter.mp hr).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hθpos : 0 < fractSym ((r : ℝ) / R - α₀) := lt_trans hWN0 hθgt
      have hgeom := norm_smoothedIntervalGridSum_le_inv_two_abs φ hL0 hL hN hθpos.ne'
        (abs_fractSym_le _)
      rw [abs_of_pos hθpos] at hgeom
      have _hk_mem : K ≤ fpos r := (mem_Icc.mp (hmaps hr)).1
      have hkr_pos : (0 : ℝ) < fpos r := by exact_mod_cast (show 0 < fpos r by omega)
      have hfl : (fpos r : ℝ) ≤ (R : ℝ) * fractSym ((r : ℝ) / R - α₀) :=
        Nat.floor_le (by positivity)
      have hinv_le : (1 + L) / (2 * fractSym ((r : ℝ) / R - α₀)) ≤
          ((1 + L) * (R : ℝ)) / (2 * (fpos r : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hfl, h1L_pos]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hgeom.trans hinv_le) 2
      calc
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
          ≤ (((1 + L) * (R : ℝ)) / (2 * (fpos r : ℝ))) ^ 2 := hsq
        _ = (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fpos r : ℝ) ^ 2) := by ring
    have himg_sub : Spos.image fpos ⊆ Icc K R := fun k hk => by
      rcases mem_image.mp hk with ⟨r, hr, rfl⟩; exact hmaps hr
    calc
      ∑ r ∈ Spos, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
        ≤ ∑ r ∈ Spos, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fpos r : ℝ) ^ 2) :=
          sum_le_sum hterm_pos
      _ = ∑ k ∈ Spos.image fpos, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ =>
            (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2))
            fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h).symm
      _ ≤ ∑ k ∈ Icc K R, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hneg_le : ∑ r ∈ Sneg,
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
      ∑ k ∈ Icc K R, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    set fneg : ℕ → ℕ := fun r => ⌊(R : ℝ) * (-fractSym ((r : ℝ) / R - α₀))⌋₊
    have hmaps : Set.MapsTo fneg Sneg (Icc K R) := by
      intro r hr
      have hθlt := (mem_filter.mp hr).2
      have hθge := (abs_le.mp (abs_fractSym_le ((r : ℝ) / R - α₀))).1
      rw [coe_Icc, Set.mem_Icc]
      refine ⟨Nat.floor_mono (by
          have hgt : W / N < -fractSym ((r : ℝ) / R - α₀) := by linarith only [hθlt]
          have := mul_lt_mul_of_pos_left hgt hRr
          linarith only [this, hRN_eq]),
        (Nat.floor_mono (by
          calc
            (R : ℝ) * (-fractSym ((r : ℝ) / R - α₀))
              ≤ (R : ℝ) * (1 / 2) :=
                mul_le_mul_of_nonneg_left (by linarith only [hθge]) hRr.le
            _ ≤ R := by linarith only [hRr])).trans (by simp)⟩
    have hinj : Set.InjOn fneg Sneg := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hu₁ : 0 ≤ (R : ℝ) * (-fractSym ((r₁ : ℝ) / R - α₀)) :=
        mul_nonneg hRr.le (by linarith only [(mem_filter.mp hr₁).2, hWN0])
      have hu₂ : 0 ≤ (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) :=
        mul_nonneg hRr.le (by linarith only [(mem_filter.mp hr₂).2, hWN0])
      have h1L := Nat.floor_le hu₁
      have h1U := Nat.lt_floor_add_one ((R : ℝ) * (-fractSym ((r₁ : ℝ) / R - α₀)))
      have h2L : (fneg r₁ : ℝ) ≤ (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) := by
        rw [hfeq]; exact Nat.floor_le hu₂
      have h2U : (R : ℝ) * (-fractSym ((r₂ : ℝ) / R - α₀)) < (fneg r₁ : ℝ) + 1 := by
        rw [hfeq]; exact Nat.lt_floor_add_one _
      have hd : |(R : ℝ) * (fractSym ((r₁ : ℝ) / R - α₀) - fractSym ((r₂ : ℝ) / R - α₀))| < 1 := by
        rw [abs_lt]; constructor <;> linarith only [h1L, h1U, h2L, h2U]
      rw [abs_mul, abs_of_pos hRr] at hd
      exact grid_eq_of_abs_fractSym_sub_lt hR0
        (mem_range.mp (mem_filter.mp hr₁).1) (mem_range.mp (mem_filter.mp hr₂).1) α₀
        ((lt_div_iff₀ hRr).mpr (by linarith only [hd]))
    have hterm_neg : ∀ r ∈ Sneg,
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
          (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fneg r : ℝ) ^ 2) := by
      intro r hr
      have hθlt := (mem_filter.mp hr).2
      have hWN0 : 0 < W / N := div_pos hW0 hNr
      have hθneg : fractSym ((r : ℝ) / R - α₀) < 0 := by linarith only [hθlt, hWN0]
      have hneg_pos : 0 < -fractSym ((r : ℝ) / R - α₀) := neg_pos.mpr hθneg
      have hgeom := norm_smoothedIntervalGridSum_le_inv_two_abs φ hL0 hL hN hθneg.ne
        (abs_fractSym_le _)
      rw [abs_of_neg hθneg] at hgeom
      have hfl : (fneg r : ℝ) ≤ (R : ℝ) * (-fractSym ((r : ℝ) / R - α₀)) :=
        Nat.floor_le (mul_nonneg hRr.le hneg_pos.le)
      have _hk_mem : K ≤ fneg r := (mem_Icc.mp (hmaps hr)).1
      have hkr_pos : (0 : ℝ) < fneg r := by exact_mod_cast (show 0 < fneg r by omega)
      have hinv_le : (1 + L) / (2 * (-fractSym ((r : ℝ) / R - α₀))) ≤
          ((1 + L) * (R : ℝ)) / (2 * (fneg r : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hneg_pos) (mul_pos two_pos hkr_pos)]
        nlinarith only [hfl, h1L_pos]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hgeom.trans hinv_le) 2
      calc
        ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
          ≤ (((1 + L) * (R : ℝ)) / (2 * (fneg r : ℝ))) ^ 2 := hsq
        _ = (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fneg r : ℝ) ^ 2) := by ring
    have himg_sub : Sneg.image fneg ⊆ Icc K R := fun k hk => by
      rcases mem_image.mp hk with ⟨r, hr, rfl⟩; exact hmaps hr
    calc
      ∑ r ∈ Sneg, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2
        ≤ ∑ r ∈ Sneg, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (fneg r : ℝ) ^ 2) :=
          sum_le_sum hterm_neg
      _ = ∑ k ∈ Sneg.image fneg, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ =>
            (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2))
            fun r₁ hr₁ r₂ hr₂ h => hinj hr₁ hr₂ h).symm
      _ ≤ ∑ k ∈ Icc K R, (1 + L) ^ 2 * ((R : ℝ) ^ 2 / 4) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  rw [hsplit, sum_union hdisj_pn]
  have hboth :
      ∑ r ∈ Spos, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 +
          ∑ r ∈ Sneg, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 ≤
        ((1 + L) ^ 2 * (R : ℝ) ^ 2 / 2) * ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have hadd := add_le_add hpos_le hneg_le
    rw [← mul_sum] at hadd
    linarith only [hadd]
  have hK_gt : 3 * W < (K : ℝ) - 1 := by
    have hlt := Nat.lt_floor_add_one (5 * W)
    linarith only [hlt, hW]
  have htel : ∑ k ∈ Icc K R, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (3 * W) :=
    (sum_inv_sq_Icc_le_local hK2).trans (one_div_le_one_div_of_le (by positivity) hK_gt.le)
  calc
    (1 / (R : ℝ)) * (∑ r ∈ Spos, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2 +
        ∑ r ∈ Sneg, ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / R - α₀))‖ ^ 2)
      ≤ (1 / (R : ℝ)) * (((1 + L) ^ 2 * (R : ℝ) ^ 2 / 2) * (1 / (3 * W))) :=
        mul_le_mul_of_nonneg_left
          (hboth.trans (mul_le_mul_of_nonneg_left htel (by positivity))) (by positivity)
    _ = (5 / 6 : ℝ) * ((1 + L) ^ 2 * ((N : ℝ) / W)) := by
        rw [hR]; push_cast
        calc
          (1 / (5 * (N : ℝ))) * (((1 + L) ^ 2 * (5 * (N : ℝ)) ^ 2 / 2) * (1 / (3 * W)))
            = ((5 * (N : ℝ)) / (5 * (N : ℝ))) *
                ((5 / 6 : ℝ) * ((1 + L) ^ 2 * ((N : ℝ) / W))) := by ring
          _ = (5 / 6 : ℝ) * ((1 + L) ^ 2 * ((N : ℝ) / W)) := by
              rw [div_self (mul_ne_zero (by norm_num) hNr.ne'), one_mul]
    _ ≤ (1 + L) ^ 2 * ((N : ℝ) / W) := by
        have hnn : 0 ≤ (1 + L) ^ 2 * ((N : ℝ) / W) := by positivity
        linarith only [hnn]

/-- Smoothed phase-preserving major-arc approximation obtained in one Abel step from
`exists_norm_sum_primeLog_majorArc_sub_le`. -/
theorem exists_norm_smoothedPrimeLog_majorArc_sub_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a q : ℕ, Nat.Coprime a q → 1 ≤ q → q < N →
      ∀ θ : ℝ,
        ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
              ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            smoothedIntervalGridSum φ N θ‖ ≤
          (1 + L) * (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * |θ| * N) := by
  obtain ⟨N₀, hM⟩ := exists_norm_sum_primeLog_majorArc_sub_le
  refine ⟨max N₀ 1, fun N hN a q hcop hq1 hqN θ => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  let Δ : ℕ → ℂ := fun n =>
    (if n.Prime then (Real.log n : ℂ) * ex ((n : ℝ) * ((a : ℝ) / q + θ)) else 0) -
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) * ex ((n : ℝ) * θ)
  let g : ℕ → ℂ := fun n => (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)
  have hpart : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ m ∈ Ioc N t, Δ m‖ ≤
        (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N) := by
    intro t hNt ht2
    have hrew : ∑ m ∈ Ioc N t, Δ m =
        ∑ p ∈ (Ioc N t).filter Nat.Prime, (Real.log p : ℂ) * ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
            ∑ m ∈ Ioc N t, ex ((m : ℝ) * θ) := by
      dsimp only [Δ]
      rw [sum_sub_distrib, ← mul_sum, sum_filter]
    rw [hrew]
    exact hM N hN0 a q hcop hq1 hqN θ t hNt ht2
  have hlhs_eq :
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
            ex ((p : ℝ) * ((a : ℝ) / q + θ)) -
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
          smoothedIntervalGridSum φ N θ =
      ∑ n ∈ Ioc N (2 * N), Δ n * g n := by
    dsimp only [Δ, g]
    unfold smoothedIntervalGridSum
    simp_rw [sub_mul]
    rw [sum_sub_distrib, sum_filter]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      by_cases hnp : n.Prime
      · rw [if_pos hnp, if_pos hnp, Complex.ofReal_mul]
        ring
      · rw [if_neg hnp, if_neg hnp, zero_mul]
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
  rw [hlhs_eq]
  refine (norm_sum_mul_le_of_partial Δ g (by omega : N ≤ 2 * N) hpart).trans ?_
  have hB_nn : 0 ≤ (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
      (1 + 2 * Real.pi * |θ| * N) := by
    have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1r
    positivity
  calc
    ((q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N)) *
        (‖g (2 * N)‖ + ∑ n ∈ Ico N (2 * N), ‖g (n + 1) - g n‖)
      ≤ ((q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * |θ| * N)) *
          (1 + L) :=
        mul_le_mul_of_nonneg_left (testWeight_grid_variation_le φ hL0 hL hN1) hB_nn
    _ = (1 + L) * (q : ℝ) * (8 + Real.log q) * (N : ℝ) ^ (49 / 50 : ℝ) *
          (1 + 2 * Real.pi * |θ| * N) := by ring

private lemma exists_norm_smoothedPrimeLog_minor_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    ∃ N_min : ℕ, ∀ N : ℕ, N_min ≤ N → ∀ a q : ℕ, Nat.Coprime a q →
      (N : ℝ) ^ (1 / 400 : ℝ) ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) →
      ∀ θ : ℝ, |θ| * N ≤ 1 →
        ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
              ex ((p : ℝ) * ((a : ℝ) / q + θ))‖ ≤
          (N : ℝ) ^ (2399 / 2400 : ℝ) := by
  obtain ⟨N_v, hv⟩ := exists_norm_sum_vonMangoldt_pow_le_power_saving
  have hev_2N : ∀ᶠ N : ℕ in atTop,
      (2 * (N : ℝ)) ^ (1 / 500 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ (1 / 500 : ℝ)),
      eventually_ge_atTop 1] with N hN hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    calc
      (2 * (N : ℝ)) ^ (1 / 500 : ℝ)
        = (2 : ℝ) ^ (1 / 500 : ℝ) * (N : ℝ) ^ (1 / 500 : ℝ) :=
          Real.mul_rpow (by norm_num) hNr.le
      _ ≤ (N : ℝ) ^ (1 / 2000 : ℝ) * (N : ℝ) ^ (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNr.le _)
      _ = (N : ℝ) ^ (1 / 400 : ℝ) := by rw [← Real.rpow_add hNr]; norm_num
  have hev_pp : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).bound
      (c := (1 / 8 : ℝ)) (by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      eventually_ge_atTop 4] with N hlog hN4
    have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith only [hNr])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hNr]) _)] at hlog
    have hl2 : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith only [hNr])]
      have h2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by linarith only [hNr])
      linarith only [h2]
    have hs2 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt (by linarith only [hNr])]
      linarith only [hNr]
    calc
      2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ))
        ≤ 2 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log (N : ℝ)) := by
          exact mul_le_mul (by linarith only [hs2]) hl2
            (Real.log_nonneg (by linarith only [hNr])) (by positivity)
      _ = 8 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) := by ring
      _ ≤ 8 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
          have hmul : 8 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) =
              (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
          rw [hmul, ← Real.rpow_add (by linarith only [hNr])]; norm_num
      _ ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hNr]) (by norm_num)
  have hev_const : ∀ᶠ N : ℕ in atTop,
      4 * (1 + L + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ) ≤ (N : ℝ) ^ (2399 / 2400 : ℝ) := by
    have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2400 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop (4 * (1 + L + 2 * Real.pi)),
      eventually_ge_atTop 1] with N hN hN1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    calc
      4 * (1 + L + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ)
        ≤ (N : ℝ) ^ (1 / 2400 : ℝ) * (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNr.le _)
      _ = (N : ℝ) ^ (2399 / 2400 : ℝ) := by rw [← Real.rpow_add hNr]; norm_num
  obtain ⟨N_min, hN_min⟩ := eventually_atTop.mp
    (hev_2N.and (hev_pp.and (hev_const.and (eventually_ge_atTop (max N_v 4)))))
  refine ⟨N_min, fun N hN a q hcop hq1 hq2 θ hθ => ?_⟩
  rcases hN_min N hN with ⟨h2N_500, hpp, hconst, hNv4⟩
  have hNv : N_v ≤ N := (le_max_left _ _).trans hNv4
  have _hN4 : 4 ≤ N := (le_max_right _ _).trans hNv4
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr1
  have hq_pos_r : (0 : ℝ) < q := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hq1
  have hq0 : q ≠ 0 := by
    have : 0 < q := by exact_mod_cast hq_pos_r
    exact this.ne'
  have hζ : IsPrimitiveRoot (ex ((a : ℝ) / q)) q := by
    have h := Complex.isPrimitiveRoot_exp_of_coprime a q hq0 hcop
    have heq : ex ((a : ℝ) / q) = Complex.exp (2 * Real.pi * Complex.I * (a / q)) := by
      rw [ex, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    rwa [heq]
  have hend : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
        2 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    intro t hNt ht2
    have htr : (N : ℝ) ≤ t := by exact_mod_cast hNt
    have ht2r : (t : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ht2
    have ht1 : (1 : ℝ) ≤ t := hNr1.trans htr
    have hqt1 : (t : ℝ) ^ (1 / 500 : ℝ) ≤ q :=
      ((Real.rpow_le_rpow (Nat.cast_nonneg t) ht2r (by norm_num)).trans h2N_500).trans hq1
    have hqt2 : (q : ℝ) ≤ (t : ℝ) ^ (499 / 500 : ℝ) :=
      (hq2.trans (Real.rpow_le_rpow hNpos.le htr (by norm_num))).trans
        (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
    refine (hv t (hNv.trans hNt) q hqt1 hqt2 _ hζ).trans ?_
    calc
      (t : ℝ) ^ (1199 / 1200 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1199 / 1200 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg t) ht2r (by norm_num)
      _ = (2 : ℝ) ^ (1199 / 1200 : ℝ) * (N : ℝ) ^ (1199 / 1200 : ℝ) :=
          Real.mul_rpow (by norm_num) hNpos.le
      _ ≤ 2 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
          have h2pow : (2 : ℝ) ^ (1199 / 1200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at h2pow
          exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hNpos.le _)
  have hpart : ∀ t : ℕ, N ≤ t → t ≤ 2 * N →
      ‖∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0)‖ ≤
        4 * (N : ℝ) ^ (1199 / 1200 : ℝ) := by
    intro t hNt ht2
    have hdecomp :
        ∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) =
          (∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n -
            ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n) -
          ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n := by
      rw [← sum_Ioc_eq_sub_Icc _ hNt,
        ← sum_filter_add_sum_filter_not (Ioc N t) Nat.Prime
          (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)]
      have hpr :
          ∑ n ∈ (Ioc N t).filter Nat.Prime,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n =
            ∑ n ∈ Ioc N t, (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) := by
        rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hnp : n.Prime
        · rw [if_pos hnp, if_pos hnp, ArithmeticFunction.vonMangoldt_apply_prime hnp]
        · rw [if_neg hnp, if_neg hnp]
      rw [hpr, add_sub_cancel_right]
    have h1 := hend t hNt ht2
    have h2 : ‖∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
        (N : ℝ) ^ (1199 / 1200 : ℝ) :=
      hv N hNv q ((Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)).trans hq1)
        (hq2.trans (Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num))) _ hζ
    have h3 :
        ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖ ≤
          (N : ℝ) ^ (1199 / 1200 : ℝ) := by
      have h2N1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
      calc
        ‖∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n‖
          ≤ ∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
              rw [norm_mul, norm_pow, norm_ex, one_pow, mul_one, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ ∑ n ∈ (Ioc 0 (2 * N)).filter (fun n => ¬ n.Prime),
              ArithmeticFunction.vonMangoldt n :=
              sum_le_sum_of_subset_of_nonneg
                (filter_subset_filter _ (Ioc_subset_Ioc (Nat.zero_le N) ht2))
                (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ = Chebyshev.psi ((2 * N : ℕ) : ℝ) - Chebyshev.theta ((2 * N : ℕ) : ℝ) :=
              sum_vonMangoldt_not_prime_eq (2 * N)
        _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) := by
              simpa only [Nat.cast_mul, Nat.cast_ofNat] using Chebyshev.psi_sub_theta_le h2N1
        _ ≤ (N : ℝ) ^ (1199 / 1200 : ℝ) := hpp
    rw [hdecomp]
    have htri1 := norm_sub_le
      (∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n -
        ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)
      (∑ n ∈ (Ioc N t).filter (fun n => ¬ n.Prime),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)
    have htri2 := norm_sub_le
      (∑ n ∈ Icc 1 t, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)
      (∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ex ((a : ℝ) / q) ^ n)
    linarith only [htri1, htri2, h1, h2, h3]
  let g : ℕ → ℂ := fun n => (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n : ℝ) * θ)
  have hrw :
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
            ex ((p : ℝ) * ((a : ℝ) / q + θ)) =
        ∑ n ∈ Ioc N (2 * N),
          (if n.Prime then (Real.log n : ℂ) * ex ((a : ℝ) / q) ^ n else 0) * g n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hnp : n.Prime
    · rw [if_pos hnp, if_pos hnp]
      dsimp only [g]
      have hex_eq : ex ((a : ℝ) / q) ^ n * ex ((n : ℝ) * θ) =
          ex ((n : ℝ) * ((a : ℝ) / q + θ)) := by
        rw [← ex_nat_mul, ← ex_add]
        congr 1; ring
      rw [Complex.ofReal_mul (φ ((n : ℝ) / (3 * (N : ℝ)))), ← hex_eq]
      ring
    · rw [if_neg hnp, if_neg hnp, zero_mul]
  rw [hrw]
  have hvar : ‖g (2 * N)‖ + ∑ n ∈ Ico N (2 * N), ‖g (n + 1) - g n‖ ≤
      1 + L + 2 * Real.pi := by
    have hlast : ‖g (2 * N)‖ ≤ 1 := by
      dsimp only [g]
      rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (φ.values _).1]
      exact (φ.values _).2
    have hstep : ∀ n ∈ Ico N (2 * N),
        ‖g (n + 1) - g n‖ ≤ L / (3 * (N : ℝ)) + 2 * Real.pi * |θ| := by
      intro n _
      dsimp only [g]
      have hsplit_g :
          (φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) * ex (((n + 1 : ℕ) : ℝ) * θ) -
              (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) * ex ((n : ℝ) * θ) =
            ((φ (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) : ℂ) -
              (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ)) * ex (((n + 1 : ℕ) : ℝ) * θ) +
            (φ ((n : ℝ) / (3 * (N : ℝ))) : ℂ) *
              (ex (((n + 1 : ℕ) : ℝ) * θ) - ex ((n : ℝ) * θ)) := by
        ring
      rw [hsplit_g]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_ex, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (hL _ _).trans ?_
        have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
        have hd : (((n + 1 : ℕ) : ℝ) / (3 * (N : ℝ))) - ((n : ℝ) / (3 * (N : ℝ))) =
            1 / (3 * (N : ℝ)) := by push_cast; ring
        rw [hd, abs_of_pos (one_div_pos.mpr h3N_pos), mul_one_div]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (φ.values _).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (φ.values _).2).trans ?_
        have hd := norm_ex_add_sub_le ((n : ℝ) * θ) θ
        rwa [show (n : ℝ) * θ + θ = ((n + 1 : ℕ) : ℝ) * θ by push_cast; ring] at hd
    calc
      ‖g (2 * N)‖ + ∑ n ∈ Ico N (2 * N), ‖g (n + 1) - g n‖
        ≤ 1 + ∑ _n ∈ Ico N (2 * N), (L / (3 * (N : ℝ)) + 2 * Real.pi * |θ|) :=
          add_le_add hlast (sum_le_sum hstep)
      _ = 1 + L / 3 + 2 * Real.pi * (|θ| * (N : ℝ)) := by
          rw [sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul, mul_add]
          have hcancel : (N : ℝ) * (L / (3 * (N : ℝ))) = L / 3 := by
            calc
              (N : ℝ) * (L / (3 * (N : ℝ))) = ((N : ℝ) / (N : ℝ)) * (L / 3) := by ring
              _ = L / 3 := by rw [div_self hNpos.ne', one_mul]
          rw [hcancel]
          ring
      _ ≤ 1 + L + 2 * Real.pi := by
          have hpiθ : 2 * Real.pi * (|θ| * (N : ℝ)) ≤ 2 * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left hθ (by positivity)
          linarith only [hpiθ, hL0]
  refine ((norm_sum_mul_le_of_partial _ g (by omega : N ≤ 2 * N) hpart).trans ?_).trans hconst
  calc
    4 * (N : ℝ) ^ (1199 / 1200 : ℝ) * (‖g (2 * N)‖ + ∑ n ∈ Ico N (2 * N), ‖g (n + 1) - g n‖)
      ≤ 4 * (N : ℝ) ^ (1199 / 1200 : ℝ) * (1 + L + 2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = 4 * (1 + L + 2 * Real.pi) * (N : ℝ) ^ (1199 / 1200 : ℝ) := by ring

private lemma abs_moebius_le_one_local (q : ℕ) : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree q
  · have hr : ((ArithmeticFunction.moebius q : ℝ)) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    have habs : |(ArithmeticFunction.moebius q : ℝ)| ^ 2 = 1 := by rw [sq_abs, hr]
    nlinarith only [habs, abs_nonneg (ArithmeticFunction.moebius q : ℝ)]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num

/-- Uniform minor-arc `L^∞` bound `‖smoothedPrimeGridSum φ (5 * N) N r‖ ≤ 2 (1 + L) N^(5999 / 6000)`
outside `majorArcGrid N`. -/
theorem exists_norm_smoothedPrimeGridSum_minor_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    ∃ N_sup : ℕ, ∀ N : ℕ, N_sup ≤ N →
      ∀ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
        ‖smoothedPrimeGridSum φ (5 * N) N r‖ ≤
          2 * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
  obtain ⟨N₀, hM⟩ := exists_norm_smoothedPrimeLog_majorArc_sub_le φ hL0 hL
  obtain ⟨N_min, hmin⟩ := exists_norm_smoothedPrimeLog_minor_le φ hL0 hL
  have hev_rpow : ∀ᶠ N : ℕ in atTop,
      (3 : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) ∧
        (1 + L) * (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ)) ≤
          (1 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
    have ht1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (399 / 400 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 200 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (59 / 6000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht1.eventually_ge_atTop 3,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht2.eventually_ge_atTop (18 * (1 + 2 * Real.pi)),
      eventually_ge_atTop 3] with N h3 hlog hgrow hN3
    refine ⟨h3, ?_⟩
    have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
    have h8log : 8 + Real.log (N : ℝ) ≤ 9 * (N : ℝ) ^ (1 / 200 : ℝ) := by
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith only [hlog, h1r]
    have h1pi : 1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ) ≤
        (1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 400 : ℝ) := by
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      linarith only [h1r]
    have hbase :
        (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ)) ≤
          (1 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
      calc
        (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ))
          ≤ (N : ℝ) ^ (1 / 400 : ℝ) * (9 * (N : ℝ) ^ (1 / 200 : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              ((1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 400 : ℝ)) := by
            have hm1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h8log (Real.rpow_nonneg hNpos.le (1 / 400 : ℝ)))
              (Real.rpow_nonneg hNpos.le (49 / 50 : ℝ))
            exact mul_le_mul hm1 h1pi (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) * (18 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (99 / 100 : ℝ) := by
            have hrp : (N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) *
                (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) =
                (N : ℝ) ^ (99 / 100 : ℝ) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
              norm_num
            calc
              (N : ℝ) ^ (1 / 400 : ℝ) * (9 * (N : ℝ) ^ (1 / 200 : ℝ)) *
                  (N : ℝ) ^ (49 / 50 : ℝ) * ((1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 400 : ℝ))
                = (1 / 2 : ℝ) * (18 * (1 + 2 * Real.pi)) *
                    ((N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (1 / 200 : ℝ) *
                      (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ)) := by ring
              _ = (1 / 2 : ℝ) * (18 * (1 + 2 * Real.pi)) * (N : ℝ) ^ (99 / 100 : ℝ) := by
                  rw [hrp]
        _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (59 / 6000 : ℝ) * (N : ℝ) ^ (99 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrow (by norm_num))
              (Real.rpow_nonneg hNpos.le _)
        _ = (1 / 2 : ℝ) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
    have hmul := mul_le_mul_of_nonneg_left hbase (by linarith only [hL0] : 0 ≤ 1 + L)
    linarith only [hmul]
  obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp hev_rpow
  refine ⟨max (max N₀ N_min) (max N_r 4), fun N hN r hr_mem => ?_⟩
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNmin : N_min ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNr_idx : N_r ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have _hN4 : 4 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rcases hN_r N hNr_idx with ⟨h3_399, hmaj_err⟩
  have hN1 : 1 ≤ N := by omega
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hNr1
  have h1L_pos : 0 < 1 + L := by linarith only [hL0]
  have hr_not_maj : r ∉ majorArcGrid N := (mem_filter.mp hr_mem).2
  have hK_pos : 0 < ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ := by
    have h3K : 3 ≤ ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ :=
      (show 3 = ⌊(3 : ℝ)⌋₊ by norm_num) ▸ Nat.floor_mono h3_399
    omega
  obtain ⟨m, a', q', hq'1, hq'K, hcop, hdir⟩ :=
    exists_coprime_approx ((r : ℝ) / ((5 * N : ℕ) : ℝ)) hK_pos
  have hq'r_pos : (0 : ℝ) < q' := by exact_mod_cast hq'1
  have hq'r_1 : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
  have hK_gt : (N : ℝ) ^ (399 / 400 : ℝ) < (⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hq'le : (q' : ℝ) ≤ (N : ℝ) ^ (399 / 400 : ℝ) :=
    (show (q' : ℝ) ≤ ⌊(N : ℝ) ^ (399 / 400 : ℝ)⌋₊ by exact_mod_cast hq'K).trans
      (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
  set θ : ℝ := (r : ℝ) / ((5 * N : ℕ) : ℝ) - (m : ℝ) - (a' : ℝ) / q'
  have hθ_le : |θ| ≤ 1 / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ)) :=
    hdir.trans (one_div_le_one_div_of_le
      (mul_pos hq'r_pos (Real.rpow_pos_of_pos hNpos _))
      (mul_le_mul_of_nonneg_left hK_gt.le hq'r_pos.le))
  have hsum_eq :
      smoothedPrimeGridSum φ (5 * N) N r =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
            ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) := by
    unfold smoothedPrimeGridSum
    refine sum_congr rfl fun p _ => ?_
    congr 1
    rw [mul_div_assoc]
    exact ex_natCast_mul_of_eq_add_int p m (by dsimp only [θ]; ring)
  rw [hsum_eq]
  by_cases hq'_case : (N : ℝ) ^ (1 / 400 : ℝ) ≤ (q' : ℝ)
  · have hθN : |θ| * (N : ℝ) ≤ 1 := by
      have hprod : (N : ℝ) ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) := by
        calc
          (N : ℝ) = (N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          _ ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
            mul_le_mul_of_nonneg_right hq'_case (Real.rpow_nonneg hNpos.le _)
      calc
        |θ| * (N : ℝ)
          ≤ (1 / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hθ_le hNpos.le
        _ = (N : ℝ) / ((q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ)) := one_div_mul_eq_div _ _
        _ ≤ 1 := (div_le_one (mul_pos hq'r_pos (Real.rpow_pos_of_pos hNpos _))).mpr hprod
    refine (hmin N hNmin a' q' hcop hq'_case hq'le θ hθN).trans ?_
    calc
      (N : ℝ) ^ (2399 / 2400 : ℝ)
        ≤ (N : ℝ) ^ (5999 / 6000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)
      _ ≤ 2 * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
          have hnn := Real.rpow_nonneg hNpos.le (5999 / 6000 : ℝ)
          nlinarith only [hnn, hL0]
  · have hq'_lt : (q' : ℝ) < (N : ℝ) ^ (1 / 400 : ℝ) := lt_of_not_ge hq'_case
    have hq'N : q' < N := by
      have hr : (q' : ℝ) < (N : ℝ) :=
        hq'_lt.trans_le ((Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)).trans_eq
          (Real.rpow_one _))
      exact_mod_cast hr
    have hθN : |θ| * (N : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := by
      have h1_le_q : (N : ℝ) ^ (399 / 400 : ℝ) ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hNpos.le _) hq'r_1
      calc
        |θ| * (N : ℝ)
          ≤ (1 / ((N : ℝ) ^ (399 / 400 : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right
              (hθ_le.trans (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos _) h1_le_q))
              hNpos.le
        _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (399 / 400 : ℝ) := by
            rw [Real.rpow_one, one_div_mul_eq_div]
        _ = (N : ℝ) ^ (1 / 400 : ℝ) := by rw [← Real.rpow_sub hNpos]; norm_num
    have hrem :
        ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
            ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
              ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) -
          (((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
            smoothedIntervalGridSum φ N θ‖ ≤
          (1 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
      refine (hM N hN0 a' q' hcop hq'1 hq'N θ).trans ?_
      have hlogq' : Real.log (q' : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hq'r_pos (by exact_mod_cast hq'N.le)
      have hbr1 : (1 + L) * (q' : ℝ) * (8 + Real.log q') ≤
          (1 + L) * (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) := by
        have hm : (q' : ℝ) * (8 + Real.log q') ≤
            (N : ℝ) ^ (1 / 400 : ℝ) * (8 + Real.log (N : ℝ)) :=
          mul_le_mul hq'_lt.le (by linarith only [hlogq'])
            (add_nonneg (by norm_num) (Real.log_nonneg hq'r_1)) (Real.rpow_nonneg hNpos.le _)
        nlinarith only [hm, h1L_pos]
      have hbr2 : 1 + 2 * Real.pi * |θ| * (N : ℝ) ≤
          1 + 2 * Real.pi * (N : ℝ) ^ (1 / 400 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hθN (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        linarith only [hmul]
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hNpos.le _))
        hbr2 (by positivity) (by positivity)).trans hmaj_err
    have hmain_le :
        ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
            smoothedIntervalGridSum φ N θ‖ ≤
          (3 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
      by_cases hq'Q : q' ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊
      · have ha₀_lt : a' % q' < q' := Nat.mod_lt a' hq'1
        have ha₀_cop : (a' % q').Coprime q' := by
          rw [Nat.Coprime, ← Nat.gcd_rec q' a', Nat.gcd_comm]; exact hcop
        have hqa_mem : (q', a' % q') ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
          simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range]
          exact ⟨⟨⟨hq'1, hq'Q⟩, lt_of_lt_of_le ha₀_lt (hq'Q.trans (Nat.le_succ _))⟩,
            ha₀_lt, ha₀_cop⟩
        have hr_not_arc : r ∉ innerMajorArc N q' (a' % q') := fun h =>
          hr_not_maj (mem_biUnion.mpr ⟨(q', a' % q'), hqa_mem, h⟩)
        have hcirc_gt :
            (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q' (a' % q') r| := by
          by_contra hle
          exact hr_not_arc (mem_filter.mpr ⟨(mem_filter.mp hr_mem).1, le_of_not_gt hle⟩)
        have hθ_lt_half : |θ| < 1 / 2 := by
          have hle_third : |θ| ≤ 1 / 3 := by
            refine hθ_le.trans (one_div_le_one_div_of_le (by norm_num) ?_)
            calc
              (3 : ℝ) = 1 * 3 := by ring
              _ ≤ (q' : ℝ) * (N : ℝ) ^ (399 / 400 : ℝ) :=
                mul_le_mul hq'r_1 h3_399 (by norm_num) hq'r_pos.le
          linarith only [hle_third]
        have hcirc_eq : circOffset (5 * N) q' (a' % q') r = θ := by
          unfold circOffset
          refine fractSym_eq_of_abs_lt_half (m + ((a' / q' : ℕ) : ℤ)) ?_ hθ_lt_half
          have hdiv_a : (a' : ℝ) = (q' : ℝ) * ((a' / q' : ℕ) : ℝ) + ((a' % q' : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod a' q').symm
          have ha_frac : (a' : ℝ) / q' = ((a' / q' : ℕ) : ℝ) + ((a' % q' : ℕ) : ℝ) / q' := by
            rw [hdiv_a, add_div, mul_div_cancel_left₀ _ hq'r_pos.ne']
          simp only [θ, Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
          linarith only [ha_frac]
        rw [hcirc_eq] at hcirc_gt
        have hθ_pos : 0 < |θ| := lt_trans (div_pos (Real.rpow_pos_of_pos hNpos _) hNpos) hcirc_gt
        have hgeom := norm_smoothedIntervalGridSum_le_inv_two_abs φ hL0 hL hN1
          (abs_pos.mp hθ_pos) hθ_lt_half.le
        have hcoeff_le1 :
            ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ))‖ ≤ 1 := by
          rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
          have htot1 : (1 : ℝ) ≤ q'.totient := by exact_mod_cast Nat.totient_pos.mpr hq'1
          exact (div_le_one (lt_of_lt_of_le zero_lt_one htot1)).mpr
            ((abs_moebius_le_one_local q').trans htot1)
        rw [norm_mul]
        calc
          ‖(((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ))‖ *
              ‖smoothedIntervalGridSum φ N θ‖
            ≤ 1 * ((1 + L) / (2 * |θ|)) :=
              mul_le_mul hcoeff_le1 hgeom (norm_nonneg _) zero_le_one
          _ ≤ ((1 + L) * (N : ℝ)) / (2 * (N : ℝ) ^ (1 / 1000 : ℝ)) := by
              rw [one_mul, div_le_div_iff₀ (by positivity)
                (mul_pos two_pos (Real.rpow_pos_of_pos hNpos _))]
              have hmul := (div_lt_iff₀ hNpos).mp hcirc_gt
              nlinarith only [hmul, h1L_pos]
          _ = (1 / 2 : ℝ) * (1 + L) * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = (1 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (999 / 1000 : ℝ) := by
              rw [← Real.rpow_sub hNpos]; norm_num
          _ ≤ (3 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
              have hexp := Real.rpow_le_rpow_of_exponent_le hNr1
                (by norm_num : (999 / 1000 : ℝ) ≤ 5999 / 6000)
              have hnn := Real.rpow_nonneg hNpos.le (999 / 1000 : ℝ)
              nlinarith only [hexp, hnn, h1L_pos]
      · by_cases hsq : Squarefree q'
        · have hq'_gt : (N : ℝ) ^ (1 / 3000 : ℝ) < (q' : ℝ) :=
            (Nat.floor_lt (Real.rpow_nonneg hNpos.le _)).mp (Nat.lt_of_not_ge hq'Q)
          have htot_sq : (q' : ℝ) ≤ 2 * (q'.totient : ℝ) ^ 2 := by
            exact_mod_cast le_two_mul_totient_sq_of_squarefree hsq
          have htot_pos : (0 : ℝ) < q'.totient := by exact_mod_cast Nat.totient_pos.mpr hq'1
          have htot_ge : (N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2 ≤ (q'.totient : ℝ) := by
            have hlt2 : (N : ℝ) ^ (1 / 3000 : ℝ) / 2 ≤ (q'.totient : ℝ) ^ 2 := by
              linarith only [hq'_gt, htot_sq]
            have hsq_le := Real.sqrt_le_sqrt hlt2
            rw [Real.sqrt_sq htot_pos.le, Real.sqrt_div (Real.rpow_nonneg hNpos.le _),
              Real.sqrt_eq_rpow ((N : ℝ) ^ (1 / 3000 : ℝ)), ← Real.rpow_mul hNpos.le] at hsq_le
            norm_num at hsq_le
            exact hsq_le
          have hmu1 : ‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact abs_moebius_le_one_local q'
          rw [norm_mul, norm_div, Complex.norm_natCast]
          have hdiv_tot :
              ‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ / (q'.totient : ℝ) ≤
                1 / ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2) :=
            (div_le_div_of_nonneg_right hmu1 htot_pos.le).trans
              (one_div_le_one_div_of_le
                (div_pos (Real.rpow_pos_of_pos hNpos _) (Real.sqrt_pos.mpr zero_lt_two)) htot_ge)
          have hsqrt2_le : Real.sqrt 2 ≤ (3 / 2 : ℝ) :=
            (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
          calc
            (‖((ArithmeticFunction.moebius q' : ℤ) : ℂ)‖ / (q'.totient : ℝ)) *
                ‖smoothedIntervalGridSum φ N θ‖
              ≤ (1 / ((N : ℝ) ^ (1 / 6000 : ℝ) / Real.sqrt 2)) * (N : ℝ) :=
                mul_le_mul hdiv_tot (norm_smoothedIntervalGridSum_le φ N θ)
                  (norm_nonneg _) (by positivity)
            _ = Real.sqrt 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 6000 : ℝ)) := by
                rw [Real.rpow_one, one_div_div]; ring
            _ = Real.sqrt 2 * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
                rw [← Real.rpow_sub hNpos]; norm_num
            _ ≤ (3 / 2 : ℝ) * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ) := by
                have hnn := Real.rpow_nonneg hNpos.le (5999 / 6000 : ℝ)
                nlinarith only [hsqrt2_le, hnn, hL0]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp only [Int.cast_zero, zero_div, zero_mul, norm_zero]
          positivity
    have htri := norm_add_le
      (∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
        ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
          ex ((p : ℝ) * ((a' : ℝ) / q' + θ)) -
        (((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
          smoothedIntervalGridSum φ N θ)
      ((((ArithmeticFunction.moebius q' : ℤ) : ℂ) / (q'.totient : ℂ)) *
        smoothedIntervalGridSum φ N θ)
    rw [sub_add_cancel] at htri
    linarith only [htri, hrem, hmain_le]

private def smoothedMajorArcModelTerm (φ : ℝ → ℝ) (N M q a r : ℕ) : ℂ :=
  (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
    smoothedIntervalGridSum φ N (circOffset (5 * N) q a r) ^ 2 *
    ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))

private lemma sum_fareyCenters_eq_sum_Icc_local (Q : ℕ) (F : ℕ × ℕ → ℂ) :
    ∑ qa ∈ fareyCenters Q, F qa =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (·.Coprime q), F (q, a) := by
  rw [← Finset.sum_sigma (s := Icc 1 Q) (t := fun q => (range q).filter (·.Coprime q))
    (f := fun x => F (x.1, x.2))]
  refine sum_bij (fun qa _ => ⟨qa.1, qa.2⟩) ?_ ?_ ?_ ?_
  · intro qa hqa
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range, mem_sigma] at hqa ⊢
    exact ⟨hqa.1.1, hqa.2.1, hqa.2.2⟩
  · intro qa₁ _ qa₂ _ h
    cases qa₁; cases qa₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro s hs
    simp only [mem_sigma, mem_Icc, mem_filter, mem_range] at hs
    refine ⟨(s.1, s.2), ?_, rfl⟩
    simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨hs.1, lt_of_lt_of_le hs.2.1 (hs.1.2.trans (Nat.le_succ Q))⟩, hs.2.1, hs.2.2⟩
  · intro _ _; rfl

private lemma norm_smoothedPrimeGridSum_le_mul_log (φ : TestWeight) {R N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    ‖smoothedPrimeGridSum φ R N r‖ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  unfold smoothedPrimeGridSum
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hNr]
  calc
    ‖∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
        ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) * ex ((p : ℝ) * r / R)‖
      ≤ ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, Real.log p := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
        rw [norm_mul, norm_ex, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (φ.values _).1 (Real.log_nonneg hp_pos))]
        exact mul_le_of_le_one_left (Real.log_nonneg hp_pos) (φ.values _).2
    _ ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) := by
        refine (sum_le_sum fun p hp => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => Real.log_nonneg h2N1)
        exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos)
          (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)
    _ = (N : ℝ) * Real.log (2 * (N : ℝ)) := by
        rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]

/-- **Smoothed major-arc asymptotic on `[3 N, 3 N + 3 H]`:** for all sufficiently large `N`,
`1 ≤ H ≤ 2 * N^(11999 / 12000)`, and even `M ∈ [3 N, 3 N + 3 H]`, the normalized real major-arc
contribution approximates `φ.mass * singularSeries M` to within `(1 / 2) * M^(-1 / 40000)`. -/
theorem exists_abs_smoothedMajorArc_sub_mainTerm_le (φ : TestWeight) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x y : ℝ, |φ x - φ y| ≤ L * |x - y|) :
    ∃ N_maj : ℕ, ∀ N : ℕ, N_maj ≤ N → ∀ H : ℕ, 1 ≤ H →
      (H : ℝ) ≤ 2 * (N : ℝ) ^ (11999 / 12000 : ℝ) →
      ∀ M : ℕ, Even M → 3 * N ≤ M → M ≤ 3 * N + 3 * H →
        |(1 / (3 * (N : ℝ))) *
            ((1 / ((5 * N : ℕ) : ℂ)) *
              ∑ r ∈ majorArcGrid N,
                smoothedPrimeGridSum φ (5 * N) N r ^ 2 *
                  ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))).re -
          φ.mass * singularSeries M| ≤
          (1 / 2 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
  obtain ⟨N₀, hM_approx⟩ := exists_norm_smoothedPrimeLog_majorArc_sub_le φ hL0 hL
  obtain ⟨N_ss, hss⟩ := exists_abs_truncatedRamanujan_sub_singularSeries_le
  obtain ⟨C_ss, hC_ss_pos, hss_upper⟩ := singularSeries_le_rpow_eps (ε := (1 / 200000 : ℝ))
    (by norm_num)
  have hev : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (1 / 600 : ℝ) < (N : ℝ) ∧
        6 * (N : ℝ) ^ (11999 / 12000 : ℝ) ≤ (N : ℝ) ∧
        (1 / (3 * (N : ℝ))) *
          ((1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
            (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) *
              (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))) ≤
          (1 / 16 : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ∧
        (1 / (3 * (N : ℝ))) * ((1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ)) ≤
          (1 / 16 : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ∧
        φ.mass * (N : ℝ) ^ (-(1 / 35000 : ℝ)) ≤
          (1 / 16 : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ∧
        ((4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) *
            (C_ss * (4 * (N : ℝ)) ^ (1 / 200000 : ℝ) + 1) ≤
          (1 / 16 : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
    have ht_disj : Tendsto (fun N : ℕ => (N : ℝ) ^ (599 / 600 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht_H : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 12000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o := (isLittleO_log_rpow_atTop (r := (1 / 1000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht_e1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (599 / 40000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht_e2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (77 / 120000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht_e3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 280000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht_e4 : Tendsto (fun N : ℕ => (N : ℝ) ^ (32 / 600000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    let K₁ : ℝ := 16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (27 * (1 + L) * (1 + 2 * Real.pi))
    let K₂ : ℝ := 16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * ((1 + L) ^ 2 / 3)
    let K₃ : ℝ := 16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * φ.mass
    let K₄ : ℝ := 16 * (4 : ℝ) ^ (1 / 40000 : ℝ) *
      ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1))
    filter_upwards [ht_disj.eventually_gt_atTop 2,
      ht_H.eventually_ge_atTop 6,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o,
      ht_e1.eventually_ge_atTop K₁,
      ht_e2.eventually_ge_atTop K₂,
      ht_e3.eventually_ge_atTop K₃,
      ht_e4.eventually_ge_atTop K₄,
      eventually_ge_atTop 6] with N hdisj hH6 hlog he1 he2 he3 he4 hN6
    have hNr : (6 : ℝ) ≤ N := by exact_mod_cast hN6
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    have h4N_inv : (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) =
        (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := (Real.mul_rpow (by norm_num) hNpos.le).symm
    have h4_cancel : (4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        2 * (N : ℝ) ^ (1 / 600 : ℝ)
          < (N : ℝ) ^ (599 / 600 : ℝ) * (N : ℝ) ^ (1 / 600 : ℝ) :=
            mul_lt_mul_of_pos_right hdisj (Real.rpow_pos_of_pos hNpos _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    · calc
        6 * (N : ℝ) ^ (11999 / 12000 : ℝ)
          ≤ (N : ℝ) ^ (1 / 12000 : ℝ) * (N : ℝ) ^ (11999 / 12000 : ℝ) :=
            mul_le_mul_of_nonneg_right hH6 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    · have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
        abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog
      have h1r : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have h8log : 8 + Real.log (N : ℝ) ≤ 9 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        linarith only [hlog, h1r]
      have hl2N : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        have hl2 : Real.log 2 ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith only [hNr])
        linarith only [hl2, hlog]
      have h1pi : 1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ) ≤
          (1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 1000 : ℝ) := by linarith only [h1r]
      have hinner :
          (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) ≤
            (36 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) * (N : ℝ) ^ (2950 / 3000 : ℝ) := by
        have hm1 : (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) ≤
            (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (9 * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left h8log (by positivity)
        have hm2 : 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) ≤
            2 * (N : ℝ) * (2 * (N : ℝ) ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2N (by positivity)
        calc
          (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))
            ≤ ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (9 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (N : ℝ) ^ (49 / 50 : ℝ) *
                ((1 + 2 * Real.pi) * (N : ℝ) ^ (1 / 1000 : ℝ))) *
                (2 * (N : ℝ) * (2 * (N : ℝ) ^ (1 / 1000 : ℝ))) :=
              mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg hNpos.le _))
                  h1pi (by positivity) (by positivity))
                hm2 (mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hNr])))
                (by positivity)
          _ = (36 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) *
                ((N : ℝ) ^ (1 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (49 / 50 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (1 / 1000 : ℝ)) := by ring
          _ = (36 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) * (N : ℝ) ^ (2950 / 3000 : ℝ) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
                ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
              congr 2; norm_num
      have hlhs_le :
          (1 / (3 * (N : ℝ))) *
            ((1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
              (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) *
                (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))) ≤
            (27 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-(45 / 3000 : ℝ)) := by
        calc
          (1 / (3 * (N : ℝ))) *
              ((1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
                (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) *
                  (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                  (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))))
            ≤ (1 / (3 * (N : ℝ))) *
                ((1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
                  (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                  ((36 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) *
                    (N : ℝ) ^ (2950 / 3000 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity))
                (by positivity)
          _ = ((396 / 15 : ℝ) * (1 + L) * (1 + 2 * Real.pi)) *
                (((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (2950 / 3000 : ℝ)) / (N : ℝ)) := by
              calc
                (1 / (3 * (N : ℝ))) *
                    ((1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
                      (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                      ((36 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) *
                        (N : ℝ) ^ (2950 / 3000 : ℝ)))
                  = ((N : ℝ) / (N : ℝ)) * (((396 / 15 : ℝ) * (1 + L) * (1 + 2 * Real.pi)) *
                      (((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                        (N : ℝ) ^ (2950 / 3000 : ℝ)) / (N : ℝ))) := by ring
                _ = ((396 / 15 : ℝ) * (1 + L) * (1 + 2 * Real.pi)) *
                      (((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                        (N : ℝ) ^ (2950 / 3000 : ℝ)) / (N : ℝ)) := by
                    rw [div_self hNpos.ne', one_mul]
          _ = ((396 / 15 : ℝ) * (1 + L) * (1 + 2 * Real.pi)) *
                (N : ℝ) ^ (-(45 / 3000 : ℝ)) := by
              conv_lhs => rw [show ((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                (N : ℝ) ^ (2950 / 3000 : ℝ)) / (N : ℝ) =
                ((N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) *
                  (N : ℝ) ^ (2950 / 3000 : ℝ)) / (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_sub hNpos]
              congr 2; norm_num
          _ ≤ (27 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-(45 / 3000 : ℝ)) := by
              have hnn := Real.rpow_nonneg hNpos.le (-(45 / 3000 : ℝ))
              have hpi_nn : 0 ≤ (1 + L) * (1 + 2 * Real.pi) := by positivity
              nlinarith only [hnn, hpi_nn]
      refine hlhs_le.trans ?_
      have hmul_e1 := mul_le_mul_of_nonneg_right he1
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 40000 : ℝ)))
          (Real.rpow_nonneg hNpos.le (-(45 / 3000 : ℝ))))
      dsimp only [K₁] at hmul_e1
      have hrew_l :
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (27 * (1 + L) * (1 + 2 * Real.pi)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) =
            16 * ((27 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) := by
        calc
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (27 * (1 + L) * (1 + 2 * Real.pi)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(45 / 3000 : ℝ)))
            = 16 * ((4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ))) *
                ((27 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) := by ring
          _ = 16 * ((27 * (1 + L) * (1 + 2 * Real.pi)) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) := by
              rw [h4_cancel, mul_one]
      have hrew_r :
          (N : ℝ) ^ (599 / 40000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) =
            (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
        calc
          (N : ℝ) ^ (599 / 40000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(45 / 3000 : ℝ)))
            = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
                ((N : ℝ) ^ (599 / 40000 : ℝ) * (N : ℝ) ^ (-(45 / 3000 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
          _ = (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := h4N_inv
      rw [hrew_l, hrew_r] at hmul_e1
      linarith only [hmul_e1]
    · have hlhs_eq :
          (1 / (3 * (N : ℝ))) * ((1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ)) =
            ((1 + L) ^ 2 / 3) * (N : ℝ) ^ (-(2 / 3000 : ℝ)) := by
        calc
          (1 / (3 * (N : ℝ))) * ((1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ))
            = ((1 + L) ^ 2 / 3) * ((N : ℝ) ^ (2998 / 3000 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = ((1 + L) ^ 2 / 3) * (N : ℝ) ^ (-(2 / 3000 : ℝ)) := by
              rw [← Real.rpow_sub hNpos]; congr 2; norm_num
      rw [hlhs_eq]
      have hmul_e2 := mul_le_mul_of_nonneg_right he2
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 40000 : ℝ)))
          (Real.rpow_nonneg hNpos.le (-(2 / 3000 : ℝ))))
      dsimp only [K₂] at hmul_e2
      have hr1 :
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * ((1 + L) ^ 2 / 3) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) =
            16 * (((1 + L) ^ 2 / 3) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) := by
        calc
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * ((1 + L) ^ 2 / 3) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(2 / 3000 : ℝ)))
            = 16 * ((4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ))) *
                (((1 + L) ^ 2 / 3) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) := by ring
          _ = 16 * (((1 + L) ^ 2 / 3) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) := by
              rw [h4_cancel, mul_one]
      have hr2 :
          (N : ℝ) ^ (77 / 120000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) =
            (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
        calc
          (N : ℝ) ^ (77 / 120000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(2 / 3000 : ℝ)))
            = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
                ((N : ℝ) ^ (77 / 120000 : ℝ) * (N : ℝ) ^ (-(2 / 3000 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
          _ = (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := h4N_inv
      rw [hr1, hr2] at hmul_e2
      linarith only [hmul_e2]
    · have hmul_e3 := mul_le_mul_of_nonneg_right he3
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 40000 : ℝ)))
          (Real.rpow_nonneg hNpos.le (-(1 / 35000 : ℝ))))
      dsimp only [K₃] at hmul_e3
      have hr1 :
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * φ.mass *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 35000 : ℝ))) =
            16 * (φ.mass * (N : ℝ) ^ (-(1 / 35000 : ℝ))) := by
        calc
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) * φ.mass *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 35000 : ℝ)))
            = 16 * ((4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ))) *
                (φ.mass * (N : ℝ) ^ (-(1 / 35000 : ℝ))) := by ring
          _ = 16 * (φ.mass * (N : ℝ) ^ (-(1 / 35000 : ℝ))) := by rw [h4_cancel, mul_one]
      have hr2 :
          (N : ℝ) ^ (1 / 280000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 35000 : ℝ))) =
            (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
        calc
          (N : ℝ) ^ (1 / 280000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 35000 : ℝ)))
            = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
                ((N : ℝ) ^ (1 / 280000 : ℝ) * (N : ℝ) ^ (-(1 / 35000 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
          _ = (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := h4N_inv
      rw [hr1, hr2] at hmul_e3
      linarith only [hmul_e3]
    · have hlhs_le :
          ((4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) *
              (C_ss * (4 * (N : ℝ)) ^ (1 / 200000 : ℝ) + 1) ≤
            ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
              (N : ℝ) ^ (-(47 / 600000 : ℝ)) := by
        have h1_le_Nr : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 200000 : ℝ) :=
          Real.one_le_rpow hN1 (by norm_num)
        rw [Real.mul_rpow (by norm_num) hNpos.le]
        have hbr : C_ss * ((4 : ℝ) ^ (1 / 200000 : ℝ) * (N : ℝ) ^ (1 / 200000 : ℝ)) + 1 ≤
            (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1) * (N : ℝ) ^ (1 / 200000 : ℝ) := by
          linarith only [h1_le_Nr]
        calc
          ((4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) *
              (C_ss * ((4 : ℝ) ^ (1 / 200000 : ℝ) * (N : ℝ) ^ (1 / 200000 : ℝ)) + 1)
            ≤ ((4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) *
                ((C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1) * (N : ℝ) ^ (1 / 200000 : ℝ)) :=
              mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
                ((N : ℝ) ^ (-(1 / 12000 : ℝ)) * (N : ℝ) ^ (1 / 200000 : ℝ)) := by ring
          _ = ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
                (N : ℝ) ^ (-(47 / 600000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
      refine hlhs_le.trans ?_
      have hmul_e4 := mul_le_mul_of_nonneg_right he4
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 40000 : ℝ)))
          (Real.rpow_nonneg hNpos.le (-(47 / 600000 : ℝ))))
      dsimp only [K₄] at hmul_e4
      have hr1 :
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) *
              ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(47 / 600000 : ℝ))) =
            16 * (((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
              (N : ℝ) ^ (-(47 / 600000 : ℝ))) := by
        calc
          16 * (4 : ℝ) ^ (1 / 40000 : ℝ) *
              ((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(47 / 600000 : ℝ)))
            = 16 * ((4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ))) *
                (((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
                  (N : ℝ) ^ (-(47 / 600000 : ℝ))) := by ring
          _ = 16 * (((4 + 3 * L) * 2 * (C_ss * (4 : ℝ) ^ (1 / 200000 : ℝ) + 1)) *
                (N : ℝ) ^ (-(47 / 600000 : ℝ))) := by rw [h4_cancel, mul_one]
      have hr2 :
          (N : ℝ) ^ (32 / 600000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(47 / 600000 : ℝ))) =
            (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
        calc
          (N : ℝ) ^ (32 / 600000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(47 / 600000 : ℝ)))
            = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
                ((N : ℝ) ^ (32 / 600000 : ℝ) * (N : ℝ) ^ (-(47 / 600000 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
          _ = (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := h4N_inv
      rw [hr1, hr2] at hmul_e4
      linarith only [hmul_e4]
  obtain ⟨N_e, hN_e⟩ := eventually_atTop.mp hev
  refine ⟨max (max N₀ N_ss) (max N_e 6), fun N hN H hH1 hH_ub M hMeven hM_lo hM_hi => ?_⟩
  have hN0 : N₀ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNss : N_ss ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : N_e ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6 : 6 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rcases hN_e N hNe with ⟨hdisj_pow, h6H_N, herr1, herr2, herr3, herr4⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h3H_le_N : 3 * H ≤ N := by
    have hr : 3 * (H : ℝ) ≤ (N : ℝ) := by linarith only [hH_ub, h6H_N]
    exact_mod_cast hr
  have hM2 : 2 ≤ M := by omega
  have hM4N : M ≤ 4 * N := by omega
  have hMR : M < 5 * N := by omega
  have h4NR : 4 * N < 5 * N := by omega
  have hMr_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMr_le4N : (M : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hM4N
  have hM_rpow_ge : (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hMr_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hMr_pos _)
      (Real.rpow_le_rpow hMr_pos.le hMr_le4N (by norm_num))
  have hW1 : 1 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := Real.one_le_rpow hNr1 (by norm_num)
  have hQ_le : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hNpos.le _)
  have hQ2W : 2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) < (N : ℝ) := by
    have hsq : (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / 3000 : ℝ) := by
      calc
        (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2
          ≤ ((N : ℝ) ^ (1 / 3000 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = (N : ℝ) ^ (2 / 3000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    calc
      2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 * (N : ℝ) ^ (1 / 1000 : ℝ)
        ≤ 2 * (N : ℝ) ^ (2 / 3000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two)
            (Real.rpow_nonneg hNpos.le _)
      _ = 2 * (N : ℝ) ^ (1 / 600 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; norm_num
      _ < (N : ℝ) := hdisj_pow
  -- Split majorArcGrid N into pairwise-disjoint inner major arcs
  have hdisj_arcs :
      (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun qa => innerMajorArc N qa.1 qa.2) :=
    fun qa₁ h₁ qa₂ h₂ hne => disjoint_innerMajorArc (by omega) hQ2W h₁ h₂ hne
  have hbiUnion_eq :
      ∑ r ∈ majorArcGrid N,
          smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
        ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          ∑ r ∈ innerMajorArc N qa.1 qa.2,
            smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) :=
    sum_biUnion hdisj_arcs
  -- (A) Approximate `smoothedPrimeGridSum²` by `smoothedMajorArcModelTerm`
  have happrox_le :
      ‖(1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                smoothedMajorArcModelTerm φ N M qa.1 qa.2 r)‖ ≤
        (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
          (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
          ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
            (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
    rw [← sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hqa_err : ∀ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        ‖∑ r ∈ innerMajorArc N qa.1 qa.2,
              smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            ∑ r ∈ innerMajorArc N qa.1 qa.2, smoothedMajorArcModelTerm φ N M qa.1 qa.2 r‖ ≤
          (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
      intro qa hqa
      rcases qa with ⟨q, a⟩
      simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa
      rcases hqa with ⟨⟨⟨hq1, hqQ⟩, _⟩, _, hcop⟩
      have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1
      have hqr_1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hqr_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3000 : ℝ) :=
        (show (q : ℝ) ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ by exact_mod_cast hqQ).trans hQ_le
      have hqN : q < N := by
        have hr : (q : ℝ) < N := by
          have hq_sq : (q : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 := by
            have hnat : q ≤ ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ :=
              hqQ.trans (Nat.le_mul_self _)
            simpa only [Nat.cast_mul, sq] using (show (q : ℝ) ≤ _ by exact_mod_cast hnat)
          have h2q : 2 * (q : ℝ) ≤ 2 * (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 *
              (N : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith only [hq_sq, hW1]
          linarith only [hqr_pos, h2q, hQ2W]
        exact_mod_cast hr
      rw [← sum_sub_distrib]
      have hr_err : ∀ r ∈ innerMajorArc N q a,
          ‖smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
              smoothedMajorArcModelTerm φ N M q a r‖ ≤
            (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ))) := by
        intro r hr
        have hθW : |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) :=
          (mem_filter.mp hr).2
        have hθN : |circOffset (5 * N) q a r| * (N : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
          (le_div_iff₀ hNpos).mp hθW
        obtain ⟨m, hm_eq⟩ := eq_int_add_fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)
        have hgrid_eq :
            smoothedPrimeGridSum φ (5 * N) N r =
              ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
                ((φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p : ℝ) : ℂ) *
                  ex ((p : ℝ) * ((a : ℝ) / q + circOffset (5 * N) q a r)) := by
          unfold smoothedPrimeGridSum
          refine sum_congr rfl fun p _ => ?_
          congr 1; rw [mul_div_assoc]
          refine ex_natCast_mul_of_eq_add_int p m ?_
          unfold circOffset; linarith only [hm_eq]
        have hdiff_AB :
            ‖smoothedPrimeGridSum φ (5 * N) N r -
                (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                  smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)‖ ≤
              (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
                (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) := by
          rw [hgrid_eq]
          refine (hM_approx N hN0 a q hcop hq1 hqN (circOffset (5 * N) q a r)).trans ?_
          have hlogq : Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log hqr_pos (by exact_mod_cast hqN.le)
          have hbr1 : (1 + L) * (q : ℝ) * (8 + Real.log q) ≤
              (1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) := by
            have h8log : (8 : ℝ) + Real.log (q : ℝ) ≤ 8 + Real.log (N : ℝ) := by
              linarith only [hlogq]
            have h8log_nn : (0 : ℝ) ≤ 8 + Real.log (q : ℝ) := by
              have hln := Real.log_nonneg hqr_1
              linarith only [hln]
            have hm := mul_le_mul hqr_le h8log h8log_nn
              (Real.rpow_nonneg hNpos.le (1 / 3000 : ℝ))
            have h1L : 0 ≤ 1 + L := by linarith only [hL0]
            nlinarith only [hm, h1L]
          have hbr2 : 1 + 2 * Real.pi * |circOffset (5 * N) q a r| * (N : ℝ) ≤
              1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hθN (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            linarith only [this]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hbr1 (Real.rpow_nonneg hNpos.le _))
            hbr2 (by positivity) (by positivity)
        have hsum_AB :
            ‖smoothedPrimeGridSum φ (5 * N) N r +
                (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                  smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)‖ ≤
              2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
          have hA := norm_smoothedPrimeGridSum_le_mul_log φ (N := N) (by omega) r (R := 5 * N)
          have hB :
              ‖(((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                  smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)‖ ≤
                (N : ℝ) * Real.log (2 * (N : ℝ)) := by
            rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
            have htot1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
            have hdiv1 : |(ArithmeticFunction.moebius q : ℝ)| / (q.totient : ℝ) ≤ 1 :=
              (div_le_one (lt_of_lt_of_le zero_lt_one htot1)).mpr
                ((abs_moebius_le_one_local q).trans htot1)
            have hl2N_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
              rw [← Real.log_exp 1]
              refine Real.log_le_log (Real.exp_pos 1) ?_
              have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
              have hN6r : (6 : ℝ) ≤ N := by exact_mod_cast hN6
              linarith only [h3, hN6r]
            calc
              (|(ArithmeticFunction.moebius q : ℝ)| / (q.totient : ℝ)) *
                  ‖smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)‖
                ≤ 1 * (N : ℝ) :=
                  mul_le_mul hdiv1 (norm_smoothedIntervalGridSum_le φ N _)
                    (norm_nonneg _) zero_le_one
              _ ≤ (N : ℝ) * Real.log (2 * (N : ℝ)) := by
                  rw [one_mul]; exact le_mul_of_one_le_right hNpos.le hl2N_ge1
          exact (norm_add_le _ _).trans (by linarith only [hA, hB])
        have hfactor :
            smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
                smoothedMajorArcModelTerm φ N M q a r =
              (smoothedPrimeGridSum φ (5 * N) N r -
                (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                  smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)) *
              (smoothedPrimeGridSum φ (5 * N) N r +
                (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)) *
                  smoothedIntervalGridSum φ N (circOffset (5 * N) q a r)) *
              ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) := by
          unfold smoothedMajorArcModelTerm; ring
        rw [hfactor, norm_mul, norm_mul, norm_ex, mul_one]
        exact mul_le_mul hdiff_AB hsum_AB (norm_nonneg _) (by positivity)
      have hcard_arc : ((innerMajorArc N q a).card : ℝ) ≤ 11 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
        have hc := card_innerMajorArc_le (rfl : 5 * N = 5 * N) (by omega)
          (Real.rpow_nonneg hNpos.le (1 / 1000 : ℝ)) q a
        unfold innerMajorArc
        linarith only [hc, hW1]
      refine ((norm_sum_le _ _).trans (sum_le_sum hr_err)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hNr1]
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
      have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) (Real.log_nonneg hNr1)
      exact mul_le_mul_of_nonneg_right hcard_arc (by positivity)
    have hcard_fc : ((fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card : ℝ) ≤
        (N : ℝ) ^ (2 / 3000 : ℝ) := by
      have hsub : fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ ⊆
          (Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) ×ˢ (range ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊) := by
        intro qa hqa
        simp only [fareyCenters, mem_filter, mem_product, mem_Icc, mem_range] at hqa ⊢
        exact ⟨hqa.1.1, lt_of_lt_of_le hqa.2.1 hqa.1.1.2⟩
      have hnat : (fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card ≤
          ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ * ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ := by
        simpa [card_product, Nat.card_Icc, card_range] using card_le_card hsub
      have hcr : ((fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊).card : ℝ) ≤
          (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) ^ 2 := by
        simpa only [Nat.cast_mul, sq] using (show _ ≤ _ by exact_mod_cast hnat)
      exact hcr.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num))
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hNr1]
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have h8_nn : 0 ≤ 8 + Real.log (N : ℝ) := add_nonneg (by norm_num) (Real.log_nonneg hNr1)
    have hsum_fc :
        ‖∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            (∑ r ∈ innerMajorArc N qa.1 qa.2,
                smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                smoothedMajorArcModelTerm φ N M qa.1 qa.2 r)‖ ≤
          (N : ℝ) ^ (2 / 3000 : ℝ) *
            ((11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) *
                (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                (2 * (N : ℝ) * Real.log (2 * (N : ℝ))))) := by
      refine ((norm_sum_le _ _).trans (sum_le_sum hqa_err)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_fc (by positivity)
    calc
      (1 / ((5 * N : ℕ) : ℝ)) *
          ‖∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              (∑ r ∈ innerMajorArc N qa.1 qa.2,
                  smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
                ∑ r ∈ innerMajorArc N qa.1 qa.2,
                  smoothedMajorArcModelTerm φ N M qa.1 qa.2 r)‖
        ≤ (1 / ((5 * N : ℕ) : ℝ)) *
            ((N : ℝ) ^ (2 / 3000 : ℝ) *
              ((11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) *
                  (N : ℝ) ^ (49 / 50 : ℝ) * (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
                  (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))))) :=
          mul_le_mul_of_nonneg_left hsum_fc (by positivity)
      _ = (1 / (5 * (N : ℝ))) * (N : ℝ) ^ (2 / 3000 : ℝ) *
            (11 * (N : ℝ) ^ (1 / 1000 : ℝ)) *
            ((1 + L) * (N : ℝ) ^ (1 / 3000 : ℝ) * (8 + Real.log (N : ℝ)) * (N : ℝ) ^ (49 / 50 : ℝ) *
              (1 + 2 * Real.pi * (N : ℝ) ^ (1 / 1000 : ℝ)) *
              (2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) := by
          push_cast; ring
  -- (B) Complete each inner major arc to `range (5 * N)`
  have hcompl_le :
      ‖(1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M qa.1 qa.2 r -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2, smoothedMajorArcModelTerm φ N M qa.1 qa.2 r)‖ ≤
        (1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ) := by
    rw [sum_fareyCenters_eq_sum_Icc_local, sum_fareyCenters_eq_sum_Icc_local,
      ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hq_tail : ∀ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        ‖(1 / ((5 * N : ℕ) : ℂ)) *
            (∑ a ∈ (range q).filter (·.Coprime q),
                ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r -
              ∑ a ∈ (range q).filter (·.Coprime q),
                ∑ r ∈ innerMajorArc N q a, smoothedMajorArcModelTerm φ N M q a r)‖ ≤
          (1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      rw [← sum_sub_distrib, mul_sum]
      have ha_each : ∀ a ∈ (range q).filter (·.Coprime q),
          ‖(1 / ((5 * N : ℕ) : ℂ)) *
              (∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r -
                ∑ r ∈ innerMajorArc N q a, smoothedMajorArcModelTerm φ N M q a r)‖ ≤
            ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := by
        intro a _
        have hpart := (sum_filter_add_sum_filter_not (range (5 * N))
          (fun r : ℕ => |circOffset (5 * N) q a r| ≤ (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ))
          (smoothedMajorArcModelTerm φ N M q a)).symm
        have hnot :
            (range (5 * N)).filter
                (fun r : ℕ => ¬ |circOffset (5 * N) q a r| ≤
                  (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ)) =
              (range (5 * N)).filter
                (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) <
                  |circOffset (5 * N) q a r|) := by
          ext r; simp only [mem_filter, not_le]
        rw [hnot] at hpart
        have hsub_eq :
            ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r -
                ∑ r ∈ innerMajorArc N q a, smoothedMajorArcModelTerm φ N M q a r =
              ∑ r ∈ (range (5 * N)).filter
                  (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
                smoothedMajorArcModelTerm φ N M q a r := by
          unfold innerMajorArc; linear_combination hpart
        rw [hsub_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
        have hpt_norm : ∀ r : ℕ,
            ‖smoothedMajorArcModelTerm φ N M q a r‖ =
              ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                ‖smoothedIntervalGridSum φ N (fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))‖ ^ 2 := by
          intro r
          unfold smoothedMajorArcModelTerm circOffset
          simp only [norm_mul, norm_div, norm_pow, norm_ex, Complex.norm_intCast,
            Complex.norm_natCast, sq_abs, mul_one]
        have htail_grid := sum_tail_smoothedIntervalGridSum_sq_le φ hL0 hL
          (rfl : 5 * N = 5 * N) (by omega) hW1 ((a : ℝ) / q)
        calc
          (1 / ((5 * N : ℕ) : ℝ)) *
              ‖∑ r ∈ (range (5 * N)).filter
                  (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) < |circOffset (5 * N) q a r|),
                smoothedMajorArcModelTerm φ N M q a r‖
            ≤ (1 / ((5 * N : ℕ) : ℝ)) *
                ∑ r ∈ (range (5 * N)).filter
                    (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) <
                      |fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)|),
                  (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                    ‖smoothedIntervalGridSum φ N
                      (fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
              unfold circOffset
              exact sum_le_sum fun r _ => (hpt_norm r).le
          _ = ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                ((1 / ((5 * N : ℕ) : ℝ)) *
                  ∑ r ∈ (range (5 * N)).filter
                      (fun r : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ) / (N : ℝ) <
                        |fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)|),
                    ‖smoothedIntervalGridSum φ N
                      (fractSym ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))‖ ^ 2) := by
              rw [← mul_sum]; ring
          _ ≤ ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) :=
              mul_le_mul_of_nonneg_left htail_grid (by positivity)
      refine ((norm_sum_le _ _).trans (sum_le_sum ha_each)).trans ?_
      have hcard_tot : ((range q).filter (·.Coprime q)).card = q.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext a; simp [Nat.coprime_comm]
      rw [sum_const, hcard_tot, nsmul_eq_mul]
      have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hmu_sq : (ArithmeticFunction.moebius q : ℝ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have h := abs_moebius_le_one_local q
        nlinarith only [h, abs_nonneg (ArithmeticFunction.moebius q : ℝ)]
      have hcoeff_le1 :
          (q.totient : ℝ) * ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) ≤ 1 := by
        rw [sq (q.totient : ℝ), mul_div_assoc', mul_div_mul_left _ _ htot_pos.ne']
        exact (div_le_one htot_pos).mpr
          (hmu_sq.trans (by exact_mod_cast Nat.totient_pos.mpr hq1))
      calc
        (q.totient : ℝ) *
            (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
              ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))))
          = ((q.totient : ℝ) * ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2)) *
              ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := by ring
        _ ≤ 1 * ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoeff_le1 (by positivity)
        _ = (1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)) := one_mul _
    calc
      ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
          ‖(1 / ((5 * N : ℕ) : ℂ)) *
              (∑ a ∈ (range q).filter (·.Coprime q),
                  ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r -
                ∑ a ∈ (range q).filter (·.Coprime q),
                  ∑ r ∈ innerMajorArc N q a, smoothedMajorArcModelTerm φ N M q a r)‖
        ≤ ∑ _q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := sum_le_sum hq_tail
      _ = (⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊ : ℝ) *
            ((1 + L) ^ 2 * ((N : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (1 / 3000 : ℝ) *
            ((1 + L) ^ 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hQ_le (by positivity)
      _ = (1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ) := by
          calc
            (N : ℝ) ^ (1 / 3000 : ℝ) *
                ((1 + L) ^ 2 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ)))
              = (1 + L) ^ 2 *
                  ((N : ℝ) ^ (1 / 3000 : ℝ) * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 1000 : ℝ))) := by
                ring
            _ = (1 + L) ^ 2 * (N : ℝ) ^ (2998 / 3000 : ℝ) := by
                rw [← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]
                congr 2; norm_num
  -- (C) Exact evaluation of the completed smoothed major-arc sum
  have hcompleted_eq :
      (1 / ((5 * N : ℕ) : ℂ)) *
          ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M qa.1 qa.2 r =
        (frozenTentSum φ N M : ℂ) *
          ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
            (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ramanujanSum q M := by
    rw [sum_fareyCenters_eq_sum_Icc_local, mul_sum]
    have hq_eval : ∀ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        (1 / ((5 * N : ℕ) : ℂ)) *
            ∑ a ∈ (range q).filter (·.Coprime q),
              ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r =
          (frozenTentSum φ N M : ℂ) *
            ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ramanujanSum q M) := by
      intro q _
      rw [mul_sum]
      have ha_eval : ∀ a ∈ (range q).filter (·.Coprime q),
          (1 / ((5 * N : ℕ) : ℂ)) * ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M q a r =
            (frozenTentSum φ N M : ℂ) *
              (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ex (-((a : ℝ) * M / q)) := by
        intro a _
        have hr_rw : ∀ r ∈ range (5 * N),
            smoothedMajorArcModelTerm φ N M q a r =
              ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
                ex (-((a : ℝ) * M / q))) *
              (smoothedIntervalGridSum φ N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
                ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) := by
          intro r _
          unfold smoothedMajorArcModelTerm
          rw [smoothedIntervalGridSum_circOffset]
          have hphase :
              ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
                ex (-((a : ℝ) * M / q)) *
                  ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q))) := by
            rw [← ex_add]; congr 1; ring
          rw [hphase]; ring
        rw [sum_congr rfl hr_rw, ← mul_sum,
          show (1 / ((5 * N : ℕ) : ℂ)) *
              (((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
                ex (-((a : ℝ) * M / q))) *
                ∑ r ∈ range (5 * N),
                  smoothedIntervalGridSum φ N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
                    ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) =
            ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
              ex (-((a : ℝ) * M / q))) *
              ((1 / ((5 * N : ℕ) : ℂ)) *
                ∑ r ∈ range (5 * N),
                  smoothedIntervalGridSum φ N ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q) ^ 2 *
                    ex (-((M : ℝ) * ((r : ℝ) / ((5 * N : ℕ) : ℝ) - (a : ℝ) / q)))) by ring,
          sum_smoothedIntervalGridSum_sq_eq φ h4NR hMR ((a : ℝ) / q)]
        ring
      rw [sum_congr rfl ha_eval, ← mul_sum, ← mul_assoc]
      rfl
    rw [sum_congr rfl hq_eval, ← mul_sum]
  -- (D) Assemble the 4-term triangle inequality
  set Z_maj : ℂ :=
    (1 / ((5 * N : ℕ) : ℂ)) *
      ∑ r ∈ majorArcGrid N,
        smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))
  set Z_mod : ℂ :=
    (1 / ((5 * N : ℕ) : ℂ)) *
      ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        ∑ r ∈ innerMajorArc N qa.1 qa.2, smoothedMajorArcModelTerm φ N M qa.1 qa.2 r
  set Z_comp : ℂ :=
    (1 / ((5 * N : ℕ) : ℂ)) *
      ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
        ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M qa.1 qa.2 r
  set S_trunc : ℝ :=
    (∑ q ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) *
        ramanujanSum q M).re
  have hZcomp_re : Z_comp.re = frozenTentSum φ N M * S_trunc := by
    rw [hcompleted_eq, Complex.re_ofReal_mul]
  have h1_bound :
      |(1 / (3 * (N : ℝ))) * (Z_maj.re - Z_mod.re)| ≤
        (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    have hre : |Z_maj.re - Z_mod.re| ≤ ‖Z_maj - Z_mod‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hzm : Z_maj - Z_mod =
        (1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2,
                smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2, smoothedMajorArcModelTerm φ N M qa.1 qa.2 r) := by
      dsimp only [Z_maj, Z_mod]
      rw [hbiUnion_eq, mul_sub]
    rw [abs_mul, abs_of_pos (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (hre.trans (hzm ▸ happrox_le)) (by positivity)).trans herr1).trans
      (mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num))
  have h2_bound :
      |(1 / (3 * (N : ℝ))) * (Z_mod.re - Z_comp.re)| ≤
        (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    have hre : |Z_mod.re - Z_comp.re| ≤ ‖Z_comp - Z_mod‖ := by
      rw [abs_sub_comm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hzc : Z_comp - Z_mod =
        (1 / ((5 * N : ℕ) : ℂ)) *
          (∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ range (5 * N), smoothedMajorArcModelTerm φ N M qa.1 qa.2 r -
            ∑ qa ∈ fareyCenters ⌊(N : ℝ) ^ (1 / 3000 : ℝ)⌋₊,
              ∑ r ∈ innerMajorArc N qa.1 qa.2, smoothedMajorArcModelTerm φ N M qa.1 qa.2 r) := by
      dsimp only [Z_comp, Z_mod]; rw [mul_sub]
    rw [abs_mul, abs_of_pos (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (hre.trans (hzc ▸ hcompl_le)) (by positivity)).trans herr2).trans
      (mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num))
  have hStrunc_err : |S_trunc - singularSeries M| ≤ (N : ℝ) ^ (-(1 / 35000 : ℝ)) :=
    hss N hNss M hMeven hM2 hM4N
  have hStrunc_abs : |S_trunc| ≤ C_ss * (4 * (N : ℝ)) ^ (1 / 200000 : ℝ) + 1 := by
    have hss_M : singularSeries M ≤ C_ss * (4 * (N : ℝ)) ^ (1 / 200000 : ℝ) :=
      (hss_upper (by omega : 1 ≤ M)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg M) hMr_le4N (by norm_num))
          hC_ss_pos.le)
    have h1_ge : (N : ℝ) ^ (-(1 / 35000 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hNpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hNr1 (by norm_num))
    have htri_s : |S_trunc| ≤ |S_trunc - singularSeries M| + |singularSeries M| := by
      simpa using abs_add_le (S_trunc - singularSeries M) (singularSeries M)
    rw [abs_of_pos (singularSeries_pos M)] at htri_s
    linarith only [htri_s, hStrunc_err, h1_ge, hss_M]
  have h3_bound :
      |((1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass) * S_trunc| ≤
        (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    rw [abs_mul]
    have htent := abs_frozenTentSum_sub_mass_le φ hL0 hL (by omega) hH1 hM_lo hM_hi
    have hHN_le : (H : ℝ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
      calc
        (H : ℝ) / (N : ℝ)
          ≤ (2 * (N : ℝ) ^ (11999 / 12000 : ℝ)) / (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact div_le_div_of_nonneg_right hH_ub hNpos.le
        _ = 2 * ((N : ℝ) ^ (11999 / 12000 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := mul_div_assoc _ _ _
        _ = 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
            rw [← Real.rpow_sub hNpos]; congr 2; norm_num
    have htent' : |(1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass| ≤
        (4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
      calc
        |(1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass|
          ≤ (4 + 3 * L) * ((H : ℝ) / (N : ℝ)) := htent
        _ ≤ (4 + 3 * L) * (2 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) :=
            mul_le_mul_of_nonneg_left hHN_le (by positivity)
        _ = (4 + 3 * L) * 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by ring
    exact ((mul_le_mul htent' hStrunc_abs (abs_nonneg _) (by positivity)).trans herr4).trans
      (mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num))
  have h4_bound :
      |φ.mass * (S_trunc - singularSeries M)| ≤
        (1 / 16 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    rw [abs_mul, abs_of_pos φ.mass_pos]
    exact ((mul_le_mul_of_nonneg_left hStrunc_err φ.mass_pos.le).trans herr3).trans
      (mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num))
  have htotal_split :
      (1 / (3 * (N : ℝ))) * Z_maj.re - φ.mass * singularSeries M =
        (1 / (3 * (N : ℝ))) * (Z_maj.re - Z_mod.re) +
        (1 / (3 * (N : ℝ))) * (Z_mod.re - Z_comp.re) +
        ((1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass) * S_trunc +
        φ.mass * (S_trunc - singularSeries M) := by
    rw [hZcomp_re]
    ring
  change |(1 / (3 * (N : ℝ))) * Z_maj.re - φ.mass * singularSeries M| ≤ _
  rw [htotal_split]
  have htri1 := abs_add_le
    ((1 / (3 * (N : ℝ))) * (Z_maj.re - Z_mod.re) +
      (1 / (3 * (N : ℝ))) * (Z_mod.re - Z_comp.re) +
      ((1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass) * S_trunc)
    (φ.mass * (S_trunc - singularSeries M))
  have htri2 := abs_add_le
    ((1 / (3 * (N : ℝ))) * (Z_maj.re - Z_mod.re) +
      (1 / (3 * (N : ℝ))) * (Z_mod.re - Z_comp.re))
    (((1 / (3 * (N : ℝ))) * frozenTentSum φ N M - φ.mass) * S_trunc)
  have htri3 := abs_add_le
    ((1 / (3 * (N : ℝ))) * (Z_maj.re - Z_mod.re))
    ((1 / (3 * (N : ℝ))) * (Z_mod.re - Z_comp.re))
  have hpos_M : 0 ≤ (M : ℝ) ^ (-(1 / 40000 : ℝ)) := Real.rpow_nonneg hMr_pos.le _
  linarith only [htri1, htri2, htri3, h1_bound, h2_bound, h3_bound, h4_bound, hpos_M]

/-! ## §4. Micro-Window Fourth-Moment Bessel and Unconditional Smoothed Goldbach Exceptional Set -/

private lemma sum_norm_sq_smoothedPrimeGridSum_le (φ : TestWeight) {R N : ℕ}
    (hRN : 2 * N < R) (hN : 1 ≤ N) :
    (1 / (R : ℝ)) * ∑ r ∈ range R, ‖smoothedPrimeGridSum φ R N r‖ ^ 2 ≤
      (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
  have hR0 : 0 < R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have h2N_le : 2 * N + 1 ≤ R := by omega
  set c : ℕ → ℂ := fun s =>
    if N < s ∧ s.Prime then ((φ ((s : ℝ) / (3 * (N : ℝ))) * Real.log s : ℝ) : ℂ) else 0
  have hrew : ∀ r : ℕ, smoothedPrimeGridSum φ R N r =
      ∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R) := by
    intro r
    unfold smoothedPrimeGridSum
    have hset : (Ioc N (2 * N)).filter Nat.Prime =
        (range (2 * N + 1)).filter (fun s => N < s ∧ s.Prime) := by
      ext s
      simp only [mem_filter, mem_Ioc, mem_range]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ => ⟨⟨h2, by omega⟩, hp⟩⟩
    rw [hset, sum_filter]
    exact sum_congr rfl fun s _ => by dsimp [c]; split_ifs <;> simp
  have hpars := sum_normSq_eq hR0 h2N_le c
  have hlhs : ∑ r ∈ range R, ‖smoothedPrimeGridSum φ R N r‖ ^ 2 =
      ∑ r ∈ range R, Complex.normSq (∑ s ∈ range (2 * N + 1), c s * ex ((s : ℝ) * r / R)) :=
    sum_congr rfl fun r _ => by rw [hrew r, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) ≤
      (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
    have hset : (Ioc N (2 * N)).filter Nat.Prime =
        (range (2 * N + 1)).filter (fun s => N < s ∧ s.Prime) := by
      ext s
      simp only [mem_filter, mem_Ioc, mem_range]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨by omega, h1, hp⟩,
        fun ⟨h1, h2, hp⟩ => ⟨⟨h2, by omega⟩, hp⟩⟩
    have heq_s : ∑ s ∈ range (2 * N + 1), Complex.normSq (c s) =
        ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime,
          (φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p) ^ 2 := by
      rw [hset, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      dsimp [c]
      by_cases hs : N < s ∧ s.Prime
      · simp only [if_pos hs, Complex.normSq_ofReal, sq]
      · simp only [if_neg hs, Complex.normSq_zero]
    rw [heq_s]
    calc
      ∑ p ∈ (Ioc N (2 * N)).filter Nat.Prime, (φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p) ^ 2
        ≤ ∑ _p ∈ Ioc N (2 * N), Real.log (2 * (N : ℝ)) ^ 2 := by
          refine (sum_le_sum fun p hp => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
          have hp_1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
          have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
          have h1 : φ ((p : ℝ) / (3 * (N : ℝ))) * Real.log p ≤ Real.log (2 * (N : ℝ)) :=
            (mul_le_of_le_one_left (Real.log_nonneg hp_1) (φ.values _).2).trans
              (Real.log_le_log hp_pos hp_le)
          exact pow_le_pow_left₀ (mul_nonneg (φ.values _).1 (Real.log_nonneg hp_1)) h1 2
      _ = (N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 := by
          rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]
  rw [hlhs, hpars, one_div, inv_mul_cancel_left₀ hRr.ne']
  exact hrhs

/-- Exceptional even targets in the micro-window `[3 N, 3 N + 3 H]` where `correlation φ M` deviates
from `φ.mass * singularSeries M` by more than `M^(-1 / 40000)`. -/
def microExceptionalSet (φ : TestWeight) (N H : ℕ) : Finset ℕ :=
  (Icc (3 * N) (3 * N + 3 * H)).filter (fun M : ℕ =>
    Even M ∧ (M : ℝ) ^ (-(1 / 40000 : ℝ)) < |correlation φ M - φ.mass * singularSeries M|)

private lemma exists_card_microExceptionalSet_le (φ : TestWeight) :
    ∃ N_star : ℕ, 100 ≤ N_star ∧ ∀ N : ℕ, N_star ≤ N → ∀ H : ℕ, 1 ≤ H →
      (H : ℝ) ≤ 2 * (N : ℝ) ^ (11999 / 12000 : ℝ) →
        ((microExceptionalSet φ N H).card : ℝ) ≤ (N : ℝ) ^ (3999 / 4000 : ℝ) := by
  obtain ⟨L, hL0, hL⟩ := exists_testWeight_lipschitz φ
  obtain ⟨N_sup, hsup⟩ := exists_norm_smoothedPrimeGridSum_minor_le φ hL0 hL
  obtain ⟨N_maj, hmaj⟩ := exists_abs_smoothedMajorArc_sub_mainTerm_le φ hL0 hL
  have hev : ∀ᶠ N : ℕ in atTop,
      6 * (N : ℝ) ^ (11999 / 12000 : ℝ) ≤ (N : ℝ) ∧
        (16 + 12 * L) * Real.log (4 * (N : ℝ)) ^ 2 * (3 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) ≤
          (1 / 4 : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ∧
        256 * (1 + L) ^ 2 * (N : ℝ) ^ (59983 / 60000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2 ≤
          (N : ℝ) ^ (3999 / 4000 : ℝ) := by
    have ht_H : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 12000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o1 := (isLittleO_log_rpow_atTop (r := (1 / 60000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht_f : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 40000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h_o2 := (isLittleO_log_rpow_atTop (r := (1 / 240000 : ℝ)) (by norm_num)).bound
      (c := (1 : ℝ)) one_pos
    have ht_b : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 40000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    let Kf : ℝ := 4 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (12 * (16 + 12 * L))
    let Kb : ℝ := 1024 * (1 + L) ^ 2
    filter_upwards [ht_H.eventually_ge_atTop 6,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o1,
      ht_f.eventually_ge_atTop Kf,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h_o2,
      ht_b.eventually_ge_atTop Kb,
      eventually_ge_atTop 4] with N hH6 hlog1 hKf hlog2 hKb hN4
    have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hNpos : (0 : ℝ) < N := by linarith only [hNr]
    have hN1 : (1 : ℝ) ≤ N := by linarith only [hNr]
    have hl0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
      abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hlog1 hlog2
    refine ⟨?_, ?_, ?_⟩
    · calc
        6 * (N : ℝ) ^ (11999 / 12000 : ℝ)
          ≤ (N : ℝ) ^ (1 / 12000 : ℝ) * (N : ℝ) ^ (11999 / 12000 : ℝ) :=
            mul_le_mul_of_nonneg_right hH6 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    · have hl4N : Real.log (4 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 60000 : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        have hl4 : Real.log 4 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hNr
        linarith only [hl4, hlog1]
      have hl4N_sq : Real.log (4 * (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ (2 / 60000 : ℝ) := by
        calc
          Real.log (4 * (N : ℝ)) ^ 2
            ≤ (2 * (N : ℝ) ^ (1 / 60000 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hNr])) hl4N 2
          _ = 4 * ((N : ℝ) ^ (1 / 60000 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 4 * (N : ℝ) ^ (2 / 60000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hlhs_le :
          (16 + 12 * L) * Real.log (4 * (N : ℝ)) ^ 2 * (3 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) ≤
            (12 * (16 + 12 * L)) * (N : ℝ) ^ (-(3 / 60000 : ℝ)) := by
        calc
          (16 + 12 * L) * Real.log (4 * (N : ℝ)) ^ 2 * (3 * (N : ℝ) ^ (-(1 / 12000 : ℝ)))
            ≤ (16 + 12 * L) * (4 * (N : ℝ) ^ (2 / 60000 : ℝ)) *
                (3 * (N : ℝ) ^ (-(1 / 12000 : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hl4N_sq (by positivity)) (by positivity)
          _ = (12 * (16 + 12 * L)) *
                ((N : ℝ) ^ (2 / 60000 : ℝ) * (N : ℝ) ^ (-(1 / 12000 : ℝ))) := by ring
          _ = (12 * (16 + 12 * L)) * (N : ℝ) ^ (-(3 / 60000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
      refine hlhs_le.trans ?_
      have h4_cancel : (4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hm := mul_le_mul_of_nonneg_right hKf
        (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-(1 / 40000 : ℝ)))
          (Real.rpow_nonneg hNpos.le (-(3 / 60000 : ℝ))))
      dsimp only [Kf] at hm
      have hr1 :
          4 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (12 * (16 + 12 * L)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) =
            4 * ((12 * (16 + 12 * L)) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) := by
        calc
          4 * (4 : ℝ) ^ (1 / 40000 : ℝ) * (12 * (16 + 12 * L)) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(3 / 60000 : ℝ)))
            = 4 * ((4 : ℝ) ^ (1 / 40000 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ))) *
                ((12 * (16 + 12 * L)) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) := by ring
          _ = 4 * ((12 * (16 + 12 * L)) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) := by
              rw [h4_cancel, mul_one]
      have hr2 :
          (N : ℝ) ^ (1 / 40000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) =
            (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
        calc
          (N : ℝ) ^ (1 / 40000 : ℝ) *
              ((4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(3 / 60000 : ℝ)))
            = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
                ((N : ℝ) ^ (1 / 40000 : ℝ) * (N : ℝ) ^ (-(3 / 60000 : ℝ))) := by ring
          _ = (4 : ℝ) ^ (-(1 / 40000 : ℝ)) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
              rw [← Real.rpow_add hNpos]; congr 2; norm_num
          _ = (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := (Real.mul_rpow (by norm_num) hNpos.le).symm
      rw [hr1, hr2] at hm
      linarith only [hm]
    · have hl2N : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 240000 : ℝ) := by
        rw [Real.log_mul (by norm_num) hNpos.ne']
        have hl2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by linarith only [hNr])
        linarith only [hl2, hlog2]
      have hl2N_sq : Real.log (2 * (N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ (1 / 120000 : ℝ) := by
        calc
          Real.log (2 * (N : ℝ)) ^ 2
            ≤ (2 * (N : ℝ) ^ (1 / 240000 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hNr])) hl2N 2
          _ = 4 * ((N : ℝ) ^ (1 / 240000 : ℝ)) ^ (2 : ℕ) := by ring
          _ = 4 * (N : ℝ) ^ (1 / 120000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      calc
        256 * (1 + L) ^ 2 * (N : ℝ) ^ (59983 / 60000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2
          ≤ 256 * (1 + L) ^ 2 * (N : ℝ) ^ (59983 / 60000 : ℝ) *
              (4 * (N : ℝ) ^ (1 / 120000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hl2N_sq (by positivity)
        _ = (1024 * (1 + L) ^ 2) *
              ((N : ℝ) ^ (59983 / 60000 : ℝ) * (N : ℝ) ^ (1 / 120000 : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (1 / 40000 : ℝ) *
              ((N : ℝ) ^ (59983 / 60000 : ℝ) * (N : ℝ) ^ (1 / 120000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hKb (by positivity)
        _ = (N : ℝ) ^ (119970 / 120000 : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
        _ = (N : ℝ) ^ (3999 / 4000 : ℝ) := by norm_num
  obtain ⟨N_b, hN_b⟩ := eventually_atTop.mp hev
  refine ⟨max (max N_sup N_maj) (max N_b 100),
    (le_max_right _ _).trans (le_max_right _ _), fun N hN H hH1 hH_ub => ?_⟩
  have hNsup : N_sup ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNmaj : N_maj ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNb : N_b ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have _hN100 : 100 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  rcases hN_b N hNb with ⟨h6H_N, hfreeze_small, hbessel_cap⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h3H_le_N : 3 * H ≤ N := by
    have hr : 3 * (H : ℝ) ≤ (N : ℝ) := by linarith only [hH_ub, h6H_N]
    exact_mod_cast hr
  have h2NR : 2 * N < 5 * N := by omega
  have h4NR : 4 * N < 5 * N := by omega
  have hE_sub : microExceptionalSet φ N H ⊆ range (5 * N) := by
    intro M hM
    rcases mem_Icc.mp (mem_filter.mp hM).1 with ⟨_, hhi⟩
    exact mem_range.mpr (by omega)
  set Δ : ℝ := (1 / 8 : ℝ) * (N : ℝ) ^ (39999 / 40000 : ℝ)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hlarge : ∀ M ∈ microExceptionalSet φ N H,
      Δ ≤ ‖(1 / ((5 * N : ℕ) : ℂ)) *
        ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
          smoothedPrimeGridSum φ (5 * N) N r ^ 2 *
            ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))‖ := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMIcc, hMeven, hdev⟩
    rcases mem_Icc.mp hMIcc with ⟨hM_lo, hM_hi⟩
    have hMR : M < 5 * N := by omega
    have hM4N : M ≤ 4 * N := by omega
    have hMr_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hMr_le4N : (M : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hM4N
    have hM_rpow_ge : (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hMr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hMr_pos _)
        (Real.rpow_le_rpow hMr_pos.le hMr_le4N (by norm_num))
    -- Bound scale-freezing error by `(1 / 4) * M^(-1 / 40000)`
    have hfrz :
        |correlation φ M - (1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M| ≤
          (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) := by
      have h1 := abs_correlation_sub_frozenPrimePairSum_le φ hL0 hL (by omega) hH1 h3H_le_N
        hM_lo hM_hi
      have hHN_le : (H : ℝ) / (N : ℝ) + 1 / Real.sqrt (N : ℝ) ≤
          3 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
        have ha : (H : ℝ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
          calc
            (H : ℝ) / (N : ℝ)
              ≤ (2 * (N : ℝ) ^ (11999 / 12000 : ℝ)) / (N : ℝ) ^ (1 : ℝ) := by
                rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hH_ub hNpos.le
            _ = 2 * ((N : ℝ) ^ (11999 / 12000 : ℝ) / (N : ℝ) ^ (1 : ℝ)) := mul_div_assoc _ _ _
            _ = 2 * (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
                rw [← Real.rpow_sub hNpos]; congr 2; norm_num
        have hb : 1 / Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 12000 : ℝ)) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
          exact Real.rpow_le_rpow_of_exponent_le hNr1 (by norm_num)
        linarith only [ha, hb]
      exact ((h1.trans (mul_le_mul_of_nonneg_left hHN_le (by positivity))).trans
        hfreeze_small).trans (mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num))
    -- Major-arc main-term error is at most `(1 / 2) * M^(-1 / 40000)`
    have hmaj_M := hmaj N hNmaj H hH1 hH_ub M hMeven hM_lo hM_hi
    -- Fourier identity splits `frozenPrimePairSum` into major + minor
    have hfour := frozenPrimePairSum_eq_grid_fourier φ h4NR hMR
    have hpart_grid :
        ∑ r ∈ range (5 * N),
            smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) =
          ∑ r ∈ majorArcGrid N,
              smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) +
            ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
              smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))) := by
      have hfl := (sum_filter_add_sum_filter_not (range (5 * N))
        (fun r : ℕ => r ∈ majorArcGrid N)
        (fun r => smoothedPrimeGridSum φ (5 * N) N r ^ 2 *
          ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ))))).symm
      have hmaj_eq : (range (5 * N)).filter (fun r : ℕ => r ∈ majorArcGrid N) = majorArcGrid N := by
        ext r; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hr => majorArcGrid_subset N hr
      rwa [hmaj_eq] at hfl
    rw [hpart_grid, mul_add] at hfour
    have hfour_re := congrArg Complex.re hfour
    simp only [Complex.add_re, Complex.ofReal_re] at hfour_re
    set Z_maj : ℂ :=
      (1 / ((5 * N : ℕ) : ℂ)) *
        ∑ r ∈ majorArcGrid N,
          smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))
    set Z_min : ℂ :=
      (1 / ((5 * N : ℕ) : ℂ)) *
        ∑ r ∈ (range (5 * N)).filter (fun r : ℕ => r ∉ majorArcGrid N),
          smoothedPrimeGridSum φ (5 * N) N r ^ 2 * ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))
    change Z_maj.re + Z_min.re = frozenPrimePairSum φ N M at hfour_re
    have hsplit_corr :
        correlation φ M - φ.mass * singularSeries M =
          (correlation φ M - (1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M) +
          ((1 / (3 * (N : ℝ))) * Z_maj.re - φ.mass * singularSeries M) +
          (1 / (3 * (N : ℝ))) * Z_min.re := by
      rw [← hfour_re]; ring
    have htri_corr :
        |correlation φ M - φ.mass * singularSeries M| ≤
          |correlation φ M - (1 / (3 * (N : ℝ))) * frozenPrimePairSum φ N M| +
          |(1 / (3 * (N : ℝ))) * Z_maj.re - φ.mass * singularSeries M| +
          (1 / (3 * (N : ℝ))) * |Z_min.re| := by
      rw [hsplit_corr]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (3 * (N : ℝ)))]
    have hmin_ge : (1 / 4 : ℝ) * (M : ℝ) ^ (-(1 / 40000 : ℝ)) ≤
        (1 / (3 * (N : ℝ))) * |Z_min.re| := by
      linarith only [hdev, htri_corr, hfrz, hmaj_M]
    have hZmin_re_ge :
        (3 / 4 : ℝ) * (N : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) ≤ |Z_min.re| := by
      have hm1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hM_rpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hmin_ge)
        (by positivity : 0 ≤ 3 * (N : ℝ))
      have hcancel : (3 * (N : ℝ)) * ((1 / (3 * (N : ℝ))) * |Z_min.re|) = |Z_min.re| := by
        field_simp [hNpos.ne']
      rw [hcancel] at hm1
      linarith only [hm1]
    have h4_inv_ge : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (-(1 / 40000 : ℝ)) := by
      rw [one_div, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 40000 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one 4))
    have hΔ_le_re : Δ ≤ |Z_min.re| := by
      dsimp only [Δ]
      calc
        (1 / 8 : ℝ) * (N : ℝ) ^ (39999 / 40000 : ℝ)
          ≤ (3 / 16 : ℝ) * (N : ℝ) ^ (39999 / 40000 : ℝ) := by
            have := Real.rpow_nonneg hNpos.le (39999 / 40000 : ℝ)
            linarith only [this]
        _ = (3 / 4 : ℝ) * (1 / 4 : ℝ) * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 40000 : ℝ))) := by
            rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ (3 / 4 : ℝ) * (4 : ℝ) ^ (-(1 / 40000 : ℝ)) *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 40000 : ℝ))) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4_inv_ge (by norm_num)) (by positivity)
        _ = (3 / 4 : ℝ) * (N : ℝ) * (4 * (N : ℝ)) ^ (-(1 / 40000 : ℝ)) := by
            rw [Real.rpow_one, Real.mul_rpow (by norm_num) hNpos.le]; ring
        _ ≤ |Z_min.re| := hZmin_re_ge
    exact hΔ_le_re.trans (Complex.abs_re_le_norm Z_min)
  -- Apply dual fourth-moment Bessel on `range (5 * N)`
  set B : ℝ := 2 * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ)
  have hfourth :
      ((microExceptionalSet φ N H).card : ℝ) * Δ ^ 2 ≤
        B ^ 2 * ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) := by
    have hR0 : 0 < 5 * N := by omega
    calc
      ((microExceptionalSet φ N H).card : ℝ) * Δ ^ 2
        = ∑ _M ∈ microExceptionalSet φ N H, Δ ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ M ∈ microExceptionalSet φ N H,
            ‖(1 / ((5 * N : ℕ) : ℂ)) *
              ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ majorArcGrid N),
                smoothedPrimeGridSum φ (5 * N) N r ^ 2 *
                  ex (-((M : ℝ) * r / ((5 * N : ℕ) : ℝ)))‖ ^ 2 :=
          sum_le_sum fun M hM => pow_le_pow_left₀ hΔ_pos.le (hlarge M hM) 2
      _ ≤ (1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ (range (5 * N)).filter (fun r => r ∉ majorArcGrid N),
              ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 4 :=
          sum_norm_sq_minorArc_fourier_le hR0 (smoothedPrimeGridSum φ (5 * N) N)
            (fun r => r ∉ majorArcGrid N) hE_sub
      _ ≤ (1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ range (5 * N), B ^ 2 * ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            ((sum_le_sum fun r hr => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun _ _ _ => mul_nonneg (sq_nonneg B) (sq_nonneg _)))
            (by positivity)
          have hr2 : ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hsup N hNsup r hr) 2
          calc
            ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 4
              = ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2 *
                  ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2 := by ring
            _ ≤ B ^ 2 * ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
      _ = B ^ 2 * ((1 / ((5 * N : ℕ) : ℝ)) *
            ∑ r ∈ range (5 * N), ‖smoothedPrimeGridSum φ (5 * N) N r‖ ^ 2) := by
          rw [← mul_sum]; ring
      _ ≤ B ^ 2 * ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_smoothedPrimeGridSum_le φ h2NR (by omega))
            (sq_nonneg B)
  have hrhs_le :
      B ^ 2 * ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) ≤
        ((N : ℝ) ^ (3999 / 4000 : ℝ)) * Δ ^ 2 := by
    dsimp only [B, Δ]
    have hpow : ((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) =
        (N : ℝ) ^ (59983 / 60000 : ℝ) * ((N : ℝ) ^ (39999 / 40000 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (5999 / 6000 : ℝ)) 2, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (39999 / 40000 : ℝ)) 2, ← Real.rpow_mul hNpos.le,
        show (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) =
          (N : ℝ) ^ (5999 / 6000 * (2 : ℕ) : ℝ) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      norm_num
    calc
      (2 * (1 + L) * (N : ℝ) ^ (5999 / 6000 : ℝ)) ^ 2 * ((N : ℝ) * Real.log (2 * (N : ℝ)) ^ 2)
        = 4 * (1 + L) ^ 2 * (((N : ℝ) ^ (5999 / 6000 : ℝ)) ^ (2 : ℕ) * (N : ℝ)) *
            Real.log (2 * (N : ℝ)) ^ 2 := by ring
      _ = (256 * (1 + L) ^ 2 * (N : ℝ) ^ (59983 / 60000 : ℝ) * Real.log (2 * (N : ℝ)) ^ 2) *
            ((1 / 8 : ℝ) * (N : ℝ) ^ (39999 / 40000 : ℝ)) ^ 2 := by
          rw [hpow]; ring
      _ ≤ ((N : ℝ) ^ (3999 / 4000 : ℝ)) *
            ((1 / 8 : ℝ) * (N : ℝ) ^ (39999 / 40000 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hbessel_cap (sq_nonneg _)
  exact le_of_mul_le_mul_right (hfourth.trans hrhs_le) (sq_pos_of_pos hΔ_pos)

/-- **Unconditional power-saving smoothed Hardy–Littlewood exceptional-set theorem:**
for every `φ : TestWeight`, there exists `C_φ > 0` such that for all `X ≥ 1`, at most
`C_φ * X^(9999 / 10000)` even integers `4 ≤ M ≤ X` violate
`|correlation φ M - φ.mass * singularSeries M| ≤ M^(-1 / 40000)`. -/
theorem exists_smoothed_goldbach_asymptotic_exceptional_set (φ : TestWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ (M : ℝ) ^ (-(1 / 40000 : ℝ)) <
            |correlation φ M - φ.mass * singularSeries M|)).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨N_star, hN_star100, hmicro⟩ := exists_card_microExceptionalSet_le φ
  have hevX : ∀ᶠ X : ℕ in atTop,
      (4 : ℝ) * (X : ℝ) ^ (11999 / 12000 : ℝ) ≤ (X : ℝ) / 6 ∧
        (5 : ℝ) * (X : ℝ) ^ (5999 / 6000 : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) := by
    have ht1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 12000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 15000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht1.eventually_ge_atTop 24, ht2.eventually_ge_atTop 5,
      eventually_ge_atTop 1] with X h1 h2 hX1
    have hXr : (0 : ℝ) < X := by exact_mod_cast hX1
    refine ⟨?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hXr.le (11999 / 12000 : ℝ))
      rw [← Real.rpow_add hXr] at hm
      norm_num at hm
      linarith only [hm]
    · calc
        (5 : ℝ) * (X : ℝ) ^ (5999 / 6000 : ℝ)
          ≤ (X : ℝ) ^ (1 / 15000 : ℝ) * (X : ℝ) ^ (5999 / 6000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hXr.le _)
        _ = (X : ℝ) ^ (9999 / 10000 : ℝ) := by rw [← Real.rpow_add hXr]; norm_num
  obtain ⟨X_cap, hX_cap⟩ := eventually_atTop.mp hevX
  set X_star : ℕ := max (4 * N_star + 144) X_cap
  have h11_lt1 : (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) < 1 := by
    have hlt := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (by norm_num : (11 / 12 : ℝ) < 1) (by norm_num : (0 : ℝ) < 9999 / 10000)
    rwa [Real.one_rpow] at hlt
  have hδ_pos : 0 < 1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) := by linarith only [h11_lt1]
  have hδ_le1 : 1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) ≤ 1 := by
    have hnn : (0 : ℝ) ≤ (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) := Real.rpow_nonneg (by norm_num) _
    linarith only [hnn]
  let C : ℝ := ((X_star : ℝ) + 1) / (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ))
  have hC_pos : 0 < C := div_pos (by positivity) hδ_pos
  have hC_ge : (X_star : ℝ) + 1 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ hδ_pos]
    have hpos : 0 ≤ (X_star : ℝ) + 1 := by positivity
    nlinarith only [hδ_le1, hpos]
  refine ⟨C, hC_pos, ?_⟩
  let P_bad : ℕ → Prop := fun M =>
    Even M ∧ (M : ℝ) ^ (-(1 / 40000 : ℝ)) < |correlation φ M - φ.mass * singularSeries M|
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
      intro hX1
      have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      have hXr_pos : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hXr1
      by_cases hsmall : X < X_star
      · have hsub : (Icc 4 X).filter P_bad ⊆ Icc 1 X :=
          (filter_subset _ _).trans (Icc_subset_Icc (by norm_num) le_rfl)
        have hcard_le : ((Icc 4 X).filter P_bad).card ≤ X := by
          simpa [Nat.card_Icc] using card_le_card hsub
        have hcr : (((Icc 4 X).filter P_bad).card : ℝ) ≤ (X_star : ℝ) :=
          (show (((Icc 4 X).filter P_bad).card : ℝ) ≤ (X : ℝ) by exact_mod_cast hcard_le).trans
            (by exact_mod_cast hsmall.le)
        calc
          (((Icc 4 X).filter P_bad).card : ℝ)
            ≤ (X_star : ℝ) := hcr
          _ ≤ C * 1 := by rw [mul_one]; linarith only [hC_ge]
          _ ≤ C * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow hXr1 (by norm_num)) hC_pos.le
      · have hX_large : X_star ≤ X := le_of_not_gt hsmall
        have hX_4N : 4 * N_star + 144 ≤ X := (le_max_left _ _).trans hX_large
        rcases hX_cap X ((le_max_right _ _).trans hX_large) with ⟨hHX_small, h5X_cap⟩
        have hX'1 : 1 ≤ (11 * X) / 12 := by omega
        have hX'_lt : (11 * X) / 12 < X := by omega
        -- Tile `((11 * X) / 12, X]` by micro-windows `[3 * (N_base + j * H), 3 * (N_base + j * H) + 3 * H]`
        set N_base : ℕ := (11 * X) / 36
        have hNbase_ge : N_star ≤ N_base := by dsimp only [N_base]; omega
        have hNbase_quarter : (X : ℝ) / 4 ≤ (N_base : ℝ) := by
          have hnat : 9 * X ≤ 36 * N_base := by dsimp only [N_base]; omega
          have hr : 9 * (X : ℝ) ≤ 36 * (N_base : ℝ) := by exact_mod_cast hnat
          linarith only [hr]
        set H : ℕ := ⌊(N_base : ℝ) ^ (11999 / 12000 : ℝ)⌋₊ + 1
        have hH1 : 1 ≤ H := Nat.succ_pos _
        have _hHr_pos : (0 : ℝ) < H := by exact_mod_cast hH1
        have hH_ge : (N_base : ℝ) ^ (11999 / 12000 : ℝ) ≤ (H : ℝ) := by
          dsimp only [H]; push_cast
          exact (Nat.lt_floor_add_one _).le
        have hH_ub_base : (H : ℝ) ≤ 2 * (N_base : ℝ) ^ (11999 / 12000 : ℝ) := by
          have h1_le : (1 : ℝ) ≤ (N_base : ℝ) ^ (11999 / 12000 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N_base by omega)) (by norm_num)
          have hfl : (⌊(N_base : ℝ) ^ (11999 / 12000 : ℝ)⌋₊ : ℝ) ≤
              (N_base : ℝ) ^ (11999 / 12000 : ℝ) := Nat.floor_le (by positivity)
          dsimp only [H]; push_cast
          linarith only [hfl, h1_le]
        set J : ℕ := X / (36 * H) + 4
        have hunion :
            (Icc 4 X).filter P_bad ⊆
              ((Icc 4 ((11 * X) / 12)).filter P_bad) ∪
                (range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H) := by
          intro M hM
          rcases mem_filter.mp hM with ⟨hMIcc, hMP⟩
          rcases mem_Icc.mp hMIcc with ⟨h4M, hMX⟩
          by_cases hMX' : M ≤ (11 * X) / 12
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h4M, hMX'⟩, hMP⟩)
          · apply mem_union_right
            have h3Nb_le : 3 * N_base ≤ M := by dsimp only [N_base]; omega
            set j : ℕ := (M - 3 * N_base) / (3 * H)
            refine mem_biUnion.mpr ⟨j, mem_range.mpr ?_, ?_⟩
            · have hdiff_le : M - 3 * N_base ≤ X / 12 + 4 := by dsimp only [N_base]; omega
              have hj_le : j ≤ (X / 12 + 4) / (3 * H) := Nat.div_le_div_right hdiff_le
              have hdiv_bound : (X / 12 + 4) / (3 * H) < X / (36 * H) + 4 := by
                have h1 : X / 12 + 4 < 3 * H * (X / (36 * H) + 4) := by
                  have h12_lhs : 12 * (X / 12 + 4) ≤ X + 48 := by
                    have hd := Nat.mul_div_le X 12; omega
                  have h36_rhs : X < 36 * H * (X / (36 * H) + 1) :=
                    Nat.lt_mul_div_succ X (by positivity)
                  have h12_rhs : X + 48 < 12 * (3 * H * (X / (36 * H) + 4)) := by
                    have hexp1 : 36 * H * (X / (36 * H) + 1) =
                        36 * H * (X / (36 * H)) + 36 * H := by ring
                    have hexp2 : 12 * (3 * H * (X / (36 * H) + 4)) =
                        36 * H * (X / (36 * H)) + 144 * H := by ring
                    rw [hexp1] at h36_rhs
                    rw [hexp2]
                    omega
                  exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h12_lhs h12_rhs)
                exact Nat.div_lt_of_lt_mul h1
              exact lt_of_le_of_lt hj_le hdiv_bound
            · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hMP⟩
              · have hdiv := Nat.mul_div_le (M - 3 * N_base) (3 * H)
                have hrew : 3 * (N_base + j * H) = 3 * N_base + 3 * H * j := by ring
                rw [hrew]; dsimp only [j] at *; omega
              · have hlt := Nat.lt_mul_div_succ (M - 3 * N_base) (show 0 < 3 * H by omega)
                have hrew : 3 * (N_base + j * H) + 3 * H = 3 * N_base + 3 * H * (j + 1) := by ring
                rw [hrew]; dsimp only [j] at *; omega
        have hbiUnion_card :
            (((range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H)).card : ℝ) ≤
              (X : ℝ) ^ (9999 / 10000 : ℝ) := by
          have hnat_sum :
              ((range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H)).card ≤
                ∑ j ∈ range J, (microExceptionalSet φ (N_base + j * H) H).card := by
            let t : ℕ → Finset ℕ := fun j => microExceptionalSet φ (N_base + j * H) H
            change ((range J).biUnion t).card ≤ ∑ j ∈ range J, (t j).card
            induction J with
            | zero => simp
            | succ m ih =>
                rw [Finset.range_add_one, biUnion_insert, sum_insert notMem_range_self]
                exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)
          have hreal_sum :
              (((range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H)).card : ℝ) ≤
                ∑ j ∈ range J, ((microExceptionalSet φ (N_base + j * H) H).card : ℝ) := by
            exact_mod_cast hnat_sum
          have heach_j : ∀ j ∈ range J,
              ((microExceptionalSet φ (N_base + j * H) H).card : ℝ) ≤
                (X : ℝ) ^ (3999 / 4000 : ℝ) := by
            intro j hj
            have _hj_lt : j < X / (36 * H) + 4 := mem_range.mp hj
            set Nj : ℕ := N_base + j * H
            have hNj_ge : N_star ≤ Nj := hNbase_ge.trans (Nat.le_add_right _ _)
            have hNj_base : (N_base : ℝ) ≤ (Nj : ℝ) := by
              exact_mod_cast (Nat.le_add_right N_base (j * H))
            have hH_ub_j : (H : ℝ) ≤ 2 * (Nj : ℝ) ^ (11999 / 12000 : ℝ) :=
              hH_ub_base.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hNj_base (by norm_num)) zero_le_two)
            have hNj_le_X : (Nj : ℝ) ≤ (X : ℝ) := by
              have hjH : j * H ≤ X / 36 + 3 * H := by
                have hm : (X / (36 * H)) * H ≤ X / 36 := by
                  have h36 : 36 * ((X / (36 * H)) * H) ≤ X := by
                    rw [show 36 * ((X / (36 * H)) * H) = (36 * H) * (X / (36 * H)) by ring]
                    exact Nat.mul_div_le X (36 * H)
                  omega
                have hj_le_q : j ≤ X / (36 * H) + 3 := by omega
                calc
                  j * H ≤ (X / (36 * H) + 3) * H := Nat.mul_le_mul_right H hj_le_q
                  _ = (X / (36 * H)) * H + 3 * H := by ring
                  _ ≤ X / 36 + 3 * H := Nat.add_le_add_right hm (3 * H)
              have _hNbase_le : N_base ≤ (11 * X) / 36 := le_rfl
              have hHr_le : (H : ℝ) ≤ 2 * (X : ℝ) ^ (11999 / 12000 : ℝ) :=
                hH_ub_base.trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _)
                    (by
                      have hnb : N_base ≤ X := by dsimp only [N_base]; omega
                      exact_mod_cast hnb)
                    (by norm_num)) zero_le_two)
              have h3H_X6 : 3 * (H : ℝ) ≤ (X : ℝ) / 4 := by linarith only [hHr_le, hHX_small]
              have hNj_nat : Nj ≤ (11 * X) / 36 + X / 36 + 3 * H := by dsimp only [Nj]; omega
              have hNj_r : (Nj : ℝ) ≤ (((11 * X) / 36 : ℕ) : ℝ) + ((X / 36 : ℕ) : ℝ) + 3 * (H : ℝ) := by
                exact_mod_cast hNj_nat
              have hd1 : (((11 * X) / 36 : ℕ) : ℝ) ≤ (11 / 36 : ℝ) * (X : ℝ) := by
                have hn := Nat.mul_div_le (11 * X) 36
                have hr : (36 : ℝ) * (((11 * X) / 36 : ℕ) : ℝ) ≤ 11 * (X : ℝ) := by exact_mod_cast hn
                linarith only [hr]
              have hd2 : ((X / 36 : ℕ) : ℝ) ≤ (1 / 36 : ℝ) * (X : ℝ) := by
                have hn := Nat.mul_div_le X 36
                have hr : (36 : ℝ) * ((X / 36 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn
                linarith only [hr]
              linarith only [hNj_r, hd1, hd2, h3H_X6]
            exact (hmicro Nj hNj_ge H hH1 hH_ub_j).trans
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hNj_le_X (by norm_num))
          have hJ_le : (J : ℝ) ≤ 5 * (X : ℝ) ^ (1 / 12000 : ℝ) := by
            have hJ_div : (J : ℝ) ≤ (X : ℝ) / (36 * (H : ℝ)) + 4 := by
              dsimp only [J]; push_cast
              have hn := Nat.mul_div_le X (36 * H)
              have hr : (36 * (H : ℝ)) * ((X / (36 * H) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hn
              have hdiv : ((X / (36 * H) : ℕ) : ℝ) ≤ (X : ℝ) / (36 * (H : ℝ)) :=
                (le_div_iff₀ (by positivity : (0 : ℝ) < 36 * (H : ℝ))).mpr
                  (by linarith only [hr])
              linarith only [hdiv]
            have hH_X4 : ((X : ℝ) / 4) ^ (11999 / 12000 : ℝ) ≤ (H : ℝ) :=
              (Real.rpow_le_rpow (by positivity) hNbase_quarter (by norm_num)).trans hH_ge
            have h4_le : (4 : ℝ) ^ (11999 / 12000 : ℝ) ≤ 4 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
                (Real.rpow_one 4)
            have hquot_le : (X : ℝ) / (36 * (H : ℝ)) ≤ (X : ℝ) ^ (1 / 12000 : ℝ) := by
              calc
                (X : ℝ) / (36 * (H : ℝ))
                  ≤ (X : ℝ) / (36 * ((X : ℝ) / 4) ^ (11999 / 12000 : ℝ)) :=
                    div_le_div_of_nonneg_left hXr_pos.le
                      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _))
                      (mul_le_mul_of_nonneg_left hH_X4 (by norm_num))
                _ = ((4 : ℝ) ^ (11999 / 12000 : ℝ) / 36) *
                      ((X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (11999 / 12000 : ℝ)) := by
                    have hB_ne : (X : ℝ) ^ (11999 / 12000 : ℝ) ≠ 0 :=
                      (Real.rpow_pos_of_pos hXr_pos _).ne'
                    have hF_ne : (4 : ℝ) ^ (11999 / 12000 : ℝ) ≠ 0 :=
                      (Real.rpow_pos_of_pos (by norm_num) _).ne'
                    rw [Real.rpow_one, Real.div_rpow hXr_pos.le (by norm_num)]
                    field_simp [hB_ne, hF_ne]
                _ = ((4 : ℝ) ^ (11999 / 12000 : ℝ) / 36) * (X : ℝ) ^ (1 / 12000 : ℝ) := by
                    rw [← Real.rpow_sub hXr_pos]; congr 2; norm_num
                _ ≤ 1 * (X : ℝ) ^ (1 / 12000 : ℝ) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hXr_pos.le _)
                    linarith only [h4_le]
                _ = (X : ℝ) ^ (1 / 12000 : ℝ) := one_mul _
            have h1_X : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 12000 : ℝ) :=
              Real.one_le_rpow hXr1 (by norm_num)
            linarith only [hJ_div, hquot_le, h1_X]
          calc
            (((range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H)).card : ℝ)
              ≤ ∑ _j ∈ range J, (X : ℝ) ^ (3999 / 4000 : ℝ) :=
                hreal_sum.trans (sum_le_sum heach_j)
            _ = (J : ℝ) * (X : ℝ) ^ (3999 / 4000 : ℝ) := by
                rw [sum_const, card_range, nsmul_eq_mul]
            _ ≤ (5 * (X : ℝ) ^ (1 / 12000 : ℝ)) * (X : ℝ) ^ (3999 / 4000 : ℝ) :=
                mul_le_mul_of_nonneg_right hJ_le (Real.rpow_nonneg hXr_pos.le _)
            _ = 5 * (X : ℝ) ^ (5999 / 6000 : ℝ) := by
                rw [mul_assoc, ← Real.rpow_add hXr_pos]; congr 2; norm_num
            _ ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) := h5X_cap
        have hcard_split :
            (((Icc 4 X).filter P_bad).card : ℝ) ≤
              (((Icc 4 ((11 * X) / 12)).filter P_bad).card : ℝ) +
                (((range J).biUnion (fun j => microExceptionalSet φ (N_base + j * H) H)).card : ℝ) := by
          have hnat := (card_le_card hunion).trans (card_union_le _ _)
          exact_mod_cast hnat
        have hX'_le : (((11 * X) / 12 : ℕ) : ℝ) ≤ (11 / 12 : ℝ) * (X : ℝ) := by
          have hn := Nat.mul_div_le (11 * X) 12
          have hr : (12 : ℝ) * (((11 * X) / 12 : ℕ) : ℝ) ≤ (11 : ℝ) * (X : ℝ) := by exact_mod_cast hn
          linarith only [hr]
        have hX'_rpow :
            (((11 * X) / 12 : ℕ) : ℝ) ^ (9999 / 10000 : ℝ) ≤
              (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hX'_le (by norm_num)).trans_eq
            (Real.mul_rpow (by norm_num) hXr_pos.le)
        have hih_X' := (ih ((11 * X) / 12) hX'_lt hX'1).trans
          (mul_le_mul_of_nonneg_left hX'_rpow hC_pos.le)
        have hCδ : C * (1 - (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ)) = (X_star : ℝ) + 1 :=
          div_mul_cancel₀ _ hδ_pos.ne'
        have hXstar_nn : (0 : ℝ) ≤ X_star := Nat.cast_nonneg X_star
        have hcoeff : C * (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) + 1 ≤ C := by
          linarith only [hCδ, hXstar_nn]
        calc
          (((Icc 4 X).filter P_bad).card : ℝ)
            ≤ C * ((11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) * (X : ℝ) ^ (9999 / 10000 : ℝ)) +
                (X : ℝ) ^ (9999 / 10000 : ℝ) :=
              hcard_split.trans (add_le_add hih_X' hbiUnion_card)
          _ = (C * (11 / 12 : ℝ) ^ (9999 / 10000 : ℝ) + 1) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
              ring
          _ ≤ C * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hXr_pos.le _)

/-! ## §5. Almost-All Chiral Spectral Cancellation and Quantitative Central Prime-Pair Count -/

local instance (priority := high) instInnerHardySpaceAlmostAll (a b : ℝ) :
    Inner ℂ (hardySpace a b) :=
  InnerProductSpace.toInner

/-- **Unconditional almost-all chiral spectral cancellation for `unconditionalHardyOperator`:**
for every left-chiral `ψ : CentralProfile` (`∃ x, ψ x ≠ 0`) and every closed Stage-2 substrip
`[a, b] ⊂ (stage2StripEdge, 1 / 2)` (`a < b`), there exists `C_ψ > 0` such that for every `X ≥ 1`,
all even moduli `M = 2 * m + 4 ∈ [4, X]` (`m : ℕ`) outside at most `C_ψ * X^(9999 / 10000)`
exceptions satisfy
`|2 * Re ⟪v_M(ψ), T_{M, a, b} v_M(ψ.reflect)⟫_ℂ| ≤ M^(-1 / 40000)`. -/
theorem exists_almost_all_chiral_cancellation {ψ : CentralProfile}
    (hleft : IsLeftChiral ψ) (hnz : ∃ x, ψ x ≠ 0)
    {a b : ℝ} (ha : stage2StripEdge < a) (hab : a < b) (hb : b < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((((range X).filter (fun m : ℕ => 2 * m + 4 ≤ X)).filter (fun m : ℕ =>
          ((2 * m + 4 : ℕ) : ℝ) ^ (-(1 / 40000 : ℝ)) <
            |2 * (⟪chiralHardyVector ψ (2 * m + 4) (by omega) hab,
                unconditionalHardyOperator (n := 2 * m + 3) (by omega) ha hab.le hb
                  (chiralHardyVector ψ.reflect (2 * m + 4) (by omega) hab)⟫_ℂ).re|)).card : ℝ) ≤
        C * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  let φ := splitTestWeight ψ hleft hnz
  obtain ⟨C, hC_pos, hcorr⟩ := exists_smoothed_goldbach_asymptotic_exceptional_set φ
  refine ⟨C, hC_pos, fun X hX1 => ?_⟩
  let S_m := ((range X).filter (fun m : ℕ => 2 * m + 4 ≤ X)).filter (fun m : ℕ =>
    ((2 * m + 4 : ℕ) : ℝ) ^ (-(1 / 40000 : ℝ)) <
      |2 * (⟪chiralHardyVector ψ (2 * m + 4) (by omega) hab,
          unconditionalHardyOperator (n := 2 * m + 3) (by omega) ha hab.le hb
            (chiralHardyVector ψ.reflect (2 * m + 4) (by omega) hab)⟫_ℂ).re|)
  let S_M := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ (M : ℝ) ^ (-(1 / 40000 : ℝ)) < |correlation φ M - φ.mass * singularSeries M|)
  have hinj_card : S_m.card ≤ S_M.card := by
    refine Finset.card_le_card_of_injOn (fun m => 2 * m + 4) (fun m hm => ?_)
      (fun m₁ _ m₂ _ heq => by dsimp only at heq; omega)
    dsimp only
    rcases mem_filter.mp hm with ⟨hm_in, hgt⟩
    rcases mem_filter.mp hm_in with ⟨_, h2m_le⟩
    have hpol := chiral_goldbach_polarization (k := 2 * m + 2) (by omega) hleft hnz ha hab hb
    dsimp only at hpol
    have habs_eq :
        |2 * (⟪chiralHardyVector ψ (2 * m + 4) (by omega) hab,
            unconditionalHardyOperator (n := 2 * m + 3) (by omega) ha hab.le hb
              (chiralHardyVector ψ.reflect (2 * m + 4) (by omega) hab)⟫_ℂ).re| =
          |correlation φ (2 * m + 4) - φ.mass * singularSeries (2 * m + 4)| := by
      rw [← hpol, abs_sub_comm]
    rw [habs_eq] at hgt
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h2m_le⟩, ⟨m + 2, by ring⟩, hgt⟩
  exact (show (S_m.card : ℝ) ≤ (S_M.card : ℝ) by exact_mod_cast hinj_card).trans (hcorr X hX1)

/-- **Unconditional quantitative central prime-pair count on almost all even targets:**
for every `φ : TestWeight`, there exists `C'_φ > 0` such that for all `X ≥ 1`, all even integers
`4 ≤ M ≤ X` outside at most `C'_φ * X^(9999 / 10000)` exceptions satisfy
`(φ.mass / 4) * singularSeries M * M / (log M)² ≤ (centralPrimePairs M).card`. -/
theorem exists_centralPrimePairs_count_exceptional_set (φ : TestWeight) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X →
      (((Icc 4 X).filter (fun M : ℕ =>
          Even M ∧ ¬ (φ.mass / 4 * singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2 ≤
            ((centralPrimePairs M).card : ℝ)))).card : ℝ) ≤
        C' * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
  obtain ⟨C, hC_pos, hcorr⟩ := exists_smoothed_goldbach_asymptotic_exceptional_set φ
  have hev_cnt := eventually_correlation_sub_le_count φ
    (show 0 < φ.mass / 4 from div_pos φ.mass_pos (by norm_num))
  have hev_thr : ∀ᶠ M : ℕ in atTop,
      (M : ℝ) ^ (-(1 / 40000 : ℝ)) ≤ (φ.mass / 2) * (2 * twinPrimeConstant) := by
    have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (-(1 / 40000 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40000)).comp tendsto_natCast_atTop_atTop
    have hpos : 0 < (φ.mass / 2) * (2 * twinPrimeConstant) :=
      mul_pos (div_pos φ.mass_pos zero_lt_two) (mul_pos zero_lt_two twinPrimeConstant_pos)
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with M hM
    exact hM.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev_cnt.and hev_thr)
  refine ⟨C + (M₀ : ℝ) + 1, by positivity, fun X hX1 => ?_⟩
  have hXr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  let E_cnt := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ ¬ (φ.mass / 4 * singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2 ≤
      ((centralPrimePairs M).card : ℝ)))
  let E_corr := (Icc 4 X).filter (fun M : ℕ =>
    Even M ∧ (M : ℝ) ^ (-(1 / 40000 : ℝ)) < |correlation φ M - φ.mass * singularSeries M|)
  have hsub : E_cnt ⊆ E_corr ∪ Icc 1 M₀ := by
    intro M hM
    rcases mem_filter.mp hM with ⟨hMIcc, hMeven, hnot_cnt⟩
    by_cases hle : M ≤ M₀
    · exact mem_union_right _ (mem_Icc.mpr ⟨by have := (mem_Icc.mp hMIcc).1; omega, hle⟩)
    · apply mem_union_left
      refine mem_filter.mpr ⟨hMIcc, hMeven, ?_⟩
      by_contra hnot_gt
      have hcorr_close := le_of_not_gt hnot_gt
      rcases hM₀ M (by omega) with ⟨hcnt_M, hthr_M⟩
      have hss_ge := two_mul_twinPrimeConstant_le M
      have hmain_err :
          |correlation φ M - φ.mass * singularSeries M| ≤ (φ.mass / 2) * singularSeries M :=
        (hcorr_close.trans hthr_M).trans
          (mul_le_mul_of_nonneg_left hss_ge (div_nonneg φ.mass_pos.le zero_le_two))
      have hcorr_ge : (φ.mass / 2) * singularSeries M ≤ correlation φ M := by
        have h := (abs_le.mp hmain_err).1
        linarith only [h]
      have _h4M : 4 ≤ M := (mem_Icc.mp hMIcc).1
      have hlog_pos : 0 < Real.log (M : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      have hcard_ge :
          φ.mass / 4 * singularSeries M * (M : ℝ) / Real.log (M : ℝ) ^ 2 ≤
            ((centralPrimePairs M).card : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
        refine le_trans ?_ hcnt_M
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M)
        linarith only [hcorr_ge]
      exact hnot_cnt hcard_ge
  have hcard_nat : E_cnt.card ≤ E_corr.card + M₀ := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    simpa [Nat.card_Icc] using h1
  have hcard_real : (E_cnt.card : ℝ) ≤ (E_corr.card : ℝ) + (M₀ : ℝ) := by exact_mod_cast hcard_nat
  have h1_rpow : (1 : ℝ) ≤ (X : ℝ) ^ (9999 / 10000 : ℝ) := Real.one_le_rpow hXr1 (by norm_num)
  have hM0_rpow : (M₀ : ℝ) ≤ ((M₀ : ℝ) + 1) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by
    have hM0_nn : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
    nlinarith only [h1_rpow, hM0_nn]
  calc
    (E_cnt.card : ℝ)
      ≤ C * (X : ℝ) ^ (9999 / 10000 : ℝ) + ((M₀ : ℝ) + 1) * (X : ℝ) ^ (9999 / 10000 : ℝ) :=
        hcard_real.trans (add_le_add (hcorr X hX1) hM0_rpow)
    _ = (C + (M₀ : ℝ) + 1) * (X : ℝ) ^ (9999 / 10000 : ℝ) := by ring

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.singularSeries_eq_hardyLittlewoodSingularSeries
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_abs_truncatedRamanujan_sub_singularSeries_le
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_testWeight_lipschitz
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_norm_smoothedPrimeGridSum_minor_le
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_abs_smoothedMajorArc_sub_mainTerm_le
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_smoothed_goldbach_asymptotic_exceptional_set
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_almost_all_chiral_cancellation
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_centralPrimePairs_count_exceptional_set
