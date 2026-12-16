import GaloisForLFunctions.goldbach.Dilation.CoherentRamanujanKernel
import GaloisForLFunctions.goldbach.ProductResidueRamanujan

/-!
# Coherent Dispersion Synthesis: Conductor Divisibility, Mixed Product-Residue Mean, and 4-Term Cancellation

This module connects the local `2 × 2` factorization and Dirichlet-series singular series of
`CoherentRamanujanKernel` to the finite product-residue Ramanujan expansion of
`ProductResidueRamanujan` and the inclusion–exclusion row densities of the prime-dilation dispersion
method:

1. **Finite conductor support divisibility** (`dvd_lcm_of_coherentRamanujanKernel_ne_zero`):
   if `K_{T, p, q}(d, e) ≠ 0`, then `d ∣ lcm(e, p q)` and `e ∣ lcm(d, p q)`.
2. **Multiple-period invariance** (`coherentRamanujanKernel_eq_period_average`):
   averaging `1_{gcd(r, p q) = 1} c_d(T - p r) c_e(T - q r)` over `[0, M)` reproduces
   `K_{T, p, q}(d, e)` for every positive multiple `M` of `coherentPeriod d e p q`.
3. **Exact mixed product-residue mean identity**
   (`mixed_productResidueCount_mean_eq_tsum_coherentRamanujanKernel`):
   for every `e ∈ ℕ+` and positive multiple `M ∈ ℕ+` of `lcm(e, p q)`, the period-`M` coprime-masked
   correlation between `productResidueCount M ((T - p r) mod M) / M` and `c_e(T - q r)` equals the
   infinite series `∑'_{d : ℕ+} K_{T, p, q}(d, e) / d` with zero truncation error.
4. **Inclusion–exclusion row-density singular-series identity**
   (`inclusion_exclusion_row_density_eq_singular_series`):
   `σ_{-1}(|D|) (A_1 - A_p / p - A_q / q + A_{p q} / (p q)) = ∑'_{d, e : ℕ+} K_{T, p, q}(d, e) / (d e)`.
5. **Exact four-term coherent dispersion cancellation and tail bound**
   (`coherent_dispersion_residual_eq_tail`, `coherent_dispersion_residual_norm_le`):
   subtracting the two mixed series `e ≤ Q` and `d ≤ Q` from the full singular series and adding
   back the finite `d, e ≤ Q` sum leaves the pure double tail `d > Q, e > Q`, bounded in norm by
   `4 ζ_ℝ(2 - θ) (Q / (p q))^{-θ} σ_{θ - 1}(|D|)`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset
open scoped BigOperators Classical
open GaloisForLFunctions.Goldbach

noncomputable section
set_option autoImplicit false

/-! ## §1. Symmetry, Finite Conductor Divisibility, and Period Extension -/

/-- Swapping `(p, d)` and `(q, e)` leaves `coherentRamanujanKernel` invariant. -/
theorem coherentRamanujanKernel_swap (T p q : ℕ) (d e : ℕ+) :
    coherentRamanujanKernel T q p e d = coherentRamanujanKernel T p q d e := by
  have hper : coherentPeriod e d q p = coherentPeriod d e p q := by
    unfold coherentPeriod
    rw [Nat.lcm_comm (e : ℕ) (d : ℕ), mul_comm q p]
  unfold coherentRamanujanKernel
  simp only [hper, mul_comm q p]
  congr 1
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma dvd_lcm_left_of_ne_zero {T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) {d e : ℕ+}
    (hne : coherentRamanujanKernel T p q d e ≠ 0) :
    (d : ℕ) ∣ Nat.lcm (e : ℕ) (p * q) := by
  have hfac := coherentRamanujanKernel_eq_local_product_factorization hp hq hpq hTp hTq d e
  rw [hfac] at hne
  have hpart_eq : coprimePQPart p q (d : ℕ) = coprimePQPart p q (e : ℕ) := by
    by_contra hne_part
    rw [if_neg hne_part] at hne
    exact hne rfl
  rw [if_pos hpart_eq] at hne
  have hvp_le : (d : ℕ).factorization p ≤ 1 := by
    by_contra hgt
    obtain ⟨n, hn⟩ : ∃ n, (d : ℕ).factorization p = n + 2 :=
      ⟨(d : ℕ).factorization p - 2, by omega⟩
    rw [hn] at hne
    simp [localUnshiftedEdge] at hne
  have hvq_le : (d : ℕ).factorization q ≤ 1 := by
    by_contra hgt
    obtain ⟨n, hn⟩ : ∃ n, (d : ℕ).factorization q = n + 2 :=
      ⟨(d : ℕ).factorization q - 2, by omega⟩
    rw [hn] at hne
    simp [localMaskedEdge] at hne
  obtain ⟨_, hd_cop, hd_eq⟩ := coprimePQPart_spec hp hq hpq d.pos
  obtain ⟨_, _, he_eq⟩ := coprimePQPart_spec hp hq hpq e.pos
  have hd'p : Nat.Coprime (coprimePQPart p q (d : ℕ)) p :=
    (Nat.coprime_mul_iff_right.mp hd_cop).1
  have hd'q : Nat.Coprime (coprimePQPart p q (d : ℕ)) q :=
    (Nat.coprime_mul_iff_right.mp hd_cop).2
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hd'_dvd : coprimePQPart p q (d : ℕ) ∣ Nat.lcm (e : ℕ) (p * q) := by
    rw [hpart_eq]
    refine dvd_trans ?_ (Nat.dvd_lcm_left (e : ℕ) (p * q))
    exact ⟨p ^ (e : ℕ).factorization p * q ^ (e : ℕ).factorization q,
      by rw [he_eq, mul_assoc]⟩
  have hp_dvd : p ^ (d : ℕ).factorization p ∣ Nat.lcm (e : ℕ) (p * q) := by
    refine dvd_trans (pow_dvd_pow p hvp_le) ?_
    rw [pow_one]
    exact dvd_trans (dvd_mul_right p q) (Nat.dvd_lcm_right (e : ℕ) (p * q))
  have hq_dvd : q ^ (d : ℕ).factorization q ∣ Nat.lcm (e : ℕ) (p * q) := by
    refine dvd_trans (pow_dvd_pow q hvq_le) ?_
    rw [pow_one]
    exact dvd_trans (dvd_mul_left q p) (Nat.dvd_lcm_right (e : ℕ) (p * q))
  rw [hd_eq, mul_assoc]
  exact ((hd'p.pow_right _).mul_right (hd'q.pow_right _)).mul_dvd_of_dvd_of_dvd hd'_dvd
    (((hp_cop_q.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd)

/-- **Finite conductor support divisibility:** whenever `K_{T, p, q}(d, e) ≠ 0`, `d ∣ lcm(e, p q)`
and `e ∣ lcm(d, p q)`. -/
theorem dvd_lcm_of_coherentRamanujanKernel_ne_zero {T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) {d e : ℕ+}
    (hne : coherentRamanujanKernel T p q d e ≠ 0) :
    (d : ℕ) ∣ Nat.lcm (e : ℕ) (p * q) ∧ (e : ℕ) ∣ Nat.lcm (d : ℕ) (p * q) := by
  refine ⟨dvd_lcm_left_of_ne_zero hp hq hpq hTp hTq hne, ?_⟩
  rw [mul_comm p q]
  apply dvd_lcm_left_of_ne_zero hq hp hpq.symm hTq hTp
  rwa [coherentRamanujanKernel_swap]

private lemma sum_range_mul_periodic {L : ℕ} {g : ℕ → ℂ}
    (hper : ∀ r : ℕ, g (r + L) = g r) :
    ∀ k : ℕ, (∑ r ∈ Finset.range (k * L), g r) = (k : ℂ) * ∑ r ∈ Finset.range L, g r
  | 0 => by simp
  | k + 1 => by
      rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_periodic hper k]
      have hshift : (∑ x ∈ Finset.range L, g (k * L + x)) = ∑ x ∈ Finset.range L, g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        induction k with
        | zero => simp
        | succ m ihm =>
            rw [Nat.succ_mul, add_right_comm, hper, ihm]
      rw [hshift]
      push_cast
      ring

/-- **Period extension invariance:** averaging `1_{gcd(r, p q) = 1} c_d(T - p r) c_e(T - q r)` over
any positive multiple `M` of `coherentPeriod d e p q` reproduces `coherentRamanujanKernel T p q d e`. -/
theorem coherentRamanujanKernel_eq_period_average (T p q : ℕ) (d e : ℕ+)
    {M : ℕ} (hM0 : 0 < M) (hLM : coherentPeriod d e p q ∣ M) :
    coherentRamanujanKernel T p q d e =
      (1 / (M : ℂ)) *
        ∑ r ∈ (Finset.range M).filter (fun r => Nat.Coprime r (p * q)),
          _root_.RHTower.cglRamanujanAdditiveSum ⟨(d : ℕ), d.pos⟩
              (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (d : ℕ)) *
            _root_.RHTower.cglRamanujanAdditiveSum ⟨(e : ℕ), e.pos⟩
              (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ)) := by
  let L := coherentPeriod d e p q
  have hL0 : 0 < L := Nat.pos_of_dvd_of_pos hLM hM0
  let k := M / L
  have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hM0 hLM) hL0
  have hM_eq : M = k * L := by
    dsimp only [k]
    rw [mul_comm, Nat.mul_div_cancel' hLM]
  have hdL : (d : ℕ) ∣ L :=
    dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
  have heL : (e : ℕ) ∣ L :=
    dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
  have hpqL : p * q ∣ L := Nat.dvd_lcm_right _ _
  let g : ℕ → ℂ := fun r =>
    if Nat.Coprime r (p * q) then
      _root_.RHTower.cglRamanujanAdditiveSum ⟨(d : ℕ), d.pos⟩
          (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (d : ℕ)) *
        _root_.RHTower.cglRamanujanAdditiveSum ⟨(e : ℕ), e.pos⟩
          (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ))
    else 0
  have hg_per : ∀ r : ℕ, g (r + L) = g r := by
    intro r
    have hcop_iff : Nat.Coprime (r + L) (p * q) ↔ Nat.Coprime r (p * q) := by
      have hgcd_eq : Nat.gcd (r + L) (p * q) = Nat.gcd r (p * q) := by
        apply Nat.dvd_antisymm
        · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          have h1 : Nat.gcd (r + L) (p * q) ∣ r + L := Nat.gcd_dvd_left _ _
          have h2 : Nat.gcd (r + L) (p * q) ∣ L :=
            dvd_trans (Nat.gcd_dvd_right _ _) hpqL
          exact (Nat.dvd_add_iff_left h2).mpr h1
        · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
          exact dvd_add (Nat.gcd_dvd_left _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) hpqL)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hgcd_eq]
    have hd_zero : ((L : ℕ) : ZMod (d : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff L (d : ℕ)).mpr hdL
    have he_zero : ((L : ℕ) : ZMod (e : ℕ)) = 0 := (ZMod.natCast_eq_zero_iff L (e : ℕ)).mpr heL
    have hd_arg :
        (((T : ℤ) - (p : ℤ) * ((r + L : ℕ) : ℤ)) : ZMod (d : ℕ)) =
          (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (d : ℕ)) := by
      push_cast
      rw [hd_zero, add_zero]
    have he_arg :
        (((T : ℤ) - (q : ℤ) * ((r + L : ℕ) : ℤ)) : ZMod (e : ℕ)) =
          (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ)) := by
      push_cast
      rw [he_zero, add_zero]
    dsimp only [g]
    by_cases hc : Nat.Coprime r (p * q)
    · rw [if_pos (hcop_iff.mpr hc), if_pos hc, hd_arg, he_arg]
    · rw [if_neg (fun h => hc (hcop_iff.mp h)), if_neg hc]
  unfold coherentRamanujanKernel
  simp only [Finset.sum_filter]
  change (1 / (L : ℂ)) * (∑ r ∈ Finset.range L, g r) =
    (1 / (M : ℂ)) * (∑ r ∈ Finset.range M, g r)
  rw [hM_eq, sum_range_mul_periodic hg_per k]
  have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  push_cast
  field_simp [hLC, hkC]

/-! ## §2. Exact Mixed Product-Residue Mean Identity -/

/-- **Exact Mixed Product-Residue Mean Identity**
(`mixed_productResidueCount_mean_eq_tsum_coherentRamanujanKernel`):
for distinct primes `p ≠ q` coprime to `T`, conductor `e ∈ ℕ+`, and any modulus `M ∈ ℕ+` divisible
by `lcm(e, p q)`, the period-`M` coprime-masked correlation between
`productResidueCount M ((T - p r) mod M) / M` and `c_e(T - q r)` equals the full infinite series
`∑'_{d : ℕ+} K_{T, p, q}(d, e) / d`. -/
theorem mixed_productResidueCount_mean_eq_tsum_coherentRamanujanKernel {T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q)
    (e M : ℕ+) (hM_dvd : Nat.lcm (e : ℕ) (p * q) ∣ (M : ℕ)) :
    (1 / ((M : ℕ) : ℂ)) *
      (∑ r ∈ (Finset.range (M : ℕ)).filter (fun r => Nat.Coprime r (p * q)),
        ((productResidueCount M (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (M : ℕ)) : ℂ) /
            ((M : ℕ) : ℂ)) *
          _root_.RHTower.cglRamanujanAdditiveSum ⟨(e : ℕ), e.pos⟩
            (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ))) =
      ∑' d : ℕ+, coherentRamanujanKernel T p q d e / ((d : ℕ) : ℂ) := by
  haveI : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
  have hval_mod : ∀ {d : ℕ}, d ∣ (M : ℕ) → ∀ z : ℤ,
      (((z : ZMod (M : ℕ)).val : ℕ) : ZMod d) = (z : ZMod d) := by
    intro d hdM z
    have h1 : (((z : ZMod (M : ℕ)).val : ℕ) : ZMod (M : ℕ)) = (z : ZMod (M : ℕ)) :=
      ZMod.natCast_zmod_val _
    simpa only [map_natCast, map_intCast] using
      congrArg (ZMod.castHom hdM (ZMod d)) h1
  have hexpand : ∀ r : ℕ,
      ((productResidueCount M (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (M : ℕ)) : ℂ) /
          ((M : ℕ) : ℂ)) =
        ∑ d : {d : ℕ // d ∈ (M : ℕ).divisors},
          _root_.RHTower.cglRamanujanAdditiveSum
            ⟨d.val, Nat.pos_of_mem_divisors d.property⟩
            (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod d.val) / (d.val : ℂ) := by
    intro r
    rw [productResidueCount_eq_cglRamanujanDivisorSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hval_mod (Nat.dvd_of_mem_divisors d.property)]
  simp_rw [hexpand, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hdiv_term : ∀ d : {d : ℕ // d ∈ (M : ℕ).divisors},
      (1 / ((M : ℕ) : ℂ)) *
          (∑ r ∈ (Finset.range (M : ℕ)).filter (fun r => Nat.Coprime r (p * q)),
            (_root_.RHTower.cglRamanujanAdditiveSum
                ⟨d.val, Nat.pos_of_mem_divisors d.property⟩
                (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod d.val) / (d.val : ℂ)) *
              _root_.RHTower.cglRamanujanAdditiveSum ⟨(e : ℕ), e.pos⟩
                (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ))) =
        coherentRamanujanKernel T p q ⟨d.val, Nat.pos_of_mem_divisors d.property⟩ e /
          (d.val : ℂ) := by
    intro d
    let d_pos : ℕ+ := ⟨d.val, Nat.pos_of_mem_divisors d.property⟩
    have hdM : (d_pos : ℕ) ∣ (M : ℕ) := Nat.dvd_of_mem_divisors d.property
    have heM : (e : ℕ) ∣ (M : ℕ) := dvd_trans (Nat.dvd_lcm_left (e : ℕ) (p * q)) hM_dvd
    have hpqM : p * q ∣ (M : ℕ) := dvd_trans (Nat.dvd_lcm_right (e : ℕ) (p * q)) hM_dvd
    have hperM : coherentPeriod d_pos e p q ∣ (M : ℕ) :=
      Nat.lcm_dvd (Nat.lcm_dvd hdM heM) hpqM
    rw [coherentRamanujanKernel_eq_period_average T p q d_pos e M.pos hperM,
      mul_div_assoc', ← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [d_pos]
    ring
  simp_rw [hdiv_term]
  let emb : {d : ℕ // d ∈ (M : ℕ).divisors} → ℕ+ :=
    fun d => ⟨d.val, Nat.pos_of_mem_divisors d.property⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    exact Subtype.ext (congrArg Subtype.val h)
  have houtside : ∀ d : ℕ+, d ∉ Set.range emb →
      coherentRamanujanKernel T p q d e / ((d : ℕ) : ℂ) = 0 := by
    intro d hd_not
    by_cases hker : coherentRamanujanKernel T p q d e = 0
    · rw [hker, zero_div]
    · exfalso
      have hd_lcm := (dvd_lcm_of_coherentRamanujanKernel_ne_zero hp hq hpq hTp hTq hker).1
      have hdM : (d : ℕ) ∣ (M : ℕ) := dvd_trans hd_lcm hM_dvd
      have hmem : (d : ℕ) ∈ (M : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdM, M.pos.ne'⟩
      exact hd_not ⟨⟨(d : ℕ), hmem⟩, Subtype.ext rfl⟩
  rw [← Function.Injective.tsum_eq hemb_inj houtside, tsum_fintype]
  rfl

/-! ## §3. Inclusion–Exclusion Row-Density Identity and Four-Term Coherent Cancellation -/

/-- Unmasked prime-dilation determinant main-term density
`A_1(p, q) = (1 / ζ(2)) * (p / (p + 1)) * (q / (q + 1))`. -/
def dilationRowDensityBase (p q : ℕ) : ℂ :=
  ((1 : ℂ) / riemannZeta 2) *
    (((p : ℂ) / ((p : ℂ) + 1)) * ((q : ℂ) / ((q : ℂ) + 1)))

/-- **Inclusion–Exclusion Row-Density Singular-Series Identity:** combining the four determinant
main-term densities `h ∈ {1, p, q, p q}` reproduces the double Dirichlet series of
`coherentRamanujanKernel`. -/
theorem inclusion_exclusion_row_density_eq_singular_series {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) :
    let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
    let A₁ := dilationRowDensityBase p q
    let Ap := A₁ * (1 - 1 / (p : ℂ))
    let Aq := A₁ * (1 - 1 / (q : ℂ))
    let Apq := A₁ * (1 - 1 / (p : ℂ)) * (1 - 1 / (q : ℂ))
    (∑ m ∈ D.divisors, (1 : ℂ) / (m : ℂ)) *
        (A₁ - Ap / (p : ℂ) - Aq / (q : ℂ) + Apq / ((p : ℂ) * (q : ℂ))) =
      ∑' de : ℕ+ × ℕ+,
        coherentRamanujanKernel T p q de.1 de.2 /
          (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ)) := by
  dsimp only
  rw [tsum_coherentRamanujanKernel_div_mul hT hp hq hpq hTp hTq]
  unfold dilationRowDensityBase
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp1 : (p : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_pos p).ne'
  have hq1 : (q : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_pos q).ne'
  have hfac :
      ((1 : ℂ) / riemannZeta 2 * ((p : ℂ) / ((p : ℂ) + 1) * ((q : ℂ) / ((q : ℂ) + 1))) -
          (1 : ℂ) / riemannZeta 2 * ((p : ℂ) / ((p : ℂ) + 1) * ((q : ℂ) / ((q : ℂ) + 1))) *
            (1 - 1 / (p : ℂ)) / (p : ℂ) -
          (1 : ℂ) / riemannZeta 2 * ((p : ℂ) / ((p : ℂ) + 1) * ((q : ℂ) / ((q : ℂ) + 1))) *
            (1 - 1 / (q : ℂ)) / (q : ℂ) +
          (1 : ℂ) / riemannZeta 2 * ((p : ℂ) / ((p : ℂ) + 1) * ((q : ℂ) / ((q : ℂ) + 1))) *
            (1 - 1 / (p : ℂ)) * (1 - 1 / (q : ℂ)) / ((p : ℂ) * (q : ℂ))) =
        ((1 : ℂ) / riemannZeta 2) *
          ((((p : ℂ) ^ 2 - (p : ℂ) + 1) / ((p : ℂ) * ((p : ℂ) + 1))) *
            (((q : ℂ) ^ 2 - (q : ℂ) + 1) / ((q : ℂ) * ((q : ℂ) + 1)))) := by
    calc
      _ = ((1 : ℂ) / riemannZeta 2) *
            (((p : ℂ) / ((p : ℂ) + 1) * (1 - (1 - 1 / (p : ℂ)) / (p : ℂ))) *
              ((q : ℂ) / ((q : ℂ) + 1) * (1 - (1 - 1 / (q : ℂ)) / (q : ℂ)))) := by ring
      _ = _ := by
            congr 1
            congr 1
            · field_simp [hp0, hp1]; ring
            · field_simp [hq0, hq1]; ring
  rw [hfac]
  ring

/-- **Exact Four-Term Coherent Dispersion Cancellation** (`coherent_dispersion_residual_eq_tail`):
subtracting the two mixed series `e ≤ Q` and `d ≤ Q` from the full double Dirichlet series and
adding back the finite `d ≤ Q ∧ e ≤ Q` sum cancels every pair with `min(d, e) ≤ Q` identically,
leaving the pure double tail `Q < d ∧ Q < e`. -/
theorem coherent_dispersion_residual_eq_tail {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) (Q : ℝ) :
    (∑' de : ℕ+ × ℕ+,
        coherentRamanujanKernel T p q de.1 de.2 /
          (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))) -
      (∑' e : ℕ+,
        if ((e : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((e : ℕ) : ℂ)) *
            ∑' d : ℕ+, coherentRamanujanKernel T p q d e / ((d : ℕ) : ℂ)
        else 0) -
      (∑' d : ℕ+,
        if ((d : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((d : ℕ) : ℂ)) *
            ∑' e : ℕ+, coherentRamanujanKernel T p q d e / ((e : ℕ) : ℂ)
        else 0) +
      (∑' de : ℕ+ × ℕ+,
        if ((de.1 : ℕ) : ℝ) ≤ Q ∧ ((de.2 : ℕ) : ℝ) ≤ Q then
          coherentRamanujanKernel T p q de.1 de.2 /
            (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
        else 0) =
      ∑' de : ℕ+ × ℕ+,
        if Q < ((de.1 : ℕ) : ℝ) ∧ Q < ((de.2 : ℕ) : ℝ) then
          coherentRamanujanKernel T p q de.1 de.2 /
            (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
        else 0 := by
  let F : ℕ+ × ℕ+ → ℂ := fun de =>
    coherentRamanujanKernel T p q de.1 de.2 / (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
  have hF_norm : Summable (fun de : ℕ+ × ℕ+ => ‖F de‖) := by
    refine (summable_norm_coherentRamanujanKernel_div_mul hT hp hq hpq hTp hTq).congr fun de => ?_
    dsimp only [F]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hF : Summable F := hF_norm.of_norm
  have hsub_ind : ∀ P : ℕ+ × ℕ+ → Prop, [DecidablePred P] →
      Summable (fun de : ℕ+ × ℕ+ => if P de then F de else 0) := by
    intro P _
    refine hF_norm.of_norm_bounded fun de => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hmix_e :
      (∑' e : ℕ+,
        if ((e : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((e : ℕ) : ℂ)) *
            ∑' d : ℕ+, coherentRamanujanKernel T p q d e / ((d : ℕ) : ℂ)
        else 0) =
      ∑' de : ℕ+ × ℕ+, if ((de.2 : ℕ) : ℝ) ≤ Q then F de else 0 := by
    rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
    have hswap_ind : Summable (fun ed : ℕ+ × ℕ+ =>
        if ((ed.1 : ℕ) : ℝ) ≤ Q then F (ed.2, ed.1) else 0) :=
      (hsub_ind (fun de => ((de.2 : ℕ) : ℝ) ≤ Q)).comp_injective
        (Equiv.prodComm ℕ+ ℕ+).injective
    rw [hswap_ind.tsum_prod' (fun e => hswap_ind.prod_factor e)]
    refine tsum_congr fun e => ?_
    by_cases he : ((e : ℕ) : ℝ) ≤ Q
    · simp only [if_pos he, ← tsum_mul_left]
      refine tsum_congr fun d => ?_
      dsimp only [F]
      ring
    · simp [if_neg he]
  have hmix_d :
      (∑' d : ℕ+,
        if ((d : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((d : ℕ) : ℂ)) *
            ∑' e : ℕ+, coherentRamanujanKernel T p q d e / ((e : ℕ) : ℂ)
        else 0) =
      ∑' de : ℕ+ × ℕ+, if ((de.1 : ℕ) : ℝ) ≤ Q then F de else 0 := by
    have h1 : Summable (fun de : ℕ+ × ℕ+ => if ((de.1 : ℕ) : ℝ) ≤ Q then F de else 0) :=
      hsub_ind _
    rw [h1.tsum_prod' (fun d => h1.prod_factor d)]
    refine tsum_congr fun d => ?_
    by_cases hd : ((d : ℕ) : ℝ) ≤ Q
    · simp only [if_pos hd, ← tsum_mul_left]
      refine tsum_congr fun e => ?_
      dsimp only [F]
      ring
    · simp [if_neg hd]
  rw [hmix_e, hmix_d]
  have hSe := hsub_ind (fun de => ((de.2 : ℕ) : ℝ) ≤ Q)
  have hSd := hsub_ind (fun de => ((de.1 : ℕ) : ℝ) ≤ Q)
  have hSde := hsub_ind (fun de => ((de.1 : ℕ) : ℝ) ≤ Q ∧ ((de.2 : ℕ) : ℝ) ≤ Q)
  rw [← hF.tsum_sub hSe, ← (hF.sub hSe).tsum_sub hSd,
    ← ((hF.sub hSe).sub hSd).tsum_add hSde]
  refine tsum_congr fun de => ?_
  dsimp only [Pi.add_apply, Pi.sub_apply]
  by_cases hd : ((de.1 : ℕ) : ℝ) ≤ Q <;> by_cases he : ((de.2 : ℕ) : ℝ) ≤ Q
  · simp [hd, he, not_lt.mpr hd]
  · simp [hd, he, not_lt.mpr hd]
  · simp [hd, he, not_lt.mpr he]
  · have hgt_d : Q < ((de.1 : ℕ) : ℝ) := lt_of_not_ge hd
    have hgt_e : Q < ((de.2 : ℕ) : ℝ) := lt_of_not_ge he
    simp [hd, he, hgt_d, hgt_e]

/-- **Quantitative Norm Bound on the Coherent Dispersion Residual**
(`coherent_dispersion_residual_norm_le`):
for `T ≥ 1`, distinct primes `p ≠ q` coprime to `T`, `D = T (q - p)`, `Q > 0`, and `θ ∈ (0, 1)`,
the coherent dispersion residual after subtracting both mixed terms and adding back the finite
`Q × Q` correction sum has norm at most
`4 * (∑'_{j : ℕ} j^{-(2 - θ)}) * (Q / (p q))^{-θ} * ∑_{m ∣ |D|} m^{θ - 1}`. -/
theorem coherent_dispersion_residual_norm_le {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q)
    {Q θ : ℝ} (hQ : 0 < Q) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
    ‖(∑' de : ℕ+ × ℕ+,
        coherentRamanujanKernel T p q de.1 de.2 /
          (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))) -
      (∑' e : ℕ+,
        if ((e : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((e : ℕ) : ℂ)) *
            ∑' d : ℕ+, coherentRamanujanKernel T p q d e / ((d : ℕ) : ℂ)
        else 0) -
      (∑' d : ℕ+,
        if ((d : ℕ) : ℝ) ≤ Q then
          ((1 : ℂ) / ((d : ℕ) : ℂ)) *
            ∑' e : ℕ+, coherentRamanujanKernel T p q d e / ((e : ℕ) : ℂ)
        else 0) +
      (∑' de : ℕ+ × ℕ+,
        if ((de.1 : ℕ) : ℝ) ≤ Q ∧ ((de.2 : ℕ) : ℝ) ≤ Q then
          coherentRamanujanKernel T p q de.1 de.2 /
            (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
        else 0)‖ ≤
      4 * (∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) *
        (Q / ((p : ℝ) * (q : ℝ))) ^ (-θ) *
        (∑ m ∈ D.divisors, (m : ℝ) ^ (θ - 1)) := by
  dsimp only
  rw [coherent_dispersion_residual_eq_tail hT hp hq hpq hTp hTq Q]
  have htail_norm_sum : Summable (fun de : ℕ+ × ℕ+ =>
      ‖if Q < ((de.1 : ℕ) : ℝ) ∧ Q < ((de.2 : ℕ) : ℝ) then
        coherentRamanujanKernel T p q de.1 de.2 /
          (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
      else 0‖) := by
    refine (summable_norm_coherentRamanujanKernel_div_mul hT hp hq hpq hTp hTq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun de => ?_
    split_ifs
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    · rw [norm_zero]; positivity
  refine (norm_tsum_le_tsum_norm htail_norm_sum).trans ?_
  have heq : (fun de : ℕ+ × ℕ+ =>
      ‖if Q < ((de.1 : ℕ) : ℝ) ∧ Q < ((de.2 : ℕ) : ℝ) then
        coherentRamanujanKernel T p q de.1 de.2 /
          (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))
      else 0‖) =
    fun de : ℕ+ × ℕ+ =>
      if Q < ((de.1 : ℕ) : ℝ) ∧ Q < ((de.2 : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q de.1 de.2‖ /
          (((de.1 : ℕ) : ℝ) * ((de.2 : ℕ) : ℝ))
      else 0 := by
    ext de
    split_ifs
    · rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    · exact norm_zero
  rw [heq]
  exact tsum_tail_coherentRamanujanKernel_le hT hp hq hpq hTp hTq hQ hθ0 hθ1

end

end GaloisForLFunctions.Goldbach.Dilation

#print axioms GaloisForLFunctions.Goldbach.Dilation.dvd_lcm_of_coherentRamanujanKernel_ne_zero
#print axioms GaloisForLFunctions.Goldbach.Dilation.coherentRamanujanKernel_eq_period_average
#print axioms GaloisForLFunctions.Goldbach.Dilation.mixed_productResidueCount_mean_eq_tsum_coherentRamanujanKernel
#print axioms GaloisForLFunctions.Goldbach.Dilation.inclusion_exclusion_row_density_eq_singular_series
#print axioms GaloisForLFunctions.Goldbach.Dilation.coherent_dispersion_residual_eq_tail
#print axioms GaloisForLFunctions.Goldbach.Dilation.coherent_dispersion_residual_norm_le
