import GaloisForLFunctions.BezoutValuationIncidence.DilationSuccessorFiberReciprocity
import GaloisForLFunctions.BezoutValuationIncidence.NonMarkovianLagOperatorAlgebraAndPrimePowerRevival
import GaloisForLFunctions.SuccessorShellArithmetic.Conductor.AffineShellConductorSelection
import GaloisForLFunctions.RHTower.ThetaCusp.ThetaCuspHawkingBMEisensteinRamanujanDirichletSeries

/-!
# Coherent Prime-Dilation Ramanujan Kernel: Local 2×2 Factorization, Singular Series, and Tail Bound

For a target integer `T ≥ 1` and distinct primes `p ≠ q` coprime to `T` (with nonzero discriminant
`D = T (q - p)`), this module analyzes the complete-period coprime-masked Ramanujan dilation kernel
`K_{T, p, q}(d, e) = (1 / L) ∑_{0 ≤ r < L, gcd(r, p q) = 1} c_d(T - p r) c_e(T - q r)`
at period `L = lcm(lcm(d, e), p q)`:

1. **Exact conductor support and local `2 × 2` factorization**
   (`coherentRamanujanKernel_eq_local_product`,
   `coherentRamanujanKernel_eq_local_product_factorization`): writing `d = d' p^α q^β` and
   `e = e' p^γ q^δ` with `gcd(d', p q) = gcd(e', p q) = 1`, `K_{T, p, q}(d, e)` vanishes unless
   `d' = e'` and `α, β, γ, δ ∈ {0, 1}`, and otherwise equals
   `c_{d'}(|D|) u(α) t_p(γ) t_q(β) u(δ)`.
2. **Double Dirichlet-series singular-series evaluation** (`tsum_coherentRamanujanKernel_div_mul`):
   `∑_{d, e ≥ 1} K_{T, p, q}(d, e) / (d e)` converges absolutely to
   `(σ_{-1}(|D|) / ζ(2)) * ((p^2 - p + 1) / (p (p + 1))) * ((q^2 - q + 1) / (q (q + 1)))`.
3. **Quantitative truncated tail bound** (`tsum_tail_coherentRamanujanKernel_le`): for every
   `Q > 0` and `θ ∈ (0, 1)`,
   `∑_{d > Q, e > Q} ‖K_{T, p, q}(d, e)‖ / (d e) ≤ 4 ζ_ℝ(2 - θ) (Q / (p q))^{-θ} σ_{θ - 1}(|D|)`.
-/

namespace GaloisForLFunctions.Goldbach.Dilation

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
open GaloisForLFunctions.BezoutValuationIncidence

noncomputable section
set_option autoImplicit false

/-! ## §1. Definitions and Integer Ramanujan Bridge -/

/-- Common period `L(d, e, p, q) = lcm(lcm(d, e), p * q)` of the masked prime-dilation correlation. -/
def coherentPeriod (d e : ℕ+) (p q : ℕ) : ℕ :=
  Nat.lcm (Nat.lcm (d : ℕ) (e : ℕ)) (p * q)

/-- Complete-period coprime-masked Ramanujan dilation kernel
`K_{T, p, q}(d, e) = (1 / L) ∑_{0 ≤ r < L, gcd(r, p q) = 1} c_d(T - p r) c_e(T - q r)`. -/
def coherentRamanujanKernel (T p q : ℕ) (d e : ℕ+) : ℂ :=
  let L := coherentPeriod d e p q
  (1 / (L : ℂ)) *
    ∑ r ∈ (Finset.range L).filter (fun r => Nat.Coprime r (p * q)),
      _root_.RHTower.cglRamanujanAdditiveSum ⟨(d : ℕ), d.pos⟩
          (((T : ℤ) - (p : ℤ) * (r : ℤ)) : ZMod (d : ℕ)) *
        _root_.RHTower.cglRamanujanAdditiveSum ⟨(e : ℕ), e.pos⟩
          (((T : ℤ) - (q : ℤ) * (r : ℤ)) : ZMod (e : ℕ))

/-- Unshifted prime-power Ramanujan edge vector `u(0) = 1`, `u(1) = -1`, `u(n + 2) = 0`. -/
def localUnshiftedEdge : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

/-- Masked prime-power Ramanujan edge vector `t_ℓ(0) = 1 - 1 / ℓ`, `t_ℓ(1) = 1 / ℓ`,
`t_ℓ(n + 2) = 0`. -/
def localMaskedEdge (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1 - 1 / (ℓ : ℝ)
  | 1 => 1 / (ℓ : ℝ)
  | _ + 2 => 0

/-- Real-valued Ramanujan sum extended to integer arguments via `|z|`. -/
def ramanujanZ (m : ℕ) (z : ℤ) : ℝ :=
  ramanujanLagCoefficient m z.natAbs

private lemma val_intCast_gcd_eq_natAbs_gcd {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (z : ZMod q).val.gcd q = Nat.gcd q z.natAbs := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have hzero : (((z - ((z : ZMod q).val : ℤ)) : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have hmod : (q : ℤ) ∣ z - ((z : ZMod q).val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hzero
  have hd_iff : ∀ {d : ℕ}, d ∣ q → (d ∣ (z : ZMod q).val ↔ d ∣ z.natAbs) := by
    intro d hdq
    have hd_diff : (d : ℤ) ∣ z - ((z : ZMod q).val : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hdq) hmod
    constructor
    · intro hdv
      have hdz : (d : ℤ) ∣ z := by
        have h1 := dvd_add hd_diff (Int.natCast_dvd_natCast.mpr hdv)
        rwa [sub_add_cancel] at h1
      exact Int.natCast_dvd.mp hdz
    · intro hda
      have hdz : (d : ℤ) ∣ z := Int.natCast_dvd.mpr hda
      have hdv : (d : ℤ) ∣ ((z : ZMod q).val : ℤ) := by
        have h1 := dvd_sub hdz hd_diff
        rwa [sub_sub_cancel] at h1
      exact Int.natCast_dvd_natCast.mp hdv
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      ((hd_iff (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
  · exact Nat.dvd_gcd ((hd_iff (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))
      (Nat.gcd_dvd_left _ _)

private lemma cglRamanujanAdditiveSum_intCast_eq_ramanujanZ {q : ℕ} (hq : 0 < q) (z : ℤ) :
    _root_.RHTower.cglRamanujanAdditiveSum ⟨q, hq⟩ (z : ZMod q) =
      ((ramanujanZ q z : ℝ) : ℂ) := by
  rw [_root_.RHTower.cglRamanujanAdditiveSum_eq_gcd_mobiusDivisorSum, ramanujanZ,
    ramanujanLagCoefficient_eq_gcd_divisor_sum, val_intCast_gcd_eq_natAbs_gcd hq z]
  push_cast
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [moebiusReal]

private lemma d4BMRamanujanNaturalCoefficient_eq_lag (n q : ℕ) :
    _root_.RHTower.d4BMRamanujanNaturalCoefficient n q =
      ((ramanujanLagCoefficient q n : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [_root_.RHTower.d4BMRamanujanNaturalCoefficient, ramanujanLagCoefficient]
  · rw [_root_.RHTower.d4BMRamanujanNaturalCoefficient_eq_gcd_mobiusDivisorSum hq,
      ramanujanLagCoefficient_eq_gcd_divisor_sum, Nat.gcd_comm]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [moebiusReal]

private lemma ramanujanZ_eq_of_intCast_eq {q : ℕ} (hq : 0 < q) {z₁ z₂ : ℤ}
    (h : (z₁ : ZMod q) = (z₂ : ZMod q)) :
    ramanujanZ q z₁ = ramanujanZ q z₂ := by
  apply Complex.ofReal_injective
  rw [← cglRamanujanAdditiveSum_intCast_eq_ramanujanZ hq z₁,
    ← cglRamanujanAdditiveSum_intCast_eq_ramanujanZ hq z₂, h]

private lemma ramanujanZ_eq_lag_val {q : ℕ} (hq : 0 < q) (z : ℤ) :
    ramanujanZ q z = ramanujanLagCoefficient q (z : ZMod q).val := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have h : (z : ZMod q) = (((z : ZMod q).val : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simpa only [ramanujanZ, Int.natAbs_natCast] using ramanujanZ_eq_of_intCast_eq hq h

private lemma ramanujanZ_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (z : ℤ) :
    ramanujanZ (q₁ * q₂) z = ramanujanZ q₁ z * ramanujanZ q₂ z :=
  ramanujanLagCoefficient_mul_of_coprime hcop z.natAbs

private lemma ramanujanZ_neg (q : ℕ) (z : ℤ) :
    ramanujanZ q (-z) = ramanujanZ q z := by
  simp [ramanujanZ]

private lemma ramanujanLagCoefficient_one_left (n : ℕ) :
    ramanujanLagCoefficient 1 n = 1 := by
  rw [ramanujanLagCoefficient_eq_gcd_divisor_sum, Nat.gcd_one_left]
  simp [moebiusReal]

private lemma moebiusReal_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ α : ℕ, moebiusReal (p ^ α) = localUnshiftedEdge α
  | 0 => by simp [localUnshiftedEdge, moebiusReal]
  | 1 => by simp [localUnshiftedEdge, moebiusReal, ArithmeticFunction.moebius_apply_prime hp]
  | n + 2 => by
      have hnsq : ¬ Squarefree (p ^ (n + 2)) := by
        intro hsq
        exact hp.not_unit (hsq p ⟨p ^ n, by rw [pow_succ, pow_succ]; ring⟩)
      simp [localUnshiftedEdge, moebiusReal,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]

private lemma ramanujanZ_prime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) (α : ℕ) {z : ℤ}
    (hnd : ¬ (p : ℤ) ∣ z) :
    ramanujanZ (p ^ α) z = localUnshiftedEdge α := by
  have hnd_nat : ¬ p ∣ z.natAbs := fun h => hnd (Int.natCast_dvd.mpr h)
  have hcop : Nat.Coprime (p ^ α) z.natAbs :=
    (hp.coprime_iff_not_dvd.mpr hnd_nat).pow_left α
  rw [ramanujanZ, ramanujanLagCoefficient_eq_gcd_divisor_sum, hcop.gcd_eq_one]
  simp [moebiusReal_prime_pow hp α]

/-! ## §2. Local Prime-Power and Coprime-Conductor Period Averages -/

private lemma sum_zmod_real_eq_sum_range (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ a : ZMod q, f a = ∑ n ∈ Finset.range q, f (n : ZMod q) := by
  refine Finset.sum_nbij' (fun a => a.val) (fun n => (n : ZMod q))
    (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ => ZMod.natCast_zmod_val a)
    (fun _ hn => ZMod.val_natCast_of_lt (Finset.mem_range.mp hn))
    (fun a _ => by rw [ZMod.natCast_zmod_val])

private lemma affine_zmod_equiv {M : ℕ} [NeZero M] (T : ℕ) (u : (ZMod M)ˣ) :
    ZMod M ≃ ZMod M where
  toFun x := (T : ZMod M) - (u : ZMod M) * x
  invFun y := ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((T : ZMod M) - y)
  left_inv x := by
    calc
      ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((T : ZMod M) - ((T : ZMod M) - (u : ZMod M) * x))
        = (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (u : ZMod M)) * x := by ring
      _ = x := by rw [Units.inv_mul, one_mul]
  right_inv y := by
    calc
      (T : ZMod M) - (u : ZMod M) * (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((T : ZMod M) - y))
        = (T : ZMod M) - ((u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)) * ((T : ZMod M) - y) := by
            ring
      _ = y := by rw [Units.mul_inv]; ring

private lemma local_prime_power_correlation_eq {T p q : ℕ}
    (hp : p.Prime) (hTp : Nat.Coprime T p) (hqp : Nat.Coprime q p)
    {K α γ : ℕ} (hK1 : 1 ≤ K) (_hαK : α ≤ K) (hγK : γ ≤ K) :
    let P := p ^ K
    (1 / (P : ℝ)) *
      (∑ x : ZMod P,
        (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
          ramanujanZ (p ^ α) ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
          ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
      localUnshiftedEdge α * localMaskedEdge p γ := by
  dsimp only
  let P := p ^ K
  have hP0 : 0 < P := pow_pos hp.pos K
  haveI : NeZero P := ⟨hP0.ne'⟩
  have hp_not_dvd_T : ¬ p ∣ T := hp.coprime_iff_not_dvd.mp hTp.symm
  have hunshift : ∀ x : ZMod P,
      ramanujanZ (p ^ α) ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) = localUnshiftedEdge α := by
    intro x
    apply ramanujanZ_prime_pow_of_not_dvd hp α
    intro hdvd
    have hdT : (p : ℤ) ∣ (T : ℤ) := by
      have h1 := dvd_add hdvd (dvd_mul_right (p : ℤ) (x.val : ℤ))
      rwa [sub_add_cancel] at h1
    exact hp_not_dvd_T (Int.natCast_dvd_natCast.mp hdT)
  have hpP : p ∣ P := by
    simpa only [pow_one] using pow_dvd_pow p hK1
  have hp_mem : p ∈ P.divisors := Nat.mem_divisors.mpr ⟨hpP, hP0.ne'⟩
  have hcard_dvd : (Finset.univ.filter (fun x : ZMod P => p ∣ x.val)).card = P / p := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (_root_.RHTower.Sieve.ramanujanMultiplesFinEquiv hP0 hp_mem)).symm.trans
      (Fintype.card_fin (P / p))
  have hPR_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP0.ne'
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
  have hP_div_p : ((P / p : ℕ) : ℝ) / (P : ℝ) = 1 / (p : ℝ) := by
    have hmul : (P : ℝ) = (p : ℝ) * ((P / p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hpP).symm
    rw [hmul]
    field_simp [hpR_ne]
  have hpull :
      (1 / (P : ℝ)) *
        (∑ x : ZMod P,
          (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ α) ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
            ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
      localUnshiftedEdge α *
        ((1 / (P : ℝ)) *
          ∑ x : ZMod P,
            (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
              ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) := by
    simp_rw [hunshift]
    rw [← Finset.mul_sum]
    calc
      (1 / (P : ℝ)) *
          (∑ x : ZMod P,
            (if ¬ p ∣ x.val then (1 : ℝ) else 0) * localUnshiftedEdge α *
              ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)))
        = (1 / (P : ℝ)) *
          (localUnshiftedEdge α *
            ∑ x : ZMod P,
              (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
                ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
          rw [← Finset.mul_sum]
          ring
  rw [hpull]
  congr 1
  rcases γ with _ | g
  · have h1 : ∀ x : ZMod P,
        ramanujanZ (p ^ 0) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) = 1 := fun x => by
      simp [ramanujanZ, ramanujanLagCoefficient_one_left]
    simp_rw [h1, mul_one]
    have hsplit :
        (∑ x : ZMod P, if ¬ p ∣ x.val then (1 : ℝ) else 0) +
          (∑ x : ZMod P, if p ∣ x.val then (1 : ℝ) else 0) = (P : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have hall : ∀ x : ZMod P,
          (if ¬ p ∣ x.val then (1 : ℝ) else 0) + (if p ∣ x.val then (1 : ℝ) else 0) = 1 := by
        intro x; by_cases hx : p ∣ x.val <;> simp [hx]
      simp_rw [hall]
      simp
    have hdvd_sum : (∑ x : ZMod P, if p ∣ x.val then (1 : ℝ) else 0) = ((P / p : ℕ) : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_dvd]
    have hnot_sum :
        (∑ x : ZMod P, if ¬ p ∣ x.val then (1 : ℝ) else 0) = (P : ℝ) - ((P / p : ℕ) : ℝ) := by
      linarith only [hsplit, hdvd_sum]
    rw [hnot_sum, localMaskedEdge]
    calc
      (1 / (P : ℝ)) * ((P : ℝ) - ((P / p : ℕ) : ℝ))
        = (P : ℝ) / (P : ℝ) - ((P / p : ℕ) : ℝ) / (P : ℝ) := by ring
      _ = 1 - 1 / (p : ℝ) := by rw [div_self hPR_ne, hP_div_p]
  · have hpgP : p ^ (g + 1) ∣ P := pow_dvd_pow p hγK
    have hpg0 : 0 < p ^ (g + 1) := pow_pos hp.pos (g + 1)
    have hqP : Nat.Coprime q P := hqp.pow_right K
    let uq : (ZMod P)ˣ := ZMod.unitOfCoprime q hqP
    let e_aff : ZMod P ≃ ZMod P := affine_zmod_equiv T uq
    have hfull_zero :
        (∑ x : ZMod P, ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) = 0 := by
      have hterm : ∀ x : ZMod P,
          ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) =
            ramanujanLagCoefficient (p ^ (g + 1)) (e_aff x).val := by
        intro x
        have hmodP : (((T : ℤ) - (q : ℤ) * (x.val : ℤ)) : ZMod P) = ((e_aff x).val : ZMod P) := by
          rw [ZMod.natCast_zmod_val]
          dsimp only [e_aff, affine_zmod_equiv, uq]
          simp [ZMod.natCast_zmod_val]
        have hmod_pg :
            (((T : ℤ) - (q : ℤ) * (x.val : ℤ)) : ZMod (p ^ (g + 1))) =
              ((((e_aff x).val : ℕ) : ℤ) : ZMod (p ^ (g + 1))) := by
          simpa only [map_intCast, map_natCast, Int.cast_natCast] using
            congrArg (ZMod.castHom hpgP (ZMod (p ^ (g + 1)))) hmodP
        simpa only [ramanujanZ, Int.natAbs_natCast] using
          ramanujanZ_eq_of_intCast_eq hpg0 hmod_pg
      simp_rw [hterm]
      rw [e_aff.sum_comp (fun y : ZMod P => ramanujanLagCoefficient (p ^ (g + 1)) y.val),
        sum_zmod_real_eq_sum_range]
      have hval : ∀ n ∈ Finset.range P,
          ramanujanLagCoefficient (p ^ (g + 1)) (n : ZMod P).val =
            ramanujanLagCoefficient (p ^ (g + 1)) n * ramanujanLagCoefficient 1 n := by
        intro n hn
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn),
          ramanujanLagCoefficient_one_left, mul_one]
      rw [Finset.sum_congr rfl hval,
        GaloisForLFunctions.SuccessorShellArithmetic.sum_range_ramanujanLagCoefficient_mul
          hpg0 zero_lt_one hpgP (one_dvd P),
        if_neg (Nat.one_lt_pow (Nat.succ_ne_zero g) hp.one_lt).ne']
    have hsplit :
        (∑ x : ZMod P,
          (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) +
        (∑ x : ZMod P,
          (if p ∣ x.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) = 0 := by
      rw [← Finset.sum_add_distrib]
      have hall : ∀ x : ZMod P,
          (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
              ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) +
            (if p ∣ x.val then (1 : ℝ) else 0) *
              ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) =
            ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) := by
        intro x; by_cases hx : p ∣ x.val <;> simp [hx]
      simp_rw [hall]
      exact hfull_zero
    have hdvd_eval :
        (∑ x : ZMod P,
          (if p ∣ x.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
          ((P / p : ℕ) : ℝ) * localUnshiftedEdge (g + 1) := by
      have hconst : ∀ x : ZMod P,
          (if p ∣ x.val then (1 : ℝ) else 0) *
              ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ)) =
            if p ∣ x.val then localUnshiftedEdge (g + 1) else 0 := by
        intro x
        by_cases hx : p ∣ x.val
        · rw [if_pos hx, if_pos hx, one_mul]
          apply ramanujanZ_prime_pow_of_not_dvd hp (g + 1)
          intro hdvd
          have hpx : (p : ℤ) ∣ (q : ℤ) * (x.val : ℤ) :=
            dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx) (q : ℤ)
          have hdT : (p : ℤ) ∣ (T : ℤ) := by
            have h1 := dvd_add hdvd hpx
            rwa [sub_add_cancel] at h1
          exact hp_not_dvd_T (Int.natCast_dvd_natCast.mp hdT)
        · simp [hx]
      simp_rw [hconst]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_dvd]
    have hnot_eval :
        (∑ x : ZMod P,
          (if ¬ p ∣ x.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ (g + 1)) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
          -(((P / p : ℕ) : ℝ) * localUnshiftedEdge (g + 1)) := by
      linarith only [hsplit, hdvd_eval]
    rw [hnot_eval]
    calc
      (1 / (P : ℝ)) * -(((P / p : ℕ) : ℝ) * localUnshiftedEdge (g + 1))
        = -((((P / p : ℕ) : ℝ) / (P : ℝ)) * localUnshiftedEdge (g + 1)) := by ring
      _ = -((1 / (p : ℝ)) * localUnshiftedEdge (g + 1)) := by rw [hP_div_p]
      _ = localMaskedEdge p (g + 1) := by
          cases g <;> simp [localUnshiftedEdge, localMaskedEdge]

private lemma coprime_part_correlation_eq {T p q d' e' : ℕ}
    (hd'0 : 0 < d') (he'0 : 0 < e')
    (hd'pq : Nat.Coprime d' (p * q)) (he'pq : Nat.Coprime e' (p * q)) :
    let L' := Nat.lcm d' e'
    (1 / (L' : ℝ)) *
      (∑ x : ZMod L',
        ramanujanZ d' ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
          ramanujanZ e' ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
      if d' = e' then
        ramanujanLagCoefficient d' ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
      else 0 := by
  dsimp only
  let L' := Nat.lcm d' e'
  have hL'0 : 0 < L' := Nat.lcm_pos hd'0 he'0
  haveI : NeZero L' := ⟨hL'0.ne'⟩
  have hd'L : d' ∣ L' := Nat.dvd_lcm_left d' e'
  have he'L : e' ∣ L' := Nat.dvd_lcm_right d' e'
  have hd'p : Nat.Coprime d' p := (Nat.coprime_mul_iff_right.mp hd'pq).1
  have hd'q : Nat.Coprime d' q := (Nat.coprime_mul_iff_right.mp hd'pq).2
  have he'p : Nat.Coprime e' p := (Nat.coprime_mul_iff_right.mp he'pq).1
  have he'q : Nat.Coprime e' q := (Nat.coprime_mul_iff_right.mp he'pq).2
  have hpL : Nat.Coprime p L' :=
    ((hd'p.mul_left he'p).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).symm
  have hqL : Nat.Coprime q L' :=
    ((hd'q.mul_left he'q).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).symm
  let up : (ZMod L')ˣ := ZMod.unitOfCoprime p hpL
  let a : ℕ := ((up⁻¹ : (ZMod L')ˣ) : ZMod L').val
  have haL : Nat.Coprime a L' := ZMod.val_coe_unit_coprime up⁻¹
  let e_aff : ZMod L' ≃ ZMod L' := affine_zmod_equiv T up
  let k : ℕ := q * a
  let h : ℕ := ((T : ZMod L') - ((q * a * T : ℕ) : ZMod L')).val
  have he'k : Nat.Coprime e' k :=
    he'q.mul_right (haL.symm.coprime_dvd_left he'L)
  have hreindex :
      (∑ x : ZMod L',
        ramanujanZ d' ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
          ramanujanZ e' ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
      ∑ n ∈ Finset.range L',
        ramanujanLagCoefficient d' n * ramanujanLagCoefficient e' (k * n + h) := by
    rw [← e_aff.symm.sum_comp]
    have hterm : ∀ y : ZMod L',
        ramanujanZ d' ((T : ℤ) - (p : ℤ) * ((e_aff.symm y).val : ℤ)) *
            ramanujanZ e' ((T : ℤ) - (q : ℤ) * ((e_aff.symm y).val : ℤ)) =
          ramanujanLagCoefficient d' y.val *
            ramanujanLagCoefficient e' (k * y.val + h) := by
      intro y
      have hy_eq : e_aff (e_aff.symm y) = y := e_aff.apply_symm_apply y
      have hmod1_L :
          (((T : ℤ) - (p : ℤ) * ((e_aff.symm y).val : ℤ)) : ZMod L') = (y.val : ZMod L') := by
        rw [ZMod.natCast_zmod_val, ← hy_eq]
        dsimp only [e_aff, affine_zmod_equiv, up]
        simp [ZMod.natCast_zmod_val]
      have hmod1 :
          (((T : ℤ) - (p : ℤ) * ((e_aff.symm y).val : ℤ)) : ZMod d') =
            (((y.val : ℕ) : ℤ) : ZMod d') := by
        simpa only [map_intCast, map_natCast, Int.cast_natCast] using
          congrArg (ZMod.castHom hd'L (ZMod d')) hmod1_L
      have h1 : ramanujanZ d' ((T : ℤ) - (p : ℤ) * ((e_aff.symm y).val : ℤ)) =
          ramanujanLagCoefficient d' y.val := by
        simpa only [ramanujanZ, Int.natAbs_natCast] using ramanujanZ_eq_of_intCast_eq hd'0 hmod1
      have hmod2_L :
          (((T : ℤ) - (q : ℤ) * ((e_aff.symm y).val : ℤ)) : ZMod L') =
            ((k * y.val + h : ℕ) : ZMod L') := by
        have hsym : ((e_aff.symm y).val : ZMod L') = (a : ZMod L') * ((T : ZMod L') - y) := by
          rw [ZMod.natCast_zmod_val]
          dsimp only [e_aff, affine_zmod_equiv, Equiv.coe_fn_symm_mk, a]
          rw [ZMod.natCast_zmod_val]
        have hh_cast : (h : ZMod L') = (T : ZMod L') - ((q * a * T : ℕ) : ZMod L') :=
          ZMod.natCast_zmod_val _
        push_cast
        rw [hsym, hh_cast, ZMod.natCast_zmod_val y]
        dsimp only [k]
        push_cast
        ring
      have hmod2 :
          (((T : ℤ) - (q : ℤ) * ((e_aff.symm y).val : ℤ)) : ZMod e') =
            (((k * y.val + h : ℕ) : ℤ) : ZMod e') := by
        simpa only [map_intCast, map_natCast, Int.cast_natCast] using
          congrArg (ZMod.castHom he'L (ZMod e')) hmod2_L
      have h2 : ramanujanZ e' ((T : ℤ) - (q : ℤ) * ((e_aff.symm y).val : ℤ)) =
          ramanujanLagCoefficient e' (k * y.val + h) := by
        simpa only [ramanujanZ, Int.natAbs_natCast] using ramanujanZ_eq_of_intCast_eq he'0 hmod2
      rw [h1, h2]
    simp_rw [hterm]
    rw [sum_zmod_real_eq_sum_range]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)]
  rw [hreindex,
    GaloisForLFunctions.SuccessorShellArithmetic.sum_range_ramanujanLagCoefficient_mul_affine_of_coprime
      hd'0 he'0 hd'L he'L he'k h]
  by_cases hde : d' = e'
  · subst e'
    rw [if_pos rfl, if_pos rfl]
    have hLR : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL'0.ne'
    have hmul_cancel : (1 / (L' : ℝ)) * ((L' : ℝ) * ramanujanLagCoefficient d' h) =
        ramanujanLagCoefficient d' h := by
      field_simp [hLR]
    rw [hmul_cancel]
    have hpa_one : (p : ZMod L') * (a : ZMod L') = 1 := by
      dsimp only [a, up]
      rw [ZMod.natCast_zmod_val]
      have hu := Units.mul_inv up
      simpa only [ZMod.coe_unitOfCoprime] using hu
    have hph_L : ((p * h : ℕ) : ZMod L') =
        (-((T : ℤ) * ((q : ℤ) - (p : ℤ))) : ZMod L') := by
      have hh_cast : (h : ZMod L') = (T : ZMod L') - ((q * a * T : ℕ) : ZMod L') :=
        ZMod.natCast_zmod_val _
      push_cast
      rw [hh_cast]
      push_cast
      calc
        (p : ZMod L') * ((T : ZMod L') - (q : ZMod L') * (a : ZMod L') * (T : ZMod L'))
          = (p : ZMod L') * (T : ZMod L') -
              ((p : ZMod L') * (a : ZMod L')) * ((q : ZMod L') * (T : ZMod L')) := by ring
        _ = (p : ZMod L') * (T : ZMod L') - 1 * ((q : ZMod L') * (T : ZMod L')) := by
              rw [hpa_one]
        _ = -((T : ZMod L') * ((q : ZMod L') - (p : ZMod L'))) := by ring
    have hph_d : (((p * h : ℕ) : ℤ) : ZMod d') =
        (-((T : ℤ) * ((q : ℤ) - (p : ℤ))) : ZMod d') := by
      simpa only [map_intCast, map_natCast, Int.cast_natCast] using
        congrArg (ZMod.castHom hd'L (ZMod d')) hph_L
    have hlag_ph : ramanujanLagCoefficient d' (p * h) =
        ramanujanLagCoefficient d' ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs := by
      have hz := ramanujanZ_eq_of_intCast_eq hd'0 hph_d
      rw [ramanujanZ_neg] at hz
      simpa only [ramanujanZ, Int.natAbs_natCast] using hz
    have hcop_mul : ramanujanLagCoefficient d' (p * h) = ramanujanLagCoefficient d' h := by
      apply Complex.ofReal_injective
      rw [← d4BMRamanujanNaturalCoefficient_eq_lag,
        ← d4BMRamanujanNaturalCoefficient_eq_lag]
      exact ramanujanNaturalCoefficient_mul_of_coprime hd'p.symm h
    rw [← hcop_mul, hlag_ph]
  · rw [if_neg hde, if_neg hde, mul_zero]

/-! ## §3. CRT 3-Way Period Splitting and Exact Local `2 × 2` Factorization -/

private lemma chineseRemainder_symm_val_cast_fst {m n d : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (hd : d ∣ m) (x₁ : ZMod m) (x₂ : ZMod n) :
    ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℕ) : ZMod d) = (x₁.val : ZMod d) := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let y := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hy : (y.val : ZMod m) = (x₁.val : ZMod m) := by
    rw [ZMod.natCast_val, ZMod.natCast_zmod_val]
    have h1 := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂))
    simpa only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk,
      ZMod.castHom_apply, Prod.fst_zmod_cast] using h1
  simpa only [map_natCast] using congrArg (ZMod.castHom hd (ZMod d)) hy

private lemma chineseRemainder_symm_val_cast_snd {m n d : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (hd : d ∣ n) (x₁ : ZMod m) (x₂ : ZMod n) :
    ((((ZMod.chineseRemainder hcop).symm (x₁, x₂)).val : ℕ) : ZMod d) = (x₂.val : ZMod d) := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let y := (ZMod.chineseRemainder hcop).symm (x₁, x₂)
  have hy : (y.val : ZMod n) = (x₂.val : ZMod n) := by
    rw [ZMod.natCast_val, ZMod.natCast_zmod_val]
    have h1 := congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (x₁, x₂))
    simpa only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk,
      ZMod.castHom_apply, Prod.snd_zmod_cast] using h1
  simpa only [map_natCast] using congrArg (ZMod.castHom hd (ZMod d)) hy

private lemma coherentPeriod_eq_mul_three {d e : ℕ+} {p q d' e' α β γ δ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : (d : ℕ) = d' * p ^ α * q ^ β) (he : (e : ℕ) = e' * p ^ γ * q ^ δ)
    (hd'pq : Nat.Coprime d' (p * q)) (he'pq : Nat.Coprime e' (p * q)) :
    coherentPeriod d e p q =
      Nat.lcm d' e' * (p ^ max (max α γ) 1 * q ^ max (max β δ) 1) := by
  let L' := Nat.lcm d' e'
  let P := p ^ max (max α γ) 1
  let Q₀ := q ^ max (max β δ) 1
  have hd'p : Nat.Coprime d' p := (Nat.coprime_mul_iff_right.mp hd'pq).1
  have hd'q : Nat.Coprime d' q := (Nat.coprime_mul_iff_right.mp hd'pq).2
  have he'p : Nat.Coprime e' p := (Nat.coprime_mul_iff_right.mp he'pq).1
  have he'q : Nat.Coprime e' q := (Nat.coprime_mul_iff_right.mp he'pq).2
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hL'P : Nat.Coprime L' P :=
    ((hd'p.mul_left he'p).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).pow_right _
  have hL'Q : Nat.Coprime L' Q₀ :=
    ((hd'q.mul_left he'q).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).pow_right _
  have hPQ : Nat.Coprime P Q₀ := (hp_cop_q.pow_left _).pow_right _
  unfold coherentPeriod
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd
    · apply Nat.lcm_dvd
      · rw [hd, mul_assoc]
        exact mul_dvd_mul (Nat.dvd_lcm_left d' e')
          (mul_dvd_mul (pow_dvd_pow p (le_trans (le_max_left α γ) (le_max_left _ 1)))
            (pow_dvd_pow q (le_trans (le_max_left β δ) (le_max_left _ 1))))
      · rw [he, mul_assoc]
        exact mul_dvd_mul (Nat.dvd_lcm_right d' e')
          (mul_dvd_mul (pow_dvd_pow p (le_trans (le_max_right α γ) (le_max_left _ 1)))
            (pow_dvd_pow q (le_trans (le_max_right β δ) (le_max_left _ 1))))
    · have hpP : p ∣ P := by simpa only [pow_one] using pow_dvd_pow p (le_max_right (max α γ) 1)
      have hqQ : q ∣ Q₀ := by simpa only [pow_one] using pow_dvd_pow q (le_max_right (max β δ) 1)
      exact dvd_mul_of_dvd_right (mul_dvd_mul hpP hqQ) L'
  · have hdL : (d : ℕ) ∣ Nat.lcm (Nat.lcm (d : ℕ) (e : ℕ)) (p * q) :=
      dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
    have heL : (e : ℕ) ∣ Nat.lcm (Nat.lcm (d : ℕ) (e : ℕ)) (p * q) :=
      dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
    have hpqL : p * q ∣ Nat.lcm (Nat.lcm (d : ℕ) (e : ℕ)) (p * q) :=
      Nat.dvd_lcm_right _ _
    refine (hL'P.mul_right hL'Q).mul_dvd_of_dvd_of_dvd ?_ (hPQ.mul_dvd_of_dvd_of_dvd ?_ ?_)
    · apply Nat.lcm_dvd
      · exact dvd_trans ⟨p ^ α * q ^ β, by rw [hd, mul_assoc]⟩ hdL
      · exact dvd_trans ⟨p ^ γ * q ^ δ, by rw [he, mul_assoc]⟩ heL
    · dsimp only [P]
      rcases max_choice (max α γ) 1 with h1 | h1
      · rw [h1]
        rcases max_choice α γ with h2 | h2
        · rw [h2]
          exact dvd_trans ⟨d' * q ^ β, by rw [hd]; ring⟩ hdL
        · rw [h2]
          exact dvd_trans ⟨e' * q ^ δ, by rw [he]; ring⟩ heL
      · rw [h1, pow_one]
        exact dvd_trans (dvd_mul_right p q) hpqL
    · dsimp only [Q₀]
      rcases max_choice (max β δ) 1 with h1 | h1
      · rw [h1]
        rcases max_choice β δ with h2 | h2
        · rw [h2]
          exact dvd_trans ⟨d' * p ^ α, by rw [hd]; ring⟩ hdL
        · rw [h2]
          exact dvd_trans ⟨e' * p ^ γ, by rw [he]; ring⟩ heL
      · rw [h1, pow_one]
        exact dvd_trans (dvd_mul_left q p) hpqL

/-- **Exact Conductor Support and Local `2 × 2` Factorization**
(`coherentRamanujanKernel_eq_local_product`): for distinct primes `p ≠ q` coprime to `T`,
writing `d = d' p^α q^β` and `e = e' p^γ q^δ` with `gcd(d', p q) = gcd(e', p q) = 1` factors
`K_{T, p, q}(d, e)` into `c_{d'}(|D|) u(α) t_p(γ) t_q(β) u(δ)` on the diagonal `d' = e'` and `0`
off the diagonal `d' ≠ e'`, where `D = T (q - p)`. -/
theorem coherentRamanujanKernel_eq_local_product {T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q)
    {d e : ℕ+} {d' e' α β γ δ : ℕ}
    (hd : (d : ℕ) = d' * p ^ α * q ^ β) (he : (e : ℕ) = e' * p ^ γ * q ^ δ)
    (hd'pq : Nat.Coprime d' (p * q)) (he'pq : Nat.Coprime e' (p * q)) :
    coherentRamanujanKernel T p q d e =
      if d' = e' then
        _root_.RHTower.d4BMRamanujanNaturalCoefficient
            ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs d' *
          ((localUnshiftedEdge α : ℝ) : ℂ) *
          ((localMaskedEdge p γ : ℝ) : ℂ) *
          ((localMaskedEdge q β : ℝ) : ℂ) *
          ((localUnshiftedEdge δ : ℝ) : ℂ)
      else 0 := by
  have hd'0 : 0 < d' := by
    by_contra h0
    have hz : d' = 0 := Nat.eq_zero_of_not_pos h0
    have : (d : ℕ) = 0 := by rw [hd, hz]; simp
    exact d.pos.ne' this
  have he'0 : 0 < e' := by
    by_contra h0
    have hz : e' = 0 := Nat.eq_zero_of_not_pos h0
    have : (e : ℕ) = 0 := by rw [he, hz]; simp
    exact e.pos.ne' this
  let L' := Nat.lcm d' e'
  let K_p := max (max α γ) 1
  let K_q := max (max β δ) 1
  let P := p ^ K_p
  let Q₀ := q ^ K_q
  have hL'0 : 0 < L' := Nat.lcm_pos hd'0 he'0
  have hP0 : 0 < P := pow_pos hp.pos K_p
  have hQ0 : 0 < Q₀ := pow_pos hq.pos K_q
  haveI : NeZero L' := ⟨hL'0.ne'⟩
  haveI : NeZero P := ⟨hP0.ne'⟩
  haveI : NeZero Q₀ := ⟨hQ0.ne'⟩
  have hd'p : Nat.Coprime d' p := (Nat.coprime_mul_iff_right.mp hd'pq).1
  have hd'q : Nat.Coprime d' q := (Nat.coprime_mul_iff_right.mp hd'pq).2
  have he'p : Nat.Coprime e' p := (Nat.coprime_mul_iff_right.mp he'pq).1
  have he'q : Nat.Coprime e' q := (Nat.coprime_mul_iff_right.mp he'pq).2
  have hp_cop_q : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hL'P : Nat.Coprime L' P :=
    ((hd'p.mul_left he'p).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).pow_right K_p
  have hL'Q : Nat.Coprime L' Q₀ :=
    ((hd'q.mul_left he'q).coprime_dvd_left (Nat.lcm_dvd_mul d' e')).pow_right K_q
  have hPQ : Nat.Coprime P Q₀ := (hp_cop_q.pow_left K_p).pow_right K_q
  have hL'_PQ : Nat.Coprime L' (P * Q₀) := hL'P.mul_right hL'Q
  haveI : NeZero (P * Q₀) := ⟨(Nat.mul_pos hP0 hQ0).ne'⟩
  haveI : NeZero (L' * (P * Q₀)) := ⟨(Nat.mul_pos hL'0 (Nat.mul_pos hP0 hQ0)).ne'⟩
  have hL_eq : coherentPeriod d e p q = L' * (P * Q₀) :=
    coherentPeriod_eq_mul_three hp hq hpq hd he hd'pq he'pq
  have hreal_kernel :
      coherentRamanujanKernel T p q d e =
        ((((1 / ((L' * (P * Q₀) : ℕ) : ℝ)) *
          ∑ x : ZMod (L' * (P * Q₀)),
            (if Nat.Coprime x.val (p * q) then (1 : ℝ) else 0) *
              ramanujanZ (d : ℕ) ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
              ramanujanZ (e : ℕ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) : ℝ) : ℂ) := by
    unfold coherentRamanujanKernel
    simp_rw [cglRamanujanAdditiveSum_intCast_eq_ramanujanZ d.pos,
      cglRamanujanAdditiveSum_intCast_eq_ramanujanZ e.pos, hL_eq, Finset.sum_filter]
    rw [sum_zmod_real_eq_sum_range (L' * (P * Q₀))]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]
    by_cases hc : Nat.Coprime r (p * q) <;> simp [hc]
  rw [hreal_kernel]
  let crt : ZMod (L' * (P * Q₀)) ≃ ZMod L' × (ZMod P × ZMod Q₀) :=
    (ZMod.chineseRemainder hL'_PQ).toEquiv.trans
      (Equiv.prodCongr (Equiv.refl _) (ZMod.chineseRemainder hPQ).toEquiv)
  have hd_split : ∀ z : ℤ,
      ramanujanZ (d : ℕ) z = ramanujanZ d' z * ramanujanZ (p ^ α) z * ramanujanZ (q ^ β) z := by
    intro z
    rw [hd, ramanujanZ_mul_of_coprime
        ((hd'q.pow_right β).mul_left ((hp_cop_q.pow_left α).pow_right β)),
      ramanujanZ_mul_of_coprime (hd'p.pow_right α)]
  have he_split : ∀ z : ℤ,
      ramanujanZ (e : ℕ) z = ramanujanZ e' z * ramanujanZ (p ^ γ) z * ramanujanZ (q ^ δ) z := by
    intro z
    rw [he, ramanujanZ_mul_of_coprime
        ((he'q.pow_right δ).mul_left ((hp_cop_q.pow_left γ).pow_right δ)),
      ramanujanZ_mul_of_coprime (he'p.pow_right γ)]
  have hpP : p ∣ P := by simpa only [pow_one] using pow_dvd_pow p (le_max_right (max α γ) 1)
  have hqQ : q ∣ Q₀ := by simpa only [pow_one] using pow_dvd_pow q (le_max_right (max β δ) 1)
  have hαK : α ≤ K_p := le_trans (le_max_left α γ) (le_max_left _ 1)
  have hγK : γ ≤ K_p := le_trans (le_max_right α γ) (le_max_left _ 1)
  have hβK : β ≤ K_q := le_trans (le_max_left β δ) (le_max_left _ 1)
  have hδK : δ ≤ K_q := le_trans (le_max_right β δ) (le_max_left _ 1)
  have hcrt_term : ∀ w : ZMod L' × (ZMod P × ZMod Q₀),
      (if Nat.Coprime (crt.symm w).val (p * q) then (1 : ℝ) else 0) *
          ramanujanZ (d : ℕ) ((T : ℤ) - (p : ℤ) * ((crt.symm w).val : ℤ)) *
          ramanujanZ (e : ℕ) ((T : ℤ) - (q : ℤ) * ((crt.symm w).val : ℤ)) =
        (ramanujanZ d' ((T : ℤ) - (p : ℤ) * (w.1.val : ℤ)) *
          ramanujanZ e' ((T : ℤ) - (q : ℤ) * (w.1.val : ℤ))) *
        (((if ¬ p ∣ w.2.1.val then (1 : ℝ) else 0) *
            ramanujanZ (p ^ α) ((T : ℤ) - (p : ℤ) * (w.2.1.val : ℤ)) *
            ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (w.2.1.val : ℤ))) *
          ((if ¬ q ∣ w.2.2.val then (1 : ℝ) else 0) *
            ramanujanZ (q ^ δ) ((T : ℤ) - (q : ℤ) * (w.2.2.val : ℤ)) *
            ramanujanZ (q ^ β) ((T : ℤ) - (p : ℤ) * (w.2.2.val : ℤ)))) := by
    rintro ⟨x₁, x₂, x₃⟩
    let y₂₃ : ZMod (P * Q₀) := (ZMod.chineseRemainder hPQ).symm (x₂, x₃)
    let x : ZMod (L' * (P * Q₀)) := (ZMod.chineseRemainder hL'_PQ).symm (x₁, y₂₃)
    have hcrt_symm : crt.symm (x₁, (x₂, x₃)) = x := rfl
    rw [hcrt_symm, hd_split, he_split]
    have hval_mod_L' : ∀ {m : ℕ}, m ∣ L' → ((x.val : ℕ) : ZMod m) = (x₁.val : ZMod m) :=
      fun hm => chineseRemainder_symm_val_cast_fst hL'_PQ hm x₁ y₂₃
    have hval_mod_P : ∀ {m : ℕ}, m ∣ P → ((x.val : ℕ) : ZMod m) = (x₂.val : ZMod m) := by
      intro hm
      have h1 : ((x.val : ℕ) : ZMod m) = (y₂₃.val : ZMod m) :=
        chineseRemainder_symm_val_cast_snd hL'_PQ (dvd_mul_of_dvd_left hm Q₀) x₁ y₂₃
      exact h1.trans (chineseRemainder_symm_val_cast_fst hPQ hm x₂ x₃)
    have hval_mod_Q : ∀ {m : ℕ}, m ∣ Q₀ → ((x.val : ℕ) : ZMod m) = (x₃.val : ZMod m) := by
      intro hm
      have h1 : ((x.val : ℕ) : ZMod m) = (y₂₃.val : ZMod m) :=
        chineseRemainder_symm_val_cast_snd hL'_PQ (dvd_mul_of_dvd_right hm P) x₁ y₂₃
      exact h1.trans (chineseRemainder_symm_val_cast_snd hPQ hm x₂ x₃)
    have hshift_eq : ∀ {m : ℕ} (hm0 : 0 < m) (c : ℕ) {r₁ r₂ : ℕ},
        ((r₁ : ℕ) : ZMod m) = ((r₂ : ℕ) : ZMod m) →
        ramanujanZ m ((T : ℤ) - (c : ℤ) * (r₁ : ℤ)) =
          ramanujanZ m ((T : ℤ) - (c : ℤ) * (r₂ : ℤ)) := by
      intro m hm0 c r₁ r₂ hmod
      apply ramanujanZ_eq_of_intCast_eq hm0
      push_cast
      rw [hmod]
    have hd'_eq := hshift_eq hd'0 p (hval_mod_L' (Nat.dvd_lcm_left d' e'))
    have he'_eq := hshift_eq he'0 q (hval_mod_L' (Nat.dvd_lcm_right d' e'))
    have hpα_eq := hshift_eq (pow_pos hp.pos α) p (hval_mod_P (pow_dvd_pow p hαK))
    have hpγ_eq := hshift_eq (pow_pos hp.pos γ) q (hval_mod_P (pow_dvd_pow p hγK))
    have hqβ_eq := hshift_eq (pow_pos hq.pos β) p (hval_mod_Q (pow_dvd_pow q hβK))
    have hqδ_eq := hshift_eq (pow_pos hq.pos δ) q (hval_mod_Q (pow_dvd_pow q hδK))
    rw [hd'_eq, he'_eq, hpα_eq, hpγ_eq, hqβ_eq, hqδ_eq]
    have hp_dvd_iff : p ∣ x.val ↔ p ∣ x₂.val := by
      rw [← ZMod.natCast_eq_zero_iff x.val p, ← ZMod.natCast_eq_zero_iff x₂.val p,
        hval_mod_P hpP]
    have hq_dvd_iff : q ∣ x.val ↔ q ∣ x₃.val := by
      rw [← ZMod.natCast_eq_zero_iff x.val q, ← ZMod.natCast_eq_zero_iff x₃.val q,
        hval_mod_Q hqQ]
    have hcop_iff : Nat.Coprime x.val (p * q) ↔ (¬ p ∣ x₂.val) ∧ (¬ q ∣ x₃.val) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, hp.coprime_iff_not_dvd,
        Nat.coprime_comm, hq.coprime_iff_not_dvd, hp_dvd_iff, hq_dvd_iff]
    have hmask :
        (if Nat.Coprime x.val (p * q) then (1 : ℝ) else 0) =
          (if ¬ p ∣ x₂.val then (1 : ℝ) else 0) * (if ¬ q ∣ x₃.val then (1 : ℝ) else 0) := by
      by_cases h2 : ¬ p ∣ x₂.val <;> by_cases h3 : ¬ q ∣ x₃.val
      · rw [if_pos (hcop_iff.mpr ⟨h2, h3⟩), if_pos h2, if_pos h3, mul_one]
      · rw [if_neg (fun hc => h3 (hcop_iff.mp hc).2), if_pos h2, if_neg h3, mul_zero]
      · rw [if_neg (fun hc => h2 (hcop_iff.mp hc).1), if_neg h2, zero_mul]
      · rw [if_neg (fun hc => h2 (hcop_iff.mp hc).1), if_neg h2, zero_mul]
    rw [hmask]
    ring
  have hfactor :
      (1 / ((L' * (P * Q₀) : ℕ) : ℝ)) *
          (∑ x : ZMod (L' * (P * Q₀)),
            (if Nat.Coprime x.val (p * q) then (1 : ℝ) else 0) *
              ramanujanZ (d : ℕ) ((T : ℤ) - (p : ℤ) * (x.val : ℤ)) *
              ramanujanZ (e : ℕ) ((T : ℤ) - (q : ℤ) * (x.val : ℤ))) =
        ((1 / (L' : ℝ)) *
          ∑ x₁ : ZMod L',
            ramanujanZ d' ((T : ℤ) - (p : ℤ) * (x₁.val : ℤ)) *
              ramanujanZ e' ((T : ℤ) - (q : ℤ) * (x₁.val : ℤ))) *
        ((1 / (P : ℝ)) *
          ∑ x₂ : ZMod P,
            (if ¬ p ∣ x₂.val then (1 : ℝ) else 0) *
              ramanujanZ (p ^ α) ((T : ℤ) - (p : ℤ) * (x₂.val : ℤ)) *
              ramanujanZ (p ^ γ) ((T : ℤ) - (q : ℤ) * (x₂.val : ℤ))) *
        ((1 / (Q₀ : ℝ)) *
          ∑ x₃ : ZMod Q₀,
            (if ¬ q ∣ x₃.val then (1 : ℝ) else 0) *
              ramanujanZ (q ^ δ) ((T : ℤ) - (q : ℤ) * (x₃.val : ℤ)) *
              ramanujanZ (q ^ β) ((T : ℤ) - (p : ℤ) * (x₃.val : ℤ))) := by
    rw [← crt.symm.sum_comp]
    simp_rw [hcrt_term]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
      Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    push_cast
    ring
  rw [hfactor,
    coprime_part_correlation_eq hd'0 he'0 hd'pq he'pq,
    local_prime_power_correlation_eq hp hTp hp_cop_q.symm (le_max_right (max α γ) 1) hαK hγK,
    local_prime_power_correlation_eq hq hTq hp_cop_q (le_max_right (max β δ) 1) hδK hβK]
  by_cases hde : d' = e'
  · rw [if_pos hde, if_pos hde, d4BMRamanujanNaturalCoefficient_eq_lag]
    push_cast
    ring
  · rw [if_neg hde, if_neg hde]
    simp

/-- Canonical prime-to-`p q` part `n / (p ^ v_p(n) * q ^ v_q(n))` of a natural number `n`. -/
def coprimePQPart (p q n : ℕ) : ℕ :=
  (n / p ^ n.factorization p) / q ^ n.factorization q

theorem coprimePQPart_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {n : ℕ} (hn : 0 < n) :
    0 < coprimePQPart p q n ∧
      Nat.Coprime (coprimePQPart p q n) (p * q) ∧
      n = coprimePQPart p q n * p ^ n.factorization p * q ^ n.factorization q := by
  let m := n / p ^ n.factorization p
  have hm0 : 0 < m := Nat.ordCompl_pos p hn.ne'
  have hmp : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hrecon_p : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hq_not_pow : ¬ q ∣ p ^ n.factorization p := by
    intro hdiv
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)).symm
  have hm_fac_q : m.factorization q = n.factorization q := by
    have hfac := congrArg (fun f => f q)
      (Nat.factorization_mul (pow_ne_zero (n.factorization p) hp.ne_zero) hm0.ne')
    simp only [Finsupp.coe_add, Pi.add_apply, hrecon_p,
      Nat.factorization_eq_zero_of_not_dvd hq_not_pow, zero_add] at hfac
    exact hfac.symm
  have hk_def : coprimePQPart p q n = m / q ^ m.factorization q := by
    rw [coprimePQPart, hm_fac_q]
  have hk0 : 0 < coprimePQPart p q n := by
    rw [hk_def]
    exact Nat.ordCompl_pos q hm0.ne'
  have hkq : ¬ q ∣ coprimePQPart p q n := by
    rw [hk_def]
    exact Nat.not_dvd_ordCompl hq hm0.ne'
  have hrecon_q : q ^ n.factorization q * coprimePQPart p q n = m := by
    rw [hk_def, ← hm_fac_q]
    exact Nat.ordProj_mul_ordCompl_eq_self m q
  have hkp : ¬ p ∣ coprimePQPart p q n := by
    intro hdiv
    exact hmp (dvd_trans hdiv ⟨q ^ n.factorization q, by rw [← hrecon_q, mul_comm]⟩)
  refine ⟨hk0, ?_, ?_⟩
  · exact Nat.coprime_mul_iff_right.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hkp).symm, (hq.coprime_iff_not_dvd.mpr hkq).symm⟩
  · calc
      n = p ^ n.factorization p * m := hrecon_p.symm
      _ = p ^ n.factorization p * (q ^ n.factorization q * coprimePQPart p q n) := by
            rw [hrecon_q]
      _ = coprimePQPart p q n * p ^ n.factorization p * q ^ n.factorization q := by ring

/-- Canonical `Nat.factorization` specialization of `coherentRamanujanKernel_eq_local_product`. -/
theorem coherentRamanujanKernel_eq_local_product_factorization {T p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) (d e : ℕ+) :
    coherentRamanujanKernel T p q d e =
      if coprimePQPart p q (d : ℕ) = coprimePQPart p q (e : ℕ) then
        _root_.RHTower.d4BMRamanujanNaturalCoefficient
            ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs (coprimePQPart p q (d : ℕ)) *
          ((localUnshiftedEdge ((d : ℕ).factorization p) : ℝ) : ℂ) *
          ((localMaskedEdge p ((e : ℕ).factorization p) : ℝ) : ℂ) *
          ((localMaskedEdge q ((d : ℕ).factorization q) : ℝ) : ℂ) *
          ((localUnshiftedEdge ((e : ℕ).factorization q) : ℝ) : ℂ)
      else 0 := by
  obtain ⟨_, hd_cop, hd_eq⟩ := coprimePQPart_spec hp hq hpq d.pos
  obtain ⟨_, he_cop, he_eq⟩ := coprimePQPart_spec hp hq hpq e.pos
  exact coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq hd_eq he_eq hd_cop he_cop

/-! ## §4. Two-Prime Factorization Equivalence, Absolute Convergence, and Singular Series -/

private def coprimePrimeEquiv {p : ℕ} (hp : p.Prime) :
    {m : ℕ // 0 < m ∧ ¬ p ∣ m} × ℕ ≃ {n : ℕ // 0 < n} where
  toFun x := ⟨x.1.1 * p ^ x.2, Nat.mul_pos x.1.2.1 (pow_pos hp.pos x.2)⟩
  invFun y :=
    (⟨y.1 / p ^ y.1.factorization p,
      Nat.ordCompl_pos p y.2.ne', Nat.not_dvd_ordCompl hp y.2.ne'⟩,
     y.1.factorization p)
  left_inv := by
    rintro ⟨⟨m, hm0, hmp⟩, α⟩
    have hfac : (m * p ^ α).factorization p = α := by
      have h1 := congrArg (fun f => f p)
        (Nat.factorization_mul hm0.ne' (pow_ne_zero α hp.ne_zero))
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hmp, zero_add,
        hp.factorization_pow, Finsupp.single_eq_same] at h1
      exact h1
    ext
    · dsimp only
      rw [hfac, Nat.mul_div_cancel m (pow_pos hp.pos α)]
    · exact hfac
  right_inv := by
    rintro ⟨n, hn0⟩
    ext
    dsimp only
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n p

private def coprimePQEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    {k : ℕ // 0 < k ∧ Nat.Coprime k (p * q)} × (ℕ × ℕ) ≃ ℕ+ where
  toFun x := ⟨x.1.1 * p ^ x.2.1 * q ^ x.2.2,
    Nat.mul_pos (Nat.mul_pos x.1.2.1 (pow_pos hp.pos x.2.1)) (pow_pos hq.pos x.2.2)⟩
  invFun m :=
    (⟨coprimePQPart p q (m : ℕ),
      (coprimePQPart_spec hp hq hpq m.pos).1,
      (coprimePQPart_spec hp hq hpq m.pos).2.1⟩,
     ((m : ℕ).factorization p, (m : ℕ).factorization q))
  left_inv := by
    rintro ⟨⟨k, hk0, hkcop⟩, ⟨α, β⟩⟩
    have hkp : ¬ p ∣ k :=
      hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hkcop).1.symm
    have hkq : ¬ q ∣ k :=
      hq.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hkcop).2.symm
    have hp_not_qpow : ¬ p ∣ q ^ β := by
      intro hdiv
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv))
    have hq_not_ppow : ¬ q ∣ p ^ α := by
      intro hdiv
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)).symm
    have hkpa0 : 0 < k * p ^ α := Nat.mul_pos hk0 (pow_pos hp.pos α)
    have hfac_p : (k * p ^ α * q ^ β).factorization p = α := by
      have h1 := congrArg (fun f => f p)
        (Nat.factorization_mul hkpa0.ne' (pow_ne_zero β hq.ne_zero))
      have h2 := congrArg (fun f => f p)
        (Nat.factorization_mul hk0.ne' (pow_ne_zero α hp.ne_zero))
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_not_qpow,
        Nat.factorization_eq_zero_of_not_dvd hkp,
        hp.factorization_pow, Finsupp.single_eq_same, add_zero, zero_add] at h1 h2
      exact h1.trans h2
    have hfac_q : (k * p ^ α * q ^ β).factorization q = β := by
      have h1 := congrArg (fun f => f q)
        (Nat.factorization_mul hkpa0.ne' (pow_ne_zero β hq.ne_zero))
      have h2 := congrArg (fun f => f q)
        (Nat.factorization_mul hk0.ne' (pow_ne_zero α hp.ne_zero))
      simp only [Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_not_ppow,
        Nat.factorization_eq_zero_of_not_dvd hkq,
        hq.factorization_pow, Finsupp.single_eq_same, add_zero, zero_add] at h1 h2
      exact h1.trans h2
    have hpart : coprimePQPart p q (k * p ^ α * q ^ β) = k := by
      unfold coprimePQPart
      rw [hfac_p, hfac_q,
        show k * p ^ α * q ^ β = (k * q ^ β) * p ^ α by ring,
        Nat.mul_div_cancel (k * q ^ β) (pow_pos hp.pos α),
        Nat.mul_div_cancel k (pow_pos hq.pos β)]
    ext
    · exact hpart
    · exact hfac_p
    · exact hfac_q
  right_inv := by
    intro m
    ext
    exact (coprimePQPart_spec hp hq hpq m.pos).2.2.symm

private lemma abs_moebiusReal_le_one (n : ℕ) : |moebiusReal n| ≤ 1 := by
  rcases ArithmeticFunction.moebius_trichotomy n with h | h | h <;>
    simp [moebiusReal, h]

private lemma abs_ramanujanLagCoefficient_le_divisor_sum {D : ℕ} (hD : 0 < D) (k : ℕ) :
    |ramanujanLagCoefficient k D| ≤
      ∑ m ∈ D.divisors, if m ∣ k then (m : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [ramanujanLagCoefficient, Nat.divisors_zero, sum_empty, abs_zero]
    exact Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
  rw [ramanujanLagCoefficient_eq_gcd_divisor_sum]
  have hset : (Nat.gcd k D).divisors = D.divisors.filter (fun m => m ∣ k) := by
    ext m
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hD.ne', hk0.ne', and_comm]
  calc
    |∑ m ∈ (Nat.gcd k D).divisors, (m : ℝ) * moebiusReal (k / m)|
      ≤ ∑ m ∈ (Nat.gcd k D).divisors, |(m : ℝ) * moebiusReal (k / m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ (Nat.gcd k D).divisors, (m : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg m) (abs_moebiusReal_le_one _)
    _ = ∑ m ∈ D.divisors, if m ∣ k then (m : ℝ) else 0 := by
        rw [hset, Finset.sum_filter]

private lemma summable_abs_ramanujanLagCoefficient_div_sq {D : ℕ} (hD : 0 < D) :
    Summable (fun k : ℕ => |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2) := by
  have hinv_sq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine h.congr fun k => ?_
    rw [Real.rpow_two]
  have hbound_sum : Summable (fun k : ℕ => ((D * D : ℕ) : ℝ) * ((k : ℝ) ^ 2)⁻¹) :=
    hinv_sq.mul_left _
  refine hbound_sum.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | _hk0
  · simp
  calc
    |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2
      ≤ (∑ m ∈ D.divisors, if m ∣ k then (m : ℝ) else 0) / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (abs_ramanujanLagCoefficient_le_divisor_sum hD k)
          (sq_nonneg _)
    _ ≤ (∑ _m ∈ D.divisors, (D : ℝ)) / (k : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_) (sq_nonneg _)
        split_ifs
        · exact_mod_cast Nat.le_of_dvd hD (Nat.dvd_of_mem_divisors hm)
        · positivity
    _ ≤ ((D * D : ℕ) : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg _))
        push_cast
        have hcard : (D.divisors.card : ℝ) ≤ D := by
          exact_mod_cast Nat.card_divisors_le_self D
        exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg D)

private lemma tsum_localUnshiftedEdge_div_pow (x : ℝ) :
    (∑' α : ℕ, localUnshiftedEdge α / x ^ α) = 1 - 1 / x := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [localUnshiftedEdge, sub_eq_add_neg, neg_div]
  · intro α hα
    rcases α with _ | _ | n
    · exact absurd (by simp) hα
    · exact absurd (by simp) hα
    · simp [localUnshiftedEdge]

private lemma tsum_abs_localUnshiftedEdge_div_pow {x : ℝ} (hx : 0 < x) :
    Summable (fun α : ℕ => |localUnshiftedEdge α| / x ^ α) ∧
      (∑' α : ℕ, |localUnshiftedEdge α| / x ^ α) = 1 + 1 / x := by
  have hfin : ∀ α ∉ ({0, 1} : Finset ℕ), |localUnshiftedEdge α| / x ^ α = 0 := by
    intro α hα
    rcases α with _ | _ | n
    · exact absurd (by simp) hα
    · exact absurd (by simp) hα
    · simp [localUnshiftedEdge]
  refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
  rw [tsum_eq_sum hfin]
  simp [localUnshiftedEdge]

private lemma tsum_localMaskedEdge_div_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∑' γ : ℕ, localMaskedEdge ℓ γ / (ℓ : ℝ) ^ γ) =
      ((ℓ : ℝ) ^ 2 - (ℓ : ℝ) + 1) / (ℓ : ℝ) ^ 2 := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hℓ)
    exact this.ne'
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp only [Finset.sum_pair zero_ne_one, localMaskedEdge, pow_zero, pow_one, div_one]
    field_simp [hℓ0]
    ring
  · intro γ hγ
    rcases γ with _ | _ | n
    · exact absurd (by simp) hγ
    · exact absurd (by simp) hγ
    · simp [localMaskedEdge]

private lemma tsum_abs_localMaskedEdge_div_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Summable (fun γ : ℕ => |localMaskedEdge ℓ γ| / (ℓ : ℝ) ^ γ) ∧
      (∑' γ : ℕ, |localMaskedEdge ℓ γ| / (ℓ : ℝ) ^ γ) =
        1 - 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2 := by
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ_pos : (0 : ℝ) < ℓ := lt_of_lt_of_le zero_lt_two hℓR
  have h1_nonneg : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
    have : 1 / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [hℓR]) hℓ_pos.le
    linarith only [this]
  have hfin : ∀ γ ∉ ({0, 1} : Finset ℕ), |localMaskedEdge ℓ γ| / (ℓ : ℝ) ^ γ = 0 := by
    intro γ hγ
    rcases γ with _ | _ | n
    · exact absurd (by simp) hγ
    · exact absurd (by simp) hγ
    · simp [localMaskedEdge]
  refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
  rw [tsum_eq_sum hfin]
  simp only [Finset.sum_pair zero_ne_one, localMaskedEdge, pow_zero, pow_one, div_one,
    abs_of_nonneg h1_nonneg, abs_of_pos (one_div_pos.mpr hℓ_pos)]
  field_simp [hℓ_pos.ne']
  ring

private lemma tsum_ramanujanLag_strip_prime {D p : ℕ} {P : ℕ → Prop}
    (hD : 0 < D) (hp : p.Prime) (hDp : ¬ p ∣ D)
    (hP_inv : ∀ m α : ℕ, 0 < m → ¬ p ∣ m → (P (m * p ^ α) ↔ P m)) :
    (∑' n : {n : ℕ // 0 < n ∧ P n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) =
      (1 - 1 / (p : ℝ) ^ 2) *
        ∑' m : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m},
          ramanujanLagCoefficient m.1 D / (m.1 : ℝ) ^ 2 := by
  let e : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m} × ℕ ≃ {n : ℕ // 0 < n ∧ P n} :=
    { toFun := fun x =>
        ⟨x.1.1 * p ^ x.2, Nat.mul_pos x.1.2.1 (pow_pos hp.pos x.2),
          (hP_inv x.1.1 x.2 x.1.2.1 x.1.2.2.1).mpr x.1.2.2.2⟩
      invFun := fun y =>
        let z := (coprimePrimeEquiv hp).symm ⟨y.1, y.2.1⟩
        have hy_eq : z.1.1 * p ^ z.2 = y.1 :=
          congrArg Subtype.val ((coprimePrimeEquiv hp).apply_symm_apply ⟨y.1, y.2.1⟩)
        (⟨z.1.1, z.1.2.1, z.1.2.2,
          (hP_inv z.1.1 z.2 z.1.2.1 z.1.2.2).mp (hy_eq.symm ▸ y.2.2)⟩,
         z.2)
      left_inv := by
        rintro ⟨⟨m, hm0, hmp, hPm⟩, α⟩
        have h := (coprimePrimeEquiv hp).symm_apply_apply (⟨m, hm0, hmp⟩, α)
        ext
        · exact congrArg (fun u => u.1.1) h
        · exact congrArg Prod.snd h
      right_inv := by
        rintro ⟨n, hn0, hPn⟩
        ext
        exact congrArg Subtype.val ((coprimePrimeEquiv hp).apply_symm_apply ⟨n, hn0⟩) }
  rw [← e.tsum_eq]
  have hsum_m : Summable (fun m : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m} =>
      |ramanujanLagCoefficient m.1 D| / (m.1 : ℝ) ^ 2) :=
    (summable_abs_ramanujanLagCoefficient_div_sq hD).comp_injective
      (fun a b h => Subtype.ext h)
  obtain ⟨hsum_α, _⟩ := tsum_abs_localUnshiftedEdge_div_pow
    (sq_pos_of_pos (Nat.cast_pos.mpr hp.pos))
  have hprod_abs : Summable (fun x : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m} × ℕ =>
      (|ramanujanLagCoefficient x.1.1 D| / (x.1.1 : ℝ) ^ 2) *
        (|localUnshiftedEdge x.2| / ((p : ℝ) ^ 2) ^ x.2)) :=
    hsum_m.mul_prod hsum_α
  have hterm : ∀ x : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m} × ℕ,
      ramanujanLagCoefficient (e x).1 D / ((e x).1 : ℝ) ^ 2 =
        (ramanujanLagCoefficient x.1.1 D / (x.1.1 : ℝ) ^ 2) *
          (localUnshiftedEdge x.2 / ((p : ℝ) ^ 2) ^ x.2) := by
    rintro ⟨⟨m, hm0, hmp, hPm⟩, α⟩
    dsimp only [e]
    have hcop : Nat.Coprime m (p ^ α) :=
      (hp.coprime_iff_not_dvd.mpr hmp).symm.pow_right α
    have hpα_eval : ramanujanLagCoefficient (p ^ α) D = localUnshiftedEdge α := by
      simpa only [ramanujanZ, Int.natAbs_natCast] using
        ramanujanZ_prime_pow_of_not_dvd hp α (z := (D : ℤ))
          (fun h => hDp (Int.natCast_dvd_natCast.mp h))
    rw [ramanujanLagCoefficient_mul_of_coprime hcop D, hpα_eval]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm 2 α, pow_mul, div_mul_div_comm]
  simp_rw [hterm]
  have hprod_signed : Summable (fun x : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ P m} × ℕ =>
      (ramanujanLagCoefficient x.1.1 D / (x.1.1 : ℝ) ^ 2) *
        (localUnshiftedEdge x.2 / ((p : ℝ) ^ 2) ^ x.2)) := by
    refine hprod_abs.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_div, abs_of_nonneg (sq_nonneg _),
      abs_div, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  rw [hprod_signed.tsum_prod]
  simp_rw [tsum_mul_left, tsum_localUnshiftedEdge_div_pow ((p : ℝ) ^ 2), tsum_mul_right]
  ring

private lemma disc_natAbs_pos_and_coprime {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) :
    let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
    0 < D ∧ ¬ p ∣ D ∧ ¬ q ∣ D := by
  dsimp only
  let Dℤ : ℤ := (T : ℤ) * ((q : ℤ) - (p : ℤ))
  have hT_ne : (T : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hqp_ne : (q : ℤ) - (p : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (Int.natCast_ne_natCast.mpr hpq.symm)
  have hD_pos : 0 < Dℤ.natAbs := Int.natAbs_pos.mpr (mul_ne_zero hT_ne hqp_ne)
  have hp_not_q : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hq_not_p : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hp_not_D : ¬ p ∣ Dℤ.natAbs := by
    intro h
    have hmul : Dℤ.natAbs = T * ((q : ℤ) - (p : ℤ)).natAbs := by
      simp [Dℤ, Int.natAbs_mul]
    rw [hmul] at h
    rcases hp.dvd_mul.mp h with hpT | hp_diff
    · exact (hp.coprime_iff_not_dvd.mp hTp.symm) hpT
    · have hpq_z : (p : ℤ) ∣ (q : ℤ) := by
        have h1 := dvd_add (Int.natCast_dvd.mpr hp_diff) (dvd_refl (p : ℤ))
        rwa [sub_add_cancel] at h1
      exact hp_not_q (Int.natCast_dvd_natCast.mp hpq_z)
  have hq_not_D : ¬ q ∣ Dℤ.natAbs := by
    intro h
    have hmul : Dℤ.natAbs = T * ((q : ℤ) - (p : ℤ)).natAbs := by
      simp [Dℤ, Int.natAbs_mul]
    rw [hmul] at h
    rcases hq.dvd_mul.mp h with hqT | hq_diff
    · exact (hq.coprime_iff_not_dvd.mp hTq.symm) hqT
    · have hqp_z : (q : ℤ) ∣ (p : ℤ) := by
        have h1 := dvd_sub (dvd_refl (q : ℤ)) (Int.natCast_dvd.mpr hq_diff)
        rwa [sub_sub_cancel] at h1
      exact hq_not_p (Int.natCast_dvd_natCast.mp hqp_z)
  exact ⟨hD_pos, hp_not_D, hq_not_D⟩

/-- **Absolute convergence** of `∑_{(d, e) ∈ ℕ+²} ‖K_{T, p, q}(d, e)‖ / (d e)`. -/
theorem summable_norm_coherentRamanujanKernel_div_mul {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) :
    Summable (fun de : ℕ+ × ℕ+ =>
      ‖coherentRamanujanKernel T p q de.1 de.2‖ /
        (((de.1 : ℕ) : ℝ) * ((de.2 : ℕ) : ℝ))) := by
  let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
  obtain ⟨hD0, _, _⟩ := disc_natAbs_pos_and_coprime hT hp hq hpq hTp hTq
  let KType := {k : ℕ // 0 < k ∧ Nat.Coprime k (p * q)}
  let eqv1 : KType × (ℕ × ℕ) ≃ ℕ+ := coprimePQEquiv hp hq hpq
  let eqv2 : (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) ≃ ℕ+ × ℕ+ := eqv1.prodCongr eqv1
  rw [← eqv2.summable_iff]
  let diagEmb : KType × ((ℕ × ℕ) × (ℕ × ℕ)) → (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) :=
    fun z => ((z.1, z.2.1), (z.1, z.2.2))
  have hdiag_inj : Function.Injective diagEmb := by
    rintro ⟨k₁, u₁, v₁⟩ ⟨k₂, u₂, v₂⟩ h
    simp only [diagEmb, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hvanish : ∀ w ∉ Set.range diagEmb,
      ‖coherentRamanujanKernel T p q (eqv2 w).1 (eqv2 w).2‖ /
        ((((eqv2 w).1 : ℕ) : ℝ) * (((eqv2 w).2 : ℕ) : ℝ)) = 0 := by
    rintro ⟨⟨k₁, α, β⟩, ⟨k₂, γ, δ⟩⟩ hw
    have hkne : k₁.1 ≠ k₂.1 := by
      intro heq
      apply hw
      refine ⟨(k₁, ((α, β), (γ, δ))), ?_⟩
      have hk_eq : k₁ = k₂ := Subtype.ext heq
      subst hk_eq
      rfl
    have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
      (d := eqv1 (k₁, (α, β))) (e := eqv1 (k₂, (γ, δ)))
      rfl rfl k₁.2.2 k₂.2.2
    rw [if_neg hkne] at hker
    change ‖coherentRamanujanKernel T p q (eqv1 (k₁, (α, β))) (eqv1 (k₂, (γ, δ)))‖ / _ = 0
    rw [hker, norm_zero, zero_div]
  rw [← Function.Injective.summable_iff hdiag_inj hvanish]
  have hsum_k : Summable (fun k : KType => |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2) :=
    (summable_abs_ramanujanLagCoefficient_div_sq hD0).comp_injective
      (fun a b h => Subtype.ext h)
  obtain ⟨hsum_u_p, _⟩ := tsum_abs_localUnshiftedEdge_div_pow (Nat.cast_pos.mpr hp.pos)
  obtain ⟨hsum_t_p, _⟩ := tsum_abs_localMaskedEdge_div_pow hp.two_le
  obtain ⟨hsum_t_q, _⟩ := tsum_abs_localMaskedEdge_div_pow hq.two_le
  obtain ⟨hsum_u_q, _⟩ := tsum_abs_localUnshiftedEdge_div_pow (Nat.cast_pos.mpr hq.pos)
  have hsum_local : Summable (fun uv : (ℕ × ℕ) × (ℕ × ℕ) =>
      (|localUnshiftedEdge uv.1.1| / (p : ℝ) ^ uv.1.1) *
        (|localMaskedEdge q uv.1.2| / (q : ℝ) ^ uv.1.2) *
        ((|localMaskedEdge p uv.2.1| / (p : ℝ) ^ uv.2.1) *
          (|localUnshiftedEdge uv.2.2| / (q : ℝ) ^ uv.2.2))) := by
    have h1 := hsum_u_p.mul_prod hsum_t_q
    have h2 := hsum_t_p.mul_prod hsum_u_q
    exact (h1.mul_prod h2).congr fun _ => by ring
  refine (hsum_k.mul_prod hsum_local).congr fun z => ?_
  rcases z with ⟨k, ⟨⟨α, β⟩, ⟨γ, δ⟩⟩⟩
  change _ = ‖coherentRamanujanKernel T p q (eqv1 (k, (α, β))) (eqv1 (k, (γ, δ)))‖ /
    ((((eqv1 (k, (α, β)) : ℕ+) : ℕ) : ℝ) * (((eqv1 (k, (γ, δ)) : ℕ+) : ℕ) : ℝ))
  have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
    (d := eqv1 (k, (α, β))) (e := eqv1 (k, (γ, δ))) rfl rfl k.2.2 k.2.2
  rw [if_pos rfl, d4BMRamanujanNaturalCoefficient_eq_lag] at hker
  rw [hker]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eqv1, coprimePQEquiv]
  dsimp only
  push_cast
  field_simp [(Nat.cast_pos.mpr k.2.1).ne', (Nat.cast_pos.mpr hp.pos).ne',
    (Nat.cast_pos.mpr hq.pos).ne']
  ring

/-- **Double Dirichlet-Series Singular-Series Identity** (`tsum_coherentRamanujanKernel_div_mul`):
for `T ≥ 1` and distinct primes `p ≠ q` coprime to `T` with `D = T (q - p)`,
`∑_{(d, e) ∈ ℕ+²} K_{T, p, q}(d, e) / (d e) =
  (σ_{-1}(|D|) / ζ(2)) * ((p^2 - p + 1) / (p (p + 1))) * ((q^2 - q + 1) / (q (q + 1)))`. -/
theorem tsum_coherentRamanujanKernel_div_mul {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q) :
    let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
    (∑' de : ℕ+ × ℕ+,
      coherentRamanujanKernel T p q de.1 de.2 /
        (((de.1 : ℕ) : ℂ) * ((de.2 : ℕ) : ℂ))) =
      ((∑ m ∈ D.divisors, (1 : ℂ) / (m : ℂ)) / riemannZeta 2) *
        ((((p : ℂ) ^ 2 - (p : ℂ) + 1) / ((p : ℂ) * ((p : ℂ) + 1))) *
          (((q : ℂ) ^ 2 - (q : ℂ) + 1) / ((q : ℂ) * ((q : ℂ) + 1)))) := by
  dsimp only
  let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
  obtain ⟨hD0, hp_not_D, hq_not_D⟩ := disc_natAbs_pos_and_coprime hT hp hq hpq hTp hTq
  let KType := {k : ℕ // 0 < k ∧ Nat.Coprime k (p * q)}
  let eqv1 : KType × (ℕ × ℕ) ≃ ℕ+ := coprimePQEquiv hp hq hpq
  let eqv2 : (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) ≃ ℕ+ × ℕ+ := eqv1.prodCongr eqv1
  rw [← eqv2.tsum_eq]
  let diagEmb : KType × ((ℕ × ℕ) × (ℕ × ℕ)) → (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) :=
    fun z => ((z.1, z.2.1), (z.1, z.2.2))
  have hdiag_inj : Function.Injective diagEmb := by
    rintro ⟨k₁, u₁, v₁⟩ ⟨k₂, u₂, v₂⟩ h
    simp only [diagEmb, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hvanish : ∀ w ∉ Set.range diagEmb,
      coherentRamanujanKernel T p q (eqv2 w).1 (eqv2 w).2 /
        ((((eqv2 w).1 : ℕ) : ℂ) * (((eqv2 w).2 : ℕ) : ℂ)) = 0 := by
    rintro ⟨⟨k₁, α, β⟩, ⟨k₂, γ, δ⟩⟩ hw
    have hkne : k₁.1 ≠ k₂.1 := by
      intro heq
      apply hw
      refine ⟨(k₁, ((α, β), (γ, δ))), ?_⟩
      have hk_eq : k₁ = k₂ := Subtype.ext heq
      subst hk_eq
      rfl
    have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
      (d := eqv1 (k₁, (α, β))) (e := eqv1 (k₂, (γ, δ)))
      rfl rfl k₁.2.2 k₂.2.2
    rw [if_neg hkne] at hker
    change coherentRamanujanKernel T p q (eqv1 (k₁, (α, β))) (eqv1 (k₂, (γ, δ))) / _ = 0
    rw [hker, zero_div]
  rw [← Function.Injective.tsum_eq hdiag_inj hvanish]
  have hreal_diag : ∀ z : KType × ((ℕ × ℕ) × (ℕ × ℕ)),
      coherentRamanujanKernel T p q (eqv2 (diagEmb z)).1 (eqv2 (diagEmb z)).2 /
          ((((eqv2 (diagEmb z)).1 : ℕ) : ℂ) * (((eqv2 (diagEmb z)).2 : ℕ) : ℂ)) =
        ((((ramanujanLagCoefficient z.1.1 D / (z.1.1 : ℝ) ^ 2) *
          (((localUnshiftedEdge z.2.1.1 / (p : ℝ) ^ z.2.1.1) *
              (localMaskedEdge q z.2.1.2 / (q : ℝ) ^ z.2.1.2)) *
            ((localMaskedEdge p z.2.2.1 / (p : ℝ) ^ z.2.2.1) *
              (localUnshiftedEdge z.2.2.2 / (q : ℝ) ^ z.2.2.2)))) : ℝ) : ℂ) := by
    rintro ⟨k, ⟨⟨α, β⟩, ⟨γ, δ⟩⟩⟩
    change coherentRamanujanKernel T p q (eqv1 (k, (α, β))) (eqv1 (k, (γ, δ))) / _ = _
    have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
      (d := eqv1 (k, (α, β))) (e := eqv1 (k, (γ, δ))) rfl rfl k.2.2 k.2.2
    rw [if_pos rfl, d4BMRamanujanNaturalCoefficient_eq_lag] at hker
    rw [hker]
    simp only [eqv1, coprimePQEquiv]
    dsimp only
    push_cast
    field_simp [(Nat.cast_ne_zero.mpr k.2.1.ne' : (k.1 : ℂ) ≠ 0),
      (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0),
      (Nat.cast_ne_zero.mpr hq.ne_zero : (q : ℂ) ≠ 0)]
    ring
  simp_rw [hreal_diag, ← Complex.ofReal_tsum]
  have hsum_k_abs : Summable (fun k : KType => |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2) :=
    (summable_abs_ramanujanLagCoefficient_div_sq hD0).comp_injective
      (fun a b h => Subtype.ext h)
  have hsum_k : Summable (fun k : KType => ramanujanLagCoefficient k.1 D / (k.1 : ℝ) ^ 2) :=
    hsum_k_abs.of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _)]
  obtain ⟨hsum_u_p_abs, _⟩ := tsum_abs_localUnshiftedEdge_div_pow (Nat.cast_pos.mpr hp.pos)
  obtain ⟨hsum_t_p_abs, _⟩ := tsum_abs_localMaskedEdge_div_pow hp.two_le
  obtain ⟨hsum_t_q_abs, _⟩ := tsum_abs_localMaskedEdge_div_pow hq.two_le
  obtain ⟨hsum_u_q_abs, _⟩ := tsum_abs_localUnshiftedEdge_div_pow (Nat.cast_pos.mpr hq.pos)
  have hsum_u_p : Summable (fun α : ℕ => localUnshiftedEdge α / (p : ℝ) ^ α) :=
    hsum_u_p_abs.of_norm_bounded fun α => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Nat.cast_pos.mpr hp.pos) α)]
  have hsum_t_p : Summable (fun γ : ℕ => localMaskedEdge p γ / (p : ℝ) ^ γ) :=
    hsum_t_p_abs.of_norm_bounded fun γ => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Nat.cast_pos.mpr hp.pos) γ)]
  have hsum_t_q : Summable (fun β : ℕ => localMaskedEdge q β / (q : ℝ) ^ β) :=
    hsum_t_q_abs.of_norm_bounded fun β => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Nat.cast_pos.mpr hq.pos) β)]
  have hsum_u_q : Summable (fun δ : ℕ => localUnshiftedEdge δ / (q : ℝ) ^ δ) :=
    hsum_u_q_abs.of_norm_bounded fun δ => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Nat.cast_pos.mpr hq.pos) δ)]
  have hsum_ab := hsum_u_p.mul_prod hsum_t_q
  have hsum_gd := hsum_t_p.mul_prod hsum_u_q
  have hsum_local := hsum_ab.mul_prod hsum_gd
  have hsum_total := hsum_k.mul_prod hsum_local
  rw [hsum_total.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [hsum_local.tsum_prod]
  simp_rw [tsum_mul_left, hsum_ab.tsum_prod, hsum_gd.tsum_prod, tsum_mul_left, tsum_mul_right,
    tsum_localUnshiftedEdge_div_pow (p : ℝ),
    tsum_localUnshiftedEdge_div_pow (q : ℝ),
    tsum_localMaskedEdge_div_pow hp.two_le,
    tsum_localMaskedEdge_div_pow hq.two_le]
  have hp_ne_q_dvd : ∀ m α : ℕ, 0 < m → ¬ p ∣ m → (¬ q ∣ m * p ^ α ↔ ¬ q ∣ m) := by
    intro m α _ _
    constructor
    · exact fun h hqm => h (dvd_mul_of_dvd_left hqm _)
    · intro hqm hdiv
      rcases hq.dvd_mul.mp hdiv with h1 | h2
      · exact hqm h1
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h2)).symm
  have hstrip_q := tsum_ramanujanLag_strip_prime (P := fun _ => True) hD0 hq hq_not_D
    (fun _ _ _ _ => Iff.rfl)
  have hstrip_p := tsum_ramanujanLag_strip_prime (P := fun n => ¬ q ∣ n) hD0 hp hp_not_D
    hp_ne_q_dvd
  have hcop_equiv :
      {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ ¬ q ∣ m} ≃ KType :=
    { toFun := fun x =>
        ⟨x.1, x.2.1,
          Nat.coprime_mul_iff_right.mpr
            ⟨(hp.coprime_iff_not_dvd.mpr x.2.2.1).symm,
             (hq.coprime_iff_not_dvd.mpr x.2.2.2).symm⟩⟩
      invFun := fun y =>
        ⟨y.1, y.2.1,
          hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp y.2.2).1.symm,
          hq.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp y.2.2).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hall_equiv : {n : ℕ // 0 < n ∧ True} ≃ {n : ℕ // 0 < n} :=
    { toFun := fun x => ⟨x.1, x.2.1⟩
      invFun := fun y => ⟨y.1, y.2, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpR2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hqR2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp1_ne : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
    have : 1 / (p : ℝ) ^ 2 < 1 := div_lt_one (by positivity) |>.mpr (by nlinarith only [hpR2])
    linarith only [this]
  have hq1_ne : 1 - 1 / (q : ℝ) ^ 2 ≠ 0 := by
    have : 1 / (q : ℝ) ^ 2 < 1 := div_lt_one (by positivity) |>.mpr (by nlinarith only [hqR2])
    linarith only [this]
  have heuler :
      ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)) *
          (∑' k : KType, ramanujanLagCoefficient k.1 D / (k.1 : ℝ) ^ 2) =
        ∑' n : {n : ℕ // 0 < n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2 := by
    rw [← hall_equiv.tsum_eq, ← hcop_equiv.tsum_eq]
    have hstrip_p' :
        (∑' n : {n : ℕ // 0 < n ∧ ¬ q ∣ n ∧ True},
            ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) =
          (1 - 1 / (p : ℝ) ^ 2) *
            ∑' m : {m : ℕ // 0 < m ∧ ¬ p ∣ m ∧ ¬ q ∣ m},
              ramanujanLagCoefficient m.1 D / (m.1 : ℝ) ^ 2 := by
      have he1 : {n : ℕ // 0 < n ∧ ¬ q ∣ n ∧ True} ≃ {n : ℕ // 0 < n ∧ ¬ q ∣ n} :=
        { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1⟩
          invFun := fun y => ⟨y.1, y.2.1, y.2.2, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [he1.tsum_eq, hstrip_p]
    rw [hstrip_q, hstrip_p']
    ring
  have hK_eval :
      (∑' k : KType, ramanujanLagCoefficient k.1 D / (k.1 : ℝ) ^ 2) =
        (∑' n : {n : ℕ // 0 < n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) /
          ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2)) :=
    eq_div_of_mul_eq (mul_ne_zero hp1_ne hq1_ne) (by rw [mul_comm]; exact heuler)
  rw [hK_eval]
  have hlocal_simplify :
      (((∑' n : {n : ℕ // 0 < n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) /
          ((1 - 1 / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ) ^ 2))) *
        ((((1 - 1 / (p : ℝ)) * (((q : ℝ) ^ 2 - (q : ℝ) + 1) / (q : ℝ) ^ 2)) *
          ((((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2) * (1 - 1 / (q : ℝ)))))) =
      (∑' n : {n : ℕ // 0 < n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) *
        ((((p : ℝ) ^ 2 - (p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) + 1))) *
          (((q : ℝ) ^ 2 - (q : ℝ) + 1) / ((q : ℝ) * ((q : ℝ) + 1)))) := by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hp_plus : (p : ℝ) + 1 ≠ 0 := by positivity
    have hq_plus : (q : ℝ) + 1 ≠ 0 := by positivity
    have hp_minus : (p : ℝ) - 1 ≠ 0 := by linarith only [hpR2]
    have hq_minus : (q : ℝ) - 1 ≠ 0 := by linarith only [hqR2]
    have hp_fac : 1 - 1 / (p : ℝ) ^ 2 = ((p : ℝ) - 1) * ((p : ℝ) + 1) / (p : ℝ) ^ 2 := by
      field_simp [hp0]; ring
    have hq_fac : 1 - 1 / (q : ℝ) ^ 2 = ((q : ℝ) - 1) * ((q : ℝ) + 1) / (q : ℝ) ^ 2 := by
      field_simp [hq0]; ring
    rw [hp_fac, hq_fac]
    field_simp [hp0, hq0, hp_plus, hq_plus, hp_minus, hq_minus]
  rw [hlocal_simplify]
  have hLSeries :
      (((∑' n : {n : ℕ // 0 < n}, ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2) : ℝ) : ℂ) =
        (∑ m ∈ D.divisors, (1 : ℂ) / (m : ℂ)) / riemannZeta 2 := by
    have hw : 1 < (2 : ℂ).re := by norm_num
    rw [← _root_.RHTower.LSeries_d4BMRamanujanNaturalCoefficient_eq_div_riemannZeta hD0 hw]
    have hpoly : _root_.RHTower.d4BMRamanujanDivisorPolynomial D 2 =
        ∑ m ∈ D.divisors, (1 : ℂ) / (m : ℂ) := by
      unfold _root_.RHTower.d4BMRamanujanDivisorPolynomial
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hm).ne'
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
        zpow_neg, zpow_two]
      field_simp [hm_ne]
    rw [hpoly]
    unfold LSeries
    rw [Complex.ofReal_tsum]
    calc
      (∑' n : {n : ℕ // 0 < n},
          ((ramanujanLagCoefficient n.1 D / (n.1 : ℝ) ^ 2 : ℝ) : ℂ))
        = ∑' n : {n : ℕ // 0 < n},
            LSeries.term (_root_.RHTower.d4BMRamanujanNaturalCoefficient D) 2 n.1 := by
          refine tsum_congr fun n => ?_
          rw [LSeries.term_of_ne_zero n.2.ne', d4BMRamanujanNaturalCoefficient_eq_lag,
            show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
          push_cast
          rfl
      _ = ∑' n : ℕ,
            {n : ℕ | 0 < n}.indicator
              (LSeries.term (_root_.RHTower.d4BMRamanujanNaturalCoefficient D) 2) n :=
          tsum_subtype {n : ℕ | 0 < n} _
      _ = ∑' n : ℕ, LSeries.term (_root_.RHTower.d4BMRamanujanNaturalCoefficient D) 2 n := by
          refine tsum_congr fun n => ?_
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [LSeries.term_zero]
          · simp [hn]
  push_cast
  rw [hLSeries]

/-! ## §5. Quantitative Truncated Double-Tail Bound -/

/-- **Quantitative Truncated Tail Bound** (`tsum_tail_coherentRamanujanKernel_le`):
for `T ≥ 1`, distinct primes `p ≠ q` coprime to `T`, `D = T (q - p)`, real cutoff `Q > 0`, and
exponent `θ ∈ (0, 1)`,
`∑_{d > Q, e > Q} ‖K_{T, p, q}(d, e)‖ / (d e) ≤
  4 * (∑'_{j : ℕ} j^{-(2 - θ)}) * (Q / (p q))^{-θ} * ∑_{m ∣ |D|} m^{θ - 1}`. -/
theorem tsum_tail_coherentRamanujanKernel_le {T p q : ℕ}
    (hT : 1 ≤ T) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hTp : Nat.Coprime T p) (hTq : Nat.Coprime T q)
    {Q θ : ℝ} (hQ : 0 < Q) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
    (∑' de : ℕ+ × ℕ+,
      if Q < ((de.1 : ℕ) : ℝ) ∧ Q < ((de.2 : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q de.1 de.2‖ /
          (((de.1 : ℕ) : ℝ) * ((de.2 : ℕ) : ℝ))
      else 0) ≤
      4 * (∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) *
        (Q / ((p : ℝ) * (q : ℝ))) ^ (-θ) *
        (∑ m ∈ D.divisors, (m : ℝ) ^ (θ - 1)) := by
  dsimp only
  let D := ((T : ℤ) * ((q : ℤ) - (p : ℤ))).natAbs
  obtain ⟨hD0, _, _⟩ := disc_natAbs_pos_and_coprime hT hp hq hpq hTp hTq
  let Y : ℝ := Q / ((p : ℝ) * (q : ℝ))
  have hpR2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hqR2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_two hpR2
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le zero_lt_two hqR2
  have hY_pos : 0 < Y := div_pos hQ (mul_pos hp_pos hq_pos)
  let KType := {k : ℕ // 0 < k ∧ Nat.Coprime k (p * q)}
  let eqv1 : KType × (ℕ × ℕ) ≃ ℕ+ := coprimePQEquiv hp hq hpq
  let eqv2 : (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) ≃ ℕ+ × ℕ+ := eqv1.prodCongr eqv1
  rw [← eqv2.tsum_eq]
  let diagEmb : KType × ((ℕ × ℕ) × (ℕ × ℕ)) → (KType × (ℕ × ℕ)) × (KType × (ℕ × ℕ)) :=
    fun z => ((z.1, z.2.1), (z.1, z.2.2))
  have hdiag_inj : Function.Injective diagEmb := by
    rintro ⟨k₁, u₁, v₁⟩ ⟨k₂, u₂, v₂⟩ h
    simp only [diagEmb, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
    rfl
  have hvanish : ∀ w ∉ Set.range diagEmb,
      (if Q < (((eqv2 w).1 : ℕ) : ℝ) ∧ Q < (((eqv2 w).2 : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q (eqv2 w).1 (eqv2 w).2‖ /
          ((((eqv2 w).1 : ℕ) : ℝ) * (((eqv2 w).2 : ℕ) : ℝ))
      else 0) = 0 := by
    rintro ⟨⟨k₁, α, β⟩, ⟨k₂, γ, δ⟩⟩ hw
    have hkne : k₁.1 ≠ k₂.1 := by
      intro heq
      apply hw
      refine ⟨(k₁, ((α, β), (γ, δ))), ?_⟩
      have hk_eq : k₁ = k₂ := Subtype.ext heq
      subst hk_eq
      rfl
    have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
      (d := eqv1 (k₁, (α, β))) (e := eqv1 (k₂, (γ, δ)))
      rfl rfl k₁.2.2 k₂.2.2
    rw [if_neg hkne] at hker
    change (if _ then ‖coherentRamanujanKernel T p q (eqv1 (k₁, (α, β)))
      (eqv1 (k₂, (γ, δ)))‖ / _ else 0) = 0
    rw [hker, norm_zero, zero_div, if_t_t]
  rw [← Function.Injective.tsum_eq hdiag_inj hvanish]
  have hsum_tail_k : Summable (fun k : KType =>
      if Y < (k.1 : ℝ) then |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2 else 0) := by
    refine ((summable_abs_ramanujanLagCoefficient_div_sq hD0).comp_injective
      (fun a b h => Subtype.ext h)).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity) fun k => ?_
    split_ifs
    · exact le_rfl
    · positivity
  obtain ⟨hsum_u_p, hval_u_p⟩ := tsum_abs_localUnshiftedEdge_div_pow hp_pos
  obtain ⟨hsum_t_p, hval_t_p⟩ := tsum_abs_localMaskedEdge_div_pow hp.two_le
  obtain ⟨hsum_t_q, hval_t_q⟩ := tsum_abs_localMaskedEdge_div_pow hq.two_le
  obtain ⟨hsum_u_q, hval_u_q⟩ := tsum_abs_localUnshiftedEdge_div_pow hq_pos
  have hsum_ab := hsum_u_p.mul_prod hsum_t_q
  have hsum_gd := hsum_t_p.mul_prod hsum_u_q
  have hsum_local := hsum_ab.mul_prod hsum_gd
  have hsum_major := hsum_tail_k.mul_prod hsum_local
  have hdiag_le : ∀ z : KType × ((ℕ × ℕ) × (ℕ × ℕ)),
      (if Q < (((eqv2 (diagEmb z)).1 : ℕ) : ℝ) ∧ Q < (((eqv2 (diagEmb z)).2 : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q (eqv2 (diagEmb z)).1 (eqv2 (diagEmb z)).2‖ /
          ((((eqv2 (diagEmb z)).1 : ℕ) : ℝ) * (((eqv2 (diagEmb z)).2 : ℕ) : ℝ))
      else 0) ≤
        (if Y < (z.1.1 : ℝ) then |ramanujanLagCoefficient z.1.1 D| / (z.1.1 : ℝ) ^ 2 else 0) *
          ((( |localUnshiftedEdge z.2.1.1| / (p : ℝ) ^ z.2.1.1) *
              (|localMaskedEdge q z.2.1.2| / (q : ℝ) ^ z.2.1.2)) *
            ((|localMaskedEdge p z.2.2.1| / (p : ℝ) ^ z.2.2.1) *
              (|localUnshiftedEdge z.2.2.2| / (q : ℝ) ^ z.2.2.2))) := by
    rintro ⟨k, ⟨⟨α, β⟩, ⟨γ, δ⟩⟩⟩
    have hker := coherentRamanujanKernel_eq_local_product hp hq hpq hTp hTq
      (d := eqv1 (k, (α, β))) (e := eqv1 (k, (γ, δ))) rfl rfl k.2.2 k.2.2
    rw [if_pos rfl, d4BMRamanujanNaturalCoefficient_eq_lag] at hker
    have hnorm_eq :
        ‖coherentRamanujanKernel T p q (eqv1 (k, (α, β))) (eqv1 (k, (γ, δ)))‖ /
            ((((eqv1 (k, (α, β)) : ℕ+) : ℕ) : ℝ) * (((eqv1 (k, (γ, δ)) : ℕ+) : ℕ) : ℝ)) =
          (|ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2) *
            (((|localUnshiftedEdge α| / (p : ℝ) ^ α) *
                (|localMaskedEdge q β| / (q : ℝ) ^ β)) *
              ((|localMaskedEdge p γ| / (p : ℝ) ^ γ) *
                (|localUnshiftedEdge δ| / (q : ℝ) ^ δ))) := by
      rw [hker]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, eqv1, coprimePQEquiv]
      dsimp only
      push_cast
      field_simp [(Nat.cast_pos.mpr k.2.1).ne', hp_pos.ne', hq_pos.ne']
      ring
    change (if Q < (((eqv1 (k, (α, β)) : ℕ+) : ℕ) : ℝ) ∧
        Q < (((eqv1 (k, (γ, δ)) : ℕ+) : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q (eqv1 (k, (α, β))) (eqv1 (k, (γ, δ)))‖ / _ else 0) ≤ _
    rw [hnorm_eq]
    by_cases hcond :
        Q < (((eqv1 (k, (α, β)) : ℕ+) : ℕ) : ℝ) ∧ Q < (((eqv1 (k, (γ, δ)) : ℕ+) : ℕ) : ℝ)
    · rw [if_pos hcond]
      by_cases hαβ : α ≤ 1 ∧ β ≤ 1
      · have hpα_le : (p : ℝ) ^ α ≤ p := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hαβ.1 with rfl | rfl
          · simp; linarith only [hpR2]
          · simp
        have hqβ_le : (q : ℝ) ^ β ≤ q := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hαβ.2 with rfl | rfl
          · simp; linarith only [hqR2]
          · simp
        have hd_le : (((eqv1 (k, (α, β)) : ℕ+) : ℕ) : ℝ) ≤ (k.1 : ℝ) * ((p : ℝ) * (q : ℝ)) := by
          simp only [eqv1, coprimePQEquiv]
          dsimp only
          push_cast
          calc
            (k.1 : ℝ) * (p : ℝ) ^ α * (q : ℝ) ^ β
              ≤ (k.1 : ℝ) * (p : ℝ) * (q : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hpα_le (Nat.cast_nonneg k.1)
                exact mul_le_mul h1 hqβ_le (by positivity) (by positivity)
            _ = (k.1 : ℝ) * ((p : ℝ) * (q : ℝ)) := by ring
        have hYk : Y < (k.1 : ℝ) := by
          dsimp only [Y]
          exact (div_lt_iff₀ (mul_pos hp_pos hq_pos)).mpr (hcond.1.trans_le hd_le)
        rw [if_pos hYk]
      · have hzero : (|localUnshiftedEdge α| / (p : ℝ) ^ α) *
            (|localMaskedEdge q β| / (q : ℝ) ^ β) = 0 := by
          rcases not_and_or.mp hαβ with hα | hβ
          · obtain ⟨n, rfl⟩ : ∃ n, α = n + 2 := ⟨α - 2, by omega⟩
            simp [localUnshiftedEdge]
          · obtain ⟨n, rfl⟩ : ∃ n, β = n + 2 := ⟨β - 2, by omega⟩
            simp [localMaskedEdge]
        rw [hzero]
        simp
    · rw [if_neg hcond]
      split_ifs <;> positivity
  have hsum_lhs : Summable (fun z : KType × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      if Q < (((eqv2 (diagEmb z)).1 : ℕ) : ℝ) ∧ Q < (((eqv2 (diagEmb z)).2 : ℕ) : ℝ) then
        ‖coherentRamanujanKernel T p q (eqv2 (diagEmb z)).1 (eqv2 (diagEmb z)).2‖ /
          ((((eqv2 (diagEmb z)).1 : ℕ) : ℝ) * (((eqv2 (diagEmb z)).2 : ℕ) : ℝ))
      else 0) :=
    hsum_major.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) hdiag_le
  have hstep1 :
      (∑' z : KType × ((ℕ × ℕ) × (ℕ × ℕ)),
        if Q < (((eqv2 (diagEmb z)).1 : ℕ) : ℝ) ∧ Q < (((eqv2 (diagEmb z)).2 : ℕ) : ℝ) then
          ‖coherentRamanujanKernel T p q (eqv2 (diagEmb z)).1 (eqv2 (diagEmb z)).2‖ /
            ((((eqv2 (diagEmb z)).1 : ℕ) : ℝ) * (((eqv2 (diagEmb z)).2 : ℕ) : ℝ))
        else 0) ≤
      4 * ∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0 := by
    refine (hsum_lhs.tsum_le_tsum hdiag_le hsum_major).trans ?_
    rw [hsum_major.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [hsum_local.tsum_prod]
    simp_rw [tsum_mul_left, hsum_ab.tsum_prod, hsum_gd.tsum_prod,
      tsum_mul_left, tsum_mul_right, hval_u_p, hval_t_p, hval_t_q, hval_u_q]
    have hloc_le4 :
        ((1 + 1 / (p : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2)) *
          ((1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) * (1 + 1 / (q : ℝ))) ≤ 4 := by
      have hp_cube : (1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) ≤ 2 := by
        have h1 : (1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) =
            1 + 1 / (p : ℝ) ^ 3 := by field_simp [hp_pos.ne']; ring
        have h2 : 1 / (p : ℝ) ^ 3 ≤ 1 :=
          div_le_one_of_le₀ (by nlinarith only [hpR2]) (by positivity)
        linarith only [h1, h2]
      have hq_cube : (1 + 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2) ≤ 2 := by
        have h1 : (1 + 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2) =
            1 + 1 / (q : ℝ) ^ 3 := by field_simp [hq_pos.ne']; ring
        have h2 : 1 / (q : ℝ) ^ 3 ≤ 1 :=
          div_le_one_of_le₀ (by nlinarith only [hqR2]) (by positivity)
        linarith only [h1, h2]
      calc
        ((1 + 1 / (p : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2)) *
            ((1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) * (1 + 1 / (q : ℝ)))
          = ((1 + 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) *
              ((1 + 1 / (q : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2)) := by ring
        _ ≤ 2 * 2 := mul_le_mul hp_cube hq_cube (by positivity) zero_le_two
        _ = 4 := by norm_num
    have hsum_all_k : Summable (fun k : ℕ =>
        if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0) := by
      refine (summable_abs_ramanujanLagCoefficient_div_sq hD0).of_nonneg_of_le
        (fun _ => by split_ifs <;> positivity) fun _ => by split_ifs <;> [exact le_rfl; positivity]
    have hk_sub_le :
        (∑' k : KType, if Y < (k.1 : ℝ) then |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2 else 0) ≤
          ∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0 := by
      rw [tsum_subtype]
      refine (hsum_all_k.indicator _).tsum_le_tsum (fun k => ?_) hsum_all_k
      by_cases hk : k ∈ {k : ℕ | 0 < k ∧ Nat.Coprime k (p * q)}
      · simp [Set.indicator_of_mem hk]
      · simp only [Set.indicator_of_notMem hk]
        split_ifs <;> positivity
    have hnn_k : 0 ≤ ∑' k : KType,
        if Y < (k.1 : ℝ) then |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2 else 0 :=
      tsum_nonneg fun _ => by split_ifs <;> positivity
    calc
      (∑' k : KType, if Y < (k.1 : ℝ) then |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2 else 0) *
          (((1 + 1 / (p : ℝ)) * (1 - 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2)) *
            ((1 - 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) * (1 + 1 / (q : ℝ))))
        ≤ (∑' k : KType,
            if Y < (k.1 : ℝ) then |ramanujanLagCoefficient k.1 D| / (k.1 : ℝ) ^ 2 else 0) * 4 :=
          mul_le_mul_of_nonneg_left hloc_le4 hnn_k
      _ ≤ (∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0) * 4 :=
          mul_le_mul_of_nonneg_right hk_sub_le (by norm_num)
      _ = 4 * ∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0 :=
          mul_comm _ 4
  refine hstep1.trans ?_
  have hzeta_sum : Summable (fun j : ℕ => (j : ℝ) ^ (-(2 - θ))) :=
    Real.summable_nat_rpow.mpr (by linarith only [hθ1])
  have hm_sum : ∀ m ∈ D.divisors,
      Summable (fun k : ℕ =>
        if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0) := by
    intro m _
    have h1 := ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left (m : ℝ))
    refine h1.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun k => ?_
    split_ifs
    · rw [Real.rpow_two, div_eq_mul_inv]
    · positivity
  have hsum_all_k : Summable (fun k : ℕ =>
      if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0) :=
    (summable_abs_ramanujanLagCoefficient_div_sq hD0).of_nonneg_of_le
      (fun _ => by split_ifs <;> positivity) fun _ => by split_ifs <;> [exact le_rfl; positivity]
  have hk_div_bound :
      (∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0) ≤
        ∑ m ∈ D.divisors,
          ∑' k : ℕ, if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0 := by
    rw [← Summable.tsum_finsetSum hm_sum]
    refine hsum_all_k.tsum_le_tsum (fun k => ?_) (summable_sum hm_sum)
    by_cases hYk : Y < (k : ℝ)
    · rw [if_pos hYk]
      calc
        |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2
          ≤ (∑ m ∈ D.divisors, if m ∣ k then (m : ℝ) else 0) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (abs_ramanujanLagCoefficient_le_divisor_sum hD0 k)
              (sq_nonneg _)
        _ = ∑ m ∈ D.divisors, if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hmk : m ∣ k <;> simp [hYk, hmk]
    · rw [if_neg hYk]
      refine Finset.sum_nonneg fun m _ => ?_
      split_ifs <;> positivity
  have hm_each : ∀ m ∈ D.divisors,
      (∑' k : ℕ, if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0) ≤
        Y ^ (-θ) * (m : ℝ) ^ (θ - 1) * (∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) := by
    intro m hm
    have hm0 : 0 < m := Nat.pos_of_mem_divisors hm
    have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hmul_inj : Function.Injective (fun j : ℕ => m * j) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hm0 h
    have houtside : ∀ k ∉ Set.range (fun j : ℕ => m * j),
        (if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0) = 0 := by
      intro k hk
      rw [if_neg]
      rintro ⟨_, ⟨j, rfl⟩⟩
      exact hk ⟨j, rfl⟩
    rw [← Function.Injective.tsum_eq hmul_inj houtside, ← tsum_mul_left]
    have hsum_j_lhs : Summable (fun j : ℕ =>
        if Y < ((m * j : ℕ) : ℝ) ∧ m ∣ m * j then (m : ℝ) / ((m * j : ℕ) : ℝ) ^ 2 else 0) :=
      (hm_sum m hm).comp_injective hmul_inj
    refine hsum_j_lhs.tsum_le_tsum (fun j => ?_) (hzeta_sum.mul_left _)
    by_cases hYmj : Y < ((m * j : ℕ) : ℝ)
    · rw [if_pos ⟨hYmj, dvd_mul_right m j⟩]
      have hj0 : 0 < j := by
        by_contra hj_not
        have hjz : j = 0 := Nat.eq_zero_of_not_pos hj_not
        rw [hjz, Nat.mul_zero, Nat.cast_zero] at hYmj
        linarith only [hY_pos, hYmj]
      have hjR_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj0
      have hquot_gt1 : 1 ≤ ((m : ℝ) * (j : ℝ)) / Y :=
        (one_le_div hY_pos).mpr (by simpa only [Nat.cast_mul] using hYmj.le)
      have hrpow_ge1 : 1 ≤ (((m : ℝ) * (j : ℝ)) / Y) ^ θ :=
        Real.one_le_rpow hquot_gt1 hθ0.le
      calc
        (m : ℝ) / ((m * j : ℕ) : ℝ) ^ 2
          = ((m : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-2 : ℝ)) * 1 := by
              rw [Nat.cast_mul, mul_pow, mul_one,
                Real.rpow_neg_one,
                show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
                zpow_neg, zpow_two]
              field_simp [hmR_pos.ne', hjR_pos.ne']
        _ ≤ ((m : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-2 : ℝ)) *
              (((m : ℝ) * (j : ℝ)) / Y) ^ θ :=
            mul_le_mul_of_nonneg_left hrpow_ge1 (by positivity)
        _ = Y ^ (-θ) * (m : ℝ) ^ (θ - 1) * (j : ℝ) ^ (-(2 - θ)) := by
            rw [Real.div_rpow (mul_nonneg hmR_pos.le hjR_pos.le) hY_pos.le,
              Real.mul_rpow hmR_pos.le hjR_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg hY_pos.le]
            calc
              (m : ℝ) ^ (-1 : ℝ) * (j : ℝ) ^ (-2 : ℝ) *
                  ((m : ℝ) ^ θ * (j : ℝ) ^ θ * Y ^ (-θ))
                = Y ^ (-θ) * ((m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ θ) *
                    ((j : ℝ) ^ (-2 : ℝ) * (j : ℝ) ^ θ) := by ring
              _ = Y ^ (-θ) * (m : ℝ) ^ (θ - 1) * (j : ℝ) ^ (-(2 - θ)) := by
                  rw [← Real.rpow_add hmR_pos, ← Real.rpow_add hjR_pos]
                  ring_nf
    · rw [if_neg (fun h => hYmj h.1)]
      positivity
  have hsum_m_le :
      (∑ m ∈ D.divisors,
          ∑' k : ℕ, if Y < (k : ℝ) ∧ m ∣ k then (m : ℝ) / (k : ℝ) ^ 2 else 0) ≤
        (∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) * Y ^ (-θ) *
          (∑ m ∈ D.divisors, (m : ℝ) ^ (θ - 1)) := by
    refine (Finset.sum_le_sum hm_each).trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  calc
    4 * (∑' k : ℕ, if Y < (k : ℝ) then |ramanujanLagCoefficient k D| / (k : ℝ) ^ 2 else 0)
      ≤ 4 * ((∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) * Y ^ (-θ) *
          (∑ m ∈ D.divisors, (m : ℝ) ^ (θ - 1))) :=
        mul_le_mul_of_nonneg_left (hk_div_bound.trans hsum_m_le) (by norm_num)
    _ = 4 * (∑' j : ℕ, (j : ℝ) ^ (-(2 - θ))) * Y ^ (-θ) *
          (∑ m ∈ D.divisors, (m : ℝ) ^ (θ - 1)) := by ring

end

end GaloisForLFunctions.Goldbach.Dilation

#print axioms GaloisForLFunctions.Goldbach.Dilation.coherentRamanujanKernel_eq_local_product
#print axioms GaloisForLFunctions.Goldbach.Dilation.coherentRamanujanKernel_eq_local_product_factorization
#print axioms GaloisForLFunctions.Goldbach.Dilation.summable_norm_coherentRamanujanKernel_div_mul
#print axioms GaloisForLFunctions.Goldbach.Dilation.tsum_coherentRamanujanKernel_div_mul
#print axioms GaloisForLFunctions.Goldbach.Dilation.tsum_tail_coherentRamanujanKernel_le
