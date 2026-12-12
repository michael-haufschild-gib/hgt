import GaloisForLFunctions.goldbach.SquareDivisorTail
import GaloisForLFunctions.RHTower.Sieve.MaynardFixedDivisorMoment
import GaloisForLFunctions.RHTower.Sieve.SquarefreeIndicatorZero
import GaloisForLFunctions.RHTower.Sieve.FinitePowerSumFourier
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Data.ZMod.Units

/-!
# Unconditional squarefree-to-Liouville bilinear transfer for reflected product sums

For `T ≥ 2`, `R : ℕ+`, finite index sets `I, J, Q`, and any complex weight `w : ℕ → ℂ`, let
`reflectedBilinearSeminorm T I J Q w f` be the common-coefficient reflected bilinear seminorm
`sup_{|α_m| ≤ 1, |β_n| ≤ 1} ∑_{q ∈ Q, q > 0} max_{0 ≤ t < T} |∑_{m ∈ I⁺, n ∈ J⁺, mn ≤ t, mn < T, q ∣ T - mn} α_m β_n f(T - mn) w(T - mn)|`,
where `α` and `β` are chosen once uniformly across all root moduli `q ∈ Q` and endpoints `t < T`:

1. `reflectedBilinearSeminorm_dvd_mask_le`: finite additive-character separation on `ZMod (k / g)`
   across `g ∣ gcd(T, k)` decomposes `1_{k ∣ T - m n}` into unit-modulus row and column phases
   independent of `q` and `t`, proving `N_{x ↦ f(x) 1_{k ∣ x}} ≤ τ(gcd(T, k)) · N_f`.
2. `abs_moebius_sub_truncatedLiouville_le`: truncating `μ(x) = λ(x) ∑_{d² ∣ x} μ(d)` at `R` bounds
   the pointwise discrepancy by `squareDivisorTail R x`.
3. `squareMaskCost_le`: `C_R(T) := ∑_{1 ≤ d ≤ R} |μ(d)| τ(gcd(T, d²)) ≤ R · H_R²`.
4. `reflectedBilinearSeminorm_moebius_le_liouville` and
   `reflectedBilinearSeminorm_moebius_singleton_le_liouville`: combining the mask bound with fixed
   fourth and second divisor moments and the uniform square-divisor tail second moment proves
   `N_μ ≤ C_R(T) · N_λ + √8 · A_w · T · H_T^(15/2) / √R` for general root sets `Q`, and replaces
   `H_T^(15/2)` by `H_T^(3/2)` at `Q = {1}`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical NNReal ComplexConjugate

noncomputable section
set_option autoImplicit false

/-! ## Harmonic sums, mask cost, and the common-coefficient reflected bilinear seminorm -/

/-- Real harmonic number `H_X = ∑_{1 ≤ j ≤ X} 1 / j`. -/
def harmonicReal (X : ℕ) : ℝ :=
  ((harmonic X : ℚ) : ℝ)

theorem harmonicReal_nonneg (X : ℕ) : 0 ≤ harmonicReal X := by
  simpa [harmonicReal] using RHTower.Sieve.harmonic_cast_mono (Nat.zero_le X)

theorem harmonicReal_eq_sum_Icc (X : ℕ) :
    harmonicReal X = ∑ j ∈ Icc 1 X, (1 : ℝ) / (j : ℝ) := by
  unfold harmonicReal
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [one_div]

/-- Non-unit square-congruence mask cost `C_R(T) = ∑_{1 ≤ d ≤ R} |μ(d)| τ(gcd(T, d²))`. -/
def squareMaskCost (R T : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 R, |(moebius d : ℝ)| * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ)

theorem squareMaskCost_nonneg (R T : ℕ) : 0 ≤ squareMaskCost R T :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- Maximum modulus `A_w = max_{1 ≤ x ≤ T - 1} ‖w(x)‖` of a weight on `[1, T - 1]`. -/
def maxWeightNorm (T : ℕ) (w : ℕ → ℂ) : ℝ :=
  (((Icc 1 (T - 1)).sup (fun x => ‖w x‖₊)) : ℝ)

theorem maxWeightNorm_nonneg (T : ℕ) (w : ℕ → ℂ) : 0 ≤ maxWeightNorm T w :=
  NNReal.coe_nonneg _

theorem norm_le_maxWeightNorm {T x : ℕ} (w : ℕ → ℂ) (hx : x ∈ Icc 1 (T - 1)) :
    ‖w x‖ ≤ maxWeightNorm T w :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y => ‖w y‖₊) hx)

/-- Reflected bilinear sum `∑_{m ∈ I⁺, n ∈ J⁺, mn ≤ t, mn < T, q ∣ T - mn} α_m β_n f(T - mn) w(T - mn)`. -/
def reflectedBilinearSum (T : ℕ) (I J : Finset ℕ) (w f α β : ℕ → ℂ) (q t : ℕ) : ℂ :=
  ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
    if m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n then
      α m * β n * f (T - m * n) * w (T - m * n)
    else 0

/-- Common-coefficient root-sum / endpoint-maximum objective across `q ∈ Q⁺` and `0 ≤ t < T`. -/
def reflectedRootMaxSum (T : ℕ) (I J Q : Finset ℕ) (w f α β : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Q.filter (0 < ·),
    (((range T).sup (fun t => ‖reflectedBilinearSum T I J w f α β q t‖₊)) : ℝ)

theorem reflectedRootMaxSum_nonneg (T : ℕ) (I J Q : Finset ℕ) (w f α β : ℕ → ℂ) :
    0 ≤ reflectedRootMaxSum T I J Q w f α β :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

/-- Common-coefficient reflected bilinear seminorm `N_f`. -/
def reflectedBilinearSeminorm (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ) : ℝ :=
  sSup {y : ℝ | ∃ α β : ℕ → ℂ,
    (∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1) ∧
    (∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) ∧
    y = reflectedRootMaxSum T I J Q w f α β}

private lemma reflectedBilinearSeminorm_set_nonempty (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ) :
    {y : ℝ | ∃ α β : ℕ → ℂ,
      (∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1) ∧
      (∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) ∧
      y = reflectedRootMaxSum T I J Q w f α β}.Nonempty :=
  ⟨reflectedRootMaxSum T I J Q w f 0 0, 0, 0,
    fun _ _ => by simp, fun _ _ => by simp, rfl⟩

private lemma reflectedRootMaxSum_trivial_bound (T : ℕ) (I J Q : Finset ℕ) (w f α β : ℕ → ℂ)
    (hα : ∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) :
    reflectedRootMaxSum T I J Q w f α β ≤
      ((Q.filter (0 < ·)).card : ℝ) *
        ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
          ‖f (T - m * n)‖ * ‖w (T - m * n)‖ := by
  let M : ℝ := ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
    ‖f (T - m * n)‖ * ‖w (T - m * n)‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hqt : ∀ q t : ℕ, ‖reflectedBilinearSum T I J w f α β q t‖ ≤ M := by
    intro q t
    unfold reflectedBilinearSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖α m‖ * ‖β n‖ ≤ 1 := by
        simpa using mul_le_mul (hα m hm) (hβ n hn) (norm_nonneg _) zero_le_one
      calc
        ‖α m‖ * ‖β n‖ * ‖f (T - m * n)‖ * ‖w (T - m * n)‖
          = (‖α m‖ * ‖β n‖) * (‖f (T - m * n)‖ * ‖w (T - m * n)‖) := by ring
        _ ≤ 1 * (‖f (T - m * n)‖ * ‖w (T - m * n)‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ‖f (T - m * n)‖ * ‖w (T - m * n)‖ := one_mul _
    · rw [norm_zero]; positivity
  unfold reflectedRootMaxSum
  calc
    (∑ q ∈ Q.filter (0 < ·),
        (((range T).sup (fun t => ‖reflectedBilinearSum T I J w f α β q t‖₊)) : ℝ))
      ≤ ∑ _q ∈ Q.filter (0 < ·), M := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hsup : (range T).sup (fun t => ‖reflectedBilinearSum T I J w f α β q t‖₊) ≤
            Real.toNNReal M := by
          refine Finset.sup_le fun t _ => ?_
          exact (Real.le_toNNReal_iff_coe_le hM_nn).mpr (hqt q t)
        exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal M hM_nn)
    _ = ((Q.filter (0 < ·)).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma reflectedBilinearSeminorm_set_bddAbove (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ) :
    BddAbove {y : ℝ | ∃ α β : ℕ → ℂ,
      (∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1) ∧
      (∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) ∧
      y = reflectedRootMaxSum T I J Q w f α β} := by
  refine ⟨((Q.filter (0 < ·)).card : ℝ) *
    ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
      ‖f (T - m * n)‖ * ‖w (T - m * n)‖, ?_⟩
  rintro y ⟨α, β, hα, hβ, rfl⟩
  exact reflectedRootMaxSum_trivial_bound T I J Q w f α β hα hβ

theorem reflectedRootMaxSum_le_seminorm (T : ℕ) (I J Q : Finset ℕ) (w f α β : ℕ → ℂ)
    (hα : ∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1)
    (hβ : ∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) :
    reflectedRootMaxSum T I J Q w f α β ≤ reflectedBilinearSeminorm T I J Q w f :=
  le_csSup (reflectedBilinearSeminorm_set_bddAbove T I J Q w f) ⟨α, β, hα, hβ, rfl⟩

theorem reflectedBilinearSeminorm_nonneg (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ) :
    0 ≤ reflectedBilinearSeminorm T I J Q w f :=
  (reflectedRootMaxSum_nonneg T I J Q w f 0 0).trans
    (reflectedRootMaxSum_le_seminorm T I J Q w f 0 0 (fun _ _ => by simp) (fun _ _ => by simp))

theorem reflectedBilinearSeminorm_le_of_forall (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ)
    {B : ℝ}
    (hB : ∀ α β : ℕ → ℂ,
      (∀ m ∈ I.filter (0 < ·), ‖α m‖ ≤ 1) →
      (∀ n ∈ J.filter (0 < ·), ‖β n‖ ≤ 1) →
      reflectedRootMaxSum T I J Q w f α β ≤ B) :
    reflectedBilinearSeminorm T I J Q w f ≤ B := by
  apply csSup_le (reflectedBilinearSeminorm_set_nonempty T I J Q w f)
  rintro y ⟨α, β, hα, hβ, rfl⟩
  exact hB α β hα hβ

private lemma sup_nnnorm_le_of_forall {S : Finset ℕ} {g : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ t ∈ S, ‖g t‖ ≤ B) :
    ((S.sup (fun t => ‖g t‖₊)) : ℝ) ≤ B := by
  have hsup : S.sup (fun t => ‖g t‖₊) ≤ Real.toNNReal B :=
    Finset.sup_le fun t ht => (Real.le_toNNReal_iff_coe_le hB).mpr (hle t ht)
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal B hB)

private lemma le_sup_nnnorm {S : Finset ℕ} (g : ℕ → ℂ) {t : ℕ} (ht : t ∈ S) :
    ‖g t‖ ≤ ((S.sup (fun u => ‖g u‖₊)) : ℝ) :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun u => ‖g u‖₊) ht)

theorem reflectedBilinearSeminorm_zero (T : ℕ) (I J Q : Finset ℕ) (w : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w 0 = 0 := by
  apply le_antisymm _ (reflectedBilinearSeminorm_nonneg T I J Q w 0)
  refine reflectedBilinearSeminorm_le_of_forall T I J Q w 0 fun α β _ _ => ?_
  unfold reflectedRootMaxSum
  refine (Finset.sum_eq_zero fun q _ => ?_).le
  have h0 : ∀ t : ℕ, reflectedBilinearSum T I J w 0 α β q t = 0 := fun t => by
    simp [reflectedBilinearSum]
  simp [h0]

theorem reflectedBilinearSeminorm_add_le (T : ℕ) (I J Q : Finset ℕ) (w f₁ f₂ : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w (fun x => f₁ x + f₂ x) ≤
      reflectedBilinearSeminorm T I J Q w f₁ + reflectedBilinearSeminorm T I J Q w f₂ := by
  refine reflectedBilinearSeminorm_le_of_forall T I J Q w _ fun α β hα hβ => ?_
  calc
    reflectedRootMaxSum T I J Q w (fun x => f₁ x + f₂ x) α β
      ≤ reflectedRootMaxSum T I J Q w f₁ α β + reflectedRootMaxSum T I J Q w f₂ α β := by
        unfold reflectedRootMaxSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun q _ => ?_
        apply sup_nnnorm_le_of_forall (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
        intro t ht
        have hsum : reflectedBilinearSum T I J w (fun x => f₁ x + f₂ x) α β q t =
            reflectedBilinearSum T I J w f₁ α β q t +
              reflectedBilinearSum T I J w f₂ α β q t := by
          unfold reflectedBilinearSum
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · ring
          · simp
        rw [hsum]
        exact (norm_add_le _ _).trans
          (add_le_add (le_sup_nnnorm _ ht) (le_sup_nnnorm _ ht))
    _ ≤ reflectedBilinearSeminorm T I J Q w f₁ + reflectedBilinearSeminorm T I J Q w f₂ :=
        add_le_add (reflectedRootMaxSum_le_seminorm T I J Q w f₁ α β hα hβ)
          (reflectedRootMaxSum_le_seminorm T I J Q w f₂ α β hα hβ)

theorem reflectedBilinearSeminorm_const_mul_le (T : ℕ) (I J Q : Finset ℕ) (w f : ℕ → ℂ) (c : ℂ) :
    reflectedBilinearSeminorm T I J Q w (fun x => c * f x) ≤
      ‖c‖ * reflectedBilinearSeminorm T I J Q w f := by
  refine reflectedBilinearSeminorm_le_of_forall T I J Q w _ fun α β hα hβ => ?_
  calc
    reflectedRootMaxSum T I J Q w (fun x => c * f x) α β
      ≤ ‖c‖ * reflectedRootMaxSum T I J Q w f α β := by
        unfold reflectedRootMaxSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        apply sup_nnnorm_le_of_forall (mul_nonneg (norm_nonneg c) (NNReal.coe_nonneg _))
        intro t ht
        have hcmul : reflectedBilinearSum T I J w (fun x => c * f x) α β q t =
            c * reflectedBilinearSum T I J w f α β q t := by
          unfold reflectedBilinearSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · ring
          · simp
        rw [hcmul, norm_mul]
        exact mul_le_mul_of_nonneg_left (le_sup_nnnorm _ ht) (norm_nonneg c)
    _ ≤ ‖c‖ * reflectedBilinearSeminorm T I J Q w f :=
        mul_le_mul_of_nonneg_left
          (reflectedRootMaxSum_le_seminorm T I J Q w f α β hα hβ) (norm_nonneg c)

theorem reflectedBilinearSeminorm_finset_sum_le {ι : Type*} (S : Finset ι)
    (T : ℕ) (I J Q : Finset ℕ) (w : ℕ → ℂ) (F : ι → ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w (fun x => ∑ i ∈ S, F i x) ≤
      ∑ i ∈ S, reflectedBilinearSeminorm T I J Q w (F i) := by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (reflectedBilinearSeminorm_zero T I J Q w).le
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (reflectedBilinearSeminorm_add_le T I J Q w (F a) (fun x => ∑ i ∈ s, F i x)).trans
        (add_le_add_left ih _)

/-! ## Section 1: `q`-independent additive-character separation of non-unit congruence masks -/

private lemma norm_stdAddChar_le_one (h : ℕ) [NeZero h] (z : ZMod h) :
    ‖(ZMod.stdAddChar z : ℂ)‖ ≤ 1 := by
  have hmul : (ZMod.stdAddChar z : ℂ) * conj (ZMod.stdAddChar z : ℂ) = 1 := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one]
  have hsq : ‖(ZMod.stdAddChar z : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
    exact_mod_cast hmul
  nlinarith only [hsq, norm_nonneg (ZMod.stdAddChar z : ℂ)]

private lemma dvd_sub_iff_gcd_and_zmod {T k m n : ℕ} (hk : 1 ≤ k) (hmn : m * n < T) :
    let g := Nat.gcd m k
    let h := k / g
    (k ∣ T - m * n) ↔
      (g ∣ T ∧
        ∃ hcop : Nat.Coprime (m / g) h,
          letI : NeZero h :=
            ⟨(Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right m k))
              (Nat.gcd_pos_of_pos_right m hk)).ne'⟩
          (n : ZMod h) =
            ((↑((ZMod.unitOfCoprime (m / g) hcop)⁻¹) : ZMod h) * ((T / g : ℕ) : ZMod h))) := by
  dsimp only
  set g := Nat.gcd m k
  set h := k / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hk
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m k
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right m k
  have hgh : g * h = k := Nat.mul_div_cancel' hg_dvd_k
  have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hk hg_dvd_k) hg_pos
  letI : NeZero h := ⟨hh_pos.ne'⟩
  have hcop : Nat.Coprime (m / g) h := by
    rw [Nat.Coprime, Nat.gcd_div hg_dvd_m hg_dvd_k, Nat.div_self hg_pos]
  have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' hg_dvd_m
  constructor
  · intro hk_dvd
    have hg_sub : g ∣ T - m * n := dvd_trans ⟨h, hgh.symm⟩ hk_dvd
    have hg_mn : g ∣ m * n := dvd_mul_of_dvd_left hg_dvd_m n
    have hg_T : g ∣ T := by
      have hadd := Nat.dvd_add hg_sub hg_mn
      rwa [Nat.sub_add_cancel hmn.le] at hadd
    refine ⟨hg_T, hcop, ?_⟩
    have hT_eq : g * (T / g) = T := Nat.mul_div_cancel' hg_T
    have hmn_div : (m / g) * n ≤ T / g := by
      have hle : g * ((m / g) * n) ≤ g * (T / g) := by
        rw [← mul_assoc, hm_eq, hT_eq]; exact hmn.le
      exact Nat.le_of_mul_le_mul_left hle hg_pos
    have hsub_eq : T - m * n = g * (T / g - (m / g) * n) := by
      rw [Nat.mul_sub_left_distrib, hT_eq, ← mul_assoc, hm_eq]
    rw [← hgh, hsub_eq] at hk_dvd
    have hh_dvd : h ∣ T / g - (m / g) * n := (mul_dvd_mul_iff_left hg_pos.ne').mp hk_dvd
    have hz0 : (((T / g - (m / g) * n : ℕ) : ZMod h)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ h).mpr hh_dvd
    rw [Nat.cast_sub hmn_div, sub_eq_zero, Nat.cast_mul] at hz0
    let u : (ZMod h)ˣ := ZMod.unitOfCoprime (m / g) hcop
    have hu_coe : (u : ZMod h) = ((m / g : ℕ) : ZMod h) := ZMod.coe_unitOfCoprime (m / g) hcop
    have hmul_u : (↑(u⁻¹) : ZMod h) * (T / g : ZMod h) = (n : ZMod h) := by
      rw [← hz0, ← hu_coe, ← mul_assoc, Units.inv_mul, one_mul]
    exact hmul_u.symm
  · rintro ⟨hg_T, hcop', hn_eq⟩
    have hT_eq : g * (T / g) = T := Nat.mul_div_cancel' hg_T
    have hmn_div : (m / g) * n ≤ T / g := by
      have hle : g * ((m / g) * n) ≤ g * (T / g) := by
        rw [← mul_assoc, hm_eq, hT_eq]; exact hmn.le
      exact Nat.le_of_mul_le_mul_left hle hg_pos
    let u : (ZMod h)ˣ := ZMod.unitOfCoprime (m / g) hcop'
    have hu_coe : (u : ZMod h) = ((m / g : ℕ) : ZMod h) := ZMod.coe_unitOfCoprime (m / g) hcop'
    have hz_eq : ((m / g : ℕ) : ZMod h) * (n : ZMod h) = ((T / g : ℕ) : ZMod h) := by
      rw [hn_eq, ← hu_coe, ← mul_assoc, Units.mul_inv, one_mul]
    have hz0 : (((T / g - (m / g) * n : ℕ) : ZMod h)) = 0 := by
      rw [Nat.cast_sub hmn_div, Nat.cast_mul, hz_eq, sub_self]
    have hh_dvd : h ∣ T / g - (m / g) * n := (ZMod.natCast_eq_zero_iff _ h).mp hz0
    have hsub_eq : T - m * n = g * (T / g - (m / g) * n) := by
      rw [Nat.mul_sub_left_distrib, hT_eq, ← mul_assoc, hm_eq]
    rw [← hgh, hsub_eq]
    exact mul_dvd_mul_left g hh_dvd

private lemma sum_sum_sum_swap {α β γ M : Type*} [AddCommMonoid M]
    (A : Finset α) (B : Finset β) (C : Finset γ) (F : α → β → γ → M) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c) =
      ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, F a b c := by
  rw [Finset.sum_congr rfl (fun a (_ : a ∈ A) => Finset.sum_comm)]
  exact Finset.sum_comm

private lemma sum_sum_const_mul_sum_swap {α β ρ M : Type*} [CommSemiring M]
    (A : Finset α) (B : Finset β) (R : Finset ρ) (c : M) (G : ρ → α → β → M) :
    (∑ a ∈ A, ∑ b ∈ B, c * ∑ r ∈ R, G r a b) =
      c * ∑ r ∈ R, ∑ a ∈ A, ∑ b ∈ B, G r a b := by
  have h1 : ∀ a : α, (∑ b ∈ B, c * ∑ r ∈ R, G r a b) =
      c * ∑ b ∈ B, ∑ r ∈ R, G r a b := fun _ => (Finset.mul_sum B _ c).symm
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_sum_sum_swap A B R (fun a b r => G r a b)

/-- **`q`-independent congruence-mask separation `(6)`:** multiplying `f(x)` by `1_{k ∣ x}` (`k ≥ 1`)
multiplies the common-coefficient reflected bilinear seminorm by at most `τ(gcd(T, k))`. -/
theorem reflectedBilinearSeminorm_dvd_mask_le {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k)
    (I J Q : Finset ℕ) (w f : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w (fun x => if k ∣ x then f x else 0) ≤
      ((Nat.gcd T k).divisors.card : ℝ) * reflectedBilinearSeminorm T I J Q w f := by
  have hg0 : Nat.gcd T k ≠ 0 := (Nat.gcd_pos_of_pos_left k hT).ne'
  refine reflectedBilinearSeminorm_le_of_forall T I J Q w _ fun α β hα hβ => ?_
  let Gd : Finset ℕ := (Nat.gcd T k).divisors
  let h_of : ℕ → ℕ := fun g => k / g
  have hh_pos : ∀ g ∈ Gd, 0 < h_of g := by
    intro g hg
    have hgd := Nat.dvd_of_mem_divisors hg
    have hg_dvd_k : g ∣ k := dvd_trans hgd (Nat.gcd_dvd_right T k)
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_k hk
    exact Nat.div_pos (Nat.le_of_dvd hk hg_dvd_k) hg_pos
  let rowPhase : (g : {x // x ∈ Gd}) →
      (letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩; ZMod (h_of g.1)) → ℕ → ℂ :=
    fun g =>
      letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
      fun r m =>
        if hgm : Nat.gcd m k = g.1 then
          have hcop_m : Nat.Coprime (m / g.1) (h_of g.1) := by
            have hg_pos : 0 < g.1 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors g.2)
            have h1 : g.1 ∣ m := hgm ▸ Nat.gcd_dvd_left m k
            have h2 : g.1 ∣ k := hgm ▸ Nat.gcd_dvd_right m k
            rw [Nat.Coprime, h_of, Nat.gcd_div h1 h2, hgm, Nat.div_self hg_pos]
          (ZMod.stdAddChar
            (r * ((↑((ZMod.unitOfCoprime (m / g.1) hcop_m)⁻¹) : ZMod (h_of g.1)) *
              ((T / g.1 : ℕ) : ZMod (h_of g.1)))) : ℂ)
        else 0
  let colPhase : (g : {x // x ∈ Gd}) →
      (letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩; ZMod (h_of g.1)) → ℕ → ℂ :=
    fun g =>
      letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
      fun r n => (ZMod.stdAddChar (-(r * (n : ZMod (h_of g.1)))) : ℂ)
  have hrow_norm : ∀ (g : {x // x ∈ Gd}),
      letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
      ∀ (r : ZMod (h_of g.1)) (m : ℕ), ‖rowPhase g r m‖ ≤ 1 := by
    intro g
    letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
    intro r m
    dsimp only [rowPhase]
    split_ifs
    · exact norm_stdAddChar_le_one (h_of g.1) _
    · simp
  have hcol_norm : ∀ (g : {x // x ∈ Gd}),
      letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
      ∀ (r : ZMod (h_of g.1)) (n : ℕ), ‖colPhase g r n‖ ≤ 1 := by
    intro g
    letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
    intro r n
    exact norm_stdAddChar_le_one (h_of g.1) _
  have hmask_indicator : ∀ (m n : ℕ), m * n < T →
      (if k ∣ T - m * n then (1 : ℂ) else 0) =
        ∑ g ∈ Gd.attach,
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
            ∑ r : ZMod (h_of g.1), rowPhase g r m * colPhase g r n := by
    intro m n hmn
    have hiff := dvd_sub_iff_gcd_and_zmod hk hmn
    by_cases hgT : Nat.gcd m k ∣ T
    · have hmem_g : Nat.gcd m k ∈ Gd :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hgT (Nat.gcd_dvd_right m k), hg0⟩
      let g₀ : {x // x ∈ Gd} := ⟨Nat.gcd m k, hmem_g⟩
      rw [Finset.sum_eq_single g₀]
      · let h := h_of g₀.1
        letI : NeZero h := ⟨(hh_pos g₀.1 g₀.2).ne'⟩
        have hh_ne : ((h : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hh_pos g₀.1 g₀.2).ne'
        have hcop_m : Nat.Coprime (m / g₀.1) h := by
          have hg_pos : 0 < g₀.1 := Nat.gcd_pos_of_pos_right m hk
          rw [Nat.Coprime, Nat.gcd_div (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k),
            Nat.div_self hg_pos]
        let a_gm : ZMod h :=
          (↑((ZMod.unitOfCoprime (m / g₀.1) hcop_m)⁻¹) : ZMod h) * ((T / g₀.1 : ℕ) : ZMod h)
        have hchar_sum :
            (∑ r : ZMod h, rowPhase g₀ r m * colPhase g₀ r n) =
              ∑ r : ZMod h, (ZMod.stdAddChar (r * (a_gm - (n : ZMod h))) : ℂ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [rowPhase, colPhase, g₀]
          rw [dif_pos rfl, ← AddChar.map_add_eq_mul]
          congr 1
          dsimp [a_gm]
          ring
        change (if k ∣ T - m * n then (1 : ℂ) else 0) =
          ((1 : ℂ) / ((h : ℕ) : ℂ)) * ∑ r : ZMod h, rowPhase g₀ r m * colPhase g₀ r n
        rw [hchar_sum, RHTower.Sieve.sum_stdAddChar_mul, sub_eq_zero]
        by_cases hdiv : k ∣ T - m * n
        · obtain ⟨_, _, hn_eq⟩ := hiff.mp hdiv
          have heq_a : a_gm = (n : ZMod h) := hn_eq.symm
          rw [if_pos hdiv, if_pos heq_a]
          field_simp [hh_ne]
        · have hne_a : a_gm ≠ (n : ZMod h) := fun heq =>
            hdiv (hiff.mpr ⟨hgT, hcop_m, heq.symm⟩)
          rw [if_neg hdiv, if_neg hne_a, mul_zero]
      · intro g' _ hne_g
        letI : NeZero (h_of g'.1) := ⟨(hh_pos g'.1 g'.2).ne'⟩
        have hnot : Nat.gcd m k ≠ g'.1 := fun heq => hne_g (Subtype.ext heq.symm)
        have hz : ∀ r : ZMod (h_of g'.1), rowPhase g' r m * colPhase g' r n = 0 := fun r => by
          dsimp only [rowPhase]
          rw [dif_neg hnot, zero_mul]
        simp [hz]
      · intro hnot_mem
        exact absurd (Finset.mem_attach Gd g₀) hnot_mem
    · have hnot_div : ¬ (k ∣ T - m * n) := fun hd => hgT (hiff.mp hd).1
      rw [if_neg hnot_div]
      symm
      refine Finset.sum_eq_zero fun g' _ => ?_
      letI : NeZero (h_of g'.1) := ⟨(hh_pos g'.1 g'.2).ne'⟩
      have hnot : Nat.gcd m k ≠ g'.1 := fun heq =>
        hgT (heq ▸ dvd_trans (Nat.dvd_of_mem_divisors g'.2) (Nat.gcd_dvd_left T k))
      have hz : ∀ r : ZMod (h_of g'.1), rowPhase g' r m * colPhase g' r n = 0 := fun r => by
        dsimp only [rowPhase]
        rw [dif_neg hnot, zero_mul]
      simp [hz]
  -- Pointwise decomposition at every `(q, t)`
  have hsum_decomp : ∀ (q t : ℕ),
      ‖reflectedBilinearSum T I J w (fun x => if k ∣ x then f x else 0) α β q t‖ ≤
        ∑ g ∈ Gd.attach,
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          ((1 : ℝ) / ((h_of g.1 : ℕ) : ℝ)) *
            ∑ r : ZMod (h_of g.1),
              ‖reflectedBilinearSum T I J w f
                (fun m => α m * rowPhase g r m)
                (fun n => β n * colPhase g r n)
                q t‖ := by
    intro q t
    have hid : reflectedBilinearSum T I J w (fun x => if k ∣ x then f x else 0) α β q t =
        ∑ g ∈ Gd.attach,
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
            ∑ r : ZMod (h_of g.1),
              reflectedBilinearSum T I J w f
                (fun m => α m * rowPhase g r m)
                (fun n => β n * colPhase g r n)
                q t := by
      unfold reflectedBilinearSum
      calc
        (∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
            if m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n then
              α m * β n * (if k ∣ T - m * n then f (T - m * n) else 0) * w (T - m * n)
            else 0)
          = ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
              ∑ g ∈ Gd.attach,
                letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
                ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
                  ∑ r : ZMod (h_of g.1),
                    (if m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n then
                      (α m * rowPhase g r m) * (β n * colPhase g r n) *
                        f (T - m * n) * w (T - m * n)
                    else 0) := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
              by_cases hcond : m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n
              · simp only [if_pos hcond]
                have hmk : (if k ∣ T - m * n then f (T - m * n) else 0) =
                    (if k ∣ T - m * n then (1 : ℂ) else 0) * f (T - m * n) := by
                  split_ifs <;> ring
                rw [hmk, hmask_indicator m n hcond.2.1,
                  Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => ?_
                letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
                calc
                  α m * β n *
                      (((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
                        ∑ r : ZMod (h_of g.1), rowPhase g r m * colPhase g r n) *
                      f (T - m * n) * w (T - m * n)
                    = ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
                        ((α m * β n * f (T - m * n) * w (T - m * n)) *
                          ∑ r : ZMod (h_of g.1), rowPhase g r m * colPhase g r n) := by ring
                  _ = ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
                        ∑ r : ZMod (h_of g.1),
                          (α m * rowPhase g r m) * (β n * colPhase g r n) *
                            f (T - m * n) * w (T - m * n) := by
                        congr 1
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun r _ => by ring
              · simp only [if_neg hcond]
                symm
                refine Finset.sum_eq_zero fun g _ => ?_
                letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
                simp
        _ = ∑ g ∈ Gd.attach,
              letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
              ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) *
                ∑ r : ZMod (h_of g.1),
                  ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
                    if m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n then
                      (α m * rowPhase g r m) * (β n * colPhase g r n) *
                        f (T - m * n) * w (T - m * n)
                    else 0 := by
              rw [sum_sum_sum_swap (I.filter (0 < ·)) (J.filter (0 < ·)) Gd.attach]
              refine Finset.sum_congr rfl fun g _ => ?_
              letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
              exact sum_sum_const_mul_sum_swap (I.filter (0 < ·)) (J.filter (0 < ·))
                Finset.univ ((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ)) _
    rw [hid]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
    rw [norm_mul]
    have hnorm_c : ‖((1 : ℂ) / ((h_of g.1 : ℕ) : ℂ))‖ = (1 : ℝ) / ((h_of g.1 : ℕ) : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hnorm_c]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  -- Maximize over `t < T`, then sum over `q ∈ Q.filter (0 < ·)`
  calc
    reflectedRootMaxSum T I J Q w (fun x => if k ∣ x then f x else 0) α β
      ≤ ∑ q ∈ Q.filter (0 < ·),
          ∑ g ∈ Gd.attach,
            letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
            ((1 : ℝ) / ((h_of g.1 : ℕ) : ℝ)) *
              ∑ r : ZMod (h_of g.1),
                (((range T).sup (fun u =>
                  ‖reflectedBilinearSum T I J w f
                    (fun m => α m * rowPhase g r m)
                    (fun n => β n * colPhase g r n) q u‖₊)) : ℝ) := by
        unfold reflectedRootMaxSum
        refine Finset.sum_le_sum fun q _ => ?_
        apply sup_nnnorm_le_of_forall
        · refine Finset.sum_nonneg fun g _ => ?_
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _)
        · intro t ht
          refine (hsum_decomp q t).trans (Finset.sum_le_sum fun g _ => ?_)
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun r _ => le_sup_nnnorm _ ht) (by positivity)
    _ = ∑ g ∈ Gd.attach,
          letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
          ((1 : ℝ) / ((h_of g.1 : ℕ) : ℝ)) *
            ∑ r : ZMod (h_of g.1),
              reflectedRootMaxSum T I J Q w f
                (fun m => α m * rowPhase g r m)
                (fun n => β n * colPhase g r n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
        rw [← Finset.mul_sum]
        congr 1
        unfold reflectedRootMaxSum
        exact Finset.sum_comm
    _ ≤ ∑ g ∈ Gd.attach, reflectedBilinearSeminorm T I J Q w f := by
        refine Finset.sum_le_sum fun g _ => ?_
        letI : NeZero (h_of g.1) := ⟨(hh_pos g.1 g.2).ne'⟩
        have hh_ne : ((h_of g.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hh_pos g.1 g.2).ne'
        have hr_le : ∀ r : ZMod (h_of g.1),
            reflectedRootMaxSum T I J Q w f
              (fun m => α m * rowPhase g r m)
              (fun n => β n * colPhase g r n) ≤
            reflectedBilinearSeminorm T I J Q w f := by
          intro r
          refine reflectedRootMaxSum_le_seminorm T I J Q w f _ _ (fun m hm => ?_) (fun n hn => ?_)
          · rw [norm_mul]
            simpa using mul_le_mul (hα m hm) (hrow_norm g r m) (norm_nonneg _) zero_le_one
          · rw [norm_mul]
            simpa using mul_le_mul (hβ n hn) (hcol_norm g r n) (norm_nonneg _) zero_le_one
        calc
          ((1 : ℝ) / ((h_of g.1 : ℕ) : ℝ)) *
              ∑ r : ZMod (h_of g.1),
                reflectedRootMaxSum T I J Q w f
                  (fun m => α m * rowPhase g r m)
                  (fun n => β n * colPhase g r n)
            ≤ ((1 : ℝ) / ((h_of g.1 : ℕ) : ℝ)) *
                ∑ _r : ZMod (h_of g.1), reflectedBilinearSeminorm T I J Q w f :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hr_le r) (by positivity)
          _ = reflectedBilinearSeminorm T I J Q w f := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
              field_simp [hh_ne]
    _ = ((Nat.gcd T k).divisors.card : ℝ) * reflectedBilinearSeminorm T I J Q w f := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-! ## Section 2: Truncated squarefree expansion of Möbius and mask-cost bound `(3)` -/

/-- Complex-valued Möbius function `n ↦ (μ(n) : ℂ)`. -/
def moebiusComplex (n : ℕ) : ℂ :=
  ((moebius n : ℤ) : ℂ)

/-- Complex-valued Liouville function `n ↦ (λ(n) : ℂ)`. -/
def liouvilleComplex (n : ℕ) : ℂ :=
  ((liouville n : ℤ) : ℂ)

/-- Truncated square-divisor Liouville approximation `λ(x) ∑_{1 ≤ d ≤ R, d² ∣ x} μ(d)`. -/
def truncatedLiouvilleApprox (R x : ℕ) : ℂ :=
  liouvilleComplex x * ∑ d ∈ (Icc 1 R).filter (fun d => d ^ 2 ∣ x), moebiusComplex d

private lemma abs_moebius_le_one (n : ℕ) : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

private lemma norm_moebiusComplex_eq_abs (n : ℕ) :
    ‖moebiusComplex n‖ = |((moebius n : ℤ) : ℝ)| := by
  unfold moebiusComplex
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_liouville_eq_one {n : ℕ} (hn : 1 ≤ n) :
    |((liouville n : ℤ) : ℝ)| = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp [liouville_apply hn0, abs_pow]

private lemma moebius_eq_liouville_mul_sq (n : ℕ) :
    ((moebius n : ℤ) : ℝ) = ((liouville n : ℤ) : ℝ) * ((moebius n : ℤ) : ℝ) ^ 2 := by
  by_cases hn : Squarefree n
  · have heq : ((liouville n : ℤ) : ℝ) = ((moebius n : ℤ) : ℝ) := by
      simp only [liouville_apply hn.ne_zero, moebius_apply_of_squarefree hn]
    rw [heq]
    rcases moebius_eq_or n with h | h | h <;> simp [h]
  · simp [moebius_eq_zero_of_not_squarefree hn]

/-- **Pointwise squarefreeness truncation bound `(9)` (real form):**
`|μ(x) - λ(x) ∑_{1 ≤ d ≤ R, d² ∣ x} μ(d)| ≤ D_R(x)` for every `x ≥ 1`. -/
theorem abs_moebius_sub_truncatedLiouville_le (R : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    |((moebius x : ℤ) : ℝ) -
        ((liouville x : ℤ) : ℝ) *
          ∑ d ∈ (Icc 1 R).filter (fun d => d ^ 2 ∣ x), ((moebius d : ℤ) : ℝ)| ≤
      (squareDivisorTail R x : ℝ) := by
  have hx_pos : 0 < x := hx
  have hunion : (Icc 1 x).filter (fun d => d ^ 2 ∣ x) =
      (Icc 1 R).filter (fun d => d ^ 2 ∣ x) ∪
        (Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x) := by
    ext d
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨⟨hd1, hdx⟩, hdvd⟩
      by_cases hdR : d ≤ R
      · exact Or.inl ⟨⟨hd1, hdR⟩, hdvd⟩
      · exact Or.inr ⟨⟨by omega, hdx⟩, hdvd⟩
    · rintro (⟨⟨hd1, _⟩, hdvd⟩ | ⟨⟨hdR, hdx⟩, hdvd⟩)
      · have hd2 : d ≤ d ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_self d
        exact ⟨⟨hd1, hd2.trans (Nat.le_of_dvd hx_pos hdvd)⟩, hdvd⟩
      · exact ⟨⟨by omega, hdx⟩, hdvd⟩
  have hdisj : Disjoint ((Icc 1 R).filter (fun d => d ^ 2 ∣ x))
      ((Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x)) := by
    rw [Finset.disjoint_filter]
    intro d hd1 hd2
    have h1 := (mem_Icc.mp hd1).2
    have h2 := hd2.1
    have h2' := (mem_Icc.mp h2).1
    omega
  have hdiff : ((moebius x : ℤ) : ℝ) -
      ((liouville x : ℤ) : ℝ) *
        ∑ d ∈ (Icc 1 R).filter (fun d => d ^ 2 ∣ x), ((moebius d : ℤ) : ℝ) =
      ((liouville x : ℤ) : ℝ) *
        ∑ d ∈ (Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x), ((moebius d : ℤ) : ℝ) := by
    rw [moebius_eq_liouville_mul_sq x, RHTower.Sieve.moebius_sq_eq_sum_sq_dvd hx_pos,
      hunion, Finset.sum_union hdisj]
    ring
  rw [hdiff, abs_mul, abs_liouville_eq_one hx, one_mul]
  calc
    |∑ d ∈ (Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x), ((moebius d : ℤ) : ℝ)|
      ≤ ∑ d ∈ (Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x), |((moebius d : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Icc (R + 1) x).filter (fun d => d ^ 2 ∣ x), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_moebius_le_one d
    _ = (squareDivisorTail R x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, squareDivisorTail]

/-- Complex norm form of `(9)`. -/
theorem norm_moebius_sub_truncatedLiouville_le (R : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    ‖moebiusComplex x - truncatedLiouvilleApprox R x‖ ≤ (squareDivisorTail R x : ℝ) := by
  have hcast : moebiusComplex x - truncatedLiouvilleApprox R x =
      ((((moebius x : ℤ) : ℝ) -
        ((liouville x : ℤ) : ℝ) *
          ∑ d ∈ (Icc 1 R).filter (fun d => d ^ 2 ∣ x), ((moebius d : ℤ) : ℝ)) : ℂ) := by
    simp [moebiusComplex, liouvilleComplex, truncatedLiouvilleApprox]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  exact abs_moebius_sub_truncatedLiouville_le R hx

private lemma two_mul_add_one_le_multichoose_three (e : ℕ) :
    2 * e + 1 ≤ (3 : ℕ).multichoose e := by
  induction e with
  | zero => simp
  | succ e ih =>
      have hratio := RHTower.Sieve.multichoose_succ_ratio 3 e (by omega)
      have hmul : (e + 1) * (2 * (e + 1) + 1) ≤ (e + 1) * (3 : ℕ).multichoose (e + 1) := by
        rw [hratio]
        have hscale : (e + 3) * (2 * e + 1) ≤ (e + 3) * (3 : ℕ).multichoose e :=
          Nat.mul_le_mul_left (e + 3) ih
        have hquad : (e + 1) * (2 * (e + 1) + 1) ≤ (e + 3) * (2 * e + 1) := by nlinarith
        exact hquad.trans hscale
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma card_divisors_sq_le_zeta_cube {d : ℕ} (hd : d ≠ 0) :
    (d ^ 2).divisors.card ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) d := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  rw [Nat.card_divisors hd2, Nat.primeFactors_pow d (by decide : 2 ≠ 0),
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3)
      ArithmeticFunction.isMultiplicative_zeta.pow hd,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    RHTower.Sieve.zeta_pow_apply_prime_pow 3 (d.factorization p) p
      (Nat.prime_of_mem_primeFactors hp)]
  exact two_mul_add_one_le_multichoose_three (d.factorization p)

/-- **Unconditional mask-cost bound `(3)`:** `C_R(T) ≤ R · H_R²` for every `R ≥ 1` and `T : ℕ`. -/
theorem squareMaskCost_le {R : ℕ} (hR : 1 ≤ R) (T : ℕ) :
    squareMaskCost R T ≤ (R : ℝ) * (harmonicReal R) ^ 2 := by
  unfold squareMaskCost
  calc
    (∑ d ∈ Icc 1 R, |((moebius d : ℤ) : ℝ)| * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ))
      ≤ ∑ d ∈ Icc 1 R,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) d : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        have hd0 : d ≠ 0 := by omega
        have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
        have hgcd_le : (Nat.gcd T (d ^ 2)).divisors.card ≤ (d ^ 2).divisors.card :=
          Finset.card_le_card (Nat.divisors_subset_of_dvd hd2 (Nat.gcd_dvd_right T (d ^ 2)))
        have hle_nat : (Nat.gcd T (d ^ 2)).divisors.card ≤
            ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) d :=
          hgcd_le.trans (card_divisors_sq_le_zeta_cube hd0)
        have hle_real : ((Nat.gcd T (d ^ 2)).divisors.card : ℝ) ≤
            ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) d : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        calc
          |((moebius d : ℤ) : ℝ)| * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ)
            ≤ 1 * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ) :=
              mul_le_mul_of_nonneg_right (abs_moebius_le_one d) (Nat.cast_nonneg _)
          _ = ((Nat.gcd T (d ^ 2)).divisors.card : ℝ) := one_mul _
          _ ≤ ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 3) d : ℕ) : ℝ) := hle_real
    _ = (RHTower.Sieve.generalizedDivisorNatSum (2 + 1) R : ℝ) := by
        rw [RHTower.Sieve.generalizedDivisorNatSum, Nat.cast_sum]
    _ ≤ (R : ℝ) * (harmonicReal R) ^ 2 := by
        simpa only [harmonicReal] using
          RHTower.Sieve.generalizedDivisorNatSum_cast_le_harmonic 2 R hR

/-! ## Section 3: Main squarefree-to-Liouville bilinear transfer theorems `(2)` -/

private lemma reflectedBilinearSeminorm_truncatedLiouville_le {T : ℕ} (hT : 1 ≤ T) (R : ℕ)
    (I J Q : Finset ℕ) (w : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w (truncatedLiouvilleApprox R) ≤
      squareMaskCost R T * reflectedBilinearSeminorm T I J Q w liouvilleComplex := by
  have hfun : truncatedLiouvilleApprox R =
      fun x => ∑ d ∈ Icc 1 R,
        moebiusComplex d * (if d ^ 2 ∣ x then liouvilleComplex x else 0) := by
    ext x
    unfold truncatedLiouvilleApprox
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hfun]
  calc
    reflectedBilinearSeminorm T I J Q w
        (fun x => ∑ d ∈ Icc 1 R,
          moebiusComplex d * (if d ^ 2 ∣ x then liouvilleComplex x else 0))
      ≤ ∑ d ∈ Icc 1 R,
          reflectedBilinearSeminorm T I J Q w
            (fun x => moebiusComplex d * (if d ^ 2 ∣ x then liouvilleComplex x else 0)) :=
        reflectedBilinearSeminorm_finset_sum_le (Icc 1 R) T I J Q w _
    _ ≤ ∑ d ∈ Icc 1 R,
          (|((moebius d : ℤ) : ℝ)| * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ)) *
            reflectedBilinearSeminorm T I J Q w liouvilleComplex := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        have hd2 : 1 ≤ d ^ 2 := one_le_pow₀ hd1
        calc
          reflectedBilinearSeminorm T I J Q w
              (fun x => moebiusComplex d * (if d ^ 2 ∣ x then liouvilleComplex x else 0))
            ≤ ‖moebiusComplex d‖ *
                reflectedBilinearSeminorm T I J Q w
                  (fun x => if d ^ 2 ∣ x then liouvilleComplex x else 0) :=
              reflectedBilinearSeminorm_const_mul_le T I J Q w _ _
          _ ≤ |((moebius d : ℤ) : ℝ)| *
                (((Nat.gcd T (d ^ 2)).divisors.card : ℝ) *
                  reflectedBilinearSeminorm T I J Q w liouvilleComplex) := by
              rw [norm_moebiusComplex_eq_abs]
              exact mul_le_mul_of_nonneg_left
                (reflectedBilinearSeminorm_dvd_mask_le hT hd2 I J Q w liouvilleComplex)
                (abs_nonneg _)
          _ = (|((moebius d : ℤ) : ℝ)| * ((Nat.gcd T (d ^ 2)).divisors.card : ℝ)) *
                reflectedBilinearSeminorm T I J Q w liouvilleComplex := by ring
    _ = squareMaskCost R T * reflectedBilinearSeminorm T I J Q w liouvilleComplex := by
        rw [← Finset.sum_mul, squareMaskCost]

private lemma card_pairs_sub_eq_le_divisors {T x : ℕ} (hx : x ∈ Icc 1 (T - 1)) (hT : 2 ≤ T)
    (I J : Finset ℕ) :
    ((((I.filter (0 < ·) ×ˢ J.filter (0 < ·)).filter (fun p => p.1 * p.2 < T)).filter
      (fun p => T - p.1 * p.2 = x)).card) ≤ (T - x).divisors.card := by
  obtain ⟨hx1, hxT⟩ := mem_Icc.mp hx
  have hTx_ne : T - x ≠ 0 := by omega
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ hfst => ?_)
  · obtain ⟨hp_lt, hsub⟩ := mem_filter.mp hp
    have hlt : p.1 * p.2 < T := (mem_filter.mp hp_lt).2
    have hmul : p.1 * p.2 = T - x := by omega
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, hTx_ne⟩
  · obtain ⟨hp₁_lt, hsub₁⟩ := mem_filter.mp hp₁
    obtain ⟨hp₂_lt, hsub₂⟩ := mem_filter.mp hp₂
    have hlt₁ : p₁.1 * p₁.2 < T := (mem_filter.mp hp₁_lt).2
    have hlt₂ : p₂.1 * p₂.2 < T := (mem_filter.mp hp₂_lt).2
    have hp₁_pos : 0 < p₁.1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hp₁_lt).1).1).2
    have hm₁ : p₁.1 * p₁.2 = T - x := by omega
    have hm₂ : p₁.1 * p₂.2 = T - x := by rw [hfst]; omega
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hp₁_pos (hm₁.trans hm₂.symm))

private lemma reflectedBilinearSeminorm_error_fiber_le {T : ℕ} (hT : 2 ≤ T) (R : ℕ)
    (I J Q : Finset ℕ) (w : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w
        (fun x => moebiusComplex x - truncatedLiouvilleApprox R x) ≤
      maxWeightNorm T w *
        ∑ x ∈ Icc 1 (T - 1),
          ((((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
            ((T - x).divisors.card : ℝ) *
            (squareDivisorTail R x : ℝ)) := by
  let err : ℕ → ℂ := fun x => moebiusComplex x - truncatedLiouvilleApprox R x
  let P : Finset (ℕ × ℕ) :=
    (I.filter (0 < ·) ×ˢ J.filter (0 < ·)).filter (fun p => p.1 * p.2 < T)
  have hP_mem : ∀ p ∈ P, T - p.1 * p.2 ∈ Icc 1 (T - 1) := by
    intro p hp
    obtain ⟨hprod, hlt⟩ := mem_filter.mp hp
    obtain ⟨hm, hn⟩ := mem_product.mp hprod
    have hm_pos : 0 < p.1 := (mem_filter.mp hm).2
    have hn_pos : 0 < p.2 := (mem_filter.mp hn).2
    have hmn_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hm_pos hn_pos
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  refine reflectedBilinearSeminorm_le_of_forall T I J Q w err fun α β hα hβ => ?_
  have hqt : ∀ q t : ℕ,
      ‖reflectedBilinearSum T I J w err α β q t‖ ≤
        maxWeightNorm T w *
          ∑ x ∈ Icc 1 (T - 1),
            if q ∣ x then
              ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ)
            else 0 := by
    intro q t
    let G : ℕ → ℝ := fun x =>
      if q ∣ x then maxWeightNorm T w * (squareDivisorTail R x : ℝ) else 0
    have hG_nn : ∀ x : ℕ, 0 ≤ G x := fun x => by
      dsimp only [G]
      split_ifs
      · exact mul_nonneg (maxWeightNorm_nonneg T w) (Nat.cast_nonneg _)
      · exact le_rfl
    have hstep1 : ‖reflectedBilinearSum T I J w err α β q t‖ ≤
        ∑ p ∈ P, G (T - p.1 * p.2) := by
      unfold reflectedBilinearSum
      refine (norm_sum_le _ _).trans ?_
      calc
        (∑ m ∈ I.filter (0 < ·),
            ‖∑ n ∈ J.filter (0 < ·),
              if m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n then
                α m * β n * err (T - m * n) * w (T - m * n)
              else 0‖)
          ≤ ∑ m ∈ I.filter (0 < ·), ∑ n ∈ J.filter (0 < ·),
              if m * n < T then G (T - m * n) else 0 := by
            refine Finset.sum_le_sum fun m hm =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            by_cases hlt : m * n < T
            · rw [if_pos hlt]
              by_cases hcond : m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n
              · rw [if_pos hcond, norm_mul, norm_mul, norm_mul]
                have hp_mem : (m, n) ∈ P :=
                  mem_filter.mpr ⟨mem_product.mpr ⟨hm, hn⟩, hlt⟩
                have hx_mem : T - m * n ∈ Icc 1 (T - 1) := hP_mem (m, n) hp_mem
                have hx1 : 1 ≤ T - m * n := (mem_Icc.mp hx_mem).1
                have h1 : ‖α m‖ * ‖β n‖ ≤ 1 := by
                  simpa using mul_le_mul (hα m hm) (hβ n hn) (norm_nonneg _) zero_le_one
                have hw_le : ‖w (T - m * n)‖ ≤ maxWeightNorm T w :=
                  norm_le_maxWeightNorm w hx_mem
                have herr_le : ‖err (T - m * n)‖ ≤ (squareDivisorTail R (T - m * n) : ℝ) :=
                  norm_moebius_sub_truncatedLiouville_le R hx1
                dsimp only [G]
                rw [if_pos hcond.2.2]
                calc
                  ‖α m‖ * ‖β n‖ * ‖err (T - m * n)‖ * ‖w (T - m * n)‖
                    = (‖α m‖ * ‖β n‖) * (‖w (T - m * n)‖ * ‖err (T - m * n)‖) := by ring
                  _ ≤ 1 * (maxWeightNorm T w * (squareDivisorTail R (T - m * n) : ℝ)) :=
                      mul_le_mul h1
                        (mul_le_mul hw_le herr_le (norm_nonneg _) (maxWeightNorm_nonneg T w))
                        (by positivity) zero_le_one
                  _ = maxWeightNorm T w * (squareDivisorTail R (T - m * n) : ℝ) := one_mul _
              · rw [if_neg hcond, norm_zero]
                exact hG_nn _
            · have hcond : ¬ (m * n ≤ t ∧ m * n < T ∧ q ∣ T - m * n) := fun h => hlt h.2.1
              rw [if_neg hcond, if_neg hlt, norm_zero]
        _ = ∑ p ∈ P, G (T - p.1 * p.2) := by
            rw [← Finset.sum_product', ← Finset.sum_filter]
    refine hstep1.trans ?_
    have hfiber : (∑ p ∈ P, G (T - p.1 * p.2)) =
        ∑ x ∈ Icc 1 (T - 1),
          (((P.filter (fun p => T - p.1 * p.2 = x)).card : ℝ) * G x) := by
      have hite : ∀ p ∈ P, G (T - p.1 * p.2) =
          ∑ x ∈ Icc 1 (T - 1), if T - p.1 * p.2 = x then G x else 0 := fun p hp => by
        rw [Finset.sum_ite_eq' (Icc 1 (T - 1)) (T - p.1 * p.2) G, if_pos (hP_mem p hp)]
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hcard : ((P.filter (fun p => T - p.1 * p.2 = x)).card : ℝ) ≤
        ((T - x).divisors.card : ℝ) := by
      exact_mod_cast card_pairs_sub_eq_le_divisors hx hT I J
    calc
      ((P.filter (fun p => T - p.1 * p.2 = x)).card : ℝ) * G x
        ≤ ((T - x).divisors.card : ℝ) * G x :=
          mul_le_mul_of_nonneg_right hcard (hG_nn x)
      _ = maxWeightNorm T w *
            (if q ∣ x then ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ) else 0) := by
          dsimp only [G]
          split_ifs <;> ring
  unfold reflectedRootMaxSum
  calc
    (∑ q ∈ Q.filter (0 < ·),
        (((range T).sup (fun t => ‖reflectedBilinearSum T I J w err α β q t‖₊)) : ℝ))
      ≤ ∑ q ∈ Q.filter (0 < ·),
          maxWeightNorm T w *
            ∑ x ∈ Icc 1 (T - 1),
              if q ∣ x then
                ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ)
              else 0 := by
        refine Finset.sum_le_sum fun q _ => ?_
        apply sup_nnnorm_le_of_forall
        · exact mul_nonneg (maxWeightNorm_nonneg T w)
            (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
        · intro t _
          exact hqt q t
    _ = maxWeightNorm T w *
          ∑ x ∈ Icc 1 (T - 1),
            ((((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
              ((T - x).divisors.card : ℝ) *
              (squareDivisorTail R x : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring

private lemma sum_Icc_sub_one_reflect {M : Type*} [AddCommMonoid M] {T : ℕ} (hT : 2 ≤ T)
    (F : ℕ → M) :
    (∑ x ∈ Icc 1 (T - 1), F (T - x)) = ∑ x ∈ Icc 1 (T - 1), F x := by
  refine Finset.sum_bij' (fun x _ => T - x) (fun x _ => T - x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    have h2 := (mem_Icc.mp hx).2
    omega
  · intro x hx
    have h2 := (mem_Icc.mp hx).2
    omega
  · intro _ _; rfl

private lemma sum_divisors_pow_Icc_sub_one_le (K : ℕ) {T : ℕ} (hT : 2 ≤ T) :
    (∑ x ∈ Icc 1 (T - 1), (x.divisors.card : ℝ) ^ K) ≤
      (T : ℝ) * (harmonicReal T) ^ (2 ^ K - 1) := by
  have hpow : 2 ^ K - 1 + 1 = 2 ^ K := by
    have := Nat.one_le_two_pow (n := K)
    omega
  have hsub : Icc 1 (T - 1) ⊆ Icc 1 T := Finset.Icc_subset_Icc_right (by omega)
  calc
    (∑ x ∈ Icc 1 (T - 1), (x.divisors.card : ℝ) ^ K)
      ≤ ∑ x ∈ Icc 1 T, (x.divisors.card : ℝ) ^ K :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ Icc 1 T,
          ((((ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ (2 ^ K)) x : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx1 := (mem_Icc.mp hx).1
        exact_mod_cast RHTower.Sieve.card_divisors_pow_le_zeta_pow K x (by omega)
    _ = (RHTower.Sieve.generalizedDivisorNatSum (2 ^ K) T : ℝ) := by
        rw [RHTower.Sieve.generalizedDivisorNatSum, Nat.cast_sum]
    _ ≤ (T : ℝ) * (harmonicReal T) ^ (2 ^ K - 1) := by
        simpa only [hpow, harmonicReal] using
          RHTower.Sieve.generalizedDivisorNatSum_cast_le_harmonic (2 ^ K - 1) T (by omega)

private lemma sum_weighted_squareDivisorTail_le {T : ℕ} (hT : 2 ≤ T) (R : ℕ+)
    (M : ℕ → ℝ) (m : ℕ)
    (hM_nn : ∀ x ∈ Icc 1 (T - 1), 0 ≤ M x)
    (hM_sq : (∑ x ∈ Icc 1 (T - 1), (M x) ^ 2) ≤ (T : ℝ) * (harmonicReal T) ^ m) :
    (∑ x ∈ Icc 1 (T - 1), M x * (squareDivisorTail R x : ℝ)) ≤
      Real.sqrt 8 * (T : ℝ) * (harmonicReal T) ^ ((m : ℝ) / 2) / Real.sqrt (R : ℕ) := by
  let S : ℝ := ∑ x ∈ Icc 1 (T - 1), M x * (squareDivisorTail R x : ℝ)
  let B : ℝ := Real.sqrt 8 * (T : ℝ) * (harmonicReal T) ^ ((m : ℝ) / 2) / Real.sqrt (R : ℕ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x hx =>
    mul_nonneg (hM_nn x hx) (Nat.cast_nonneg _)
  have hH_nn : 0 ≤ harmonicReal T := harmonicReal_nonneg T
  have hR_pos : (0 : ℝ) < (R : ℕ) := Nat.cast_pos.mpr R.pos
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg hH_nn _))
      (Real.sqrt_nonneg _)
  have htail : (∑ x ∈ Icc 1 (T - 1), (squareDivisorTail R x : ℝ) ^ 2) ≤
      8 * (T : ℝ) / (R : ℕ) := by
    have h1 := sum_squareDivisorTail_sq_le R (T - 1)
    have hle : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
    exact h1.trans (div_le_div_of_nonneg_right (by linarith only [hle]) hR_pos.le)
  have hB_sq : B ^ 2 = 8 * (T : ℝ) ^ 2 * (harmonicReal T) ^ m / (R : ℕ) := by
    dsimp only [B]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hR_pos.le]
    have hrpow : ((harmonicReal T) ^ ((m : ℝ) / 2)) ^ (2 : ℕ) = (harmonicReal T) ^ m := by
      rw [← Real.rpow_natCast ((harmonicReal T) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hH_nn]
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    rw [hrpow]
  have hS_sq : S ^ 2 ≤ B ^ 2 := by
    calc
      S ^ 2 ≤ (∑ x ∈ Icc 1 (T - 1), (M x) ^ 2) *
                (∑ x ∈ Icc 1 (T - 1), (squareDivisorTail R x : ℝ) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (T - 1)) M
                (fun x => (squareDivisorTail R x : ℝ))
      _ ≤ ((T : ℝ) * (harmonicReal T) ^ m) * (8 * (T : ℝ) / (R : ℕ)) :=
            mul_le_mul hM_sq htail
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hH_nn m))
      _ = 8 * (T : ℝ) ^ 2 * (harmonicReal T) ^ m / (R : ℕ) := by ring
      _ = B ^ 2 := hB_sq.symm
  nlinarith only [hS_sq, hS_nn, hB_nn]

/-- **Unconditional squarefree-to-Liouville bilinear transfer `(2)` (general root set `Q`):**
for every `T ≥ 2`, `R : ℕ+`, finite index sets `I, J, Q`, and complex weight `w : ℕ → ℂ`,
`N_μ ≤ C_R(T) · N_λ + √8 · A_w · T · H_T^(15/2) / √R`. -/
theorem reflectedBilinearSeminorm_moebius_le_liouville {T : ℕ} (hT : 2 ≤ T) (R : ℕ+)
    (I J Q : Finset ℕ) (w : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J Q w moebiusComplex ≤
      squareMaskCost R T * reflectedBilinearSeminorm T I J Q w liouvilleComplex +
        Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
          (harmonicReal T) ^ ((15 : ℝ) / 2) / Real.sqrt (R : ℕ) := by
  let err : ℕ → ℂ := fun x => moebiusComplex x - truncatedLiouvilleApprox R x
  have hdecomp : moebiusComplex = fun x => truncatedLiouvilleApprox R x + err x := by
    ext x; dsimp only [err]; ring
  have hmain := reflectedBilinearSeminorm_truncatedLiouville_le (by omega : 1 ≤ T) R I J Q w
  have herr_fiber := reflectedBilinearSeminorm_error_fiber_le hT R I J Q w
  have hM4 : (∑ x ∈ Icc 1 (T - 1),
      (((T - x).divisors.card : ℝ) * (x.divisors.card : ℝ)) ^ 2) ≤
      (T : ℝ) * (harmonicReal T) ^ 15 := by
    let U : ℝ := (T : ℝ) * (harmonicReal T) ^ 15
    have hU_nn : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (harmonicReal_nonneg T) 15)
    have hright : (∑ x ∈ Icc 1 (T - 1), (x.divisors.card : ℝ) ^ 4) ≤ U := by
      simpa [U] using sum_divisors_pow_Icc_sub_one_le 4 hT
    have hleft : (∑ x ∈ Icc 1 (T - 1), ((T - x).divisors.card : ℝ) ^ 4) ≤ U := by
      rw [sum_Icc_sub_one_reflect hT (fun y => (y.divisors.card : ℝ) ^ 4)]
      exact hright
    let S4 : ℝ := ∑ x ∈ Icc 1 (T - 1),
      ((T - x).divisors.card : ℝ) ^ 2 * (x.divisors.card : ℝ) ^ 2
    have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ => by positivity
    have hcs : S4 ^ 2 ≤ U ^ 2 := by
      calc
        S4 ^ 2 ≤ (∑ x ∈ Icc 1 (T - 1), (((T - x).divisors.card : ℝ) ^ 2) ^ 2) *
                  (∑ x ∈ Icc 1 (T - 1), ((x.divisors.card : ℝ) ^ 2) ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (T - 1))
                  (fun x => ((T - x).divisors.card : ℝ) ^ 2)
                  (fun x => (x.divisors.card : ℝ) ^ 2)
        _ = (∑ x ∈ Icc 1 (T - 1), ((T - x).divisors.card : ℝ) ^ 4) *
              (∑ x ∈ Icc 1 (T - 1), (x.divisors.card : ℝ) ^ 4) := by
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ U * U := mul_le_mul hleft hright
              (Finset.sum_nonneg fun _ _ => by positivity) hU_nn
        _ = U ^ 2 := (sq U).symm
    have hS4_le : S4 ≤ U := by nlinarith only [hcs, hS4_nn, hU_nn]
    refine (le_of_eq ?_).trans hS4_le
    dsimp only [S4]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have herr_le : reflectedBilinearSeminorm T I J Q w err ≤
      Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
        (harmonicReal T) ^ ((15 : ℝ) / 2) / Real.sqrt (R : ℕ) := by
    refine herr_fiber.trans ?_
    have hstep :
        (∑ x ∈ Icc 1 (T - 1),
          ((((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
            ((T - x).divisors.card : ℝ) *
            (squareDivisorTail R x : ℝ))) ≤
        ∑ x ∈ Icc 1 (T - 1),
          (((T - x).divisors.card : ℝ) * (x.divisors.card : ℝ)) *
            (squareDivisorTail R x : ℝ) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hx0 : x ≠ 0 := by have := (mem_Icc.mp hx).1; omega
      have hsub : (Q.filter (0 < ·)).filter (· ∣ x) ⊆ x.divisors := by
        intro q hq
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, hx0⟩
      have hq_le : (((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) ≤ (x.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      calc
        (((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
            ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ)
          = (((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
              (((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ)) := by ring
        _ ≤ (x.divisors.card : ℝ) *
              (((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ)) :=
              mul_le_mul_of_nonneg_right hq_le (by positivity)
        _ = (((T - x).divisors.card : ℝ) * (x.divisors.card : ℝ)) *
              (squareDivisorTail R x : ℝ) := by ring
    have hcs2 := sum_weighted_squareDivisorTail_le hT R
      (fun x => ((T - x).divisors.card : ℝ) * (x.divisors.card : ℝ)) 15
      (fun _ _ => by positivity) hM4
    calc
      maxWeightNorm T w *
          ∑ x ∈ Icc 1 (T - 1),
            ((((Q.filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
              ((T - x).divisors.card : ℝ) *
              (squareDivisorTail R x : ℝ))
        ≤ maxWeightNorm T w *
            (Real.sqrt 8 * (T : ℝ) * (harmonicReal T) ^ ((15 : ℝ) / 2) / Real.sqrt (R : ℕ)) :=
          mul_le_mul_of_nonneg_left (hstep.trans hcs2) (maxWeightNorm_nonneg T w)
      _ = Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
            (harmonicReal T) ^ ((15 : ℝ) / 2) / Real.sqrt (R : ℕ) := by ring
  rw [hdecomp]
  exact (reflectedBilinearSeminorm_add_le T I J Q w _ _).trans (add_le_add hmain herr_le)

/-- **Unconditional squarefree-to-Liouville bilinear transfer `(2)` at `Q = {1}`:**
omitting root-divisor multiplicity replaces `H_T^(15/2)` by `H_T^(3/2)`. -/
theorem reflectedBilinearSeminorm_moebius_singleton_le_liouville {T : ℕ} (hT : 2 ≤ T) (R : ℕ+)
    (I J : Finset ℕ) (w : ℕ → ℂ) :
    reflectedBilinearSeminorm T I J ({1} : Finset ℕ) w moebiusComplex ≤
      squareMaskCost R T *
          reflectedBilinearSeminorm T I J ({1} : Finset ℕ) w liouvilleComplex +
        Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
          (harmonicReal T) ^ ((3 : ℝ) / 2) / Real.sqrt (R : ℕ) := by
  let err : ℕ → ℂ := fun x => moebiusComplex x - truncatedLiouvilleApprox R x
  have hdecomp : moebiusComplex = fun x => truncatedLiouvilleApprox R x + err x := by
    ext x; dsimp only [err]; ring
  have hmain := reflectedBilinearSeminorm_truncatedLiouville_le
    (by omega : 1 ≤ T) R I J ({1} : Finset ℕ) w
  have herr_fiber := reflectedBilinearSeminorm_error_fiber_le hT R I J ({1} : Finset ℕ) w
  have hM2 : (∑ x ∈ Icc 1 (T - 1), ((T - x).divisors.card : ℝ) ^ 2) ≤
      (T : ℝ) * (harmonicReal T) ^ 3 := by
    rw [sum_Icc_sub_one_reflect hT (fun y => (y.divisors.card : ℝ) ^ 2)]
    simpa using sum_divisors_pow_Icc_sub_one_le 2 hT
  have herr_le : reflectedBilinearSeminorm T I J ({1} : Finset ℕ) w err ≤
      Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
        (harmonicReal T) ^ ((3 : ℝ) / 2) / Real.sqrt (R : ℕ) := by
    refine herr_fiber.trans ?_
    have hstep :
        (∑ x ∈ Icc 1 (T - 1),
          ((((({1} : Finset ℕ).filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
            ((T - x).divisors.card : ℝ) *
            (squareDivisorTail R x : ℝ))) ≤
        ∑ x ∈ Icc 1 (T - 1),
          ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hsub : ((({1} : Finset ℕ).filter (0 < ·)).filter (· ∣ x)) ⊆ ({1} : Finset ℕ) :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hq_le : (((({1} : Finset ℕ).filter (0 < ·)).filter (· ∣ x)).card : ℝ) ≤ 1 := by
        have hc := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hc
        exact_mod_cast hc
      calc
        ((((({1} : Finset ℕ).filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
            ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ))
          ≤ 1 * ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hq_le (Nat.cast_nonneg _))
                (Nat.cast_nonneg _)
        _ = ((T - x).divisors.card : ℝ) * (squareDivisorTail R x : ℝ) := by ring
    have hcs2 := sum_weighted_squareDivisorTail_le hT R
      (fun x => ((T - x).divisors.card : ℝ)) 3
      (fun _ _ => Nat.cast_nonneg _) hM2
    calc
      maxWeightNorm T w *
          ∑ x ∈ Icc 1 (T - 1),
            ((((({1} : Finset ℕ).filter (0 < ·)).filter (· ∣ x)).card : ℝ) *
              ((T - x).divisors.card : ℝ) *
              (squareDivisorTail R x : ℝ))
        ≤ maxWeightNorm T w *
            (Real.sqrt 8 * (T : ℝ) * (harmonicReal T) ^ ((3 : ℝ) / 2) / Real.sqrt (R : ℕ)) :=
          mul_le_mul_of_nonneg_left (hstep.trans hcs2) (maxWeightNorm_nonneg T w)
      _ = Real.sqrt 8 * maxWeightNorm T w * (T : ℝ) *
            (harmonicReal T) ^ ((3 : ℝ) / 2) / Real.sqrt (R : ℕ) := by ring
  rw [hdecomp]
  exact (reflectedBilinearSeminorm_add_le T I J ({1} : Finset ℕ) w _ _).trans
    (add_le_add hmain herr_le)

end
end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.reflectedBilinearSeminorm_dvd_mask_le
#print axioms GaloisForLFunctions.Goldbach.Parity.abs_moebius_sub_truncatedLiouville_le
#print axioms GaloisForLFunctions.Goldbach.Parity.norm_moebius_sub_truncatedLiouville_le
#print axioms GaloisForLFunctions.Goldbach.Parity.squareMaskCost_le
#print axioms GaloisForLFunctions.Goldbach.Parity.reflectedBilinearSeminorm_moebius_le_liouville
#print axioms GaloisForLFunctions.Goldbach.Parity.reflectedBilinearSeminorm_moebius_singleton_le_liouville
