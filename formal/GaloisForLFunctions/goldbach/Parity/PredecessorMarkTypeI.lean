import GaloisForLFunctions.goldbach.Parity.PowerSavingMoebiusProgressions

/-!
# Unconditional power-saving reflected Type I cancellation with predecessor marks past `√M`

For an even target `M ≥ 2`, slope `d ≥ 1`, root divisor `q ≥ 1`, predecessor mark divisor `a ≥ 1`,
and endpoint `0 ≤ t < M`, define
`predecessorMarkOddSum M d q a t = ∑_{1 ≤ k ≤ t / d, Odd k, q ∣ M - d k, a ∣ M - d k - 1} μ(M - d k)`.

1. `predecessorMarkOddSum_eq_zero_of_moebius_q_zero`,
   `predecessorMarkOddSum_eq_zero_of_moebius_gcd_zero`, and
   `predecessorMarkOddSum_eq_coprime_moebius_diff`: non-squarefree `q` or `g = gcd(d, M)` and
   incompatible congruence supports vanish identically; on compatible supports, factoring
   `M - d k = q g h` and consolidating the two congruences via the Chinese Remainder Theorem
   identifies `predecessorMarkOddSum M d q a t` exactly with `μ(q g)` times a difference of two
   coprime Möbius progression sums modulo `a * (d / g)` with coprimality modulus `2 * q * g` and
   quotient height `≤ (M - 1) / (q * g)`.
2. `exists_abs_predecessorMarkOddSum_le`: unconditional pointwise power-saving bound
   `|predecessorMarkOddSum M d q a t| ≤ C(ε) (a d q)^ε ((M : ℝ) / q + 1)^(139987 / 160000 + ε)`.
3. `exists_bilinear_predecessorMark_typeI_le` and
   `exists_power_saving_predecessorMark_past_sqrt`: summing over `1 ≤ q ≤ Q ≤ M` exploits quotient
   shortening `((M : ℝ) / q)^(139987 / 160000)` so the `q`-sum costs only `Q^(20013 / 160000)`,
   giving unconditional polynomial power saving `(M + 1)^(1 - 1 / 100)` even at `Q ≤ (M + 1)^(51 / 100)`
   (strictly past `√M`) and `D * A₀ ≤ (M + 1)^(1 / 20)`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section
set_option autoImplicit false

local instance instDecidablePredecessorMarkCond (M d q a : ℕ) :
    DecidablePred (fun k : ℕ => Odd k ∧ q ∣ M - d * k ∧ a ∣ M - d * k - 1) :=
  fun _ => Classical.propDecidable _

/-- Reflected predecessor-marked Möbius progression sum over odd `k` with `1 ≤ d * k ≤ t < M`,
`q ∣ M - d * k`, and `a ∣ M - d * k - 1`. -/
def predecessorMarkOddSum (M d q a t : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (t / d)).filter (fun k => Odd k ∧ q ∣ M - d * k ∧ a ∣ M - d * k - 1),
    (ArithmeticFunction.moebius (M - d * k) : ℝ)

/-! ## Automatic non-squarefree and congruence-incompatibility vanishing -/

private lemma moebius_eq_zero_of_dvd_of_moebius_eq_zero {u n : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n)
    (hμu : ArithmeticFunction.moebius u = 0) (hdvd : u ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  have hnot_sqf : ¬ Squarefree u := fun hsq =>
    (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq) hμu
  have hnot_sqf_n : ¬ Squarefree n := fun hsqn => hnot_sqf (hsqn.squarefree_of_dvd hdvd)
  by_contra hne
  exact hnot_sqf_n (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)

theorem predecessorMarkOddSum_eq_zero_of_moebius_q_zero {M d q a t : ℕ}
    (hq : 1 ≤ q) (htM : t < M) (hμq : ArithmeticFunction.moebius q = 0) :
    predecessorMarkOddSum M d q a t = 0 := by
  unfold predecessorMarkOddSum
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hkI, _, hq_dvd, _⟩ := mem_filter.mp hk
  have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t (mem_Icc.mp hkI).2
  have hpos : 1 ≤ M - d * k := by omega
  simp [moebius_eq_zero_of_dvd_of_moebius_eq_zero hq hpos hμq hq_dvd]

theorem predecessorMarkOddSum_eq_zero_of_moebius_gcd_zero {M d q a t : ℕ}
    (hd : 1 ≤ d) (htM : t < M) (hμg : ArithmeticFunction.moebius (Nat.gcd d M) = 0) :
    predecessorMarkOddSum M d q a t = 0 := by
  unfold predecessorMarkOddSum
  have hg1 : 1 ≤ Nat.gcd d M := Nat.gcd_pos_of_pos_left M hd
  refine sum_eq_zero fun k hk => ?_
  obtain ⟨hkI, _⟩ := mem_filter.mp hk
  have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t (mem_Icc.mp hkI).2
  have hpos : 1 ≤ M - d * k := by omega
  have hg_dvd : Nat.gcd d M ∣ M - d * k :=
    Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k)
  simp [moebius_eq_zero_of_dvd_of_moebius_eq_zero hg1 hpos hμg hg_dvd]

private lemma predecessorMarkOddSum_eq_zero_of_not_coprime_q_d' {M d q a t : ℕ}
    (hd : 1 ≤ d) (htM : t < M) (hqM : Nat.Coprime q M)
    (hnot : ¬ Nat.Coprime q (d / Nat.gcd d M)) :
    predecessorMarkOddSum M d q a t = 0 := by
  unfold predecessorMarkOddSum
  refine sum_eq_zero fun k hk => ?_
  exfalso
  obtain ⟨hkI, _, hq_dvd, _⟩ := mem_filter.mp hk
  have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t (mem_Icc.mp hkI).2
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnot
  have hpq : p ∣ q := dvd_trans hpg (Nat.gcd_dvd_left q _)
  have hpd' : p ∣ d / Nat.gcd d M := dvd_trans hpg (Nat.gcd_dvd_right q _)
  have hpd : p ∣ d := by
    have hd_eq : Nat.gcd d M * (d / Nat.gcd d M) = d :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)
    rw [← hd_eq]
    exact dvd_mul_of_dvd_right hpd' _
  have hp_sub : p ∣ M - d * k := dvd_trans hpq hq_dvd
  have hpM : p ∣ M := by
    have hadd : (M - d * k) + d * k = M := Nat.sub_add_cancel (by omega)
    rw [← hadd]
    exact dvd_add hp_sub (dvd_mul_of_dvd_left hpd k)
  exact hp.not_dvd_one (hqM ▸ Nat.dvd_gcd hpq hpM)

private lemma predecessorMarkOddSum_eq_zero_of_not_coprime_a_qg {M d q a t : ℕ}
    (hd : 1 ≤ d) (htM : t < M) (hqM : Nat.Coprime q M)
    (hnot : ¬ Nat.Coprime a (q * Nat.gcd d M)) :
    predecessorMarkOddSum M d q a t = 0 := by
  unfold predecessorMarkOddSum
  refine sum_eq_zero fun k hk => ?_
  exfalso
  obtain ⟨hkI, _, hq_dvd, ha_dvd⟩ := mem_filter.mp hk
  have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t (mem_Icc.mp hkI).2
  have hqg_cop : Nat.Coprime q (Nat.gcd d M) := hqM.coprime_dvd_right (Nat.gcd_dvd_right d M)
  have hg_dvd : Nat.gcd d M ∣ M - d * k :=
    Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k)
  have hqg_dvd : q * Nat.gcd d M ∣ M - d * k := hqg_cop.mul_dvd_of_dvd_of_dvd hq_dvd hg_dvd
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnot
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a _)
  have hpqg : p ∣ q * Nat.gcd d M := dvd_trans hpg (Nat.gcd_dvd_right a _)
  have hp_u : p ∣ M - d * k := dvd_trans hpqg hqg_dvd
  have hp_u1 : p ∣ M - d * k - 1 := dvd_trans hpa ha_dvd
  have hp1 : p ∣ 1 := by
    have h1 : M - d * k - (M - d * k - 1) = 1 := by omega
    rw [← h1]
    exact Nat.dvd_sub hp_u hp_u1
  exact hp.not_dvd_one hp1

/-! ## Exact Chinese Remainder Theorem reduction onto a single coprime progression -/

private lemma exists_reduced_crt_class {d' a q M' g : ℕ} (hd' : 1 ≤ d') (ha : 1 ≤ a)
    (had' : Nat.Coprime a d') (hqd' : Nat.Coprime q d') (hM'd' : Nat.Coprime M' d')
    (haqg : Nat.Coprime a (q * g)) :
    ∃ c : ℕ, Nat.Coprime c (a * d') ∧
      ∀ h : ℕ, (q * h ≡ M' [MOD d'] ∧ q * g * h ≡ 1 [MOD a]) ↔ h ≡ c [MOD a * d'] := by
  haveI : NeZero d' := ⟨Nat.ne_of_gt hd'⟩
  haveI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have hq_unit : IsUnit (q : ZMod d') := (ZMod.isUnit_iff_coprime q d').mpr hqd'
  have hM'_unit : IsUnit (M' : ZMod d') := (ZMod.isUnit_iff_coprime M' d').mpr hM'd'
  let u₁ : (ZMod d')ˣ := hq_unit.unit⁻¹ * hM'_unit.unit
  let c₁ : ℕ := (u₁ : ZMod d').val
  have hc₁_cast : (c₁ : ZMod d') = (u₁ : ZMod d') := ZMod.natCast_zmod_val _
  have hc₁_cop : Nat.Coprime c₁ d' :=
    (ZMod.isUnit_iff_coprime c₁ d').mp (hc₁_cast ▸ u₁.isUnit)
  have h1_iff : ∀ h : ℕ, q * h ≡ M' [MOD d'] ↔ h ≡ c₁ [MOD d'] := fun h => by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hc₁_cast]
    constructor
    · intro heq
      have hmul := congrArg (fun x : ZMod d' => (↑hq_unit.unit⁻¹ : ZMod d') * x) heq
      dsimp only [u₁] at *
      have hinv : (↑hq_unit.unit⁻¹ : ZMod d') * (q : ZMod d') = 1 := by
        change (↑hq_unit.unit⁻¹ : ZMod d') * (↑hq_unit.unit : ZMod d') = 1
        exact_mod_cast Units.inv_mul hq_unit.unit
      rw [← mul_assoc, hinv, one_mul] at hmul
      exact hmul
    · intro heq
      rw [heq]
      dsimp only [u₁]
      rw [Units.val_mul, ← mul_assoc]
      have hinv : (q : ZMod d') * (↑hq_unit.unit⁻¹ : ZMod d') = 1 := by
        change (↑hq_unit.unit : ZMod d') * (↑hq_unit.unit⁻¹ : ZMod d') = 1
        exact_mod_cast Units.mul_inv hq_unit.unit
      rw [hinv, one_mul]
      rfl
  have hqg_unit : IsUnit ((q * g : ℕ) : ZMod a) :=
    (ZMod.isUnit_iff_coprime (q * g) a).mpr haqg.symm
  let u₂ : (ZMod a)ˣ := hqg_unit.unit⁻¹
  let c₂ : ℕ := (u₂ : ZMod a).val
  have hc₂_cast : (c₂ : ZMod a) = (u₂ : ZMod a) := ZMod.natCast_zmod_val _
  have hc₂_cop : Nat.Coprime c₂ a :=
    (ZMod.isUnit_iff_coprime c₂ a).mp (hc₂_cast ▸ u₂.isUnit)
  have h2_iff : ∀ h : ℕ, q * g * h ≡ 1 [MOD a] ↔ h ≡ c₂ [MOD a] := fun h => by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      Nat.cast_one, hc₂_cast]
    constructor
    · intro heq
      have hmul := congrArg (fun x : ZMod a => (↑hqg_unit.unit⁻¹ : ZMod a) * x) heq
      have hinv : (↑hqg_unit.unit⁻¹ : ZMod a) * ((q * g : ℕ) : ZMod a) = 1 := by
        change (↑hqg_unit.unit⁻¹ : ZMod a) * (↑hqg_unit.unit : ZMod a) = 1
        exact_mod_cast Units.inv_mul hqg_unit.unit
      rw [← mul_assoc, hinv, one_mul, mul_one] at hmul
      exact hmul
    · intro heq
      rw [heq]
      dsimp only [u₂]
      change (↑hqg_unit.unit : ZMod a) * (↑hqg_unit.unit⁻¹ : ZMod a) = 1
      exact_mod_cast Units.mul_inv hqg_unit.unit
  let crt := Nat.chineseRemainder had' c₂ c₁
  let c : ℕ := crt.val
  have hc_a : c ≡ c₂ [MOD a] := crt.prop.1
  have hc_d' : c ≡ c₁ [MOD d'] := crt.prop.2
  have hc_cop_a : Nat.Coprime c a := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff c c₂ a).mpr hc_a]
    exact (ZMod.isUnit_iff_coprime c₂ a).mpr hc₂_cop
  have hc_cop_d' : Nat.Coprime c d' := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff c c₁ d').mpr hc_d']
    exact (ZMod.isUnit_iff_coprime c₁ d').mpr hc₁_cop
  refine ⟨c, Nat.coprime_mul_iff_right.mpr ⟨hc_cop_a, hc_cop_d'⟩, fun h => ?_⟩
  rw [h1_iff h, h2_iff h, and_comm]
  exact ⟨fun ⟨ha_eq, hd'_eq⟩ =>
      Nat.ModEq.and_modEq_iff_modEq_mul had' |>.mp ⟨ha_eq.trans hc_a.symm, hd'_eq.trans hc_d'.symm⟩,
    fun hmul =>
      have ⟨h1, h2⟩ := (Nat.ModEq.and_modEq_iff_modEq_mul had').mpr hmul
      ⟨h1.trans hc_a, h2.trans hc_d'⟩⟩

/-- **Exact CRT progression identity** for `predecessorMarkOddSum` on compatible squarefree supports. -/
theorem predecessorMarkOddSum_eq_coprime_moebius_diff {M d q a t : ℕ}
    (hMeven : Even M) (hM2 : 2 ≤ M) (hd_odd : Odd d) (hq_odd : Odd q)
    (ha : 1 ≤ a) (htM : t < M)
    (hμq : ArithmeticFunction.moebius q ≠ 0)
    (hμg : ArithmeticFunction.moebius (Nat.gcd d M) ≠ 0)
    (hqM : Nat.Coprime q M) (hqd' : Nat.Coprime q (d / Nat.gcd d M))
    (haqg : Nat.Coprime a (q * Nat.gcd d M)) (had' : Nat.Coprime a (d / Nat.gcd d M)) :
    let g := Nat.gcd d M
    let d' := d / g
    let H₀ := (M - 1 - t) / (q * g)
    let H₁ := (M - 1) / (q * g)
    ∃ c : ℕ, Nat.Coprime c (a * d') ∧
      predecessorMarkOddSum M d q a t =
        (ArithmeticFunction.moebius (q * g) : ℝ) *
          ((∑ h ∈ (Icc 1 H₁).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
              (ArithmeticFunction.moebius h : ℝ)) -
           (∑ h ∈ (Icc 1 H₀).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
              (ArithmeticFunction.moebius h : ℝ))) := by
  let g := Nat.gcd d M
  let d' := d / g
  let M' := M / g
  have hd : 1 ≤ d := hd_odd.pos
  have hq : 1 ≤ q := hq_odd.pos
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left M hd
  have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)
  have hM_eq : g * M' = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right d M)
  have hd' : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd_eq; omega
  have hqg_pos : 1 ≤ q * g := Nat.mul_pos hq hg
  have hcop_d'M' : Nat.Coprime d' M' := Nat.coprime_div_gcd_div_gcd hg
  have hcop_qg : Nat.Coprime q g := hqM.coprime_dvd_right (Nat.gcd_dvd_right d M)
  have hsqf_q : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμq
  have hsqf_g : Squarefree g := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμg
  have hsqf_qg : Squarefree (q * g) :=
    (Nat.squarefree_mul hcop_qg).mpr ⟨hsqf_q, hsqf_g⟩
  obtain ⟨c, hc_cop, hcrt⟩ := exists_reduced_crt_class hd' ha had' hqd' hcop_d'M'.symm haqg
  refine ⟨c, hc_cop, ?_⟩
  let H₀ := (M - 1 - t) / (q * g)
  let H₁ := (M - 1) / (q * g)
  have hH0_le_H1 : H₀ ≤ H₁ := Nat.div_le_div_right (by omega)
  have hdiff_eq :
      (∑ h ∈ (Icc 1 H₁).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
          (ArithmeticFunction.moebius h : ℝ)) -
      (∑ h ∈ (Icc 1 H₀).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
          (ArithmeticFunction.moebius h : ℝ)) =
      ∑ h ∈ (Ioc H₀ H₁).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
          (ArithmeticFunction.moebius h : ℝ) := by
    have hunion : Icc 1 H₀ ∪ Ioc H₀ H₁ = Icc 1 H₁ := by
      ext h
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hdisj : Disjoint (Icc 1 H₀) (Ioc H₀ H₁) := by
      rw [disjoint_left]
      intro h h1 h2
      simp only [mem_Icc, mem_Ioc] at h1 h2
      omega
    rw [← filter_union] at *
    have hu_filt : (Icc 1 H₀).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']) ∪
        (Ioc H₀ H₁).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']) =
        (Icc 1 H₁).filter (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']) := by
      rw [← filter_union, hunion]
    rw [← hu_filt, sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      add_sub_cancel_left]
  rw [hdiff_eq, mul_sum]
  unfold predecessorMarkOddSum
  have hg_odd : Odd g := by
    rcases hd_odd with ⟨kd, hkd⟩
    by_contra hgeven
    have h2g : 2 ∣ g := Nat.even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hgeven)
    have h2d : 2 ∣ d := dvd_trans h2g (Nat.gcd_dvd_left d M)
    omega
  have hqg_odd : Odd (q * g) := hq_odd.mul hg_odd
  -- Split LHS into terms coprime to `q * g` vs not coprime (where `μ(M - d * k) = 0`)
  let S_k := (Icc 1 (t / d)).filter (fun k => Odd k ∧ q ∣ M - d * k ∧ a ∣ M - d * k - 1)
  have hvanish_noncop : ∀ k ∈ S_k, ¬ Nat.Coprime ((M - d * k) / (q * g)) (q * g) →
      (ArithmeticFunction.moebius (M - d * k) : ℝ) = 0 := by
    intro k hk hncop
    obtain ⟨hkI, _, hq_dvd, _⟩ := mem_filter.mp hk
    have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t (mem_Icc.mp hkI).2
    have hg_dvd : g ∣ M - d * k :=
      Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k)
    have hqg_dvd : q * g ∣ M - d * k := hcop_qg.mul_dvd_of_dvd_of_dvd hq_dvd hg_dvd
    have hm_eq : (q * g) * ((M - d * k) / (q * g)) = M - d * k := Nat.mul_div_cancel' hqg_dvd
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by simpa only [Nat.Coprime] using hncop)
    have hp1 : p ∣ (M - d * k) / (q * g) := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ q * g := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hsq_dvd : p * p ∣ M - d * k := by rw [← hm_eq]; exact mul_dvd_mul hp2 hp1
    have hnot_sqf : ¬ Squarefree (M - d * k) := fun hsq =>
      hp.ne_one (Nat.isUnit_iff.mp (hsq p hsq_dvd))
    have hμ0 : ArithmeticFunction.moebius (M - d * k) = 0 := by
      by_contra hne
      exact hnot_sqf (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne)
    simp [hμ0]
  rw [← sum_filter_add_sum_filter_not S_k
    (fun k => Nat.Coprime ((M - d * k) / (q * g)) (q * g))]
  rw [sum_eq_zero (fun k hk => hvanish_noncop k (mem_filter.mp hk).1 (mem_filter.mp hk).2),
    add_zero]
  refine sum_bij (fun k _ => (M - d * k) / (q * g)) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkS, hcop_hqg⟩ := mem_filter.mp hk
    obtain ⟨hkI, hk_odd, hq_dvd, ha_dvd⟩ := mem_filter.mp hkS
    obtain ⟨hk1, hk_hi⟩ := mem_Icc.mp hkI
    have hdk_le : d * k ≤ t := Nat.mul_le_of_le_div d k t hk_hi
    have hdk_ge : d ≤ d * k := Nat.le_mul_of_pos_right d hk1
    have hg_dvd : g ∣ M - d * k :=
      Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k)
    have hqg_dvd : q * g ∣ M - d * k := hcop_qg.mul_dvd_of_dvd_of_dvd hq_dvd hg_dvd
    set h := (M - d * k) / (q * g)
    have h_eq : q * g * h = M - d * k := Nat.mul_div_cancel' hqg_dvd
    have hh_hi : h ≤ H₁ := Nat.div_le_div_right (by omega)
    have hh_lo : H₀ < h := by
      rw [Nat.div_lt_iff_lt_mul hqg_pos]
      omega
    have hh_odd : Odd h := by
      have hsum_even : Even (d * k + q * g * h) := by
        rw [h_eq, Nat.add_sub_of_le (by omega)]
        exact hMeven
      have hdk_odd : Odd (d * k) := hd_odd.mul hk_odd
      by_contra hheven
      have hqgh_even : Even (q * g * h) :=
        (Nat.not_odd_iff_even.mp hheven).mul_left (q * g)
      exact (Nat.even_add.mp hsum_even |>.mpr hqgh_even |> Nat.not_odd_iff_even.mpr) hdk_odd
    have hcop2 : Nat.Coprime h 2 := Nat.coprime_two_right.mpr hh_odd
    have hcop_2qg : Nat.Coprime h (2 * q * g) := by
      rw [mul_assoc]
      exact Nat.coprime_mul_iff_right.mpr ⟨hcop2, hcop_hqg⟩
    have hmod_d' : q * h ≡ M' [MOD d'] := by
      have hM'_eq : q * h + d' * k = M' := by
        have : g * (q * h + d' * k) = g * M' := by
          calc g * (q * h + d' * k) = q * g * h + (g * d') * k := by ring
            _ = (M - d * k) + d * k := by rw [h_eq, hd_eq]
            _ = M := Nat.sub_add_cancel (by omega)
            _ = g * M' := hM_eq.symm
        exact Nat.eq_of_mul_eq_mul_left hg this
      rw [← hM'_eq]
      simpa using (Nat.ModEq.refl (q * h)).add_right_cancel' (d' * k)
        |>.mp (by simp [Nat.ModEq, Nat.add_mul_mod_self_left])
    have hmod_a : q * g * h ≡ 1 [MOD a] := by
      rw [h_eq]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr ha_dvd |>.symm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh_lo, hh_hi⟩, hcop_2qg, (hcrt h).mp ⟨hmod_d', hmod_a⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨hkS₁, _⟩ := mem_filter.mp hk₁
    obtain ⟨hkS₂, _⟩ := mem_filter.mp hk₂
    obtain ⟨hkI₁, _, hq_dvd₁, _⟩ := mem_filter.mp hkS₁
    obtain ⟨hkI₂, _, hq_dvd₂, _⟩ := mem_filter.mp hkS₂
    have hdk₁ : d * k₁ ≤ t := Nat.mul_le_of_le_div d k₁ t (mem_Icc.mp hkI₁).2
    have hdk₂ : d * k₂ ≤ t := Nat.mul_le_of_le_div d k₂ t (mem_Icc.mp hkI₂).2
    have hg_dvd₁ : g ∣ M - d * k₁ :=
      Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k₁)
    have hg_dvd₂ : g ∣ M - d * k₂ :=
      Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k₂)
    have heq_sub : M - d * k₁ = M - d * k₂ := by
      rw [← Nat.mul_div_cancel' (hcop_qg.mul_dvd_of_dvd_of_dvd hq_dvd₁ hg_dvd₁),
        ← Nat.mul_div_cancel' (hcop_qg.mul_dvd_of_dvd_of_dvd hq_dvd₂ hg_dvd₂), heq]
    have hdk_eq : d * k₁ = d * k₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hd hdk_eq
  · intro h hh
    obtain ⟨hhI, hcop_2qg, hmod_c⟩ := mem_filter.mp hh
    obtain ⟨hh_lo, hh_hi⟩ := mem_Ioc.mp hhI
    rw [mul_assoc] at hcop_2qg
    obtain ⟨hcop2, hcop_hqg⟩ := Nat.coprime_mul_iff_right.mp hcop_2qg
    obtain ⟨hmod_d', hmod_a⟩ := (hcrt h).mpr hmod_c
    have hqgh_le : q * g * h ≤ M - 1 := Nat.mul_le_of_le_div (q * g) h (M - 1) hh_hi
    have hqgh_gt : M - 1 - t < q * g * h := (Nat.div_lt_iff_lt_mul hqg_pos).mp hh_lo
    have hqh_lt_M' : q * h < M' := by
      have : g * (q * h) < g * M' := by
        calc g * (q * h) = q * g * h := by ring
          _ ≤ M - 1 := hqgh_le
          _ < M := by omega
          _ = g * M' := hM_eq.symm
      exact lt_of_mul_lt_mul_left this (Nat.zero_le g)
    have hd'_dvd : d' ∣ M' - q * h :=
      (Nat.modEq_iff_dvd' hqh_lt_M'.le).mp hmod_d'
    let k := (M' - q * h) / d'
    have hd'k_eq : d' * k = M' - q * h := Nat.mul_div_cancel' hd'_dvd
    have hdk_eq : d * k = M - q * g * h := by
      calc d * k = g * (d' * k) := by rw [← mul_assoc, hd_eq]
        _ = g * (M' - q * h) := by rw [hd'k_eq]
        _ = g * M' - g * (q * h) := Nat.mul_sub_left_distrib g M' (q * h)
        _ = M - q * g * h := by rw [hM_eq]; ring_nf
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
      rw [hk0, mul_zero] at hd'k_eq; omega
    have hdk_le_t : d * k ≤ t := by omega
    have hk_le_div : k ≤ t / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hdk_le_t)
    have hsub_eq : M - d * k = q * g * h := by omega
    have hh_odd : Odd h := Nat.coprime_two_right.mp hcop2
    have hk_odd : Odd k := by
      have hsum_even : Even (d * k + q * g * h) := by
        rw [hdk_eq, Nat.sub_add_cancel (by omega)]
        exact hMeven
      have hqgh_odd : Odd (q * g * h) := hqg_odd.mul hh_odd
      by_contra hkeven
      have hdk_even : Even (d * k) := (Nat.not_odd_iff_even.mp hkeven).mul_left d
      exact (Nat.even_add.mp hsum_even |>.mp hdk_even |> Nat.not_odd_iff_even.mpr) hqgh_odd
    have hq_dvd : q ∣ M - d * k := by rw [hsub_eq, mul_assoc]; exact dvd_mul_right q (g * h)
    have ha_dvd : a ∣ M - d * k - 1 := by
      rw [hsub_eq]
      have hqgh_pos : 1 ≤ q * g * h := Nat.mul_pos hqg_pos (by omega)
      exact (Nat.modEq_iff_dvd' hqgh_pos).mp hmod_a.symm
    refine ⟨k, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hk_pos, hk_le_div⟩, hk_odd, hq_dvd, ha_dvd⟩, ?_⟩, ?_⟩
    · rw [hsub_eq, Nat.mul_div_cancel_left h hqg_pos]
      exact hcop_hqg
    · rw [hsub_eq, Nat.mul_div_cancel_left h hqg_pos]
  · intro k hk
    obtain ⟨hkS, hcop_hqg⟩ := mem_filter.mp hk
    obtain ⟨hkI, _, hq_dvd, _⟩ := mem_filter.mp hkS
    have hg_dvd : g ∣ M - d * k :=
      Nat.dvd_sub (Nat.gcd_dvd_right d M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d M) k)
    have hqg_dvd : q * g ∣ M - d * k := hcop_qg.mul_dvd_of_dvd_of_dvd hq_dvd hg_dvd
    set h := (M - d * k) / (q * g)
    have h_eq : (q * g) * h = M - d * k := Nat.mul_div_cancel' hqg_dvd
    rw [← h_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_hqg.symm,
      Int.cast_mul]

/-! ## Unconditional pointwise and bilinear power-saving bounds past `√M` -/

/-- **Unconditional pointwise power-saving bound** on `predecessorMarkOddSum M d q a t`. -/
theorem exists_abs_predecessorMarkOddSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M d q a t : ℕ},
      Even M → 2 ≤ M → Odd d → Odd q → 1 ≤ a → t < M →
      Nat.Coprime q M → Nat.Coprime a d →
        |predecessorMarkOddSum M d q a t| ≤
          C * ((a * d * q : ℕ) : ℝ) ^ ε *
            ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  obtain ⟨C₀, hC₀, hprog⟩ := exists_uniform_abs_sum_coprime_moebius_progression_le hε
  let C : ℝ := 2 * (2 : ℝ) ^ ε * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {M d q a t} hMeven hM2 hd_odd hq_odd ha htM hqM had => ?_⟩
  have hd : 1 ≤ d := hd_odd.pos
  have hq : 1 ≤ q := hq_odd.pos
  have hnonneg_rhs :
      0 ≤ C * ((a * d * q : ℕ) : ℝ) ^ ε *
        ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by positivity
  by_cases hμq : ArithmeticFunction.moebius q = 0
  · rw [predecessorMarkOddSum_eq_zero_of_moebius_q_zero hq htM hμq, abs_zero]
    exact hnonneg_rhs
  by_cases hμg : ArithmeticFunction.moebius (Nat.gcd d M) = 0
  · rw [predecessorMarkOddSum_eq_zero_of_moebius_gcd_zero hd htM hμg, abs_zero]
    exact hnonneg_rhs
  by_cases hqd' : Nat.Coprime q (d / Nat.gcd d M)
  · by_cases haqg : Nat.Coprime a (q * Nat.gcd d M)
    · let g := Nat.gcd d M
      let d' := d / g
      have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left M hd
      have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d M)
      have hd' : 1 ≤ d' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hd_eq; omega
      have had' : Nat.Coprime a d' := had.coprime_dvd_right ⟨g, by rw [mul_comm, hd_eq]⟩
      obtain ⟨c, hc_cop, hid⟩ := predecessorMarkOddSum_eq_coprime_moebius_diff
        hMeven hM2 hd_odd hq_odd ha htM hμq hμg hqM hqd' haqg had'
      rw [hid, abs_mul]
      have hμ_le1 : |(ArithmeticFunction.moebius (q * g) : ℝ)| ≤ 1 := by
        have hcop_qg : Nat.Coprime q g := hqM.coprime_dvd_right (Nat.gcd_dvd_right d M)
        have hsqf_qg : Squarefree (q * g) :=
          (Nat.squarefree_mul hcop_qg).mpr
            ⟨ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμq,
             ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμg⟩
        have hsq1 : ((ArithmeticFunction.moebius (q * g) : ℝ)) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsqf_qg
        nlinarith [sq_abs (ArithmeticFunction.moebius (q * g) : ℝ),
          abs_nonneg (ArithmeticFunction.moebius (q * g) : ℝ)]
      have hm1 : 1 ≤ a * d' := Nat.mul_pos ha hd'
      have hR1 : 1 ≤ 2 * q * g := by omega
      have hb1 := hprog hm1 hc_cop hR1 ((M - 1) / (q * g))
      have hb0 := hprog hm1 hc_cop hR1 ((M - 1 - t) / (q * g))
      have hH_le : ((((M - 1) / (q * g) : ℕ) : ℝ) + 1) ≤ (M : ℝ) / (q : ℝ) + 1 := by
        have hqg_pos : (0 : ℝ) < (q * g : ℕ) := by exact_mod_cast Nat.mul_pos hq hg
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
        have h1 : (((M - 1) / (q * g) : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / ((q * g : ℕ) : ℝ) := by
          rw [le_div_iff₀ hqg_pos]
          exact_mod_cast Nat.div_mul_le_self (M - 1) (q * g)
        have h2 : ((M - 1 : ℕ) : ℝ) / ((q * g : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
          have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
          have hq_le_qg : (q : ℝ) ≤ (q * g : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right q hg
          exact div_le_div₀ (Nat.cast_nonneg M) hM1_le hq_pos hq_le_qg
        linarith only [h1, h2]
      have hH0_le : ((((M - 1 - t) / (q * g) : ℕ) : ℝ) + 1) ≤ (M : ℝ) / (q : ℝ) + 1 := by
        have hle : ((M - 1 - t) / (q * g) : ℕ) ≤ (M - 1) / (q * g) :=
          Nat.div_le_div_right (by omega)
        have hle' : ((((M - 1 - t) / (q * g) : ℕ) : ℝ) + 1) ≤
            ((((M - 1) / (q * g) : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hle 1
        exact hle'.trans hH_le
      have hmR_eq : (a * d') * (2 * q * g) = 2 * (a * d * q) := by
        calc (a * d') * (2 * q * g) = 2 * (a * (g * d') * q) := by ring
          _ = 2 * (a * d * q) := by rw [hd_eq]
      have hmR_pow : (((a * d' * (2 * q * g) : ℕ) : ℝ)) ^ ε =
          (2 : ℝ) ^ ε * ((a * d * q : ℕ) : ℝ) ^ ε := by
        rw [hmR_eq, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      have hexp_pos : 0 ≤ stage2MoebiusExponent + ε := by
        unfold stage2MoebiusExponent; linarith only [hε]
      have hdiff_le := (abs_sub _ _).trans (add_le_add hb1 hb0)
      calc
        |(ArithmeticFunction.moebius (q * g) : ℝ)| *
            |(∑ h ∈ (Icc 1 ((M - 1) / (q * g))).filter
                (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
                (ArithmeticFunction.moebius h : ℝ)) -
             (∑ h ∈ (Icc 1 ((M - 1 - t) / (q * g))).filter
                (fun h => Nat.Coprime h (2 * q * g) ∧ h ≡ c [MOD a * d']),
                (ArithmeticFunction.moebius h : ℝ))|
          ≤ 1 * (C₀ * (((a * d' * (2 * q * g) : ℕ) : ℝ)) ^ ε *
                ((((M - 1) / (q * g) : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε) +
              C₀ * (((a * d' * (2 * q * g) : ℕ) : ℝ)) ^ ε *
                ((((M - 1 - t) / (q * g) : ℕ) : ℝ) + 1) ^ (stage2MoebiusExponent + ε)) :=
            mul_le_mul hμ_le1 hdiff_le (abs_nonneg _) zero_le_one
        _ ≤ 2 * (C₀ * ((2 : ℝ) ^ ε * ((a * d * q : ℕ) : ℝ) ^ ε) *
              ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε)) := by
            rw [one_mul, hmR_pow]
            have hp1 := Real.rpow_le_rpow (by positivity) hH_le hexp_pos
            have hp0 := Real.rpow_le_rpow (by positivity) hH0_le hexp_pos
            have hfac : 0 ≤ C₀ * ((2 : ℝ) ^ ε * ((a * d * q : ℕ) : ℝ) ^ ε) := by positivity
            nlinarith only [mul_le_mul_of_nonneg_left hp1 hfac,
              mul_le_mul_of_nonneg_left hp0 hfac]
        _ = C * ((a * d * q : ℕ) : ℝ) ^ ε *
              ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
            dsimp [C]; ring
    · rw [predecessorMarkOddSum_eq_zero_of_not_coprime_a_qg hd htM hqM haqg, abs_zero]
      exact hnonneg_rhs
  · rw [predecessorMarkOddSum_eq_zero_of_not_coprime_q_d' hd htM hqM hqd', abs_zero]
    exact hnonneg_rhs

private lemma sum_Icc_rpow_neg_le {Θ : ℝ} (hΘ1 : Θ < 1) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-Θ) ≤ (1 / (1 - Θ)) * (Q : ℝ) ^ (1 - Θ) := by
  have h1Θ : 0 < 1 - Θ := sub_pos.mpr hΘ1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h1Θ, mul_comm, sum_mul]
  induction Q with
  | zero => simp
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext q
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc]; omega
    rw [hsplit, sum_insert hnot, add_comm]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp only [Nat.zero_add, Icc_eq_empty (by omega : ¬ 1 ≤ 0), sum_empty, zero_add,
        Nat.cast_one, Real.one_rpow, one_mul]
      exact h1Θ.le.trans le_rfl
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hstep : (k + 1 : ℕ) ^ (-Θ) * (1 - Θ) ≤
          ((k + 1 : ℕ) : ℝ) ^ (1 - Θ) - (k : ℝ) ^ (1 - Θ) := by
        have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivWithinAt (fun u : ℝ => u ^ (1 - Θ)) ((1 - Θ) * x ^ (-Θ))
              (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) x := by
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
          have hd := (Real.hasDerivAt_rpow_const (p := 1 - Θ) (Or.inl hx_pos.ne')).hasDerivWithinAt
            (s := Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))
          simpa only [show (1 - Θ) - 1 = -Θ by ring] using hd
        have hlo_d : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), x < ((k + 1 : ℕ) : ℝ) →
            ((k + 1 : ℕ) : ℝ) ^ (-Θ) * (1 - Θ) ≤ (1 - Θ) * x ^ (-Θ) := by
          intro x hx _
          rw [mul_comm]
          have hx_pos : 0 < x := lt_of_lt_of_le hk_pos hx.1
          by_cases hΘ0 : 0 ≤ Θ
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by linarith only [hΘ0])) h1Θ.le
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hx_pos.le (by linarith [hx.2]) (by linarith)) h1Θ.le
        have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
          (convex_Icc (k : ℝ) ((k + 1 : ℕ) : ℝ))
          (fun x hx => (hderiv x hx).continuousWithinAt)
          (fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt.mono
            Set.Ioo_subset_Icc_self)
          (fun x hx => by
            have hd' := (hderiv x (Set.Ioo_subset_Icc_self hx)).mono Set.Ioo_subset_Icc_self
            have hu := uniqueDiffOn_Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) x hx
            rw [hd'.deriv hu]
            exact hlo_d x (Set.Ioo_subset_Icc_self hx) hx.2)
          (k : ℝ) (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
          ((k + 1 : ℕ) : ℝ) (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.le_succ k))
          (by exact_mod_cast Nat.le_succ k)
        have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [hsub1, mul_one] at hmvt
        exact hmvt
      linarith only [ih, hstep]

/-- **Unconditional bilinear predecessor-marked reflected Type I theorem** with quotient-shortening
root-modulus exponent `Q^(20013 / 160000 + ε)`. -/
theorem exists_bilinear_predecessorMark_typeI_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M D A₀ Q : ℕ},
      Even M → 2 ≤ M → 1 ≤ D → 1 ≤ A₀ → 1 ≤ Q → Q ≤ M →
      ∀ (α β : ℕ → ℂ) {Bα Bβ : ℝ}, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ d ∈ Icc 1 D, ‖α d‖ ≤ Bα) → (∀ a ∈ Icc 1 A₀, ‖β a‖ ≤ Bβ) →
        ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          (range M).sup' (nonempty_range_iff.mpr (by omega)) (fun t =>
            ‖∑ d ∈ (Icc 1 D).filter Odd, α d *
              ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
                β a * (predecessorMarkOddSum M d q a t : ℂ)‖) ≤
          C * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) *
            (Q : ℝ) ^ ((20013 / 160000 : ℝ) + ε) *
            ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₀, hC₀, hcell⟩ := exists_abs_predecessorMarkOddSum_le hε₀
  let C : ℝ := 4 * (160000 / 20013 : ℝ) * C₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun {M D A₀ Q} hMeven hM2 hD hA₀ hQ hQM α β {Bα Bβ}
    hBα hBβ hα hβ => ?_⟩
  have hDA1 : (1 : ℝ) ≤ (D * A₀ : ℕ) := by exact_mod_cast Nat.mul_pos hD hA₀
  have hDApos : 0 < ((D * A₀ : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hDA1
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos : 0 < (Q : ℝ) := lt_of_lt_of_le zero_lt_one hQ1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hper_q : ∀ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
      (range M).sup' (nonempty_range_iff.mpr (by omega)) (fun t =>
        ‖∑ d ∈ (Icc 1 D).filter Odd, α d *
          ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
            β a * (predecessorMarkOddSum M d q a t : ℂ)‖) ≤
      (4 * C₀ * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) * (Q : ℝ) ^ ε *
        ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε)) * (q : ℝ) ^ (-stage2MoebiusExponent) := by
    intro q hq_mem
    obtain ⟨hqI, hq_odd, hqM⟩ := mem_filter.mp hq_mem
    obtain ⟨hq1_nat, hqQ⟩ := mem_Icc.mp hqI
    have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq1_nat
    have hqr1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1_nat
    have hqM_real : (q : ℝ) ≤ M := by exact_mod_cast (hqQ.trans hQM)
    have hquot_pow :
        ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε₀) ≤
          4 * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) * (q : ℝ) ^ (-stage2MoebiusExponent) := by
      have hstep : (M : ℝ) / (q : ℝ) + 1 ≤ 2 * ((M : ℝ) + 1) / (q : ℝ) := by
        rw [div_add_one hqr_pos.ne', div_le_div_iff_of_pos_right hqr_pos]
        linarith only [hqM_real]
      have hα_pos : 0 ≤ stage2MoebiusExponent + ε₀ := by
        unfold stage2MoebiusExponent; linarith only [hε₀]
      have hα_le2 : stage2MoebiusExponent + ε₀ ≤ 2 := by
        unfold stage2MoebiusExponent; linarith only [hε₀_half]
      have h24 : (2 : ℝ) ^ (stage2MoebiusExponent + ε₀) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le2).trans_eq (by norm_num)
      have hq_inv : ((q : ℝ) ^ (stage2MoebiusExponent + ε₀))⁻¹ ≤
          (q : ℝ) ^ (-stage2MoebiusExponent) := by
        rw [← Real.rpow_neg hqr_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hqr1 (by linarith only [hε₀])
      calc
        ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε₀)
          ≤ (2 * ((M : ℝ) + 1) / (q : ℝ)) ^ (stage2MoebiusExponent + ε₀) :=
            Real.rpow_le_rpow (by positivity) hstep hα_pos
        _ = (2 : ℝ) ^ (stage2MoebiusExponent + ε₀) *
              ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε₀) *
              ((q : ℝ) ^ (stage2MoebiusExponent + ε₀))⁻¹ := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hqr_pos.le]
        _ ≤ 4 * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) *
              (q : ℝ) ^ (-stage2MoebiusExponent) :=
            mul_le_mul
              (mul_le_mul h24
                (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hε₀_le]))
                (by positivity) zero_le_four)
              hq_inv (by positivity) (by positivity)
    refine sup'_le _ _ fun t ht => ?_
    have htM : t < M := mem_range.mp ht
    have hpoint : ∀ d ∈ (Icc 1 D).filter Odd,
        ∀ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
          ‖β a * (predecessorMarkOddSum M d q a t : ℂ)‖ ≤
            Bβ * (4 * C₀ * ((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε *
              ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) *
              (q : ℝ) ^ (-stage2MoebiusExponent)) := by
      intro d hd_mem a ha_mem
      obtain ⟨hdI, hd_odd⟩ := mem_filter.mp hd_mem
      obtain ⟨haI, had⟩ := mem_filter.mp ha_mem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcell_val := hcell hMeven hM2 hd_odd hq_odd (mem_Icc.mp haI).1 htM hqM had
      have hadq_le : ((a * d * q : ℕ) : ℝ) ^ ε₀ ≤ ((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε := by
        have h1 : (a * d * q : ℕ) ≤ (D * A₀) * Q := by
          rw [Nat.mul_comm a d]
          exact Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp hdI).2 (mem_Icc.mp haI).2) hqQ
        calc
          ((a * d * q : ℕ) : ℝ) ^ ε₀
            ≤ (((D * A₀ * Q : ℕ) : ℝ)) ^ ε₀ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h1) hε₀.le
          _ ≤ (((D * A₀ * Q : ℕ) : ℝ)) ^ ε :=
              Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD hA₀) hQ) hε₀_le
          _ = ((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε := by
              rw [Nat.cast_mul, Real.mul_rpow hDApos.le hQpos.le]
      calc
        ‖β a‖ * |predecessorMarkOddSum M d q a t|
          ≤ Bβ * (C₀ * ((a * d * q : ℕ) : ℝ) ^ ε₀ *
              ((M : ℝ) / (q : ℝ) + 1) ^ (stage2MoebiusExponent + ε₀)) :=
            mul_le_mul (hβ a haI) hcell_val (abs_nonneg _) hBβ
        _ ≤ Bβ * (C₀ * (((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε) *
              (4 * ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) *
                (q : ℝ) ^ (-stage2MoebiusExponent))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hadq_le hC₀.le)
                hquot_pow (by positivity) (by positivity))
              hBβ
        _ = Bβ * (4 * C₀ * ((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε *
              ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) *
              (q : ℝ) ^ (-stage2MoebiusExponent)) := by ring
    let U := 4 * C₀ * ((D * A₀ : ℕ) : ℝ) ^ ε * (Q : ℝ) ^ ε *
      ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) * (q : ℝ) ^ (-stage2MoebiusExponent)
    have hU_nonneg : 0 ≤ U := by dsimp [U]; positivity
    have hinner : ∀ d ∈ (Icc 1 D).filter Odd,
        ‖α d * ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
            β a * (predecessorMarkOddSum M d q a t : ℂ)‖ ≤
          Bα * ((A₀ : ℝ) * (Bβ * U)) := by
      intro d hd_mem
      rw [norm_mul]
      have ha_sum : ‖∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
            β a * (predecessorMarkOddSum M d q a t : ℂ)‖ ≤ (A₀ : ℝ) * (Bβ * U) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
              ‖β a * (predecessorMarkOddSum M d q a t : ℂ)‖
            ≤ ∑ _a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d), (Bβ * U) :=
              sum_le_sum (hpoint d hd_mem)
          _ ≤ ∑ _a ∈ Icc 1 A₀, (Bβ * U) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => mul_nonneg hBβ hU_nonneg)
          _ = (A₀ : ℝ) * (Bβ * U) := by
              rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      exact mul_le_mul (hα d (mem_filter.mp hd_mem).1) ha_sum (norm_nonneg _) hBα
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ d ∈ (Icc 1 D).filter Odd,
          ‖α d * ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
            β a * (predecessorMarkOddSum M d q a t : ℂ)‖
        ≤ ∑ _d ∈ (Icc 1 D).filter Odd, (Bα * ((A₀ : ℝ) * (Bβ * U))) :=
          sum_le_sum hinner
      _ ≤ ∑ _d ∈ Icc 1 D, (Bα * ((A₀ : ℝ) * (Bβ * U))) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (D : ℝ) * (Bα * ((A₀ : ℝ) * (Bβ * U))) := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (4 * C₀ * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) * (Q : ℝ) ^ ε *
            ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε)) *
            (q : ℝ) ^ (-stage2MoebiusExponent) := by
          have hDA_pow : ((D * A₀ : ℕ) : ℝ) * ((D * A₀ : ℕ) : ℝ) ^ ε =
              ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) := by
            rw [← Real.rpow_add hDApos, Real.rpow_one]
          dsimp [U]
          rw [← hDA_pow, Nat.cast_mul]
          ring
  let W := 4 * C₀ * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) * (Q : ℝ) ^ ε *
    ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε)
  have hW_nonneg : 0 ≤ W := by dsimp [W]; positivity
  have hq_sum_le :
      ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          (q : ℝ) ^ (-stage2MoebiusExponent) ≤
        (160000 / 20013 : ℝ) * (Q : ℝ) ^ (20013 / 160000 : ℝ) := by
    calc
      ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          (q : ℝ) ^ (-stage2MoebiusExponent)
        ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) ^ (-stage2MoebiusExponent) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun q _ _ => Real.rpow_nonneg (Nat.cast_nonneg q) _)
      _ ≤ (1 / (1 - stage2MoebiusExponent)) * (Q : ℝ) ^ (1 - stage2MoebiusExponent) :=
          sum_Icc_rpow_neg_le (by unfold stage2MoebiusExponent; norm_num) Q
      _ = (160000 / 20013 : ℝ) * (Q : ℝ) ^ (20013 / 160000 : ℝ) := by
          unfold stage2MoebiusExponent; norm_num
  calc
    ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
        (range M).sup' (nonempty_range_iff.mpr (by omega)) (fun t =>
          ‖∑ d ∈ (Icc 1 D).filter Odd, α d *
            ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
              β a * (predecessorMarkOddSum M d q a t : ℂ)‖)
      ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          W * (q : ℝ) ^ (-stage2MoebiusExponent) :=
        sum_le_sum hper_q
    _ = W * ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          (q : ℝ) ^ (-stage2MoebiusExponent) := by
        rw [← mul_sum]
    _ ≤ W * ((160000 / 20013 : ℝ) * (Q : ℝ) ^ (20013 / 160000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_sum_le hW_nonneg
    _ = C * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) *
          ((Q : ℝ) ^ ε * (Q : ℝ) ^ (20013 / 160000 : ℝ)) *
          ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
        dsimp [W, C]; ring
    _ = C * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + ε) *
          (Q : ℝ) ^ ((20013 / 160000 : ℝ) + ε) *
          ((M : ℝ) + 1) ^ (stage2MoebiusExponent + ε) := by
        rw [← Real.rpow_add hQpos, add_comm ε]

/-- **Concrete power-saving predecessor-marked Type I estimate strictly past `√M`**
(`Q ≤ (M + 1)^(51 / 100)`, `D * A₀ ≤ (M + 1)^(1 / 20)`, saving `(M + 1)^(-1 / 100)`). -/
theorem exists_power_saving_predecessorMark_past_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {M D A₀ Q : ℕ},
      Even M → 2 ≤ M → 1 ≤ D → 1 ≤ A₀ → 1 ≤ Q →
      (Q : ℝ) ≤ ((M : ℝ) + 1) ^ (51 / 100 : ℝ) →
      ((D * A₀ : ℕ) : ℝ) ≤ ((M : ℝ) + 1) ^ (1 / 20 : ℝ) →
      ∀ (α β : ℕ → ℂ) {Bα Bβ : ℝ}, 0 ≤ Bα → 0 ≤ Bβ →
      (∀ d ∈ Icc 1 D, ‖α d‖ ≤ Bα) → (∀ a ∈ Icc 1 A₀, ‖β a‖ ≤ Bβ) →
        ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
          (range M).sup' (nonempty_range_iff.mpr (by omega)) (fun t =>
            ‖∑ d ∈ (Icc 1 D).filter Odd, α d *
              ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
                β a * (predecessorMarkOddSum M d q a t : ℂ)‖) ≤
          C * Bα * Bβ * ((M : ℝ) + 1) ^ (99 / 100 : ℝ) := by
  obtain ⟨C, hC, hbil⟩ := exists_bilinear_predecessorMark_typeI_le
    (ε := (1 / 1000 : ℝ)) (by norm_num)
  refine ⟨C, hC, fun {M D A₀ Q} hMeven hM2 hD hA₀ hQ hQM_pow hDA_pow α β {Bα Bβ}
    hBα hBβ hα hβ => ?_⟩
  have hB1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hBpos : 0 < (M : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hB1
  have hQM : Q ≤ M := by
    by_contra hgt
    have hMq : M + 1 ≤ Q := by omega
    have hMq' : (M : ℝ) + 1 ≤ Q := by exact_mod_cast hMq
    have hpow_lt : ((M : ℝ) + 1) ^ (51 / 100 : ℝ) < (M : ℝ) + 1 := by
      have hgt1 : (1 : ℝ) < (M : ℝ) + 1 := by
        have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
        linarith only [this]
      calc ((M : ℝ) + 1) ^ (51 / 100 : ℝ)
          < ((M : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hgt1 (by norm_num)
        _ = (M : ℝ) + 1 := Real.rpow_one _
    linarith only [hMq', hQM_pow, hpow_lt]
  have hDA_rpow : ((D * A₀ : ℕ) : ℝ) ^ (1 + (1 / 1000 : ℝ)) ≤
      ((M : ℝ) + 1) ^ ((1 / 20 : ℝ) * (1 + (1 / 1000 : ℝ))) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hDA_pow (by norm_num)).trans_eq
      (Real.rpow_mul hBpos.le _ _).symm
  have hQ_rpow : (Q : ℝ) ^ ((20013 / 160000 : ℝ) + (1 / 1000 : ℝ)) ≤
      ((M : ℝ) + 1) ^ ((51 / 100 : ℝ) * ((20013 / 160000 : ℝ) + (1 / 1000 : ℝ))) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hQM_pow (by norm_num)).trans_eq
      (Real.rpow_mul hBpos.le _ _).symm
  calc
    ∑ q ∈ (Icc 1 Q).filter (fun q => Odd q ∧ Nat.Coprime q M),
        (range M).sup' (nonempty_range_iff.mpr (by omega)) (fun t =>
          ‖∑ d ∈ (Icc 1 D).filter Odd, α d *
            ∑ a ∈ (Icc 1 A₀).filter (fun a => Nat.Coprime a d),
              β a * (predecessorMarkOddSum M d q a t : ℂ)‖)
      ≤ C * Bα * Bβ * ((D * A₀ : ℕ) : ℝ) ^ (1 + (1 / 1000 : ℝ)) *
          (Q : ℝ) ^ ((20013 / 160000 : ℝ) + (1 / 1000 : ℝ)) *
          ((M : ℝ) + 1) ^ (stage2MoebiusExponent + (1 / 1000 : ℝ)) :=
        hbil hMeven hM2 hD hA₀ hQ hQM α β hBα hBβ hα hβ
    _ ≤ C * Bα * Bβ * ((M : ℝ) + 1) ^ ((1 / 20 : ℝ) * (1 + (1 / 1000 : ℝ))) *
          ((M : ℝ) + 1) ^ ((51 / 100 : ℝ) * ((20013 / 160000 : ℝ) + (1 / 1000 : ℝ))) *
          ((M : ℝ) + 1) ^ (stage2MoebiusExponent + (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hDA_rpow (by positivity))
            hQ_rpow (by positivity) (by positivity))
          (by positivity)
    _ = C * Bα * Bβ *
          ((M : ℝ) + 1) ^
            ((1 / 20 : ℝ) * (1 + (1 / 1000 : ℝ)) +
              (51 / 100 : ℝ) * ((20013 / 160000 : ℝ) + (1 / 1000 : ℝ)) +
              (stage2MoebiusExponent + (1 / 1000 : ℝ))) := by
        rw [mul_assoc (C * Bα * Bβ), mul_assoc (C * Bα * Bβ),
          ← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
        ring
    _ ≤ C * Bα * Bβ * ((M : ℝ) + 1) ^ (99 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1
            (by unfold stage2MoebiusExponent; norm_num))
          (by positivity)

end

end GaloisForLFunctions.Goldbach.Parity

#print axioms GaloisForLFunctions.Goldbach.Parity.predecessorMarkOddSum_eq_zero_of_moebius_q_zero
#print axioms GaloisForLFunctions.Goldbach.Parity.predecessorMarkOddSum_eq_zero_of_moebius_gcd_zero
#print axioms GaloisForLFunctions.Goldbach.Parity.predecessorMarkOddSum_eq_coprime_moebius_diff
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_abs_predecessorMarkOddSum_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_bilinear_predecessorMark_typeI_le
#print axioms GaloisForLFunctions.Goldbach.Parity.exists_power_saving_predecessorMark_past_sqrt
