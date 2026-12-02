import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.ZMod.Units

/-! The principal units modulo a prime power form a cyclic prime-power group.
Powering kills the small-level quotient and puts cyclotomic values in this group. -/

namespace GroundTheory.ProfCoh.CyclotomicLayer

variable (p : ℕ) [hp : Fact p.Prime]

def principalDepth : ℕ := if p = 2 then 2 else 1

def principalExponent : ℕ := if p = 2 then 2 else p - 1

omit hp in
theorem principalDepth_pos : 0 < principalDepth p := by
  unfold principalDepth
  split <;> omega

theorem principalExponent_pos : 0 < principalExponent p := by
  unfold principalExponent
  have := hp.out.two_le
  split <;> omega

theorem pow_principalExponent (x : (ZMod (p ^ principalDepth p))ˣ) :
    x ^ principalExponent p = 1 := by
  rw [← show Fintype.card (ZMod (p ^ principalDepth p))ˣ = principalExponent p from by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (principalDepth_pos p)]
    by_cases he : p = 2
    · subst p
      norm_num [principalDepth, principalExponent]
    · simp [principalDepth, principalExponent, he]]
  exact pow_card_eq_one (x := x)

def principalUnits (n : ℕ) : Subgroup (ZMod (p ^ (n + principalDepth p)))ˣ :=
  (ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_left (principalDepth p) n))).ker

theorem card_principalUnits (n : ℕ) : Nat.card (principalUnits p n) = p ^ n := by
  let d := principalDepth p
  have hd : 0 < d := principalDepth_pos p
  have hn : 0 < n + d := by omega
  have h := Subgroup.card_mul_index (principalUnits p n)
  rw [principalUnits, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective _), Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod (p ^ d))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ (n + d)))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp.out hd, Nat.totient_prime_pow hp.out hn] at h
  have hsum : n + d - 1 = n + (d - 1) := by omega
  have hr : p ^ (n + d - 1) * (p - 1) = p ^ n * (p ^ (d - 1) * (p - 1)) := by
    rw [hsum, pow_add, mul_assoc]
  have hpos : 0 < p ^ (d - 1) * (p - 1) := by
    have := hp.out.two_le
    exact Nat.mul_pos (pow_pos hp.out.pos _) (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans hr)

private theorem coprime_principalGenerator (k : ℕ) :
    Nat.Coprime (1 + p ^ principalDepth p) (p ^ k) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro h
  rw [add_comm] at h
  exact hp.out.not_dvd_one
    ((Nat.dvd_add_right (dvd_pow_self _ (principalDepth_pos p).ne')).1 h)

def principalGenerator (n : ℕ) : (ZMod (p ^ (n + principalDepth p)))ˣ :=
  ZMod.unitOfCoprime (1 + p ^ principalDepth p) (coprime_principalGenerator p _)

@[simp] theorem coe_principalGenerator (n : ℕ) :
    (principalGenerator p n : ZMod (p ^ (n + principalDepth p))) =
      1 + (p : ZMod _) ^ principalDepth p := by
  simp [principalGenerator]

theorem orderOf_principalGenerator (n : ℕ) : orderOf (principalGenerator p n) = p ^ n := by
  have hdepth : principalDepth p + 2 ≤ p * principalDepth p := by
    by_cases he : p = 2
    · subst p
      norm_num [principalDepth]
    · have := hp.out.two_le
      simp only [principalDepth, if_neg he, mul_one]
      omega
  rw [← orderOf_units, coe_principalGenerator]
  simpa using ZMod.orderOf_one_add_mul_prime_pow hp.out _ (principalDepth_pos p).ne'
    hdepth 1 (by norm_cast; exact hp.out.not_dvd_one) n

theorem principalGenerator_mem (n : ℕ) : principalGenerator p n ∈ principalUnits p n := by
  rw [principalUnits, MonoidHom.mem_ker]
  apply Units.ext
  simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, coe_principalGenerator,
    map_add, map_one, map_pow, map_natCast, Units.val_one]
  rw [← Nat.cast_pow, ZMod.natCast_self, add_zero]

instance (n : ℕ) : IsCyclic (principalUnits p n) := by
  have hgen : Subgroup.zpowers (principalGenerator p n) = principalUnits p n :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 (principalGenerator_mem p n)) (by
      rw [card_principalUnits, Nat.card_zpowers, orderOf_principalGenerator])
  exact (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨_, hgen⟩

def principalPower (n : ℕ) : (ZMod (p ^ (n + principalDepth p)))ˣ →* principalUnits p n :=
  (powMonoidHom (principalExponent p)).codRestrict (principalUnits p n) fun x => by
    rw [principalUnits, MonoidHom.mem_ker, powMonoidHom_apply, map_pow, pow_principalExponent]

theorem coe_principalPower (n : ℕ) (x : (ZMod (p ^ (n + principalDepth p)))ˣ) :
    ((principalPower p n x : (ZMod (p ^ (n + principalDepth p)))ˣ) : ZMod _) =
      (x : ZMod (p ^ (n + principalDepth p))) ^ principalExponent p :=
  rfl

private theorem pow_dvd_orderOf_of_pow_ne_one {n e : ℕ} (u : principalUnits p n)
    (hnontrivial : u ^ (p ^ (e - 1)) ≠ 1) : p ^ e ∣ orderOf u := by
  have horder := orderOf_dvd_natCard u
  rw [card_principalUnits] at horder
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 horder
  rw [hi]
  apply Nat.pow_dvd_pow
  by_contra! hil
  exact hnontrivial (orderOf_dvd_iff_pow_eq_one.mp (hi ▸ Nat.pow_dvd_pow p (by omega)))

theorem pow_dvd_orderOf_principalPower_of_natCast {n e r : ℕ}
    (hr : 1 < r)
    (hbound : r ^ (principalExponent p * p ^ (e - 1)) < p ^ (n + principalDepth p))
    (x : (ZMod (p ^ (n + principalDepth p)))ˣ) (hx : (x : ZMod (p ^ (n + principalDepth p))) = (r : ZMod (p ^ (n + principalDepth p)))) :
    p ^ e ∣ orderOf (principalPower p n x) := by
  apply pow_dvd_orderOf_of_pow_ne_one p
  intro hpow
  have hcast := congrArg (fun u : principalUnits p n =>
    ((u.val : (ZMod (p ^ (n + principalDepth p)))ˣ) : ZMod (p ^ (n + principalDepth p)))) hpow
  change (((principalPower p n x).val : ZMod (p ^ (n + principalDepth p))) ^ (p ^ (e - 1))) = 1 at hcast
  rw [coe_principalPower, hx, ← pow_mul, ← Nat.cast_pow] at hcast
  have hmod : r ^ (principalExponent p * p ^ (e - 1)) ≡ 1 [MOD p ^ (n + principalDepth p)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_one] using hcast
  have hlarge : 1 < r ^ (principalExponent p * p ^ (e - 1)) :=
    one_lt_pow₀ hr (Nat.mul_ne_zero (principalExponent_pos p).ne' (pow_ne_zero _ hp.out.ne_zero))
  exact (ne_of_gt hlarge) (hmod.eq_of_lt_of_lt hbound (hlarge.trans hbound))

theorem pow_dvd_orderOf_principalPower_generator {n e : ℕ} (hn : e + 1 ≤ n) :
    p ^ e ∣ orderOf (principalPower p n (principalGenerator p n)) := by
  by_cases he : e = 0
  · simp [he]
  apply pow_dvd_orderOf_of_pow_ne_one p
  intro hpow
  have hgen : principalGenerator p n ^ (principalExponent p * p ^ (e - 1)) = 1 := by
    let f := (principalUnits p n).subtype
    have hf := congrArg f hpow
    rw [map_pow, map_one] at hf
    rw [pow_mul]
    exact hf
  have hd := orderOf_dvd_of_pow_eq_one hgen
  rw [orderOf_principalGenerator] at hd
  have hlt : principalExponent p < p ^ 2 := by
    by_cases hp2 : p = 2
    · subst p
      norm_num [principalExponent]
    · rw [principalExponent, if_neg hp2, pow_two]
      exact (Nat.sub_lt hp.out.pos Nat.one_pos).trans_le (Nat.le_mul_of_pos_left p hp.out.pos)
  refine Nat.not_lt_of_ge (Nat.le_of_dvd ?_ hd) ?_
  · exact Nat.mul_pos (principalExponent_pos p) (pow_pos hp.out.pos _)
  · calc
      _ < p ^ 2 * p ^ (e - 1) := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hp.out.pos _)
      _ ≤ p ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right hp.out.pos (by omega)

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.card_principalUnits
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.pow_dvd_orderOf_principalPower_of_natCast
#print axioms GroundTheory.ProfCoh.CyclotomicLayer.pow_dvd_orderOf_principalPower_generator
