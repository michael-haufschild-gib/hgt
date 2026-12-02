import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly.Divisors
import GaloisForLFunctions.RHTower.DyadicEulerTelescope

/-! # Exact convergence domain for every positive observation duration -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly

open ModeCapacities ParticleAssembly NormalizedTrace
open NormalizedTime (singlePrime odds odds_pos survival_eq calibrated_isometric)

private theorem elementary (s : ℂ) (t : Duration) (p : Nat.Primes) :
    survival s t (singlePrime p) = 1/(1+(odds p t.val)^(2*s.re)) :=
  survival_eq s p t (calibrated_isometric s t)

private theorem odds_mono (t : Duration) {p q : Nat.Primes} (hpq : p.val≤q.val) : odds p t.val ≤ odds q t.val := by
  have ht : 0<t.val := t.property
  have logs := Real.log_le_log (Nat.cast_pos.mpr p.property.pos : (0:ℝ)<p.val) (Nat.cast_le.mpr hpq)
  have surv : survive t.val q.val ≤ survive t.val p.val := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left logs (neg_nonpos.mpr ht.le))
  have oddsForm (r : Nat.Primes) : odds r t.val = 1/survive t.val r.val-1 := by
    change (1-survive t.val r.val)/survive t.val r.val=_
    rw [sub_div,div_self (survive_pos t.val r).ne']
  rw [oddsForm,oddsForm]
  exact sub_le_sub_right (one_div_le_one_div_of_le (survive_pos t.val q) surv) _

/-- A common positive fraction of the prime Gibbs weights survives even arbitrarily early in time. -/
private theorem prime_minorant (s : ℂ) (t : Duration) :
    ∃ c : ℝ, 0<c ∧ ∀ p : Nat.Primes, c*boltzmann (t.val*max (2*s.re) 0) (singlePrime p) ≤ survival s t (singlePrime p) := by
  let a := 2*s.re
  by_cases ha : 0≤a
  · refine ⟨1/2,by norm_num,?_⟩
    intro p
    rw [max_eq_left ha,←boltzmann_power,elementary]
    let v := survive t.val p.val
    have pos : 0<v := survive_pos t.val p
    have small : v≤1 := (sub_pos.mp (show 0<1-v from emit_pos t.property p)).le
    have up : odds p t.val ≤ v⁻¹ := by
      change (1-v)/v ≤ v⁻¹
      rw [←one_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ pos.le) pos.le
    have oddsBound : (odds p t.val)^a ≤ (v^a)⁻¹ := (Real.rpow_le_rpow (odds_pos p t).le up ha).trans_eq (Real.inv_rpow pos.le _)
    have bound := mul_le_mul_of_nonneg_left oddsBound (Real.rpow_pos_of_pos pos a).le
    rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos pos a).ne'] at bound
    change 1/2*v^a ≤ 1/(1+(odds p t.val)^a)
    apply (le_div_iff₀ (add_pos zero_lt_one (Real.rpow_pos_of_pos (odds_pos p t) a))).mpr
    linarith only [bound,Real.rpow_le_one pos.le small ha]
  · let two : Nat.Primes := ⟨2,Nat.prime_two⟩
    let c := 1/(1+(odds two t.val)^a)
    refine ⟨c,one_div_pos.mpr (add_pos zero_lt_one (Real.rpow_pos_of_pos (odds_pos two t) _)),?_⟩
    intro p
    rw [max_eq_right (le_of_not_ge ha),mul_zero,boltzmann,neg_zero,zero_mul,Real.exp_zero,mul_one,elementary]
    apply one_div_le_one_div_of_le (add_pos zero_lt_one (Real.rpow_pos_of_pos (odds_pos p t) a))
    exact add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (odds_pos two t) (odds_mono t p.property.two_le) (le_of_not_ge ha))

private theorem necessary {β : ℝ} (s : ℂ) (t : Duration) (hs : Summable (oneSample β s t)) :
    1<β+t.val*max (2*s.re) 0 := by
  by_contra! outside
  obtain ⟨c,hc,lower⟩ := prime_minorant s t
  have injective : Function.Injective singlePrime := fun _ _ h => Subtype.ext (congrArg PNat.val h)
  have primeSum := (hs.comp_injective injective).mul_left c⁻¹
  apply _root_.RHTower.not_summable_primeReciprocal
  apply Summable.of_nonneg_of_le (fun p : Nat.Primes => (one_div_pos.mpr (Nat.cast_pos.mpr p.property.pos)).le) _ primeSum
  intro p
  let n := singlePrime p
  have cmp : boltzmann 1 n ≤ boltzmann (β+t.val*max (2*s.re) 0) n := boltzmann_antitone n outside
  rw [boltzmann_at_one,boltzmann_add] at cmp
  have weighted := mul_le_mul_of_nonneg_left (lower p) (boltzmann_pos β n).le
  change 1/(p.val:ℝ) ≤ c⁻¹ * oneSample β s t n
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hc).mpr
  calc
    _ ≤ (boltzmann β n * boltzmann (t.val*max (2*s.re) 0) n)*c := mul_le_mul_of_nonneg_right cmp hc.le
    _ = boltzmann β n*(c*boltzmann (t.val*max (2*s.re) 0) n) := by ring
    _ ≤ _ := weighted

private theorem majorant {β : ℝ} (s : ℂ) (t : Duration) (inside : 1<β+t.val*max (2*s.re) 0) :
    ∃ r C : ℝ, 1<r ∧ 0<C ∧ ∀ n, oneSample β s t n ≤ C*boltzmann r n := by
  rcases lt_or_ge 0 (2*s.re) with pos|neg
  · rw [max_eq_left pos.le] at inside
    exact subpower_majorant s pos t inside
  · rw [max_eq_right neg,mul_zero,add_zero] at inside
    refine ⟨β,1,inside,zero_lt_one,fun n => ?_⟩
    rw [one_mul]
    exact mul_le_of_le_one_right (boltzmann_pos _ _).le (survival_le_one s t n)

theorem single_domain (β : ℝ) (s : ℂ) (t : Duration) :
    Summable (oneSample β s t) ↔ 1<β+t.val*max (2*s.re) 0 := by
  refine ⟨necessary s t,?_⟩
  intro good
  obtain ⟨r,C,hr,_,upper⟩ := majorant s t good
  exact Summable.of_nonneg_of_le (fun n => (mul_pos (boltzmann_pos β n) (survival_pos s t n)).le)
    upper (((summable_boltzmann_iff _).mpr hr).mul_left C)

theorem pair_domain (β : ℝ) (s : ℂ) (t : Duration) (how : Protocol) :
    Summable (entry β s t how) ↔ 1<β+t.val*max (2*s.re) 0 := by
  constructor
  · intro h
    have single := h.comp_injective (show Function.Injective (fun n : ℕ+ => (n,(1:ℕ+))) from fun _ _ eqn => congrArg Prod.fst eqn)
    exact (single_domain β s t).mp (single.congr fun n => entry_vacuum β s t how n)
  · intro good
    cases how with
    | separate =>
      have one := (single_domain β s t).mpr good
      exact summable_mul_of_summable_norm one.norm one.norm
    | joined =>
      obtain ⟨r,C,hr,_,upper⟩ := majorant s t good
      have one := (summable_boltzmann_iff _).mpr hr
      have prod := summable_mul_of_summable_norm one.norm one.norm
      apply Summable.of_nonneg_of_le (fun d => (entry_pos β s t .joined d).le) _ (prod.mul_left C)
      intro d
      exact (upper (d.1*d.2)).trans_eq (congrArg (fun z : ℝ => C*z) (boltzmann_mul r d.1 d.2))

#print axioms single_domain
#print axioms pair_domain

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ThermalAssembly
