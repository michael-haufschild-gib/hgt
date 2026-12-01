import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ModeCapacities.Partition
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CoherentRay.Readings

/-! # Conditional early-emission probability parametrizes all interior time cuts -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality

open ModeCapacities CoherentRay

abbrev Fraction := Set.Ioo (0:ℝ) 1
abbrev Cut (T : Duration) := Set.Ioo (0:ℝ) T.val

def early (t : ℝ) := emit t
def late (t r : ℝ) := survive t * emit r

theorem early_pos {t : ℝ} (ht : 0<t) : positive (early t) := emit_pos ht
theorem late_pos (t : ℝ) {r : ℝ} (hr : 0<r) : positive (late t r) :=
  fun p => mul_pos (survive_pos t p) (emit_pos hr p)

def fraction (p : Nat.Primes) (T : Duration) (t : Cut T) :=
  share (early t.val) (late t.val (T.val-t.val)) p

private theorem total (t r : ℝ) : early t + late t r = emit (t+r) := by
  unfold early late emit
  rw [←survive_mul]
  ring

theorem fraction_eq (p : Nat.Primes) (T : Duration) (t : Cut T) :
    fraction p T t = (1-survive t.val p.val)/(1-survive T.val p.val) := by
  have cap := congrFun (total t.val (T.val-t.val)) p.val
  rw [show t.val+(T.val-t.val)=T.val by abel] at cap
  change early t.val p.val / ((early t.val + late t.val (T.val-t.val)) p.val) = _
  exact congrArg (fun z : ℝ => early t.val p.val / z) cap

private def target (p : Nat.Primes) (T : Duration) (x : Fraction) : ℝ := 1-x.val*emit T.val p.val

private theorem target_bounds (p : Nat.Primes) (T : Duration) (x : Fraction) :
    survive T.val p.val < target p T x ∧ target p T x < 1 := by
  have emitPos := emit_pos T.property p
  have gt := mul_lt_of_lt_one_left emitPos x.property.2
  have nz := mul_pos x.property.1 emitPos
  change survive T.val p.val < 1-x.val*emit T.val p.val ∧ 1-x.val*emit T.val p.val < 1
  constructor
  · change x.val*(emit T.val p.val) < 1-survive T.val p.val at gt
    linarith only [gt]
  · linarith only [nz]

private theorem energy_pos (p : Nat.Primes) : 0<Real.log p.val :=
  Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)

private def clock (p : Nat.Primes) (T : Duration) (x : Fraction) :=
  -Real.log (target p T x)/Real.log p.val

/-- The unique time at which a prescribed fraction of all losses
have already occurred, expressed in units of the prime energy. -/
def cut (p : Nat.Primes) (T : Duration) (x : Fraction) : Cut T :=
  ⟨clock p T x,by
    have interval := target_bounds p T x
    have nz := (survive_pos T.val p).trans interval.1
    have lower := Real.log_lt_log (survive_pos T.val p) interval.1
    rw [survive,Real.log_exp] at lower
    exact ⟨div_pos (neg_pos.mpr (Real.log_neg nz interval.2)) (energy_pos p),
      (div_lt_iff₀ (energy_pos p)).mpr (by linarith only [lower])⟩⟩

theorem cut_time (p : Nat.Primes) (T : Duration) (x : Fraction) :
    (cut p T x).val = -Real.log (1-x.val*(1-survive T.val p.val))/Real.log p.val := rfl

theorem fraction_cut (p : Nat.Primes) (T : Duration) (x : Fraction) : fraction p T (cut p T x)=x.val := by
  rw [fraction_eq]
  have pos := (survive_pos T.val p).trans (target_bounds p T x).1
  have hit : survive (cut p T x).val p.val = target p T x := by
    change Real.exp (-(-Real.log (target p T x)/Real.log p.val)*Real.log p.val) = _
    rw [neg_div, neg_neg, div_mul_cancel₀ _ (energy_pos p).ne',Real.exp_log pos]
  rw [hit]
  change (1-(1-x.val*emit T.val p.val))/emit T.val p.val=x.val
  rw [sub_sub_cancel, mul_div_cancel_right₀ _ (emit_pos T.property p).ne']

theorem unique_cut (p : Nat.Primes) (T : Duration) (x : Fraction) (t : Cut T) :
    fraction p T t=x.val ↔ t=cut p T x := by
  constructor
  · intro h
    have eqn := h.trans (fraction_cut p T x).symm
    rw [fraction_eq,fraction_eq] at eqn
    have d : 1-survive T.val p.val ≠ 0 := (emit_pos T.property p).ne'
    have same := (div_left_inj' d).mp eqn
    have surv : survive t.val p.val = survive (cut p T x).val p.val := by linarith only [same]
    exact Subtype.ext (neg_injective (mul_right_cancel₀ (energy_pos p).ne' (Real.exp_injective surv)))
  · rintro rfl
    exact fraction_cut p T x

#print axioms cut_time
#print axioms fraction_cut
#print axioms unique_cut

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality
