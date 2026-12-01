import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality.Cuts
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.CoherentRay.TwoShells.Rigidity

/-! # A single lost prime measured before and after an interior time cut -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality

open ModeCapacities CoherentRay SquareTest
open scoped ComplexConjugate

private def loss (s : ℂ) (T : Duration) (p : Nat.Primes) :=
  kernel s (emit T.val) (survive T.val) (rayState p 1) 1

private def history (s : ℂ) (T : Duration) (t : Cut T) (a b : ℕ+) :=
  kernel s (emit t.val) (survive t.val) a b *
    kernel s (emit (T.val-t.val)) (survive (T.val-t.val)) b 1

/-- Compare the paired weights of the two distinguishable loss times
with the paired weight when emission time is unrecorded. -/
def reading (w s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T) :=
  let P := rayState p 1
  (conj (history w T t P 1) * history s T t P 1 +
    conj (history w T t 1 P) * history s T t 1 P) / (conj (loss w T p) * loss s T p)

private theorem factor (s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T)
    (a b : ℕ+) (ab : a*b=rayState p 1) : history s T t a b =
      loss s T p * kernel s (early t.val) (late t.val (T.val-t.val)) a b := by
  have ref := time_refinement s t.property.1 (sub_pos.mpr t.property.2) a b 1
  rw [show t.val+(T.val-t.val)=T.val by abel, ab, mul_one] at ref
  exact ref.symm

private theorem single_shares (s : ℂ) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    kernel s u v (rayState p 1) 1 = power s (share u v p) ∧
    kernel s u v 1 (rayState p 1) = power s (share v u p) := by
  have vac : rayState p 0=1 := PNat.coe_injective (pow_zero _)
  constructor
  · simpa [vac,unit_power] using amplitude_ray s hu hv p 1 0
  · simpa [vac,unit_power] using amplitude_ray s hu hv p 0 1

theorem reading_eq (w s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T) :
    reading w s p T t = power (conj w+s) (fraction p T t) +
      power (conj w+s) (1-fraction p T t) := by
  let u := early t.val
  let v := late t.val (T.val-t.val)
  have hu : positive u := early_pos t.property.1
  have hv : positive v := late_pos t.val (sub_pos.mpr t.property.2)
  have other : share v u p = 1-fraction p T t := by
    change share v u p=1-share u v p
    linarith only [share_sum hu hv p]
  let P := rayState p 1
  have first (q : ℂ) : history q T t P 1 = loss q T p * power q (fraction p T t) :=
    (factor q p T t P 1 (mul_one P)).trans (congrArg (loss q T p * ·) (single_shares q hu hv p).1)
  have second (q : ℂ) : history q T t 1 P = loss q T p * power q (1-fraction p T t) := by
    rw [←other]
    exact (factor q p T t 1 P (one_mul P)).trans (congrArg (loss q T p * ·) (single_shares q hu hv p).2)
  have nz (q : ℂ) : loss q T p ≠ 0 := Complex.exp_ne_zero _
  change (conj (history w T t P 1) * history s T t P 1 + conj (history w T t 1 P) * history s T t 1 P) /
    (conj (loss w T p)*loss s T p) = _
  apply (div_eq_iff (mul_ne_zero ((map_ne_zero _).mpr (nz w)) (nz s))).mpr
  simp only [first,second,map_mul]
  rw [←paired_power w s (fraction p T t),←paired_power w s (1-fraction p T t)]
  ring

#print axioms reading_eq

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality
