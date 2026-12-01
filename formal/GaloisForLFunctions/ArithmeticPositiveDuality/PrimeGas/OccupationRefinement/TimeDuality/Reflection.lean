import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality.Readout

/-! # The reflected exponent from two chronological measurements on a single particle -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality

open ModeCapacities CoherentRay CoherentRay.TwoShells
open scoped ComplexConjugate

def half : Fraction := ⟨1/2,by norm_num,by norm_num⟩

private theorem half_iff (w s : ℂ) (p : Nat.Primes) (T : Duration) :
    reading w s p T (cut p T half) = 1 ↔ power (conj w+s) 2=2 := by
  let z := conj w+s
  rw [reading_eq,fraction_cut]
  change power z (1/2) + power z (1-1/2) = 1 ↔ power z 2=2
  rw [show (1:ℝ)-1/2=1/2 by norm_num, ←two_mul]
  have prod := power_mul z (by norm_num : 0<(2:ℝ)) (by norm_num : 0<(1/2:ℝ))
  rw [show (2:ℝ)*(1/2)=1 by norm_num, unit_power] at prod
  exact ⟨fun H => mul_right_cancel₀ (power_ne z (1/2)) (prod.symm.trans H.symm),
    fun H => by rw [H] at prod; exact prod.symm⟩

theorem balanced_ambiguity (w s : ℂ) (p : Nat.Primes) (T : Duration) :
    reading w s p T (cut p T half)=1 ↔ lattice (conj w+s) :=
  (half_iff w s p T).trans (dyadic_iff _)

private theorem reflected (s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T) :
    reading (1-conj s) s p T t=1 := by
  let u := early t.val
  let v := late t.val (T.val-t.val)
  have hu : positive u := early_pos t.property.1
  have hv : positive v := late_pos t.val (sub_pos.mpr t.property.2)
  have fst : 0<fraction p T t := share_pos hu hv p
  have both := share_sum hu hv p
  change fraction p T t + share v u p=1 at both
  have snd : 0<1-fraction p T t := by linarith only [both,share_pos hv hu p]
  rw [reading_eq,map_sub,map_one,Complex.conj_conj,sub_add_cancel,power_at_one fst,
    power_at_one snd,←Complex.ofReal_add,show fraction p T t+(1-fraction p T t)=1 by abel,Complex.ofReal_one]

/-- For every positive total duration, the balanced cut and any other
interior cut on the same lost particle recover the full reflected exponent. -/
theorem two_cuts_iff (w s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T) (distinct : t≠cut p T half) :
    reading w s p T (cut p T half)=1 ∧ reading w s p T t=1 ↔ w=1-conj s := by
  constructor
  · rintro ⟨balanced,other⟩
    let u := early t.val
    let v := late t.val (T.val-t.val)
    let z := conj w+s
    have hu : positive u := early_pos t.property.1
    have hv : positive v := late_pos t.val (sub_pos.mpr t.property.2)
    have unequal : share u v p ≠ 1/2 := fun h => distinct ((unique_cut p T half t).mp h)
    have right : share v u p=1-fraction p T t := by
      change share v u p=1-share u v p
      linarith only [share_sum hu hv p]
    have add : power z (share u v p)+power z (share v u p)=1 := by
      rw [right]
      exact (reading_eq w s p T t).symm.trans other
    have two := (half_iff w s p T).mp balanced
    have pair : double w s u v p := by
      simp only [double,ray_polynomial w s hu hv,polynomial_one,polynomial_two,two]
      refine ⟨add,?_⟩
      calc
        _ = (power z (share u v p)+power z (share v u p))^2 := by ring
        _ = 1 := by rw [add,one_pow]
    exact ((double_iff w s hu hv p).mp pair).resolve_right fun h => unequal h.1
  · rintro rfl
    exact ⟨reflected s p T _,reflected s p T _⟩

/-- A device serves as its own dual at both cuts exactly on the critical line. -/
theorem self_dual_iff (s : ℂ) (p : Nat.Primes) (T : Duration) (t : Cut T) (distinct : t≠cut p T half) :
    reading s s p T (cut p T half)=1 ∧ reading s s p T t=1 ↔ s.re=1/2 := by
  rw [two_cuts_iff s s p T t distinct]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.one_re,Complex.conj_re] at hr
    linarith only [hr]
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.one_re,Complex.conj_re]
      linarith only [h]
    · simp

/-- Two realizable readings of the same prime determine the unique
partner and its action on the completed partition function. -/
theorem completed_partition (s : ℂ) (p : Nat.Primes) (T : Duration) :
    ∃! w : ℂ, (reading w s p T (cut p T half)=1 ∧
      reading w s p T (cut p T ⟨1/3,by norm_num,by norm_num⟩)=1) ∧
      completedRiemannZeta (conj w)=completedRiemannZeta s := by
  let third : Fraction := ⟨1/3,by norm_num,by norm_num⟩
  have ne : cut p T third ≠ cut p T half := by
    intro same
    have h := congrArg (fraction p T) same
    rw [fraction_cut,fraction_cut] at h
    norm_num [third,half] at h
  refine ⟨1-conj s,⟨⟨reflected s p T _,reflected s p T _⟩,?_⟩,?_⟩
  · rw [map_sub,map_one,Complex.conj_conj,completedRiemannZeta_one_sub]
  · exact fun w h => (two_cuts_iff w s p T _ ne).mp h.1

#print axioms balanced_ambiguity
#print axioms two_cuts_iff
#print axioms self_dual_iff
#print axioms completed_partition

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.TimeDuality
