import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Apparatus
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTime.Survival

/-! # Normalization criterion for sequential quantum responses -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset CoassociativeSplitting ModeCapacities UniversalResponse LossChannel NormalizedTime

/-- An active interior share has arbitrarily small active powers; each sufficiently small
power factors through the half-share. -/
private theorem half_of_active {A : ℝ → ℂ} (seq : sequential A) {x : ℝ} (hx : x∈Set.Ioo (0:ℝ) 1)
    (active : A x≠0) : A (1/2)≠0 := by
  have sx : x∈Shares := ⟨hx.1,hx.2.le⟩
  have unit := seq 1 ⟨zero_lt_one,le_rfl⟩ x sx
  rw [one_mul] at unit
  have unitA := mul_right_cancel₀ active (unit.symm.trans (one_mul _).symm)
  have powA (n : ℕ) : A (x^n)=(A x)^n := by
    induction n with
    | zero => simpa only [pow_zero] using unitA
    | succ n ih => rw [pow_succ,seq _ (NoiseThreshold.pow_share sx n) _ sx,ih,pow_succ]
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/2) hx.2
  have hc : 2*x^n∈Shares := ⟨mul_pos (by norm_num) (pow_pos hx.1 _),by linarith only [small]⟩
  have via := seq (1/2) ⟨by norm_num,by norm_num⟩ (2*x^n) hc
  rw [show (1/2:ℝ)*(2*x^n)=x^n by ring,powA] at via
  intro zero
  rw [zero,zero_mul] at via
  exact pow_ne_zero _ active via

/-- At any positive split, some column gain gives an isometry exactly when the
balanced amplitude is nonzero. This characterizes admissibility from the apparatus itself. -/
theorem gain_exists_iff {A : ℝ → ℂ} (seq : sequential A) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) :
    (∃ g, isometric (gained g (routing A u v))) ↔ A (1/2)≠0 := by
  constructor
  · rintro ⟨g,iso⟩
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    let n := singlePrime p
    let x := branch u v 1 p.val
    let y := branch u v p.val 1
    have left : 0<x := branch_pos hu hv 1 n
    have right : 0<y := branch_pos hu hv n 1
    have total : x+y=1 := (pair_sum p (fun d => branch u v d.1 d.2)).symm.trans (branch_sum hu hv n)
    have m : mass (routing A u v) n=‖A x‖^2+‖A y‖^2 := by
      change (∑ i : p.val.divisorsAntidiagonal, ‖A (branch u v i.val.1 i.val.2)‖^2)=_
      rw [univ_eq_attach,sum_attach _ (fun d : ℕ × ℕ => ‖A (branch u v d.1 d.2)‖^2)]
      exact pair_sum p _
    by_cases yes : A x≠0
    · exact half_of_active seq ⟨left,by linarith only [total,right]⟩ yes
    · have no := not_ne_iff.mp yes
      apply half_of_active seq (x:=y) ⟨right,by linarith only [total,left]⟩
      intro zero
      have normed := (gained_isometry_iff _ _).mp iso n
      rw [m,no,zero,norm_zero,zero_pow (by norm_num : 2≠0),add_zero,mul_zero] at normed
      exact zero_ne_one normed
  · intro active
    exact ⟨gain _,device_isometry (⟨A,seq,active⟩ : Response) hu hv⟩

#print axioms gain_exists_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
