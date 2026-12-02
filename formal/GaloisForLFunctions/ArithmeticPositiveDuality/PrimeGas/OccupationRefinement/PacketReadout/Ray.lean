import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Apparatus
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SquareTest.Odds
import GaloisForLFunctions.HTGeometry.PrimeRadialFusionNaturality
import GaloisForLFunctions.RHTower.Sieve.ExponentialJet

/-! # The no-emission reading for packets of one prime -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset ModeCapacities UniversalResponse LossChannel SquareTest

/-- Reciprocal packet survival with measured elementary odds y. -/
def row (A : Response) (y : ℝ) (k : ℕ) :=
  ∑ j∈range (k+1), W A (k.choose j : ℝ)*y^j

theorem row_zero (A : Response) (y : ℝ) : row A y 0=1 := by simp [row,W_one]

theorem row_one (A : Response) (y : ℝ) : row A y 1=1+y := by
  rw [row,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,W_one,pow_zero,pow_one,one_mul]

private theorem bin_weight (A : Response) {u v : ℝ} (hu : 0<u) (hv : 0<v) {k j : ℕ} (hj : j≤k) :
    W A (binomial u v j (k-j)) =
      (W A (v/(u+v)))^k * (W A (k.choose j:ℝ)*(W A (u/v))^j) := by
  let e := u/(u+v)
  let r := v/(u+v)
  have he : 0<e := div_pos hu (add_pos hu hv)
  have hr : 0<r := div_pos hv (add_pos hu hv)
  have odds := div_pos hu hv
  have restore : e=(u/v)*r := by
    change u/(u+v)=u/v*(v/(u+v))
    field_simp [hv.ne',(add_pos hu hv).ne']
  have elementary : W A e=W A (u/v)*W A r := restore ▸ W_mul A odds hr
  have count : j+(k-j)=k := by omega
  have powers : (W A r)^k=(W A r)^j*(W A r)^(k-j) := (congrArg (fun i : ℕ => (W A r)^i) count.symm).trans (pow_add _ _ _)
  unfold binomial
  rw [count]
  change W A ((k.choose j:ℝ)*(e^j*r^(k-j))) = (W A r)^k*_
  rw [W_mul A (Nat.cast_pos.mpr (Nat.choose_pos hj)) (mul_pos (pow_pos he _) (pow_pos hr _)),
    W_mul A (pow_pos he _) (pow_pos hr _),W_pow A he,W_pow A hr,elementary,mul_pow,powers]
  ring

/-- The probability of retaining the packet is read from the normalized quantum kernel. -/
theorem packet_reading (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) (k : ℕ) :
    stay A u v (rayState p k)=1/row A (W A (u p.val/v p.val)) k := by
  let r := W A (v p.val/(u p.val+v p.val))
  let y := W A (u p.val/v p.val)
  have atom (j : ℕ) (hj : j≤k) : W A (branch u v (p.val^j) (p.val^(k-j)))=r^k*(W A (k.choose j:ℝ)*y^j) := by
    rw [branch_on_ray,prime_ray (hu p) (hv p)]
    exact bin_weight A (hu p) (hv p) hj
  have numerator : W A (branch u v 1 (p.val^k))=r^k := by
    simpa only [pow_zero,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,W_one,mul_one] using atom 0 (Nat.zero_le k)
  have den : mass (routing A.val u v) (rayState p k)=r^k*row A y k := by
    rw [mass_sum A hu hv]
    change (∑ d∈(p.val^k).divisorsAntidiagonal, W A (branch u v d.1 d.2))=_
    rw [HTGeometry.divisorsAntidiagonal_prime_pow,sum_map]
    change (∑ d∈HasAntidiagonal.antidiagonal k, W A (branch u v (p.val^d.1) (p.val^d.2)))=_
    rw [_root_.RHTower.Sieve.sum_nat_antidiagonal_eq_range_real,row,mul_sum]
    exact sum_congr rfl fun j hj => atom j (mem_range_succ_iff.mp hj)
  rw [stay,device_probability A hu hv,one_mul,den]
  change W A (branch u v 1 (p.val^k))/(r^k*row A y k)=_
  rw [numerator]
  have nr := (pow_pos (W_pos A (div_pos (hv p) (add_pos (hu p) (hv p)))) k).ne'
  simpa only [mul_one] using mul_div_mul_left (1:ℝ) (row A y k) nr

#print axioms packet_reading

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
