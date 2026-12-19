import GaloisForLFunctions.HTGeometry.ConstraintRelativity.GeometricElimination

/-!
# The exact cost of an endpoint value

Among all polynomials of degree at most n with prescribed value z
at zero, the minimum squared norm for the geometric moment form
is a strictly decreasing product times z squared. The minimizing
coefficients are obtained by undoing the consecutive eliminations.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section
open Polynomial
namespace Spectral
variable {a b : ℝ} {N h m i j : ℕ} {s t : ℝ[X]}

local notation "M" => geometricKallenLehmannMoment
variable {p q : ℕ → ℝ} {n r : ℕ}

/-- The Christoffel function at zero, indexed by polynomial degree. -/
def price (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a * (factor a b (n+1) 0)^2 * price a b n

theorem price_product (a b : ℝ) (n : ℕ) :
    price a b n = a^n * ∏ i ∈ Finset.range n, ((1-b^(i+1))/(1-a*b^(i+1)))^2 := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [price,ih,pow_succ,Finset.prod_range_succ,factor,pow_zero,zero_add]
    ring

variable (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 1)

include ha hu hb hv

theorem price_pos (n : ℕ) : 0 < price a b n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    exact mul_pos (mul_pos ha (pow_pos (factor_pos ha hu hb hv (Nat.succ_pos _)) 2)) ih

theorem price_step (n : ℕ) : price a b (n+1) < a * price a b n := by
  have hp := factor_pos ha hu hb hv (Nat.succ_pos n)
  have h : factor a b (n+1) 0 < 1 := by
    rw [factor,pow_zero,zero_add,div_lt_one
      (geometricKallenLehmannMoment_denominator_pos ha.le hu hb.le hv.le _)]
    have hx := mul_lt_mul_of_pos_right hu (pow_pos hb (n+1))
    linarith
  rw [price]
  exact mul_lt_mul_of_pos_right
    ((mul_lt_mul_of_pos_left (pow_lt_one₀ hp.le h (by decide : (2 : ℕ) ≠ 0)) ha).trans_eq
      (mul_one a)) (price_pos ha hu hb hv _)

theorem falls : StrictAnti (price a b) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  exact (price_step ha hu hb hv n).trans
    ((mul_lt_mul_of_pos_right hu (price_pos ha hu hb hv n)).trans_eq (one_mul _))

theorem vanishes_below {u : ℝ} (hu' : 0 < u) : ∃ n, price a b n < u := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hu' hu
  have he (i : ℕ) : price a b i ≤ a^i := by
    induction i with
    | zero => rw [price,pow_zero]
    | succ i ih =>
      rw [pow_succ']
      exact (price_step ha hu hb hv i).le.trans (mul_le_mul_of_nonneg_left ih ha.le)
  exact ⟨n,(he n).trans_lt hn⟩

omit ha hb hv in
theorem base_energy (p : ℕ → ℝ) : energy (M a b) 1 p = p 0 ^ 2 := by
  simp [energy,geometricKallenLehmannMoment,div_self (sub_pos.mpr hu).ne',sq]

theorem lower (n : ℕ) (p : ℕ → ℝ) : price a b n * p 0 ^ 2 ≤ energy (M a b) (n+1) p := by
  induction n generalizing p with
  | zero => rw [price,one_mul,base_energy hu]
  | succ n ih =>
    rw [eliminate ha hu hb hv]
    have k := mul_le_mul_of_nonneg_left (ih (strip a b (n+1) p)) ha.le
    have he : price a b (n+1)*p 0^2 =
        a*(price a b n * (strip a b (n+1) p 0)^2) := by rw [price,strip]; ring
    rw [he]
    exact k.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
      (geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le _).le))

/-- Any prescribed coefficients after stripping can be realized while
zeroing the square that was separated off. -/
theorem undo (r : ℕ) (q : ℕ → ℝ) :
    ∃ p, (∀ i < r, strip a b r p i = q i) ∧
      coupling (M a b) r p + p r * M a b (r+r) = 0 := by
  let v := fun i => q i / factor a b r i
  let p := fun i => if i = r then -coupling (M a b) r v / M a b (r+r) else v i
  have hp (i) (hi : i < r) : p i = v i := if_neg hi.ne
  have eq (i) (hi : i < r) : strip a b r p i = q i := by
    rw [strip,hp i hi]
    exact mul_div_cancel₀ _ (factor_pos ha hu hb hv hi).ne'
  have he : coupling (M a b) r p = coupling (M a b) r v :=
    Finset.sum_congr rfl fun i hi => by rw [hp i (Finset.mem_range.mp hi)]
  have last : p r = -coupling (M a b) r v / M a b (r+r) := if_pos rfl
  refine ⟨p,eq,?_⟩
  rw [he,last,div_mul_cancel₀ _ (geometricKallenLehmannMoment_pos ha.le hu hb.le hv.le _).ne',
    add_neg_cancel]

theorem optimal_last (r : ℕ) (q : ℕ → ℝ) :
    ∃ p, (∀ i < r, strip a b r p i = q i) ∧
      energy (M a b) (r+1) p = a*energy (M a b) r q := by
  obtain ⟨p,eq,hp⟩ := undo ha hu hb hv r q
  refine ⟨p,eq,?_⟩
  rw [eliminate ha hu hb hv,energy_congr _ eq,hp,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div,add_zero]

theorem minimum (n : ℕ) (z : ℝ) :
    ∃ p, p 0 = z ∧ energy (M a b) (n+1) p = price a b n * z ^ 2 := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun _ => z,rfl,by rw [price,one_mul,base_energy hu]⟩
  | succ n ih =>
    obtain ⟨q,hq,eq⟩ := ih (factor a b (n+1) 0 * z)
    obtain ⟨p,hp,e⟩ := optimal_last ha hu hb hv (n+1) q
    have hp0 := hp 0 (Nat.succ_pos n)
    rw [hq,strip,mul_right_inj' (factor_pos ha hu hb hv (Nat.succ_pos n)).ne'] at hp0
    refine ⟨p,hp0,?_⟩
    rw [e,eq,price]
    ring

end Spectral

end
end HTGeometry.ConstraintRelativity.ThreeBranches
