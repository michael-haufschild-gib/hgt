import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Odds

/-! # Extending squared amplitudes from shares to positive odds -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open UniversalResponse ReferenceDuration
open NoiseThreshold (weight_mul weight_positive)

/-- A sequential amplitude nonzero at a balanced split. -/
abbrev Response := {A : ℝ → ℂ // sequential A ∧ A (1/2)≠0}

private def leftShare (x : ℝ) := x/(1+x)
private def rightShare (x : ℝ) := 1/(1+x)

private theorem shares {x : ℝ} (hx : 0<x) : leftShare x ∈ Shares ∧ rightShare x ∈ Shares := by
  have h := add_pos zero_lt_one hx
  exact ⟨⟨div_pos hx h,(div_le_one h).mpr (le_add_of_nonneg_left zero_le_one)⟩,
    ⟨one_div_pos.mpr h,(div_le_one h).mpr (le_add_of_nonneg_right hx.le)⟩⟩

private theorem left_eq (x : ℝ) : leftShare x=x*rightShare x := (mul_one_div x (1+x)).symm

/-- The measured ratio at a split whose ordinary odds are x. -/
def W (A : Response) (x : ℝ) :=
  ReferenceDuration.weight A.val (leftShare x)/ReferenceDuration.weight A.val (rightShare x)

theorem W_pos (A : Response) {x : ℝ} (hx : 0<x) : 0<W A x :=
  div_pos (weight_positive A.property.1 A.property.2 (shares hx).1)
    (weight_positive A.property.1 A.property.2 (shares hx).2)

private theorem quotient (A : Response) {x a b : ℝ} (hx : 0<x) (ha : a∈Shares) (hb : b∈Shares)
    (eqn : a=x*b) : W A x=ReferenceDuration.weight A.val a / ReferenceDuration.weight A.val b := by
  unfold W
  apply (div_eq_div_iff (weight_positive A.property.1 A.property.2 (shares hx).2).ne'
    (weight_positive A.property.1 A.property.2 hb).ne').mpr
  rw [←weight_mul A.property.1 (shares hx).1 hb,←weight_mul A.property.1 ha (shares hx).2,left_eq,eqn,mul_right_comm]

theorem W_share (A : Response) {x : ℝ} (hx : x∈Shares) : W A x=ReferenceDuration.weight A.val x := by
  have eqn := quotient A hx.1 hx (show (1:ℝ)∈Shares from ⟨zero_lt_one,le_rfl⟩) (mul_one x).symm
  rwa [NoiseThreshold.weight_one A.property.1 A.property.2,div_one] at eqn

theorem W_one (A : Response) : W A 1=1 :=
  (W_share A ⟨zero_lt_one,le_rfl⟩).trans (NoiseThreshold.weight_one A.property.1 A.property.2)

theorem W_mul (A : Response) {x y : ℝ} (hx : 0<x) (hy : 0<y) : W A (x*y)=W A x*W A y := by
  have prod {a b : ℝ} (ha : a∈Shares) (hb : b∈Shares) : a*b∈Shares :=
    ⟨mul_pos ha.1 hb.1,mul_le_one₀ ha.2 hb.1.le hb.2⟩
  have h : leftShare x * leftShare y = x*y*(rightShare x*rightShare y) := by rw [left_eq x,left_eq y]; ring
  rw [quotient A (mul_pos hx hy) (prod (shares hx).1 (shares hy).1) (prod (shares hx).2 (shares hy).2) h,
    weight_mul A.property.1 (shares hx).1 (shares hy).1,weight_mul A.property.1 (shares hx).2 (shares hy).2]
  exact (div_mul_div_comm _ _ _ _).symm

theorem W_div (A : Response) {x y : ℝ} (hx : 0<x) (hy : 0<y) : W A (x/y)=W A x/W A y := by
  apply (eq_div_iff (W_pos A hy).ne').mpr
  rw [←W_mul A (div_pos hx hy) hy,div_mul_cancel₀ _ hy.ne']

theorem W_pow (A : Response) {x : ℝ} (hx : 0<x) (k : ℕ) : W A (x^k)=(W A x)^k := by
  induction k with
  | zero => simpa only [pow_zero] using W_one A
  | succ k ih => rw [pow_succ,W_mul A (pow_pos hx k) hx,ih,pow_succ]

theorem W_prod {ι : Type*} (A : Response) (S : Finset ι) (f : ι → ℝ)
    (pos : ∀ i∈S, 0<f i) : W A (∏ i∈S, f i) = ∏ i∈S, W A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using W_one A
  | @insert i S hi ih =>
    have hS (j) (hj : j∈S) := pos j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,W_mul A (pos i (Finset.mem_insert_self _ _)) (Finset.prod_pos hS),ih hS]

#print axioms W_share
#print axioms W_mul
#print axioms W_div
#print axioms W_prod

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
