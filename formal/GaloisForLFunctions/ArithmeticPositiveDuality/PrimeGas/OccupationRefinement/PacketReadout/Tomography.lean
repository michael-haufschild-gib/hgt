import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Ray

/-! # Recovering a multiplicative response from finitely many packet sizes -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open Finset

private def fac (A : Response) (k : ℕ) := W A (k.factorial:ℝ)

private theorem fac_pos (A : Response) (k : ℕ) : 0<fac A k :=
  W_pos A (Nat.cast_pos.mpr (Nat.factorial_pos _))

private theorem fac_zero (A : Response) : fac A 0=1 := by simp only [fac,Nat.factorial_zero,Nat.cast_one,W_one]

private theorem fac_succ (A : Response) (k : ℕ) :
    fac A (k+1)=W A ((k+1:ℕ):ℝ)*fac A k := by
  change W A ((k+1).factorial:ℝ)=W A ((k+1:ℕ):ℝ)*W A (k.factorial:ℝ)
  rw [Nat.factorial_succ,Nat.cast_mul,W_mul A (Nat.cast_pos.mpr (Nat.succ_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]

private theorem choose_weight (A : Response) {j k : ℕ} (hj : j≤k) :
    W A (k.choose j:ℝ)=fac A k/(fac A j*fac A (k-j)) := by
  apply (eq_div_iff (mul_pos (fac_pos A _) (fac_pos A _)).ne').mpr
  have fact (a : ℕ) : (0:ℝ)<a.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have bin : (0:ℝ)<k.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  change W A (k.choose j:ℝ)*(W A (j.factorial:ℝ)*W A ((k-j).factorial:ℝ))=_
  rw [←mul_assoc,←W_mul A bin (fact j),←W_mul A (mul_pos bin (fact j)) (fact (k-j))]
  exact congrArg (W A) (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj)

private theorem row_of_facs (A B : Response) (y : ℝ) (k : ℕ) (h : ∀ i≤k, fac A i=fac B i) :
    row A y k=row B y k := by
  apply sum_congr rfl
  intro j hj
  have le := mem_range_succ_iff.mp hj
  rw [choose_weight A le,choose_weight B le,h k le_rfl,h j le,h _ (Nat.sub_le _ _)]

/-- In row k only the endpoints avoid k!. Every interior coefficient increases
strictly with the weight of k! once the smaller factorial weights agree. -/
private theorem interior_strict (A B : Response) {y : ℝ} (hy : 0<y) {k : ℕ} (hk : 1<k)
    (same : ∀ i<k, fac A i=fac B i) (lt : fac A k<fac B k) : row A y k<row B y k := by
  have interior (j : ℕ) (low : 0<j) (high : j<k) :
      W A (k.choose j:ℝ)*y^j<W B (k.choose j:ℝ)*y^j := by
    have other : k-j<k := by omega
    rw [choose_weight A high.le,choose_weight B high.le,same j high,same _ other]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right lt (mul_pos (fac_pos B _) (fac_pos B _))) (pow_pos hy _)
  apply sum_lt_sum _ ⟨1,mem_range_succ_iff.mpr hk.le,interior 1 Nat.zero_lt_one hk⟩
  intro j hj
  have le := mem_range_succ_iff.mp hj
  by_cases first : j=0
  · simp only [first,Nat.choose_zero_right,Nat.cast_one,W_one,le_refl]
  by_cases last : j=k
  · simp only [last,Nat.choose_self,Nat.cast_one,W_one,le_refl]
  exact (interior j (Nat.pos_of_ne_zero first) (lt_of_le_of_ne le last)).le

private theorem recover_facs (A B : Response) {y : ℝ} (hy : 0<y) (N : ℕ)
    (reads : ∀ k≤N, row A y k=row B y k) : ∀ k≤N, fac A k=fac B k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have prior (j : ℕ) (hj : j<k) := ih j hj (hj.le.trans hk)
    by_cases small : k≤1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl
      · rw [fac_zero,fac_zero]
      · simp only [fac,Nat.factorial_one,Nat.cast_one,W_one]
    have high : 1<k := lt_of_not_ge small
    obtain lt|eqn|gt := lt_trichotomy (fac A k) (fac B k)
    · exact False.elim ((interior_strict A B hy high prior lt).ne (reads k hk))
    · exact eqn
    · exact False.elim ((interior_strict B A hy high (fun j hj => (prior j hj).symm) gt).ne (reads k hk).symm)

private theorem facs_of_values (A B : Response) (N : ℕ)
    (values : ∀ j, 0<j → j≤N → W A (j:ℝ)=W B (j:ℝ)) : ∀ k≤N, fac A k=fac B k := by
  intro k
  induction k with
  | zero => exact fun _ => (fac_zero A).trans (fac_zero B).symm
  | succ k ih =>
    intro hk
    rw [fac_succ,fac_succ,values _ (Nat.succ_pos _) hk,ih ((Nat.le_succ _).trans hk)]

/-- Packet sizes through N determine the elementary odds and precisely the
same integer weights through N, for every positive choice of those odds. -/
theorem finite_rows (A B : Response) {y z : ℝ} (hy : 0<y) (N : ℕ+) :
    (∀ k≤N.val, row A y k=row B z k) ↔
      y=z ∧ ∀ j, 0<j → j≤N.val → W A (j:ℝ)=W B (j:ℝ) := by
  constructor
  · intro reads
    have one := reads 1 N.property
    rw [row_one,row_one] at one
    have eqn : y=z := add_left_cancel one
    subst z
    have facts := recover_facs A B hy N.val reads
    refine ⟨rfl,?_⟩
    intro j pos le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have eqn := facts (k+1) le
    rw [fac_succ,fac_succ,facts k ((Nat.le_succ _).trans le)] at eqn
    exact mul_right_cancel₀ (fac_pos B k).ne' eqn
  · rintro ⟨rfl,values⟩ k hk
    exact row_of_facs A B y k (fun j hj => facs_of_values A B N.val values j (hj.trans hk))

#print axioms finite_rows

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
