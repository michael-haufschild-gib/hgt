import GaloisForLFunctions.HTGeometry.PauliTwoLocalLabels
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient
import GaloisForLFunctions.HTGeometry.PauliIncidenceEntropyCompensation

/-! # A support-weighted algebra for spin controls

The coefficient at a word P pays a factor r to the power of its
support size. Products can lose support by cancellation. This makes
the norm submultiplicative for every r ≥ 1. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section

abbrev Label (K : ℕ) := Fin K → Option (Fin 3)
abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

variable {K : ℕ} {r : ℝ}

def mass (r : ℝ) (X : Reg K) : ℝ := ∑ P, ‖pauliCoeff X P‖ * r^pauliWeight P

theorem mass_nonneg (hr : 1 ≤ r) (X : Reg K) : 0 ≤ mass r X := by
  have := zero_lt_one.trans_le hr
  exact sum_nonneg fun _ _ => by positivity

theorem operator_le (hr : 1 ≤ r) (X : Reg K) : ‖X‖ ≤ mass r X := by
  have h := opNorm_pauliCombination_le (pauliCoeff X)
  rw [sum_pauliCoeff_smul] at h
  exact h.trans (sum_le_sum fun _ _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr))

theorem mass_zero (r : ℝ) (K : ℕ) : mass r (0 : Reg K) = 0 := by
  simp [mass,pauliCoeff]

theorem mass_add (hr : 1 ≤ r) (X Y : Reg K) : mass r (X+Y) ≤ mass r X + mass r Y := by
  unfold mass
  rw [←sum_add_distrib]
  have := zero_lt_one.trans_le hr
  refine sum_le_sum fun P _ => ?_
  rw [←add_mul,show pauliCoeff (X+Y) P = pauliCoeff X P + pauliCoeff Y P by
    simp only [pauliCoeff,map_add,Finsupp.add_apply]]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity)

theorem mass_sub (hr : 1 ≤ r) (X Y : Reg K) : mass r (X-Y) ≤ mass r X + mass r Y := by
  unfold mass
  rw [←sum_add_distrib]
  have := zero_lt_one.trans_le hr
  refine sum_le_sum fun P _ => ?_
  rw [←add_mul,show pauliCoeff (X-Y) P = pauliCoeff X P - pauliCoeff Y P by
    simp only [pauliCoeff,map_sub,Finsupp.sub_apply]]
  exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity)

theorem mass_smul (r : ℝ) (z : ℂ) (X : Reg K) : mass r (z • X) = ‖z‖ * mass r X := by
  simp only [mass,pauliCoeff,map_smul,Finsupp.smul_apply,smul_eq_mul,norm_mul,
    Finset.mul_sum,mul_assoc]

theorem mass_sum {I : Type*} (hr : 1 ≤ r) (S : Finset I) (A : I → Reg K) :
    mass r (∑ i ∈ S, A i) ≤ ∑ i ∈ S, mass r (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,mass_zero,le_refl]
  | insert p S hp ih =>
    rw [sum_insert hp, sum_insert hp]
    exact (mass_add hr ..).trans (add_le_add le_rfl ih)

theorem mass_word (r : ℝ) (P : Label K) : mass r (finitePauliMatrix P) = r^pauliWeight P := by
  unfold mass
  rw [sum_eq_single P]
  · simp [pauliCoeff_finitePauliMatrix]
  · intro Q _ hQ
    rw [pauliCoeff_finitePauliMatrix,if_neg hQ,norm_zero,zero_mul]
  · simp

theorem mass_one (r : ℝ) (K : ℕ) : mass r (1 : Reg K) = 1 := by
  have he : finitePauliMatrix (fun _ : Fin K => none) = (1 : Reg K) := by
    ext x y
    exact finitePauliMatrix_pauliIdentityLabel x y
  rw [←he,mass_word]
  simp [pauliWeight]

theorem mass_star_le (hr : 1 ≤ r) (X : Reg K) : mass r (star X) ≤ mass r X := by
  conv_lhs => rw [←sum_pauliCoeff_smul X,star_sum]
  apply (mass_sum hr _ _).trans_eq
  refine sum_congr rfl fun P _ => ?_
  rw [star_smul,show star (finitePauliMatrix P) = finitePauliMatrix P from
    finitePauliMatrix_isHermitian P,mass_smul,norm_star,mass_word]

theorem mass_star (hr : 1 ≤ r) (X : Reg K) : mass r (star X) = mass r X :=
  le_antisymm (mass_star_le hr X) (by simpa only [star_star] using mass_star_le hr (star X))

private theorem word_support (P Q : Label K) :
    pauliWeight (optMulLabel P Q) ≤ pauliWeight P + pauliWeight Q := by
  unfold pauliWeight
  apply le_trans _ (card_union_le _ _)
  refine card_le_card fun i hi => ?_
  rw [mem_union,mem_filter,mem_filter]
  refine or_iff_not_imp_left.mpr fun h => ⟨mem_univ _,fun hiq => ?_⟩
  have hip : P i = none := by
    by_contra h'
    exact h ⟨mem_univ _,h'⟩
  exact (mem_filter.mp hi).2 (by simp only [optMulLabel,hip,hiq]; rfl)

private theorem word_prod (hr : 1 ≤ r) (P Q : Label K) :
    mass r (finitePauliMatrix P * finitePauliMatrix Q) ≤ r^pauliWeight P * r^pauliWeight Q := by
  have h := CStarRing.norm_of_mem_unitary (mul_mem (finitePauliMatrix_mem_unitary P)
    (finitePauliMatrix_mem_unitary Q))
  rw [finitePauliMatrix_mul',norm_smul,norm_finitePauliMatrix,mul_one] at h
  rw [finitePauliMatrix_mul',mass_smul,h,one_mul,mass_word,←pow_add]
  exact pow_le_pow_right₀ hr (word_support P Q)

theorem mass_mul (hr : 1 ≤ r) (X Y : Reg K) : mass r (X*Y) ≤ mass r X * mass r Y := by
  have h (P : Label K) : mass r (finitePauliMatrix P*Y) ≤ r^pauliWeight P * mass r Y := by
    conv_lhs => rw [←sum_pauliCoeff_smul Y,Matrix.mul_sum]
    conv_rhs => rhs; unfold mass
    rw [Finset.mul_sum]
    apply (mass_sum hr _ _).trans
    refine sum_le_sum fun Q _ => ?_
    rw [Matrix.mul_smul,mass_smul,mul_left_comm (r^pauliWeight P)]
    exact mul_le_mul_of_nonneg_left (word_prod hr P Q) (norm_nonneg _)
  conv_lhs => rw [←sum_pauliCoeff_smul X,Matrix.sum_mul]
  conv_rhs => lhs; unfold mass
  rw [Finset.sum_mul]
  apply (mass_sum hr _ _).trans
  refine sum_le_sum fun P _ => ?_
  rw [Matrix.smul_mul,mass_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h P) (norm_nonneg _)

theorem mass_pow (hr : 1 ≤ r) (X : Reg K) (n : ℕ) : mass r (X^n) ≤ mass r X ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mass_one]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul hr ..).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg hr _))

theorem continuous_mass (r : ℝ) (K : ℕ) : Continuous (mass (K:=K) r) := by
  refine continuous_finsetSum _ fun P _ => ?_
  have h : Continuous fun X : Reg K => pauliCoeff X P :=
    ((finitePauliMatrixBasis (Fin K)).coord P).continuous_of_finiteDimensional
  exact h.norm.mul continuous_const

#print axioms mass_mul
#print axioms continuous_mass

end
end GaloisForLFunctions.HTGeometry.PauliAction
