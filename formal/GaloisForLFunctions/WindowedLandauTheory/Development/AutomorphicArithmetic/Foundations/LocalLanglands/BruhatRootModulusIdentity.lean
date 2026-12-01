import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Paired opposite roots cancel in the comparison of the
unnormalized Bruhat-cell modulus with normalized Jacquet induction. -/

noncomputable section

open scoped NNReal

namespace GlobalTheory.GLp

section Pairs

variable {ι : Type*} [Fintype ι]

private theorem prod_pow_eq_of_sub_swap (f : ι × ι → ℝ≥0) (hf : ∀ p, f p.swap * f p = 1)
    (A B : ι × ι → ℕ) (hAB : ∀ p, (A p : ℤ) - A p.swap = (B p : ℤ) - B p.swap) :
    ∏ p, f p ^ A p = ∏ p, f p ^ B p := by
  have hf0 : ∀ p, f p ≠ 0 := fun p h => by simpa [h] using hf p
  have hswap : ∀ p, f p.swap = (f p)⁻¹ := fun p => eq_inv_of_mul_eq_one_left (hf p)
  have key : ∀ C : ι × ι → ℕ,
      (∏ p, f p ^ C p) ^ 2 = ∏ p : ι × ι, f p ^ ((C p : ℤ) - C p.swap) := by
    intro C
    have h1 : ∏ p : ι × ι, f p.swap ^ C p.swap = ∏ p, f p ^ C p :=
      Fintype.prod_equiv (Equiv.prodComm ι ι) _ _ fun p => rfl
    rw [sq]
    conv_lhs => arg 2; rw [← h1]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hswap, inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ (hf0 p),
      sub_eq_add_neg]
  have h2 : (∏ p, f p ^ A p) ^ 2 = (∏ p, f p ^ B p) ^ 2 := by
    rw [key, key]
    exact Finset.prod_congr rfl fun p _ => by rw [hAB p]
  rw [← NNReal.sqrt_sq (∏ p, f p ^ A p), h2, NNReal.sqrt_sq]

private theorem prod_subtype_eq_prod_pow (P : ι × ι → Prop) [DecidablePred P] (f : ι × ι → ℝ≥0) :
    ∏ s : {p : ι × ι // P p}, f s.1 = ∏ p, f p ^ (if P p then 1 else 0) := by
  rw [← Finset.prod_subtype (Finset.univ.filter P) (by simp) f, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp

end Pairs

section DiagonalIdentity

variable {n : ℕ}

private def leftExponent (γ δ : Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  (if γ p.1 < γ p.2 ∧ δ p.2 < δ p.1 then 1 else 0) * 2 + (if δ p.1 < δ p.2 then 1 else 0) +
    (if δ p.1 = δ p.2 ∧ γ p.1 < γ p.2 then 1 else 0)

private def rightExponent (γ δ : Fin n → ℕ) (p : Fin n × Fin n) : ℕ :=
  (if γ p.1 = γ p.2 ∧ δ p.1 < δ p.2 then 1 else 0) + (if γ p.1 < γ p.2 then 1 else 0)

private theorem exponent_antisymm (γ δ : Fin n → ℕ) (p : Fin n × Fin n) :
    (leftExponent γ δ p : ℤ) - leftExponent γ δ p.swap =
      (rightExponent γ δ p : ℤ) - rightExponent γ δ p.swap := by
  simp only [leftExponent, rightExponent, Prod.fst_swap, Prod.snd_swap]
  split_ifs <;> omega

theorem prod_character_identity (γ δ : Fin n → ℕ) (m : Fin n → ℝ≥0) (hm : ∀ i, m i ≠ 0) :
    (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2 ∧ δ p.2 < δ p.1}, m s.1.1 / m s.1.2) ^ 2 *
        (∏ s : {p : Fin n × Fin n // δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // δ p.1 = δ p.2 ∧ γ p.1 < γ p.2}, m s.1.1 / m s.1.2) =
      (∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2}, m s.1.1 / m s.1.2) := by
  classical
  set f : Fin n × Fin n → ℝ≥0 := fun p => m p.1 / m p.2
  have hf : ∀ p, f p.swap * f p = 1 := fun p => by
    simp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [div_mul_div_comm, mul_comm (m p.2), div_self (mul_ne_zero (hm _) (hm _))]
  have e : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
      ∏ s : {p : Fin n × Fin n // P p}, m s.1.1 / m s.1.2 = ∏ p, f p ^ (if P p then 1 else 0) :=
    fun P _ => prod_subtype_eq_prod_pow P f
  have hL : (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2 ∧ δ p.2 < δ p.1}, m s.1.1 / m s.1.2) ^ 2 *
        (∏ s : {p : Fin n × Fin n // δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // δ p.1 = δ p.2 ∧ γ p.1 < γ p.2}, m s.1.1 / m s.1.2) =
      ∏ p, f p ^ leftExponent γ δ p := by
    rw [e, e, e, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [leftExponent, ← pow_mul, ← pow_add, ← pow_add]
  have hR : (∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ δ p.1 < δ p.2}, m s.1.1 / m s.1.2) *
        (∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2}, m s.1.1 / m s.1.2) =
      ∏ p, f p ^ rightExponent γ δ p := by
    rw [e, e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [rightExponent, ← pow_add]
  rw [hL, hR]
  exact prod_pow_eq_of_sub_swap f hf _ _ (exponent_antisymm γ δ)

/-- The quotient-volume factor converts the two half modulus characters
into the half modulus characters of the corresponding Levi parabolics. -/
theorem sqrt_prod_character_identity (γ δ : Fin n → ℕ) (m : Fin n → ℝ≥0)
    (hm : ∀ i, m i ≠ 0) :
    let x := ∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2 ∧ δ p.2 < δ p.1},
      m s.val.1 / m s.val.2
    let a := ∏ s : {p : Fin n × Fin n // γ p.1 < γ p.2}, m s.val.1 / m s.val.2
    let b := ∏ s : {p : Fin n × Fin n // δ p.1 < δ p.2}, m s.val.1 / m s.val.2
    let c := ∏ s : {p : Fin n × Fin n // γ p.1 = γ p.2 ∧ δ p.1 < δ p.2},
      m s.val.1 / m s.val.2
    let d := ∏ s : {p : Fin n × Fin n // δ p.1 = δ p.2 ∧ γ p.1 < γ p.2},
      m s.val.1 / m s.val.2
    x * NNReal.sqrt b / NNReal.sqrt a = NNReal.sqrt c / NNReal.sqrt d := by
  intro x a b c d
  have hn (P : Fin n × Fin n → Prop) [DecidablePred P] :
      (∏ s : {p : Fin n × Fin n // P p}, m s.val.1 / m s.val.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => div_ne_zero (hm _) (hm _)
  have ha : NNReal.sqrt a ≠ 0 := fun h => hn _ (NNReal.sqrt_eq_zero.mp h)
  have hd : NNReal.sqrt d ≠ 0 := fun h => hn _ (NNReal.sqrt_eq_zero.mp h)
  have h : x ^ 2 * b * d = c * a := prod_character_identity γ δ m hm
  have hs := congrArg NNReal.sqrt h
  simp only [NNReal.sqrt_mul, NNReal.sqrt_sq] at hs
  exact (div_eq_div_iff ha hd).2 hs

end DiagonalIdentity

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.prod_character_identity
#print axioms GlobalTheory.GLp.sqrt_prod_character_identity
