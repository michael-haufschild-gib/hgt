import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! # Interpolating onsite responses with the spectator energies -/

open Polynomial Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
noncomputable section
variable {F I B : Type*} [Field F] [Fintype I] [Fintype B]

/-- Holding all active spins up isolates the constant column. Flipping
one active spin then isolates its polynomial. Each spectator sector
supplies a distinct interpolation node for that same polynomial. -/
theorem spectator_columns (E : (I→Bool)→B→F) (hE : ∀ z, Function.Injective (E z))
    (a : F[X]) (p : I→F[X]) (ha : a.natDegree<Fintype.card B)
    (hp : ∀ j, (p j).natDegree<Fintype.card B)
    (h : ∀ z b, a.eval (E z b)+(∑ j, if z j then (p j).eval (E z b) else 0)=0) :
    a=0 ∧ ∀ j, p j=0 := by
  classical
  have hzero : a=0 := a.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (hE (fun _ => false))
    (fun b => by simpa only [Bool.false_eq_true,if_false,sum_const_zero,add_zero] using h (fun _ => false) b) ha
  refine ⟨hzero,fun j => ?_⟩
  let z : I→Bool := fun k => decide (k=j)
  apply (p j).eq_zero_of_natDegree_lt_card_of_eval_eq_zero (hE z) _ (hp j)
  intro b
  simpa [z,hzero] using h z b

/-- Multiplying by the polynomial that vanishes on the deleted levels
turns an affine phase response into a polynomial relation on the whole
spectrum. The affine term allows both a global phase and a change of clock. -/
theorem forbid_sparse_affine_response {S : Type*} [Fintype S] (E : S→F) (Q : S→I→F) (g : ℕ)
    (hind : ∀ (a : F[X]) (p : I→F[X]), a.natDegree≤g+1 → (∀ j, (p j).natDegree≤g) →
      (∀ i, a.eval (E i)+(∑ j, Q i j*(p j).eval (E i))=0) → ∀ j, p j=0)
    (T : Finset S) (hT : T.card≤g) (b d : F) (u : I→F)
    (h : ∀ i∉T, b+d*E i+(∑ j, Q i j*u j)=0) : ∀ j, u j=0 := by
  classical
  let L : F[X] := ∏ i∈T, (X-C (E i))
  have hn : L≠0 := prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (E i))
  have hdeg : L.natDegree≤g := by
    have hprod := Polynomial.natDegree_prod_le T (fun i => X-C (E i))
    exact hprod.trans ((show (∑ i∈T, (X-C (E i)).natDegree)=T.card by simp).le.trans hT)
  let a := L*(C b+C d*X)
  let p (j : I) := L*C (u j)
  have ha : a.natDegree≤g+1 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg
    (natDegree_add_le .. |>.trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))))
  have hp (j : I) : (p j).natDegree≤g := (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add_right hdeg _)).trans_eq (by simp)
  have he (i : S) : a.eval (E i)+∑ j, Q i j*(p j).eval (E i)=0 := by
    have hf : a.eval (E i)+(∑ j, Q i j*(p j).eval (E i))=
        L.eval (E i)*(b+d*E i+∑ j, Q i j*u j) := by
      simp only [a,p,eval_mul,eval_add,eval_C,eval_X,mul_add,mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [hf]
    by_cases hi : i∈T
    · have hz : L.eval (E i)=0 := by
        simp only [L,eval_prod,eval_sub,eval_X,eval_C]
        exact prod_eq_zero hi (sub_self _)
      rw [hz,zero_mul]
    · rw [h i hi,mul_zero]
  intro j
  exact C_eq_zero.mp ((mul_eq_zero.mp (hind a p ha hp he j)).resolve_left hn)

#print axioms spectator_columns
#print axioms forbid_sparse_affine_response
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
