import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Complex.Basic

/-! # Counting a fiber with polynomial separators

On a fiber, a divided difference determinant separates each
regular point from all the others. Restricting those polynomials
to a common grid preserves their linear independence. -/

open MvPolynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d : ℕ}

abbrev Inputs (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

private def grid {r : ℕ} (x : Fin d → Fin (r+1)) (i : Fin d) : ℂ := (x i).val

private theorem grid_test {r : ℕ} (P : Poly d) (hp : P.totalDegree ≤ r)
    (h : ∀ u : Fin d → Fin (r+1), eval (grid u) P = 0) : P = 0 := by
  classical
  let S := (range (r+1)).image (fun a : ℕ => (a:ℂ))
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S)
  · intro i
    have hc : S.card = r+1 := by
      unfold S
      rw [card_image_of_injective _ Nat.cast_injective,card_range]
    rw [hc]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree ..).trans hp)
  intro x hx
  have ht (i : Fin d) : ∃ a : Fin (r+1), (a.val:ℂ)=x i := by
    obtain ⟨j,hj,he⟩ := mem_image.mp (hx i)
    exact ⟨⟨j,mem_range.mp hj⟩,he⟩
  choose u hu using ht
  rw [show x=grid u from funext fun i => (hu i).symm]
  exact h u

/-- An arbitrary list of distinct points in a fiber, with one
separating polynomial of bounded degree for each point. -/
theorem fiber_card {ι : Type} [Fintype ι] {r : ℕ}
    (x : ι → Fin d → ℂ) (p : ι → Poly d)
    (hp : ∀ i, (p i).totalDegree ≤ r)
    (hn : ∀ i, eval (x i) (p i) ≠ 0)
    (hz : ∀ i j, i ≠ j → eval (x j) (p i) = 0) :
    Fintype.card ι ≤ (r+1)^d := by
  classical
  let g (i : ι) (u : Fin d → Fin (r+1)) := eval (grid u) (p i)
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let P := ∑ i, C (c i) * p i
    have hd : P.totalDegree ≤ r := by
      apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul ..).trans
      rw [totalDegree_C,zero_add]
      exact hp i
    have he : P=0 := by
      apply grid_test _ hd
      intro u
      simpa only [P,map_sum,map_mul,eval_C,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,Pi.zero_apply]
        using congrFun hc u
    have he' := congrArg (eval (x j)) he
    simp only [P,map_sum,map_mul,eval_C,map_zero] at he'
    rw [sum_eq_single_of_mem j (mem_univ _)
      (fun i _ hij => by rw [hz i j hij,mul_zero])] at he'
    exact (mul_eq_zero.mp he').resolve_right (hn j)
  simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin]
    using LinearIndependent.fintype_card_le_finrank hli

#print axioms fiber_card

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
