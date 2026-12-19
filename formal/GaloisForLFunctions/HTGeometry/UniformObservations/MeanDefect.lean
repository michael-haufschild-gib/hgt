import GaloisForLFunctions.HTGeometry.UniformObservations.SingleSign
import Mathlib.Logic.Equiv.Fintype

/-!
# Relabelling an arbitrary input

The sum of the defects over every permutation of the input is a
nonnegative constant times the number of ordered compatible pairs.
The constant depends only on the input. This compares the readings of
two tables without choosing coordinates common to both of them.
-/

open Finset Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Activation

variable {E : Type*} {N M : Set (Set E)} {x y a b : E}

private def corners (x y a b : E) : Bool × Bool → E
  | (false,false) => x
  | (false,true) => y
  | (true,false) => a
  | (true,true) => b

private theorem four (n : ¬ Touch N x y) (g : Opposite N a b x y) :
    Function.Injective (corners x y a b) := by
  have xy : x ≠ y := fun e => n (.inl e)
  have ab : a ≠ b := fun e => g.1 (.inl e)
  have ax : a ≠ x := fun e => different g x (.inl rfl) (.inl e)
  have bx : b ≠ x := fun e => different g x (.inl rfl) (.inr e)
  have ay : a ≠ y := fun e => different g y (.inr rfl) (.inl e)
  have by' : b ≠ y := fun e => different g y (.inr rfl) (.inr e)
  rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;>
    simp [corners,xy,ab,ax,bx,ay,by',xy.symm,ab.symm,ax.symm,bx.symm,ay.symm,by'.symm]

variable [Fintype E]

private def total (z : E → ℂ) (f : Bool × Bool → E) :=
  ∑ σ : Equiv.Perm E, normSq
    (z (σ (f (true,false))) * z (σ (f (true,true))) -
      z (σ (f (false,false))) * z (σ (f (false,true))))

private theorem uniform (z : E → ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : Bool × Bool → E, Function.Injective f → total z f = c := by
  by_cases h : ∃ g : Bool × Bool → E, Function.Injective g
  · obtain ⟨g,u⟩ := h
    refine ⟨total z g,sum_nonneg fun _ _ => normSq_nonneg _,fun f v => ?_⟩
    obtain ⟨σ,t⟩ := Equiv.Perm.exists_extending_pair g f u v
    unfold total
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => ?_)
    rw [show Equiv.mulRight σ τ = τ * σ from rfl]
    simp only [Equiv.Perm.mul_apply,t]
  exact ⟨0,le_rfl,fun f v => (h ⟨f,v⟩).elim⟩

private theorem at_pair (p : Pairs N) (z : E → ℂ) (c : ℝ)
    (g : ∀ f : Bool × Bool → E, Function.Injective f → total z f = c) (x y : E) :
    (∑ σ : Equiv.Perm E,
      normSq (signal N (z ∘ σ) x y - (z ∘ σ) x * (z ∘ σ) y)) =
      (if ¬ Touch N x y then (1 : ℝ) else 0) * c := by
  by_cases t : Touch N x y
  · simp only [signal,Matrix.of_apply,t,if_true,sub_self,normSq_zero,sum_const_zero,
      not_true_eq_false,if_false,zero_mul]
  rw [if_pos t,one_mul]
  obtain ⟨a,b,q⟩ := p.partner t
  rw [← g (corners x y a b) (four t q)]
  unfold total
  apply sum_congr rfl
  intro σ _
  rw [(p.reciprocal t q).signal_eq q.1]
  simp only [corners,Function.comp_apply]

theorem mean_defect (z : E → ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : Set (Set E), Pairs N →
      (∑ σ : Equiv.Perm E, defect N (z ∘ σ)) = ∑ x : E, (partners N x : ℝ) * c := by
  obtain ⟨c,h,g⟩ := uniform z
  refine ⟨c,h,fun N p => ?_⟩
  unfold defect
  rw [sum_comm,Fintype.sum_prod_type]
  simp only [at_pair p z c g,← sum_mul,sum_boole,partners]

/-- Some *common* relabelling of an arbitrary input orders the two
scores in the direction predicted by the compatible partner counts. -/
theorem compare_scores (p : Pairs N) (q : Pairs M)
    (le : ∀ x, partners M x ≤ partners N x) (z : E → ℂ) :
    ∃ σ : Equiv.Perm E, (returned N (z ∘ σ)).re ≤ (returned M (z ∘ σ)).re := by
  obtain ⟨c,h,g⟩ := mean_defect z
  have u : (∑ σ : Equiv.Perm E, defect M (z ∘ σ)) ≤ ∑ σ : Equiv.Perm E, defect N (z ∘ σ) := by
    rw [g M q,g N p]
    exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le x)) h)
  obtain ⟨σ,_,v⟩ := exists_le_of_sum_le univ_nonempty u
  rw [p.lossless.identity,q.lossless.identity] at v
  exact ⟨σ,by linarith only [v]⟩

#print axioms mean_defect
#print axioms compare_scores

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
