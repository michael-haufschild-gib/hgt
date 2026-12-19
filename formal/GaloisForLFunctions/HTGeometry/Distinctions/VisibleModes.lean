import GaloisForLFunctions.HTGeometry.Distinctions.ComplementParityModes

/-!
# Exactly what unnamed questions can observe

Signals on unnamed questions pull back to all signals in an
unbalanced orbit. On a balanced orbit they pull back to the
even modes. This describes indistinguishability of every pair
of invariant operators and the exact spectrum on observations.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

open Observations

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def Seen (v : State X k → ℂ) : Prop := ∃ g : Bit X → ℂ, v = g ∘ forget

def SameOnQuestions (M N : Kernel X k) :=
  ∀ v : State X k → ℂ, Seen v → M *ᵥ v = N *ᵥ v

def evenWeight (i : ℕ) : ℂ := if Even i then 1 else 0

def keptWeight (n k i : ℕ) : ℂ := if 2*k = n then evenWeight i else 1

def view (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :=
  mix X k (keptWeight (Fintype.card X) k)

theorem even_twice (i : ℕ) : (2 : ℂ) * evenWeight i = 1 + (-1 : ℂ)^i := by
  by_cases e : Even i
  · rw [evenWeight,if_pos e,e.neg_one_pow,mul_one,one_add_one_eq_two]
  rw [evenWeight,if_neg e,(Nat.not_even_iff_odd.mp e).neg_one_pow,mul_zero,add_neg_cancel]

theorem view_unbalanced (n : 2*k ≠ Fintype.card X) : view X k = 1 := by
  have e : keptWeight (Fintype.card X) k = fun _ => 1 := funext fun _ => if_neg n
  rw [view,e,mix_one]

theorem view_balanced (b : 2*k = Fintype.card X) :
    (2 : ℂ) • view X k = 1 + shell X k ℂ k := by
  have e : keptWeight (Fintype.card X) k = evenWeight := funext fun _ => if_pos b
  rw [view,e,flip_spectrum b,← mix_one X k,mix_add,mix,mix,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul,even_twice]

theorem view_project (m : 2*k ≤ Fintype.card X) : view X k * view X k = view X k := by
  rw [view,mix_mul m,mix_eq m]
  intro i _
  unfold keptWeight evenWeight
  split_ifs <;> simp only [one_mul,zero_mul]

theorem flip_vec (b : 2*k = Fintype.card X) (v : State X k → ℂ) (s : State X k) :
    (shell X k ℂ k *ᵥ v) s = v (opposite b s) := by
  change ∑ u, shell X k ℂ k s u * v u = _
  have h (u : State X k) : gap s u = k ↔ u = opposite b s := by
    rw [gap_comm,farthest b]
  simp only [shell_at,h,ite_mul,one_mul,zero_mul]
  exact Fintype.sum_ite_eq' _ _

theorem all_seen (n : 2*k ≠ Fintype.card X) (v : State X k → ℂ) : Seen v := by
  let g (p : Bit X) := if w : ∃ s : State X k, forget s = p then v w.choose else 0
  refine ⟨g,funext fun s => ?_⟩
  have u : ∃ t : State X k, forget t = forget s := ⟨s,rfl⟩
  rw [Function.comp_apply,show g (forget s) = v u.choose from dif_pos u,
    unbalanced n u.choose_spec]

theorem seen_iff (v : State X k → ℂ) : Seen v ↔ view X k *ᵥ v = v := by
  by_cases b : 2*k = Fintype.card X
  · have e : (2 : ℂ) • (view X k *ᵥ v) = v + shell X k ℂ k *ᵥ v := by
      rw [← Matrix.smul_mulVec,view_balanced b,Matrix.add_mulVec,Matrix.one_mulVec]
    have h : Seen v ↔ shell X k ℂ k *ᵥ v = v := by
      rw [Seen,descends b]
      exact ⟨fun a => funext fun s => (flip_vec b v s).trans (a.2 s),
        fun a => ⟨inferInstance,fun s => (flip_vec b v s).symm.trans (congrFun a s)⟩⟩
    rw [h]
    constructor
    · intro p
      rw [p,← two_smul ℂ] at e
      have f := congrArg (fun x : State X k → ℂ => (2 : ℂ)⁻¹ • x) e
      rwa [smul_smul,smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul,one_smul] at f
    intro p
    rw [p,two_smul] at e
    exact (add_left_cancel e).symm
  rw [view_unbalanced b,Matrix.one_mulVec]
  exact iff_of_true (all_seen b v) rfl

theorem same_on_iff (m : 2*k ≤ Fintype.card X) (M N : Kernel X k) :
    SameOnQuestions M N ↔ M * view X k = N * view X k := by
  constructor
  · intro h
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    apply h
    rw [seen_iff,Matrix.mulVec_mulVec,view_project m]
  intro h v a
  have e := (seen_iff v).mp a
  rw [← e,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]

theorem visible_weights (m : 2*k ≤ Fintype.card X) (a c : ℕ → ℂ) :
    SameOnQuestions (mix X k a) (mix X k c) ↔
      ∀ i ≤ k, (2*k ≠ Fintype.card X ∨ Even i) → a i = c i := by
  rw [same_on_iff m,view,mix_mul m,mix_mul m,mix_eq m]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  by_cases b : 2*k = Fintype.card X
  · by_cases e : Even i <;> simp [keptWeight,b,evenWeight,e]
  simp [keptWeight,b]

#print axioms view_balanced
#print axioms view_project
#print axioms all_seen
#print axioms seen_iff
#print axioms same_on_iff
#print axioms visible_weights

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
