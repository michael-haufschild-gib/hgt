import GaloisForLFunctions.HTGeometry.Distinctions.FarthestEntries
import GaloisForLFunctions.HTGeometry.Distinctions.QuestionAddition

/-!
# The exact ambiguity of the name of an answer

When the smaller class is strictly smaller it can be identified
from the unnamed question. At balance the only ambiguity is
the unique farthest sheet. Its operator is the last distance
matrix, so its action can be read in spectral coordinates.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

open Observations

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def forget (s : State X k) := Bit.cut (s.val : Set X)

theorem same (s t : State X k) :
    forget s = forget t ↔ s = t ∨ s.val = t.valᶜ := by
  rw [forget,forget,Bit.cut_eq,← coe_compl]
  exact or_congr ⟨fun h => Subtype.ext (Finset.coe_injective h),
    fun h => by rw [h]⟩ ⟨fun h => Finset.coe_injective h,fun h => congrArg _ h⟩

theorem unbalanced (n : 2*k ≠ Fintype.card X) :
    Function.Injective (forget : State X k → Bit X) := by
  intro s t e
  rcases (same s t).mp e with h|h
  · exact h
  have p := congrArg Finset.card h
  rw [s.property,card_compl,t.property] at p
  have q := card_le_univ s.val
  rw [s.property] at q
  omega

def opposite (b : 2*k = Fintype.card X) (s : State X k) : State X k :=
  ⟨s.valᶜ,by rw [card_compl,s.property]; omega⟩

variable (b : 2*k = Fintype.card X)

theorem twice (s : State X k) : opposite b (opposite b s) = s := by
  apply Subtype.ext
  ext x
  change x ∈ s.valᶜᶜ ↔ _
  rw [mem_compl,mem_compl,not_not]

theorem same_balanced (s t : State X k) :
    forget s = forget t ↔ s = t ∨ s = opposite b t := by
  rw [same]
  exact or_congr_right ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem farthest (s t : State X k) : gap s t = k ↔ s = opposite b t := by
  have d : gap s t = k ↔ Disjoint s.val t.val := by
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    have := gap_add s t
    omega
  rw [d]
  constructor
  · intro m
    apply Subtype.ext
    apply eq_of_subset_of_card_le
    · exact fun _ p => mem_compl.mpr (disjoint_left.mp m p)
    rw [(opposite b t).property,s.property]
  rintro rfl
  exact disjoint_left.mpr fun _ p => mem_compl.mp p

theorem opposite_gap (s t : State X k) :
    gap (opposite b s) t = k - gap s t := by
  have a : (opposite b s).val \ t.val = (s.val ∪ t.val)ᶜ := by
    ext x
    change x ∈ s.valᶜ \ t.val ↔ _
    rw [mem_sdiff,mem_compl,mem_compl,mem_union,not_or]
  rw [gap,a,card_compl,union_card]
  change _ = k - gap s t
  omega

include b in
theorem flip_left (M : Kernel X k) (s t : State X k) :
    (shell X k ℂ k * M) s t = M (opposite b s) t := by
  rw [Matrix.mul_apply]
  have h (u : State X k) : gap s u = k ↔ u = opposite b s := by
    rw [gap_comm,farthest b]
  simp only [shell_at,h,ite_mul,one_mul,zero_mul]
  exact Fintype.sum_ite_eq' _ _

include b in
theorem flip_square : shell X k ℂ k * shell X k ℂ k = 1 := by
  apply Matrix.ext
  intro s t
  rw [flip_left b,shell_at,Matrix.one_apply]
  have p : gap (opposite b s) t = k ↔ s = t := by
    rw [gap_comm,farthest b,twice,eq_comm]
  simp only [p]

theorem descends {V : Type*} (f : State X k → V) :
    (∃ g : Bit X → V, f = g ∘ forget) ↔
      (Nonempty V ∧ ∀ s, f (opposite b s) = f s) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨⟨g 0⟩,fun s => congrArg g ?_⟩
    exact (same_balanced b _ _).mpr (.inr rfl)
  rintro ⟨⟨z⟩,h⟩
  let g (p : Bit X) := if w : ∃ s : State X k, forget s = p then f w.choose else z
  refine ⟨g,funext fun s => ?_⟩
  have u : ∃ t : State X k, forget t = forget s := ⟨s,rfl⟩
  rw [Function.comp_apply,show g (forget s) = f u.choose from dif_pos u]
  rcases (same_balanced b _ _).mp u.choose_spec with v|v
  · rw [v]
  rw [v,h]

#print axioms same
#print axioms unbalanced
#print axioms same_balanced
#print axioms farthest
#print axioms opposite_gap
#print axioms flip_left
#print axioms flip_square
#print axioms descends

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
