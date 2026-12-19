import GaloisForLFunctions.HTGeometry.UniformObservations.TimingDichotomy
import GaloisForLFunctions.HTGeometry.UniformObservations.QuestionCount

/-!
# Two static answers determine whether every allowed motion repeats

Read two scalings of the same signed input. The only answer pattern
allowing a nonreturning motion is acceptance followed by rejection.
In that case the two recurrence types are both dense on bounded
observation intervals. All motions in the comparison fix the same mark.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Reading

variable {E : Type*} [Fintype E] {N : Set (Set E)}

theorem static_test (o : E) (g : Mixes (accepted (returned N))) :
    ForcesReturn (accepted (returned N)) (point o) ↔
      test o 1 ∉ accepted (returned N) ∨
      test o (boundary (Fintype.card E)) ∈ accepted (returned N) :=
  (count_test o g).trans (two_tests o g)

theorem minimum (o : E) :
    IsLeast {k | Determines (fun B => ForcesReturn B (point o)) k}
      (questions (Fintype.card E)) := by
  have eq : {k | Determines (fun B => ForcesReturn B (point o)) k} = {k | Knows o k} :=
    Set.ext fun k => determines_congr (P := fun B => ForcesReturn B (point o))
      (Q := fun B => Predicts B o) (fun _ g => count_test o g) k
  rw [eq]
  exact Reading.least o

/-- Both types occur as close as desired to each admissible trajectory. -/
def BothNear (B : Set (E → ℂ)) (p : E → ℂ) : Prop :=
  ∀ U, Evolves B p U → ∀ T η : ℝ, 0 < T → 0 < η →
    (∃ V, Evolves B p V ∧ CloseOn T η V U ∧ Repeats V) ∧
    (∃ W, Evolves B p W ∧ CloseOn T η W U ∧ ¬ Repeats W)

theorem both_iff (o : E) (g : Mixes (accepted (returned N))) :
    BothNear (accepted (returned N)) (point o) ↔
      test o 1 ∈ accepted (returned N) ∧
      test o (boundary (Fintype.card E)) ∉ accepted (returned N) := by
  have eq := not_congr (static_test o g)
  rw [not_or,not_not] at eq
  rw [← eq]
  obtain ⟨_,h⟩ := g.responds
  constructor
  · intro b f
    obtain ⟨_,w,_,n⟩ := (b _ (evolves h o 0 0 (fun _ => rfl)) 1 1 one_pos one_pos).2
    exact n (f _ w)
  intro not_all U u T η t v
  rw [forces_iff h o,not_or,not_or] at not_all
  obtain ⟨l,r,n⟩ := not_all
  obtain ⟨_,_,p,c,_,j⟩ := near_rank h o l r n u (k := 1) one_pos (by decide) t v
  obtain ⟨_,_,q,d,_,i⟩ := near_rank h o l r n u (k := 2) two_pos le_rfl t v
  exact ⟨⟨_,p,c,j.mpr le_rfl⟩,⟨_,q,d,fun e => (by decide : ¬ (2 : ℕ) ≤ 1) (i.mp e)⟩⟩

theorem sixteen_tests (o : E) (g : Mixes (accepted (returned N))) (n : Fintype.card E = 16) :
    IsLeast {k | Determines (fun B => ForcesReturn B (point o)) k} 2 ∧
    (ForcesReturn (accepted (returned N)) (point o) ↔
      gauge 252 • pulse o ∉ accepted (returned N) ∨
      gauge 188 • pulse o ∈ accepted (returned N)) ∧
    (BothNear (accepted (returned N)) (point o) ↔
      gauge 252 • pulse o ∈ accepted (returned N) ∧
      gauge 188 • pulse o ∉ accepted (returned N)) := by
  have v := minimum o
  rw [n,at_sixteen] at v
  have cut : boundary 16 = 9 := by
    norm_num [boundary,show Nat.sqrt 16 = 4 from Nat.sqrt_eq 4]
  refine ⟨v,?_,?_⟩
  · rw [static_test o g]
    norm_num [test,n,cut,height]
  rw [both_iff o g]
  norm_num [test,n,cut,height]

#print axioms static_test
#print axioms minimum
#print axioms both_iff
#print axioms sixteen_tests

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
