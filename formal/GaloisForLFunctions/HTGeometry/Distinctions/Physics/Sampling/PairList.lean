import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Packets

/-!
# A necessary coverage condition for nonadaptive populations

If no prepared population jointly occupies a particular pair of labels,
their equality cannot be inferred even with every time available. The
ambiguity is a reflection about the energy common to all other labels.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} [Fintype X] {x y : X}

/-- Agreement up to a common sign on the support of a preparation is
enough for identical survival at every time. -/
private theorem support_agreement {E F w : X → ℝ}
    (h : (∀ i, w i ≠ 0 → E i = F i) ∨ (∀ i, w i ≠ 0 → E i = -F i))
    (t : ℝ) : survival w E t = survival w F t := by
  rw [survival_sum,survival_sum]
  apply sum_congr rfl
  intro i _
  by_cases a : w i = 0
  · rw [a,zero_mul,zero_mul]
  apply congrArg (w i * ·)
  apply sum_congr rfl
  intro j _
  by_cases b : w j = 0
  · rw [b,zero_mul,zero_mul]
  rcases h with e|e
  · rw [e i a,e j b]
  rw [e i a,e j b,show -F i - -F j = -(F i - F j) by ring,mul_neg,cos_neg]

variable [DecidableEq X]

theorem missed_pair (d : x ≠ y) :
    ∃ E F : X → ℝ, E x = E y ∧ F x ≠ F y ∧
      ∀ w : X → ℝ, w x = 0 ∨ w y = 0 → ∀ t, survival w E t = survival w F t := by
  let E := fun i => if i = x then (1 : ℝ) else if i = y then 1 else 0
  let F := fun i => if i = x then (1 : ℝ) else if i = y then -1 else 0
  refine ⟨E,F,by simp [E,d.symm],by norm_num [F,d.symm],fun w h => support_agreement ?_⟩
  rcases h with a|a
  · right
    intro i b
    have n : i ≠ x := fun e => b (e.symm ▸ a)
    by_cases u : i = y <;> simp [E,F,n,u,d.symm]
  left
  intro i b
  have n : i ≠ y := fun e => b (e.symm ▸ a)
  simp [E,F,n]

def Covers (R : X → X → Prop) := ∀ x y, x ≠ y → R x y ∨ R y x

theorem pairs_of_cover {R : X → X → Prop} (c : Covers R) {E F : X → ℝ} (t : ℝ)
    (h : ∀ i j, R i j → survival (pair i j) E t = survival (pair i j) F t) :
    ∀ i j, reading t E i j = reading t F i j := by
  intro i j
  by_cases e : i = j
  · simp [reading,e]
  rcases c i j e with a|a
  · simpa only [pair_survival] using h i j a
  have eq (G : X → ℝ) : reading t G j i = reading t G i j := by
    unfold reading response
    rw [show t * (G j - G i) = -(t * (G i - G j)) by ring,cos_neg]
  simpa only [pair_survival,eq] using h j i a

theorem missed_list {R : X → X → Prop} (n : ¬Covers R) :
    ∃ E F : X → ℝ, (∃ x y, E x = E y ∧ F x ≠ F y) ∧
      ∀ t i j, R i j → survival (pair i j) E t = survival (pair i j) F t := by
  unfold Covers at n
  push Not at n
  obtain ⟨x,y,d,a,b⟩ := n
  obtain ⟨E,F,e,q,g⟩ := missed_pair d
  refine ⟨E,F,⟨x,y,e,q⟩,fun t i j p => g _ ?_ t⟩
  by_cases m : x = i
  · subst i
    have l : y ≠ j := fun u => a (u.symm ▸ p)
    exact .inr (by simp [pair,d.symm,l])
  by_cases k : x = j
  · subst j
    have l : y ≠ i := fun u => b (u.symm ▸ p)
    exact .inr (by simp [pair,d.symm,l])
  exact .inl (by simp [pair,m,k])

#print axioms missed_pair
#print axioms pairs_of_cover
#print axioms missed_list

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
