import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Cuts

/-!
# Exact criterion for detecting a shift with a fixed list of pairs

A balanced cut test suffices at any one nonperiodic date. If it fails,
an explicit background defeats the entire list at every real date.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} [DecidableEq X] {A : X → Prop} [DecidablePred A]
  {z : X → ℤ} {R : Finset (X × X)} {E : X → ℝ} {r t : ℝ}

omit [DecidableEq X] in
private theorem exchange (t : ℝ) (E : X → ℝ) (i j : X) :
    reading t E i j = reading t E j i := by
  unfold reading response
  rw [show t * (E i - E j) = -(t * (E j - E i)) by ring,cos_neg]

omit [DecidableEq X] in
private theorem midpoint_equal (p : sin (t*r/2) ≠ 0)
    (h : ∀ i j, (i,j) ∈ R → reading t (perturb E A r) i j = reading t E i j)
    (i j) (e : Cross A R i j) :
    sin (t * perturb E A (r/2) i - t * perturb E A (r/2) j) = 0 := by
  obtain ⟨a,b,m⟩ := e
  have q : reading t (perturb E A r) i j = reading t E i j := by
    rcases m with d|d
    · exact h _ _ d
    rw [exchange,exchange t E,h _ _ d]
  have s := cross_change a b E r t
  rw [q,sub_self,abs_zero] at s
  rw [perturb,perturb,if_pos a,if_neg b,add_zero,
    show t * (E i + r/2) - t * E j = t * (E i - E j) + t*r/2 by ring]
  exact abs_eq_zero.mp ((mul_eq_zero.mp s.symm).resolve_left (abs_ne_zero.mpr p))

variable [Fintype X]

omit [DecidableEq X] in
private theorem sum_active (unit : (∑ i, if A i then z i else 0) = 1) (v : ℝ) :
    (∑ i, (z i : ℝ) * (if A i then v else 0)) = v := by
  have q : (∑ i, if A i then (z i : ℝ) else 0) = 1 := by
    simpa only [Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero] using
      congrArg (fun n : ℤ => (n : ℝ)) unit
  calc
    _ = ∑ i, (if A i then (z i : ℝ) else 0) * v := by
      exact sum_congr rfl fun i _ => by by_cases a : A i <;> simp [a]
    _ = _ := by rw [← sum_mul,q,one_mul]

omit [DecidableEq X] in
theorem BalancedCuts.detection (h : BalancedCuts z A R)
    (unit : (∑ i, if A i then z i else 0) = 1) (old : ∑ i, (z i : ℝ)*E i = 0)
    (p : sin (t*r/2) ≠ 0) :
    ∃ i j, (i,j) ∈ R ∧ reading t (perturb E A r) i j ≠ reading t E i j := by
  classical
  by_contra! n
  obtain ⟨k,q⟩ := h.integral (fun i => t * perturb E A (r/2) i) (midpoint_equal p n)
  apply p
  refine sin_eq_zero_iff.mpr ⟨k,?_⟩
  calc
    _ = t * ∑ i, (z i : ℝ) * perturb E A (r/2) i := by
      rw [q,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = t*r/2 := by
      simp only [perturb,mul_add,sum_add_distrib,old,sum_active unit]
      ring

/-- Reflect the two energies about an unmeasured, unbalanced cut.
The two spectra then realize the same absolute gaps on all listed pairs. -/
theorem missed_cut (h : ¬BalancedCuts z A R) (unit : (∑ i, if A i then z i else 0) = 1)
    (r : ℝ) :
    ∃ E : X → ℝ, (∑ i, (z i : ℝ) * E i) = 0 ∧
      ∀ t i j, (i,j) ∈ R → reading t (perturb E A r) i j = reading t E i j := by
  unfold BalancedCuts at h
  push Not at h
  obtain ⟨U,cut,n⟩ := h
  let b := (∑ i ∈ U, z i : ℤ)
  let g := fun i : X => if i ∈ U then r/2/(b : ℝ) else 0
  let E := fun i => g i - if A i then r/2 else 0
  have q : (∑ i, (z i : ℝ) * g i) = r/2 := by
    simp only [g,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      ← sum_mul,← Int.cast_sum]
    exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr n)
  refine ⟨E,?_,fun t i j m => ?_⟩
  · simp only [E,mul_sub,sum_sub_distrib,q,sum_active unit,sub_self]
  have eq (x y) (e : Cross A R x y) : g x = g y := by
    simp only [g,cut x y e]
  have equal (x y) (e : Cross A R x y) :
      reading t (perturb E A r) x y = reading t E x y := by
    have d : perturb E A r x - perturb E A r y = -(E x - E y) := by
      simp only [perturb,E,if_pos e.1,if_neg e.2.1,eq x y e]
      ring
    rw [reading,reading,d,mul_neg,response,response,cos_neg]
  by_cases a : A i <;> by_cases c : A j
  · simp [reading,perturb,a,c]
  · exact equal i j ⟨a,c,.inl m⟩
  · rw [exchange,exchange t E]
    exact equal j i ⟨c,a,.inr m⟩
  simp [reading,perturb,a,c]

#print axioms BalancedCuts.detection
#print axioms missed_cut

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
