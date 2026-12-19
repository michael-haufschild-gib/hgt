import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling.Shift

/-!
# The sign balance of a measurement graph

Retain the measured pairs crossing a binary predicate. If no retained
edge crosses a cut, that cut must have zero total sign for universal
detection. This condition lifts from cuts to arbitrary real functions
constant on each retained edge, including phases reduced modulo π.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling

open Finset Real

variable {X : Type*} [DecidableEq X] {A : X → Prop} {z : X → ℤ}
  {R : Finset (X × X)}

/-- Either recorded order is allowed. Always write the active endpoint first. -/
def Cross (A : X → Prop) (R : Finset (X × X)) (i j : X) :=
  A i ∧ ¬A j ∧ ((i,j) ∈ R ∨ (j,i) ∈ R)

/-- Every union of components has zero signed mass. -/
def BalancedCuts (z : X → ℤ) (A : X → Prop) (R : Finset (X × X)) :=
  ∀ U : Finset X, (∀ i j, Cross A R i j → (i ∈ U ↔ j ∈ U)) → ∑ i ∈ U, z i = 0

variable [DecidablePred A]

/-- Each measured pair can account for at most one inactive vertex
whose sign is nonzero. -/
theorem BalancedCuts.card_le (h : BalancedCuts z A R) (S : Finset X)
    (off : ∀ i ∈ S, ¬A i) (nz : ∀ i ∈ S, z i ≠ 0) :
    S.card ≤ R.card := by
  let f := fun p : X × X => if A p.1 then p.2 else p.1
  refine le_trans (card_le_card (t := R.image f) ?_) card_image_le
  intro i a
  by_contra n
  have zero := h {i} (fun x y e => by
    obtain ⟨b,c,d⟩ := e
    have u : x ≠ i := fun q => off i a (q ▸ b)
    have v : y ≠ i := by
      intro q
      subst y
      rcases d with p|p
      · exact n (mem_image.mpr ⟨(x,i),p,if_pos b⟩)
      exact n (mem_image.mpr ⟨(i,x),p,if_neg c⟩)
    simp only [mem_singleton,u,v])
  exact nz _ a (by simpa only [sum_singleton] using zero)

variable [Fintype X]

omit [DecidablePred A] [DecidableEq X] in
theorem BalancedCuts.annihilate (h : BalancedCuts z A R) (f : X → ℝ)
    (same : ∀ i j, Cross A R i j → f i = f j) :
    ∑ i, (z i : ℝ) * f i = 0 := by
  have maps (i) (m : i ∈ univ) : f i ∈ univ.image f := mem_image.mpr ⟨i,m,rfl⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_eq_zero
  intro b _
  have zero := h (univ.filter (fun i => f i = b)) (fun i j e => by
    simp only [mem_filter,same _ _ e,mem_univ])
  calc
    _ = ∑ i ∈ univ.filter (fun i => f i = b), (z i : ℝ) * b := by
      exact sum_congr rfl fun i m => by rw [(mem_filter.mp m).2]
    _ = _ := by rw [← sum_mul,← Int.cast_sum,zero,Int.cast_zero,zero_mul]

omit [DecidablePred A] [DecidableEq X] in
/-- A contrast of phases constant modulo π on all measured cross
pairs must be an integral multiple of π. -/
theorem BalancedCuts.integral (h : BalancedCuts z A R) (f : X → ℝ)
    (same : ∀ i j, Cross A R i j → sin (f i - f j) = 0) :
    ∃ k : ℤ, (k : ℝ) * π = ∑ i, (z i : ℝ) * f i := by
  let g := fun i => f i / π
  have zero := h.annihilate (fun i => Int.fract (g i)) (fun i j e => by
    obtain ⟨k,q⟩ := sin_eq_zero_iff.mp (same _ _ e)
    have r : g i = g j + k := by
      have u : g i - g j = k := by
        unfold g
        rw [← sub_div,div_eq_iff pi_ne_zero,q]
      exact (sub_eq_iff_eq_add.mp u).trans (add_comm _ _)
    rw [r,Int.fract_add_intCast])
  let k := ∑ i, z i * ⌊g i⌋
  have eq : (k : ℝ) = ∑ i, (z i : ℝ) * g i := by
    simp only [Int.fract,mul_sub,sum_sub_distrib] at zero
    simp only [k,Int.cast_sum,Int.cast_mul]
    exact (sub_eq_zero.mp zero).symm
  refine ⟨k,?_⟩
  rw [eq,sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_assoc]; unfold g; rw [div_mul_cancel₀ _ pi_ne_zero]

#print axioms BalancedCuts.card_le
#print axioms BalancedCuts.annihilate
#print axioms BalancedCuts.integral

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Sampling
