import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.TripleRelations

/-!
# A commensurate spectrum from one moment polynomial

If the occupied energies lie in an arithmetic grid of m steps, every
point has a relation of height at most m with the two extreme levels.
Their three-label ratios reconstruct the whole spectrum against an
arbitrary real competitor. A common shift and nonzero scale remain free.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {E F : X → ℝ}

/-- Common shifts, dilations and reflections preserve every coefficient. -/
theorem affine_polynomial {r c : ℝ} (hr : r ≠ 0) (g : ∀ i, F i = c + r*E i) (m : ℕ) :
    polynomial (levels E) m = polynomial (levels F) m := by
  have d (z : X → ℤ) : Accept (levels E) z ↔ Accept (levels F) z := by
    apply and_congr_right
    intro bal
    have val : levels F z = r*levels E z := by
      have e (i) : (z i:ℝ)*F i = (z i:ℝ)*c + r*((z i:ℝ)*E i) := by rw [g]; ring
      simp only [level_sum,e,sum_add_distrib,← sum_mul,← mul_sum,← Int.cast_sum,
        bal,Int.cast_zero,zero_mul,zero_add]
    rw [val,mul_eq_zero,or_iff_right hr]
  unfold polynomial
  apply sum_congr rfl
  intro u _
  simp only [indicator,d]

private theorem grid_three (u : X → ℕ) (x a b : X) (xa : x ≠ a) (xb : x ≠ b)
    (ab : u a < u b) (l : u a ≤ u x) (h : u x ≤ u b) (width : u b - u a ≤ m) :
    ∃ z, OnThree (fun i => (u i:ℝ)) m x a b z := by
  have d : a ≠ b := ne_of_apply_ne _ ab.ne
  let z := fun i =>
    if i = x then (u b:ℤ)-u a else if i = a then (u x:ℤ)-u b else
      if i = b then (u a:ℤ)-u x else 0
  have s (i) (j : i ≠ x) (k : i ≠ a) (r : i ≠ b) : z i = 0 := by simp [z,j,k,r]
  have t : z x = (u b:ℤ)-u a := by simp [z]
  have a' : z a = (u x:ℤ)-u b := by simp [z,xa.symm]
  have b' : z b = (u a:ℤ)-u x := by simp [z,xb.symm,d.symm]
  refine ⟨z,⟨?_,?_⟩,?_,?_,s⟩
  · rw [sum_three xa xb d z s,t,a',b']
    omega
  · rw [level_sum,sum_three xa xb d _ (fun i j k r => by rw [s i j k r]; simp),t,a',b']
    push_cast
    ring
  · intro e
    rw [e,Pi.zero_apply] at t
    omega
  rw [variation,sum_three xa xb d _ (fun i j k r => by rw [s i j k r]; simp),t,a',b']
  omega

/-- Integer coordinates of diameter at most m determine all gap
ratios from just degree 2m. The competitor has arbitrary real entries. -/
theorem grid_polynomial [Nonempty X] (u : X → ℕ) (p : 0 < m)
    (width : ∀ i j, u i - u j ≤ m) :
    polynomial (levels (fun i => (u i:ℝ))) m = polynomial (levels F) m ↔
      ∃ c r : ℝ, r ≠ 0 ∧ ∀ i, F i = c + r*u i := by
  refine ⟨fun e => ?_,fun ⟨_,_,r,g⟩ => affine_polynomial r g m⟩
  obtain ⟨a,_,lo⟩ := exists_min_image univ u univ_nonempty
  obtain ⟨b,_,hi⟩ := exists_max_image univ u univ_nonempty
  rcases (lo b (mem_univ _)).eq_or_lt with h|h
  · refine ⟨F a - u a,1,one_ne_zero,fun i => ?_⟩
    have t : u i = u a := le_antisymm ((hi i (mem_univ _)).trans_eq h.symm) (lo i (mem_univ _))
    rw [t,one_mul,sub_add_cancel]
    exact pairs_at e p i a (congrArg Nat.cast t)
  have q : (u a:ℝ) ≠ u b := (Nat.cast_lt.mpr h).ne
  have r : F a ≠ F b := fun t => q (pairs_at e.symm p _ _ t)
  let scale := (F b-F a)/((u b:ℝ)-u a)
  refine ⟨F a-scale*u a,scale,div_ne_zero (sub_ne_zero.mpr r.symm)
    (sub_ne_zero.mpr q.symm),fun i => ?_⟩
  have cross : ((u i:ℝ)-u a)*(F b-F a) = (F i-F a)*((u b:ℝ)-u a) := by
    by_cases ia : i = a
    · simp [ia]
    by_cases ib : i = b
    · rw [ib,mul_comm]
    obtain ⟨z,w⟩ := grid_three u i a b ia ib h (lo i (mem_univ _)) (hi i (mem_univ _)) (width b a)
    exact triple_ratio e p w ia ib q
  have nz := sub_ne_zero.mpr q.symm
  unfold scale
  field_simp
  linarith only [cross]

#print axioms affine_polynomial
#print axioms grid_polynomial

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
