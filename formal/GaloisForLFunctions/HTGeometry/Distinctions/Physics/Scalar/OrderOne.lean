import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Inversion

/-!
# Pair equalities from one scalar order

At variation two, a nonzero balanced sign vector is unique up to
global negation. Thus the first polynomial recovers pair coincidences.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {A B : (X → ℤ) →+ ℝ}

private theorem degree_zero (A B : (X → ℤ) →+ ℝ) :
    polynomial A 0 = polynomial B 0 := by
  apply (finite_inverse 0).mpr _ 0 le_rfl
  intro z h
  have e : z = 0 := by
    have q : variation z = 0 := by omega
    have all := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)).mp q
    funext i
    have c := all i (mem_univ _)
    change z i = (0 : ℤ)
    omega
  rw [e]
  have a (σ : X → Bool) : signed σ 0 = 0 := by funext i; simp [signed]
  simp [signCount,a,indicator,Accept]

/-- A single label transferred between two histories. -/
def transfer (x y i : X) : ℤ := (if i = x then 1 else 0) - if i = y then 1 else 0

theorem transfer_balanced (x y : X) : ∑ i, transfer x y i = 0 := by
  simp [transfer,sum_sub_distrib]

theorem transfer_bound (x y : X) : variation (transfer x y) ≤ 2 := by
  let u : Pair X := (fun i => if i = x then 1 else 0, fun i => if i = y then 1 else 0)
  have e : transfer x y = delta u := by
    funext i
    simp [transfer,delta,u]
  have p : u ∈ pairs X 1 := mem_pairs.mpr (by simp [u])
  have a := variation_le (a := u.1 + u.2) (u := u) (mem_splits.mpr rfl)
  rw [total p] at a
  rw [e]
  exact a

private theorem balanced_signs (x y : X) (σ : X → Bool)
    (h : ∑ i, signed σ (transfer x y) i = 0) :
    signed σ (transfer x y) = transfer x y ∨ signed σ (transfer x y) = -transfer x y := by
  let r := fun i => if σ i then (-1 : ℤ) else 1
  have e (i : X) : signed σ (transfer x y) i =
      (if i = x then r x else 0) - if i = y then r y else 0 := by
    by_cases a : i = x <;> by_cases b : i = y
    · subst x
      subst y
      simp [transfer,signed]
    · subst x
      cases t : σ i <;> simp [transfer,signed,b,r,t]
    · subst y
      cases t : σ i <;> simp [transfer,signed,a,r,t]
    simp [transfer,signed,a,b]
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sub_eq_zero] at h
  have d : r x = 1 ∨ r x = -1 := by cases t : σ x <;> simp [r,t]
  rcases d with a | a
  · left
    funext i
    rw [e,← h,a]
    rfl
  right
  funext i
  rw [e,← h,a,Pi.neg_apply,transfer]
  split_ifs <;> omega

/-- First-order coefficient equality recovers every two-label test. -/
theorem pair_test (h : polynomial A 1 = polynomial B 1) (x y : X)
    (e : A (transfer x y) = 0) : B (transfer x y) = 0 := by
  have p : ∀ m ≤ 1, polynomial A m = polynomial B m := by
    intro m a
    rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
    · exact degree_zero _ _
    exact h
  have z : 0 < signCount A (transfer x y) :=
    (signCount_pos _ _).mpr ⟨fun _ => false,transfer_balanced x y,e⟩
  rw [(finite_inverse _).mp p _ (transfer_bound x y)] at z
  obtain ⟨σ,a,b⟩ := (signCount_pos _ _).mp z
  rcases balanced_signs _ _ _ a with c|c
  · rwa [c] at b
  rwa [c,map_neg,neg_eq_zero] at b

#print axioms transfer_bound
#print axioms pair_test

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
