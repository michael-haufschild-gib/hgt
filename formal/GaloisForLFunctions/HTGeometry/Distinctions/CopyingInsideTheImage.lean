import GaloisForLFunctions.HTGeometry.Distinctions.GlobalReversibility

/-!
# Copying on the image of a singular substitution

Choose representatives of all the image points. The double
fibre has two representatives, so on the image itself a single
collision can be made to perform any chosen copy.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem lift_copy (b : i ≠ j) (c : j ∈ Set.range s) (t : s p = s q) (l : p ≠ q) :
    ∃ r : Q → Q, Set.InjOn r (Set.range s) ∧
      ∀ z ∈ Set.range s, swap j (s p) (s (r z)) = send i j z := by
  haveI : Nonempty Q := ⟨p⟩
  let r (z : Q) := if z = i then q else if z = j then p
    else Function.invFun s (swap j (s p) z)
  have u : r i = q := if_pos rfl
  have v : r j = p := by simp [r,b.symm]
  have k (z) (m : z ∈ Set.range s) : swap j (s p) (s (r z)) = send i j z := by
    by_cases n : z = i
    · rw [n,sends,u,← t,swap_apply_right]
    rw [unchanged n]
    by_cases a : z = j
    · rw [a,v,swap_apply_right]
    have e : swap j (s p) z ∈ Set.range s := by
      by_cases w : z = s p
      · rw [w,swap_apply_right]; exact c
      rw [swap_apply_of_ne_of_ne a w]; exact m
    have w : r z = Function.invFun s (swap j (s p) z) := by simp only [r,if_neg n,if_neg a]
    rw [w,Function.invFun_eq e,swap_apply_self]
  refine ⟨r,?_,k⟩
  intro x m y n e
  have g := (k x m).symm.trans ((congrArg (fun z => swap j (s p) (s z)) e).trans (k y n))
  by_cases a : x = i <;> by_cases d : y = i
  · exact a.trans d.symm
  · rw [a,sends,unchanged d] at g
    rw [a,← g,u,v] at e
    exact (l e.symm).elim
  · rw [d,sends,unchanged a] at g
    rw [d,g,u,v] at e
    exact (l e).elim
  rwa [unchanged a,unchanged d] at g

theorem Symmetric.local_copy (h : Symmetric a) (t : Valid a s) (n : ¬ Function.Injective s)
    (k : U.Finite) (e : U ⊆ Set.range s) (c : j ∈ U) (b : i ≠ j) :
    ∃ w, Valid a w ∧ ∀ z ∈ U, w z = send i j z := by
  unfold Function.Injective at n
  push Not at n
  obtain ⟨p,q,t₁,t₂⟩ := n
  obtain ⟨r,m,f⟩ := lift_copy b (e c) t₁ t₂
  obtain ⟨l,v,_,u⟩ := h.approximate (s := r) k (fun _ y _ z => m (e y) (e z))
  refine ⟨_,(h j (s p)).comp (t.comp v),fun z y => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,u _ y,f _ (e y)]

#print axioms lift_copy
#print axioms Symmetric.local_copy

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
