import GaloisForLFunctions.HTGeometry.Distinctions.LiftOfTheOddSupport

/-!
# Gap above the minimum for integer differences

Subtract one unit per odd history with the predicted
sign. Its distance is bounded by twice the surplus.
Below three halves of the minimum this remainder is
too small to be visible at any order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


omit [Fintype X] in
theorem remove_unit (z : X → ℤ) (p : X → Prop) (x : X) :
    (((z-liftOdd z p) x).natAbs : ℤ) + ((if x ∈ occupied (residue z) then 1 else 0 : ℕ) : ℤ)
      ≤ ((z x).natAbs : ℤ) + bill z p x := by
  rw [Pi.sub_apply]
  by_cases t : x ∈ occupied (residue z)
  · have n : z x ≠ 0 := resid_sub _ t
    unfold liftOdd mask bill signedUnit score
    rw [if_pos t,if_pos t]
    split <;> omega
  rw [liftOdd,mask,if_neg t,sub_zero,if_neg t]
  exact add_le_add le_rfl (free _ _ _)

theorem near (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (h : Quiet F z A.ncard) (s : small z A.ncard) :
    volume (z-liftOdd z (predict F z A o)) + 2*2^A.ncard ≤ 2*volume z := by
  have v := sum_le_sum (s := univ) fun x _ => remove_unit z (predict F z A o) x
  rw [sum_add_distrib,sum_add_distrib,← volume_cast,← volume_cast,
    ← Nat.cast_sum,← count,t.2.1,cost_on_cube t b h s] at v
  omega

theorem lift_forced (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (h : Quiet F z A.ncard) (s : small z A.ncard) (u : SeparateOn F (occupied z)) :
    z = liftOdd z (predict F z A o) := by
  let v := liftOdd z (predict F z A o)
  have g := h.subtract (unit_quiet t b h s)
  have m : occupied (z-v) ⊆ occupied z := by
    intro x a e
    have k : v x = 0 := by
      have p : x ∉ occupied (residue z) := fun p => resid_sub _ p e
      exact if_neg p
    exact a (by rw [Pi.sub_apply,k,show z x = 0 from e,sub_zero])
  by_contra n
  have l : (occupied (z-v)).Nonempty := by
    by_contra p
    apply n
    funext x
    exact sub_eq_zero.mp (show (z-v) x = 0 from by_contra fun q => p ⟨x,q⟩)
  have w := (g.separated_size (u.subset m) l).trans (volume_size _)
  have a := near t b h s
  unfold small at s
  omega

theorem rigidity (h : Exact F z A) (s : small z A.ncard) (u : SeparateOn F (occupied z)) :
    Tight F z A ∧ volume z = 2^A.ncard ∧ ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  have t := reduced_cube h s u
  obtain ⟨o,b⟩ := t.nonempty
  have e := lift_forced t b h.2.1 s u
  have k : volume z = 2^A.ncard := (congrArg volume e).trans ((lifted_size _ _).trans t.2.1)
  refine ⟨h.tight ((volume_size z).trans k.le),k,fun x a => ?_⟩
  have g : x ∈ occupied (residue z) :=
    ((congrArg occupied e).trans (lifted_support _ _)).le a
  rw [congrFun e x,liftOdd,mask,if_pos g,signedUnit]
  split <;> rfl

theorem integer_gap (h : Exact F z A) (u : SeparateOn F (occupied z)) :
    volume z = 2^A.ncard ∨ 3*2^A.ncard ≤ 2*volume z :=
  or_iff_not_imp_right.mpr fun m => (rigidity h (lt_of_not_ge m) u).2.1


#print axioms remove_unit
#print axioms near
#print axioms lift_forced
#print axioms rigidity
#print axioms integer_gap

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
