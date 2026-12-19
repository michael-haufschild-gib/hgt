import GaloisForLFunctions.HTGeometry.Distinctions.FromParityBackToSigns

/-!
# The unit population on odd histories is invisible at the same orders

Deleting any coordinate pairs equal and opposite unit
contributions. Every smaller observation, including those
involving external readings, factors on the support
through some such deletion.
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


theorem step_inside (t : Tight F r A) (u : A) (a : x ∈ occupied r) :
    t.translate {u} x ∈ block F (A \ {u.val}) x := by
  intro i h
  by_contra n
  have m : (⟨i,h.1⟩ : A) ∈ pattern F A x (t.translate {u} x) := n
  rw [(t.translated a _).2] at m
  exact h.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp m))

theorem unit_pairing (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (u : A) : ¬ Detects F (liftOdd z (predict F z A o)) (A \ {u.val}) := by
  rintro ⟨y,l⟩
  apply l
  unfold total
  refine sum_ninvolution (t.translate {u}) ?_ ?_ (fun _ => mem_univ _) (t.translate_twice _)
  · intro x
    by_cases a : x ∈ occupied (residue z)
    · have g := readable_block (A := A \ {u.val}) Set.Subset.rfl F y x _
        (step_inside t u a)
      rw [← g,lifted_sign t b u a]
      split
      · exact add_neg_cancel _
      exact add_zero _
    rw [show t.translate {u} x = x from dif_neg a]
    simp only [liftOdd,mask,if_neg a,ite_self,add_zero]
  intro x n
  have w : x ∈ occupied (residue z) := by
    by_contra e
    apply n
    simp only [liftOdd,mask,if_neg e,ite_self]
  exact t.changes_every w (Set.nonempty_iff_ne_empty.mp ⟨_,rfl⟩)

theorem unit_essential (t : Tight F (residue z) A) (b : o ∈ occupied (residue z)) :
    Essential F (liftOdd z (predict F z A o)) A := by
  refine ⟨?_,fun D d g i a => by_contra fun n => ?_⟩
  · refine detects_one (x := o) ?_ ?_
    · rw [lifted_support]
      exact fun _ v => t.separated b v
    rw [lifted_support]
    exact b
  exact unit_pairing t b ⟨_,a⟩ (g.mono (Set.subset_sdiff_singleton d n))

theorem unit_quiet (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (h : Quiet F z A.ncard) (s : small z A.ncard) :
    Quiet F (liftOdd z (predict F z A o)) A.ncard := by
  have r : Copies F (liftOdd z (predict F z A o)) A := by
    unfold Copies Silent SameReading
    simp only [lifted_support]
    exact straight t h s
  exact fun _ f l d => l.not_ge (r.least (unit_essential t b) f d)

theorem Quiet.subtract {z v : X → ℤ} (h : Quiet F z d) (k : Quiet F v d) :
    Quiet F (z-v) d := by
  rintro B f l ⟨o,n⟩
  have a : total z (block F B o) = 0 := by_contra fun p => h _ f l ⟨o,p⟩
  have b : total v (block F B o) = 0 := by_contra fun p => k _ f l ⟨o,p⟩
  apply n
  refine Eq.trans ?_ (show total z (block F B o) - total v (block F B o) = 0 from
    sub_eq_zero.mpr (a.trans b.symm))
  unfold total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply]
  split
  · rfl
  exact (sub_zero _).symm


#print axioms step_inside
#print axioms unit_pairing
#print axioms unit_essential
#print axioms unit_quiet
#print axioms Quiet.subtract

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
