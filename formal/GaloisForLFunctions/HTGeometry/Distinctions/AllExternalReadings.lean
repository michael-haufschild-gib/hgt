import GaloisForLFunctions.HTGeometry.Distinctions.DependenceOnADirection

/-!
# Following differences through a minimum population

Travel between two histories by changing just the
coordinates separating them, once each. In any other
reading, count the steps that actually change its value.
An even count restores the original value.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def directions (F : I → Setoid X) (w : X → R) (A : Set I) (k : I) :=
  {j : A | Varies F w A j.val k}

namespace Tight

variable (t : Tight F w A)
include t

theorem turn (u : A) (a : o ∈ occupied w) (e : across F w A u.val x y) :
    F k o y ↔ (u ∈ directions F w A k ↔ ¬ F k o x) := by
  by_cases n : u ∈ directions F w A k
  · have b := t.uniform_change u n e
    simp only [n,true_iff]
    refine ⟨fun h l => b ((F k).trans ((F k).symm l) h),fun l => ?_⟩
    rcases t.any_change_binary u n ⟨_,a⟩ ⟨_,e.1⟩ ⟨_,e.2.1⟩ with q|q|q
    · exact (l q).elim
    · exact (b q).elim
    exact q
  have p : F k x y := by_contra fun m => n ⟨x,y,e,m⟩
  simp only [n,false_iff,not_not]
  exact ⟨fun h => (F k).trans h ((F k).symm p),fun h => (F k).trans h p⟩

theorem walk (a : o ∈ occupied w) (k : I) (D : Set A) :
    ∃ y ∈ occupied w, pattern F A o y = D ∧
      (F k o y ↔ Even (D ∩ directions F w A k).ncard) := by
  haveI : Finite A := t.1.finite
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty =>
    refine ⟨o,a,anchor _ _ _,?_⟩
    rw [Set.empty_inter,Set.ncard_empty]
    exact iff_of_true ((F _).refl _) ⟨0,rfl⟩
  | @insert i D n _ ih =>
    obtain ⟨x,b,e,h⟩ := ih
    obtain ⟨y,c,q,z⟩ := t.branches.step_of_unique (t.cube a).1 b i
    have d : across F w A i.val x y := ⟨b,c,q,fun l =>
      changed_bit i _ (z.symm.trans (congrArg _ l.symm))⟩
    refine ⟨y,c,by rw [z,e,insert_toggle n],?_⟩
    rw [t.turn i a d,h]
    by_cases p : i ∈ directions F w A k
    · have l : i ∉ D ∩ directions F w A k := fun m => n m.1
      rw [Set.insert_inter_of_mem p,Set.ncard_insert_of_notMem l,Nat.even_add_one,
        show (i ∈ directions F w A k) = True from eq_true p,true_iff]
    rw [Set.insert_inter_of_notMem p]
    simp only [p,false_iff,not_not]

theorem parity_reading (a : x ∈ occupied w) (b : y ∈ occupied w) (k : I) :
    F k x y ↔ Even (pattern F A x y ∩ directions F w A k).ncard := by
  obtain ⟨z,c,e,h⟩ := t.walk a k (pattern F A x y)
  have d := congrArg Subtype.val (@(t.cube a).1 ⟨z,c⟩ ⟨y,b⟩ e)
  exact (show z = y from d) ▸ h

end Tight


#print axioms Tight.turn
#print axioms Tight.walk
#print axioms Tight.parity_reading

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
