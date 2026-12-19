import GaloisForLFunctions.HTGeometry.Distinctions.NewFreeRegions

/-!
# The second change is determined by the first

The second collection of new invisible regions is the
orthogonal of two known families. One consists of the first
invisible regions. The other consists of original free parts
disjoint from all of them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

def Clear (D : Set B) (p : B) := ∀ r, New D r → Disjoint p r

theorem contains (h : Free (normalize D) p) (a : ¬ New D p) :
    ∃ q, Free D q ∧ q ≠ ⊥ ∧ q ≤ p := by
  by_contra n
  exact a ⟨h,fun _ t k l => n ⟨_,t,k,l⟩⟩

theorem clear_next (h : Free D p) (t : Clear D p) : Clear (normalize D) p := by
  intro x a
  have j : New D (p ⊓ x) := by
    apply nowhere.mpr
    intro q b n
    by_cases s : Disjoint q p
    · exact ⟨q,b,n,le_rfl,Disjoint.mono le_rfl inf_le_left s⟩
    obtain ⟨r,i,m,l,d⟩ := nowhere.mp a _ (grows (b.meet h)) (mt disjoint_iff.mpr s)
    have f : ¬ New D r := fun g => m ((t _ g).symm.eq_bot_of_le (l.trans inf_le_right))
    obtain ⟨w,u,v,e⟩ := contains i f
    exact ⟨_,u,v,e.trans (l.trans inf_le_left),Disjoint.mono e inf_le_right d⟩
  exact disjoint_iff.mpr ((t _ j).symm.eq_bot_of_le inf_le_left)

theorem second_new : New (normalize D) x ↔
    Clear D x ∧ ∀ p, Free D p → Clear D p → Disjoint x p := by
  constructor
  · exact fun h => ⟨fun _ t => (separate t h).symm,
      fun _ k t => (clear_next k t _ h).symm⟩
  rintro ⟨a,b⟩
  apply nowhere.mpr
  intro r i n
  by_cases k : New D r
  · exact ⟨_,i,n,le_rfl,(a _ k).symm⟩
  obtain ⟨q,g,h,l⟩ := contains i k
  by_cases t : Clear D q
  · exact ⟨_,grows g,h,l,(b q g t).symm⟩
  obtain ⟨s,j⟩ := not_forall.mp t
  obtain ⟨m,d⟩ := Classical.not_imp.mp j
  exact ⟨_,(m.down (show q ⊓ s ≤ s from inf_le_right)).1,mt disjoint_iff.mpr d,
    inf_le_left.trans l,Disjoint.mono inf_le_right le_rfl (a _ m).symm⟩

theorem no_third (h : New (normalize (normalize D)) x) : x = ⊥ := by
  have a : New (normalize D) x := by
    apply second_new.mpr
    constructor
    · intro r t
      exact disjoint_iff.mpr (by_contra fun n => h.2 _
        (grows (t.down inf_le_right).1) n inf_le_left)
    exact fun p k t => (clear_next (grows k) (clear_next k t) _ h).symm
  exact (separate a h).eq_bot_of_le le_rfl

theorem three (D : Set B) :
    normalize (normalize (normalize (normalize D))) = normalize (normalize (normalize D)) :=
  stabilization.mpr fun _ => no_third

#print axioms clear_next
#print axioms second_new
#print axioms no_third
#print axioms three

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
