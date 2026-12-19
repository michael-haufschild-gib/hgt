import GaloisForLFunctions.HTGeometry.Distinctions.ThreeIterations

/-!
# Stabilization of free regions and the atomic improvement

Free regions stabilize after at most two changes. On an
atomic algebra the second new invisible family vanishes.
An atom is either in the first family or protected by a
minimal positive free region.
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

theorem stable_regions (D : Set B) :
    Free (normalize (normalize (normalize D))) = Free (normalize (normalize D)) := by
  funext x
  apply propext
  refine ⟨fun h => sufficient ?_,grows⟩
  intro p k n
  by_cases t : Clear D p
  · have f : ¬ New D p := fun a => n ((t _ a).eq_bot_of_le le_rfl)
    obtain ⟨q,i,j,l⟩ := contains k f
    have c : Clear D q := fun _ a => Disjoint.mono l le_rfl (t _ a)
    obtain ⟨r,v,m,b,d⟩ := necessary h _ (grows (grows i)) j
    have a : ¬ New (normalize D) r := fun g => m ((clear_next i c r g).symm.eq_bot_of_le b)
    obtain ⟨s,e,u,y⟩ := contains v a
    exact ⟨_,e,u,y.trans (b.trans l),d.imp y.trans y.trans⟩
  obtain ⟨r,a⟩ := not_forall.mp t
  obtain ⟨m,d⟩ := Classical.not_imp.mp a
  have j := m.down (show p ⊓ r ≤ r from inf_le_right)
  have b := mt disjoint_iff.mpr d
  by_cases l : p ⊓ r ≤ x
  · exact ⟨_,j.1,b,inf_le_left,.inl l⟩
  exact ⟨_,(j.down inf_le_left).1,mt without.mpr l,inf_le_left.trans inf_le_left,.inr inf_le_right⟩

theorem alternative (i : IsAtom x) :
    New D x ∨ ∃ p, Free D p ∧ x ≤ p ∧ Clear D p := by
  by_cases t : New D x
  · exact .inl t
  right
  rw [nowhere] at t
  obtain ⟨p,k⟩ := not_forall.mp t
  obtain ⟨a,g⟩ := Classical.not_imp.mp k
  obtain ⟨n,m⟩ := Classical.not_imp.mp g
  have s (q) (l : Free D q) (b : q ≠ ⊥) (e : q ≤ p) : x ≤ q :=
    (atomic_hit i).mpr fun d => m ⟨_,l,b,e,d.symm⟩
  refine ⟨p,a,s _ a n le_rfl,fun r h => ?_⟩
  obtain ⟨u,v,b,e,d⟩ := nowhere.mp h p a n
  have f : p ≤ u := by
    by_contra z
    have j := s _ (a.meet v.neg) (mt without.mpr z) inf_le_left
    exact i.1 (le_bot_iff.mp ((le_inf (s _ v b e) (j.trans inf_le_right)).trans
      inf_compl_eq_bot.le))
  exact Disjoint.mono f le_rfl d

theorem diffuse (m : New (normalize D) r) (i : IsAtom x) : ¬ x ≤ r := by
  intro h
  rcases alternative (D := D) i with a|⟨p,t,l,c⟩
  · exact i.1 ((separate a m).eq_bot_of_le h)
  exact i.1 (le_bot_iff.mp ((le_inf l h).trans (clear_next t c _ m).le_bot))

theorem atomic [IsAtomic B] (D : Set B) :
    normalize (normalize (normalize D)) = normalize (normalize D) := by
  apply stabilization.mpr
  intro x h
  by_contra m
  obtain ⟨a,i,l⟩ := find_atom m
  exact diffuse h i l

#print axioms stable_regions
#print axioms alternative
#print axioms diffuse
#print axioms atomic

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
