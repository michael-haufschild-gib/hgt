import GaloisForLFunctions.HTGeometry.Distinctions.ReversalDistance

/-!
# The equivalence of elementary compatibility tests

For distinct elementary losses, recovery, commutation of the
two upper approximations, commutation of the two reversals,
and the distance equality all select exactly the same families.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

theorem Binary.join (a : u.Binary) (x y : B) :
    u.turn (x ⊔ y) = u.turn x ⊔ u.turn y := a.orderIso.map_sup _ _

theorem Binary.commutes (a : u.Binary) (b : v.Binary) (k : Function.Commute u.turn v.turn) :
    Permutes u v := by
  intro x
  rw [← turn_join v x,← turn_join u x,← turn_join,← turn_join v (u.turn x ⊔ x),
    a.join,b.join,k x]
  exact sup_sup_sup_comm _ _ _ _

theorem disjoint_regions (a : forget r ≠ ⊥) (b : forget s ≠ ⊥) :
    Apart (forget r) (forget s) ↔ Disjoint r s := by
  refine ⟨fun h => ?_,fun h x y => Disjoint.mono (forget_doubt _ x) (forget_doubt _ y) h⟩
  obtain ⟨x,k⟩ := changes a
  obtain ⟨y,l⟩ := changes b
  rw [← forget_cross k,← forget_cross l]
  exact h x y

theorem elementary_upper (a : IsAtom u) (b : IsAtom v) (n : u ≠ v) :
    Permutes u v ↔ Recovers {u,v} := by
  refine ⟨fun h => recovery.mpr ?_,fun h => (recovery.mp h).mixed.swap⟩
  obtain ⟨r,rfl,_⟩ := unique_region a
  obtain ⟨s,rfl,_⟩ := unique_region b
  apply (disjoint_regions a.ne_bot b.ne_bot).mpr
  rcases laminar.mp h with t|t|t
  · exact t
  · exact (n (elementary_overlap a b (forget_mono t))).elim
  exact (n (elementary_overlap b a (forget_mono t)).symm).elim

theorem elementary_commute (a : IsAtom u) (b : IsAtom v) (n : u ≠ v) :
    Function.Commute u.turn v.turn ↔ Recovers {u,v} :=
  ⟨fun h => (elementary_upper a b n).mp
    ((elementary_binary a).commutes (elementary_binary b) h),fun h => (recovery.mp h).commutes⟩

theorem elementary_geometry (a : IsAtom u) (b : IsAtom v) (n : u ≠ v) :
    Function.Commute u.turn v.turn ↔
      ∀ x, u.turn x ∆ v.turn x = (u.turn x ∆ x) ⊔ (v.turn x ∆ x) :=
  (elementary_commute a b n).trans geodesic

theorem exchange_order (a : IsAtom u) (b : IsAtom v) (n : u ≠ v) :
    Function.Commute u.turn v.turn ↔ u.Mixed v :=
  (elementary_commute a b n).trans mixed_criterion.symm

theorem exchange_acts (a : IsAtom p) (b : IsAtom q) (n : p ≠ q) :
    (forget (p ⊔ q)).turn p = q := by
  have k := a.disjoint_of_ne b n
  rw [unique_turn]
  have m : (forget (p ⊔ q)).may p = p ⊔ q := by
    rw [range,forget_cross (first_changes a b n),sup_left_idem]
  rw [inf_comm,k.eq_bot,sup_comm q p,m,and_iff_left rfl]
  symm
  rcases a.le_iff.mp ((forget (p ⊔ q)).below p) with t|t
  · exact t
  exact (first_changes a b n (fixed_lower.mpr t)).elim

end Loss

#print axioms Loss.Binary.join
#print axioms Loss.Binary.commutes
#print axioms Loss.disjoint_regions
#print axioms Loss.elementary_upper
#print axioms Loss.elementary_commute
#print axioms Loss.elementary_geometry
#print axioms Loss.exchange_order
#print axioms Loss.exchange_acts

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
