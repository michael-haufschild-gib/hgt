import GaloisForLFunctions.HTGeometry.Distinctions.GluingAssignments
import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicSplitting

/-!
# Compatibility is determined by the partial order of extensions

Two symmetric assignments have disjoint marks exactly when
they have a common extension and share no nontrivial
restriction. The common extension requirement matters.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

theorem separated_below (a : w.Binary) (p : u ≤ w) (q : v ≤ w) :
    Separate u v ↔ u.Apart v := by
  refine ⟨fun k => ?_,fun h => h.splits.2.2.1⟩
  have r := (a.subordinate.mp p).inter (a.subordinate.mp q)
  have e := k r.induced (movement_order.mpr fun x => by rw [r.realized]; exact inf_le_left)
    (movement_order.mpr fun x => by rw [r.realized]; exact inf_le_right)
  apply same_input.mpr
  intro x
  have g : r.induced.doubt x = ⊥ := by
    rw [e,doubt,exact_may,exact_may,inf_compl_eq_bot]
  exact disjoint_iff.mpr ((congrFun r.realized x).symm.trans g)

def SeparateMarks {X : Type*} {H : Set (Set X)} (t t' : X ≃ H) :=
  ∀ r : X ≃ H, Symmetric r → ExtendsMarks r t → ExtendsMarks r t' → Avoids r

theorem separate_marks (h : Ample B) (p : Acts t u) (q : Acts t' v) :
    SeparateMarks t t' ↔ Separate u v := by
  constructor
  · intro k w a b
    have d := p.choose.down a
    have m : Acts (assign d.orderIso) w := ⟨d,rfl⟩
    have r := k _ m.symmetric ((order_from_marks h m p).mpr a)
      ((order_from_marks h m q).mpr b)
    by_contra n
    obtain ⟨i,g⟩ := (marked h d).mpr n
    exact r i g
  intro k s a b c
  obtain ⟨w,m,_⟩ := (observation h).mp a
  have e := k w ((order_from_marks h m p).mp b) ((order_from_marks h m q).mp c)
  obtain ⟨d,rfl⟩ := m
  exact fun i n => (marked h d).mp ⟨i,n⟩ e

theorem compatibility_order (h : Ample B) (a : Symmetric t) (b : Symmetric t') :
    Disjoint (diagonal t) (diagonal t') ↔ (∃ s, Extending t t' s) ∧ SeparateMarks t t' := by
  obtain ⟨u,p,_⟩ := (observation h).mp a
  obtain ⟨v,q,_⟩ := (observation h).mp b
  rw [separate_marks h p q]
  constructor
  · intro d
    have e : Agree t t' := fun _ i j => (Set.disjoint_left.mp d i j).elim
    exact ⟨(joint_possible h a b).mpr e,((pair h p q).mp d).splits.2.2.1⟩
  rintro ⟨⟨s,g,r,l⟩,z⟩
  obtain ⟨w,k,_⟩ := (observation h).mp g
  exact (pair h p q).mpr ((separated_below k.choose ((order_from_marks h p k).mp r)
    ((order_from_marks h q k).mp l)).mp z)

#print axioms separated_below
#print axioms separate_marks
#print axioms compatibility_order

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
