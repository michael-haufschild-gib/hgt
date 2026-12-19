import GaloisForLFunctions.HTGeometry.Distinctions.OrderPredictsEveryTest

/-!
# Recognition of naked families of unary predicates

The checks refer only to the original labels, the predicates
and comparisons of their answer profiles. They are necessary
and sufficient for a regional presentation. The empty family
on an empty set is included.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Refinements

variable {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop} {x y z w : X}

namespace Recognition

open Readings Readings.Incidence Readings.Incidence.Changes

variable {B : Type*} [BooleanAlgebra B] {H : Set (Set X)} {e : X ≃ Item B}

/-- A test using only the unlabelled family of unary predicates. -/
def Pass (H : Set (Set X)) :=
  (Nonempty X → ProfileOrder (Entails H)) ∧ H = Set.range (predicted (Entails H))

theorem read_order (k : Blocks.Carries e H (family B)) : Fits (Entails H) e := by
  intro x y
  rw [← (erasures B).order]
  exact ⟨fun t => profile k.symm (by rwa [e.symm_apply_apply,e.symm_apply_apply]),profile k⟩

theorem necessary (k : Blocks.Carries e H (family B)) : Pass H := by
  have g (n : Nonempty X) := (read_order k).realizes (inhabited.mp (n.map e))
  refine ⟨fun n => ⟨(g n).test,(g n).ample⟩,?_⟩
  by_cases n : Nonempty X
  · exact (g n).reports.mp k
  ext D
  rw [← k,← rows]
  exact iff_of_false (fun ⟨i,_⟩ => n ⟨e.symm i⟩) (fun ⟨x,_⟩ => n ⟨x⟩)

theorem Pass.recover (k : Pass H) (n : Nonempty X) :
    ∃ (_ : BooleanAlgebra (Label (Entails H))) (e : X ≃ Item (Label (Entails H))),
      Blocks.Carries e H (family (Label (Entails H))) := by
  obtain ⟨b,e,l,m⟩ := (k.1 n).realized
  exact ⟨b,e,m.reports.mpr k.2⟩

theorem empty (k : Pass H) (n : ¬Nonempty X) :
    ∃ e : X ≃ Item (Set X), Blocks.Carries e H (family (Set X)) := by
  have none (i : Item (Set X)) : False :=
    i.property.2 (Set.ext fun x => (n ⟨x⟩).elim)
  let f : X → Item (Set X) := fun x => (n ⟨x⟩).elim
  let e := Equiv.ofBijective f
    ⟨fun x => (n ⟨x⟩).elim,fun i => (none i).elim⟩
  refine ⟨e,fun D => ?_⟩
  rw [← rows]
  have m : D ∈ H ↔ D ∈ Set.range (predicted (Entails H)) :=
    Set.ext_iff.mp k.2 D
  rw [m]
  exact iff_of_false (fun ⟨i,_⟩ => none i) (fun ⟨x,_⟩ => n ⟨x⟩)

universe u

theorem unary_recognition {X : Type u} (H : Set (Set X)) :
    Pass H ↔ ∃ (B : Type u) (_ : BooleanAlgebra B) (e : X ≃ Item B),
      Blocks.Carries e H (family B) := by
  refine ⟨fun k => ?_,fun ⟨_,_,_,m⟩ => necessary m⟩
  by_cases n : Nonempty X
  · obtain ⟨b,e,g⟩ := k.recover n
    exact ⟨_,b,e,g⟩
  obtain ⟨e,m⟩ := empty k n
  exact ⟨Set X,inferInstance,e,m⟩

theorem faithful_order {J : Set (Set X)} (h : Pass H) (k : Pass J) :
    H = J ↔ Entails H = Entails J := by
  refine ⟨fun e => congrArg Entails e,fun e => ?_⟩
  exact h.2.trans ((congrArg (fun r => Set.range (predicted r)) e).trans k.2.symm)

theorem unique_extension {C : Type*} [BooleanAlgebra C] {g : X ≃ Item C}
    (n : Nonempty X) (a : Blocks.Carries e H (family B)) (b : Blocks.Carries g H (family C)) :
    ∃! f : B ≃o C, ∀ x, f (e x).val = (g x).val := by
  have m : ∀ i j, (e.symm.trans g) i ≤ (e.symm.trans g) j ↔ i ≤ j := by
    intro i j
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    rw [Equiv.trans_apply,Equiv.trans_apply,e.symm_apply_apply,e.symm_apply_apply,
      ← read_order a,← read_order b]
  obtain ⟨f,k,t⟩ := restore (inhabited.mp (n.map e)) m
  refine ⟨f,fun x => ?_,fun f' v => t f' ?_⟩
  · rw [k,Equiv.trans_apply,e.symm_apply_apply]
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  rw [v,Equiv.trans_apply,e.symm_apply_apply]

#print axioms read_order
#print axioms necessary
#print axioms Pass.recover
#print axioms empty
#print axioms unary_recognition
#print axioms faithful_order
#print axioms unique_extension

end Recognition

end Refinements

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
