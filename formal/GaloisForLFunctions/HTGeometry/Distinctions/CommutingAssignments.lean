import GaloisForLFunctions.HTGeometry.Distinctions.PredicatesAndSteps

/-!
# When two first changes commute

The movements on the original items commute exactly for
identical first changes or disjoint predicates. All recovery
tests on collections of elementary losses use these predicates.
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

open Elementary

theorem Acts.on_item (a : Acts t u) (i : Item B) : u.turn i.val = (perm t i).val := by
  obtain ⟨k,rfl⟩ := a
  exact extension k.orderIso i

theorem Acts.unique_assignment (a : Acts t u) (b : Acts t' u) : t = t' := by
  apply perm_injective
  exact Equiv.ext fun i => Subtype.ext ((a.on_item i).symm.trans (b.on_item i))

theorem Acts.commutes (h : Ample B) (a : Acts t u) (b : Acts t' v) :
    Function.Commute (perm t) (perm t') ↔ Function.Commute u.turn v.turn := by
  refine ⟨fun k => ?_,fun k i => Subtype.ext ?_⟩
  · have r := a.choose
    have s := b.choose
    let z := (perm t').trans (perm t)
    have p : Extends z (s.orderIso.trans r.orderIso) := by
      intro i
      change u.turn (v.turn i.val) = _
      rw [b.on_item,a.on_item]
      rfl
    have q : Extends z (r.orderIso.trans s.orderIso) := by
      intro i
      change v.turn (u.turn i.val) = (perm t (perm t' i)).val
      rw [a.on_item,b.on_item,k i]
    exact fun x => congrArg (fun f : B ≃o B => f x) (Readings.unique h p q)
  rw [← a.on_item,← b.on_item,← b.on_item,← a.on_item,k _]

theorem commute_iff (a : Primitive t) (b : Primitive t') :
    Function.Commute (perm t) (perm t') ↔ t = t' ∨ Disjoint (diagonal t) (diagonal t') := by
  obtain ⟨i,_⟩ := a.2.1
  have h : Ample B := ⟨_,i.property⟩
  obtain ⟨u,k,m⟩ := (elementary h).mp a
  obtain ⟨v,l,n⟩ := (elementary h).mp b
  by_cases e : t = t'
  · subst t'; exact iff_of_true (fun _ => rfl) (.inl rfl)
  have d : u ≠ v := by rintro rfl; exact e (m.unique_assignment n)
  rw [or_iff_right e,m.commutes h n,elementary_commute k l d,recovery,pair h m n]

theorem family_test (h : Ample B) (S : Set (Step B)) :
    Clear (stepAssignment '' S) ↔ Adequate S := by
  have q : ∀ t ∈ stepAssignment '' S, Symmetric t := by
    rintro _ ⟨u,_,rfl⟩
    exact (step_acts u).symmetric
  rw [recovery_from_diagonals h q,Adequate]
  have e : losses (stepAssignment '' S) = Subtype.val '' S := by
    ext u
    constructor
    · rintro ⟨_,⟨z,a,rfl⟩,k⟩
      exact ⟨z,a,(step_acts z).unique h k⟩
    rintro ⟨z,a,rfl⟩
    exact ⟨_,⟨z,a,rfl⟩,step_acts z⟩
  rw [e]

#print axioms Acts.on_item
#print axioms Acts.unique_assignment
#print axioms Acts.commutes
#print axioms commute_iff
#print axioms family_test

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
