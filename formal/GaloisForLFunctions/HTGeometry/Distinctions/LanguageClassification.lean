import GaloisForLFunctions.HTGeometry.Distinctions.FourStatements

/-!
# Classification of isomorphic orders of information loss

Every isomorphism of orders of losses lifts to statements
once proper statements exist. It lifts uniquely outside the
four-element case. Algebras with no proper statement have
a single loss and cannot be distinguished by its order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

theorem lift_exists (h : ¬TrivialQuestions B) (i : Loss B ≃o Loss C) :
    ∃ e : B ≃o C, liftOrder e = i := by
  by_cases t : Ample B
  · exact (reconstruction t i).exists
  have s : Square B := ⟨t,not_not.mp (mt trivial_iff.mpr h)⟩
  obtain ⟨e,_⟩ := s.two_maps ((transfer_square i).mp s)
  exact ⟨_,s.unique_order (liftOrder e) i⟩

theorem same_loss_order :
    Nonempty (Loss B ≃o Loss C) ↔ Nonempty (B ≃o C) ∨
      (TrivialQuestions B ∧ TrivialQuestions C) := by
  constructor
  · rintro ⟨i⟩
    by_cases h : TrivialQuestions B
    · have t := one_loss.mpr h
      exact .inr ⟨h,one_loss.mp ⟨fun p q => i.symm.injective (t.elim _ _)⟩⟩
    obtain ⟨e,_⟩ := lift_exists h i
    exact .inl ⟨e⟩
  rintro (t|⟨b,c⟩)
  · obtain ⟨i⟩ := t
    exact ⟨liftOrder i⟩
  have t := one_loss.mpr b
  have r := one_loss.mpr c
  let e : Loss B ≃ Loss C := ⟨fun _ => ⊥,fun _ => ⊥,fun _ => t.elim _ _,fun _ => r.elim _ _⟩
  exact ⟨e.toOrderIso (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)⟩

theorem lift_unique_iff (h : ¬TrivialQuestions B) (i : Loss B ≃o Loss C) :
    (∃! e : B ≃o C, liftOrder e = i) ↔ Ample B := by
  refine ⟨?_,fun t => reconstruction t i⟩
  rintro ⟨e,_,k⟩
  by_contra n
  have s : Square B := ⟨n,not_not.mp (mt trivial_iff.mpr h)⟩
  obtain ⟨f,g,a,_⟩ := s.two_maps ((transfer_square i).mp s)
  exact a ((k f (s.unique_order _ i)).trans (k g (s.unique_order _ i)).symm)

#print axioms lift_exists
#print axioms same_loss_order
#print axioms lift_unique_iff

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
