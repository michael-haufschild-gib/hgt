import GaloisForLFunctions.HTGeometry.Distinctions.AllOriginalPrescriptions
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Finite families with expressible radii

On any Boolean algebra, every finite consistent family with
original centres and original radii has both endpoints.
Every solution is already determined on the compulsory part.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

theorem finite_bound (t : U.Finite) : ∃ y, IsLUB U y := by
  induction U,t using Set.Finite.induction_on with
  | empty => exact ⟨⊥,fun _ t => t.elim,fun _ _ => bot_le⟩
  | @insert x U _ _ ih =>
    obtain ⟨y,p,k⟩ := ih
    refine ⟨x ⊔ y,?_,fun z l => sup_le (l (.inl rfl)) (k fun _ t => l (.inr t))⟩
    rintro _ (rfl|t)
    · exact le_sup_left
    exact (p t).trans le_sup_right

variable [Finite J]

theorem original_join (m : ∀ j, Realized (g j)) : Realized (⨆ j, g j) := by
  unfold Realized at m
  choose f w using m
  rw [funext w,join_original]
  exact finite_bound (Set.finite_range _)

theorem original_meet (m : ∀ j, Realized (g j)) : Realized (⨅ j, g j) := by
  have h := original_join (g := fun j => (g j)ᶜ) fun j => (m j).neg
  rw [← compl_iInf] at h
  have k := h.neg
  rwa [compl_compl] at k

theorem finite_endpoints (t : ∀ j, Realized (g j)) (k : Consistent f g) :
    (∃ u, IsLeast (meeting f g) u) ∧ (∃ v, IsGreatest (meeting f g) v) := by
  have l (j : J) : Realized ((lift (f j)).must (g j)) := by
    obtain ⟨r,b⟩ := t j
    rw [b,(restricts _).lower]
    exact ⟨_,rfl⟩
  have p : ∃ u, IsLeast (meeting f g) u := by
    apply first_meeting.mpr
    exact ⟨k,fun x => original_sup ⟨_,rfl⟩
      (original_join (fun i => original_inf (returns_lift (f i) x) (l i).neg))⟩
  exact ⟨p,last_meeting.mpr ⟨⟨p.choose,p.choose_spec.1⟩,original_meet l⟩⟩

#print axioms finite_bound
#print axioms original_join
#print axioms original_meet
#print axioms finite_endpoints

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
