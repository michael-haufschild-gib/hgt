import GaloisForLFunctions.HTGeometry.Distinctions.UnionsOfCompatibleReports
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The first size of a missing join

An incomplete logic has a least size of a family with no
supremum. This size is infinite. Every smaller indexed union
is originally expressible in the completion.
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

open Readings.Incidence.Unions

open Cardinal

variable {κ μ : Cardinal.{v}}

def SmallJoins (B : Type v) [BooleanAlgebra B] (κ : Cardinal.{v}) :=
  ∀ U : Set B, #U < κ → ∃ z, IsLUB U z

def FirstGap (B : Type v) [BooleanAlgebra B] (κ : Cardinal.{v}) :=
  SmallJoins B κ ∧ ∃ U : Set B, #U = κ ∧ ¬ ∃ z, IsLUB U z

theorem first_gap :
    ¬ CompleteInside (⊤ : B) ↔ ∃ κ, FirstGap B κ := by
  constructor
  · intro h
    let M := {k : Cardinal.{v} | ∃ U : Set B, #U = k ∧ ¬ ∃ z, IsLUB U z}
    have t : M.Nonempty := by
      by_contra g
      exact h fun U _ => by_contra fun m => g ⟨_,U,rfl,m⟩
    have d : BddBelow M := ⟨⊥,fun _ _ => bot_le⟩
    exact ⟨sInf M,fun U m => by_contra fun n =>
      m.not_ge (csInf_le d (show #U ∈ M from ⟨U,rfl,n⟩)),csInf_mem t⟩
  rintro ⟨_,_,U,_,n⟩ c
  exact n (c _ (fun _ _ => le_top))

theorem FirstGap.unique (h : FirstGap B κ) (m : FirstGap B μ) : κ = μ := by
  obtain ⟨U,b,t⟩ := h.2
  obtain ⟨V,c,l⟩ := m.2
  exact le_antisymm (not_lt.mp fun e => l (h.1 V (c.trans_lt e)))
    (not_lt.mp fun e => t (m.1 U (b.trans_lt e)))

theorem FirstGap.infinite (h : FirstGap B κ) : ℵ₀ ≤ κ := by
  obtain ⟨U,rfl,t⟩ := h.2
  exact not_lt.mp fun l => t (finite_bound (Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp l)))

theorem SmallJoins.indexed (h : SmallJoins B κ) (m : #I < κ) (p : I → B) :
    ∃ z, IsLUB (Set.range p) z := h _ (mk_range_le.trans_lt m)

theorem SmallJoins.represents (h : SmallJoins B κ) (m : #I < κ)
    {F : I → DedekindCut B} (r : ∀ i, Realized (F i)) : Realized (⨆ i, F i) := by
  unfold Realized at r
  choose p l using r
  rw [funext l,join_original]
  exact h.indexed m p

theorem FirstGap.family (h : FirstGap B κ) :
    ∃ (I : Type v) (p : I → B), #I = κ ∧ ¬ Realized (⨆ i, principal (p i)) := by
  obtain ⟨U,m,t⟩ := h.2
  exact ⟨U,Subtype.val,m,mt represented_join.mp t⟩

#print axioms first_gap
#print axioms FirstGap.unique
#print axioms FirstGap.infinite
#print axioms SmallJoins.indexed
#print axioms SmallJoins.represents
#print axioms FirstGap.family

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
