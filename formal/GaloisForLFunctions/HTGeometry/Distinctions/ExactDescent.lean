import GaloisForLFunctions.HTGeometry.Distinctions.InvarianceOfSize

/-!
# Isomorphisms of incomplete logics admitting all gluings

A common threshold makes every isomorphism of
completions preserve the original statements, even when
no individual statement is marked as original.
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

variable {C : Type v} [BooleanAlgebra C] {e : B ≃o C}
  {i : DedekindCut B ≃o DedekindCut C}

theorem descends_by_size (h : Helly B) (g : FirstGap B κ)
    (k : Helly C) (t : FirstGap C κ) (i : DedekindCut B ≃o DedekindCut C) :
    Descends i := by
  intro P
  rw [((realized_by_size t).mp k),((realized_by_size g).mp h),admitted_invariant]

theorem exact_descent (h : Helly B) (g : FirstGap B κ)
    (k : Helly C) (t : FirstGap C μ) (i : DedekindCut B ≃o DedekindCut C) :
    (∃! e : B ≃o C, Restriction i e) ↔ κ = μ := by
  refine ⟨fun ⟨e,_,_⟩ => g.invariant t e,?_⟩
  rintro rfl
  exact (descends_by_size h g k t i).unique

theorem same_geometry (h : Helly B) (g : FirstGap B κ)
    (k : Helly C) (t : FirstGap C μ) :
    Nonempty (B ≃o C) ↔ κ = μ ∧ Nonempty (DedekindCut B ≃o DedekindCut C) := by
  refine ⟨fun ⟨e⟩ => ⟨g.invariant t e,⟨extendIso e⟩⟩,?_⟩
  rintro ⟨rfl,⟨i⟩⟩
  exact ⟨(descends_by_size h g k t i).original⟩

/-- For a common threshold the lift gives every symmetry of the completion exactly once. -/
def all_isomorphisms (h : Helly B) (g : FirstGap B κ)
    (k : Helly C) (t : FirstGap C κ) :
    (B ≃o C) ≃ (DedekindCut B ≃o DedekindCut C) where
  toFun := extendIso
  invFun i := (descends_by_size h g k t i).original
  left_inv e := ((exact_descent h g k t (extendIso e)).mpr rfl).unique
    (show Restriction _ _ from (descends_by_size h g k t (extendIso e)).represents)
    (extends_original e)
  right_inv i := (extension_unique _).unique (extends_original _)
    (descends_by_size h g k t i).represents

#print axioms descends_by_size
#print axioms exact_descent
#print axioms same_geometry
#print axioms all_isomorphisms

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
