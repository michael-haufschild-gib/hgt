import GaloisForLFunctions.HTGeometry.Distinctions.OriginalStatements
import GaloisForLFunctions.HTGeometry.Distinctions.OneCompleteSide

/-!
# Extending an isomorphism to the completion

A completed proposition is determined by all the
original propositions above it. An isomorphism of the
original propositions transports exactly these bounds.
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

def carry (e : B ≃o C) (P : DedekindCut B) :=
  ⨆ x : {x : B // principal x ≤ P}, principal (e x.val)

theorem carry_upper (e : B ≃o C) (P : DedekindCut B) (y : C) :
    carry e P ≤ principal y ↔ P ≤ principal (e.symm y) := by
  rw [carry,iSup_le_iff,from_below (P := P)]
  simp only [principal_le_principal,e.le_symm_apply]
  exact ⟨fun h x l => h ⟨x,l⟩,fun h x => h x.val x.property⟩

theorem carry_order (e : B ≃o C) (P Q : DedekindCut B) :
    carry e P ≤ carry e Q ↔ P ≤ Q := by
  rw [from_above,from_above (P := P)]
  simp only [carry_upper]
  exact ⟨fun h x => by simpa only [e.symm_apply_apply] using h (e x),
    fun h y => h (e.symm y)⟩

theorem same_upper (l : ∀ x, P ≤ principal x ↔ Q ≤ principal x) : P = Q :=
  le_antisymm (from_above.mpr fun x => (l x).mpr) (from_above.mpr fun x => (l x).mp)

theorem carry_back (e : B ≃o C) (P : DedekindCut B) : carry e.symm (carry e P) = P :=
  same_upper fun x => by rw [carry_upper,carry_upper,e.symm_symm,e.symm_apply_apply]

def extendIso (e : B ≃o C) : DedekindCut B ≃o DedekindCut C where
  toFun := carry e
  invFun := carry e.symm
  left_inv := carry_back e
  right_inv := carry_back e.symm
  map_rel_iff' := carry_order e _ _

theorem extends_original (e : B ≃o C) : Restriction (extendIso e) e := by
  intro x
  apply same_upper
  intro y
  change carry e (principal x) ≤ principal y ↔ _
  rw [carry_upper,principal_le_principal,principal_le_principal,e.le_symm_apply]

theorem extension_unique (e : B ≃o C) :
    ∃! i : DedekindCut B ≃o DedekindCut C, Restriction i e := by
  refine ⟨_,extends_original e,fun i h => OrderIso.ext (funext fun P => same_upper ?_)⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← h,i.le_iff_le,h,← extends_original e,(extendIso e).le_iff_le]

#print axioms carry_upper
#print axioms carry_order
#print axioms carry_back
#print axioms extendIso
#print axioms extends_original
#print axioms extension_unique

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
