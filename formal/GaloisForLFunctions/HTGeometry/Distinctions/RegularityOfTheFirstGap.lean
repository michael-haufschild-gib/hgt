import GaloisForLFunctions.HTGeometry.Distinctions.FirstMissingJoin

/-!
# The first gap is regular

Well order a failed family in its initial order type. Each
proper bounded segment has a supremum. A shorter cofinal
sequence would assemble the missing supremum from these.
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

theorem regular_of_failure (k : SmallJoins B #I) (m : ℵ₀ ≤ #I)
    (t : ¬ Realized (⨆ i, principal (p i))) : (#I).IsRegular := by
  obtain ⟨_,_,w⟩ := exists_ord_eq_type_lt I
  refine ⟨m,?_⟩
  rw [w,Ordinal.cof_type]
  by_contra! n
  obtain ⟨U,h,b⟩ := Order.exists_cof_eq I
  let F (i : I) := ⨆ j : Set.Iic i, principal (p j.val)
  have r (i) : Realized (F i) :=
    k.represents (F := fun j : Set.Iic i => principal (p j.val)) (mk_Iic_lt i w m) (fun j => ⟨p j.val,rfl⟩)
  have e : (⨆ i : U, F i.val) = ⨆ i, principal (p i) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i => ?_
      exact iSup_le fun j : Set.Iic i.val => le_iSup (fun z => principal (p z)) j.val
    apply iSup_le
    intro i
    obtain ⟨j,q,y⟩ := h i
    have a : principal (p i) ≤ F j :=
      le_iSup (fun x : Set.Iic j => principal (p x.val)) ⟨i,y⟩
    exact a.trans (le_iSup (fun x : U => F x.val) ⟨j,q⟩)
  apply t
  rw [← e]
  exact k.represents (F := fun i : U => F i.val) (b.trans_lt n) (fun i => r i.val)

theorem FirstGap.regular (h : FirstGap B κ) : κ.IsRegular := by
  obtain ⟨I,p,rfl,t⟩ := h.family
  exact regular_of_failure h.1 h.infinite t

#print axioms regular_of_failure
#print axioms FirstGap.regular

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
