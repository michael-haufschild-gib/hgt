import GaloisForLFunctions.HTGeometry.Distinctions.SingleBlock

/-!
# The complete ambiguity of a single class

Fix a class with greatest member m. Each realization arises
once by adding an arbitrary loss supported in the complement of
m to the forced local restriction. This is an order isomorphism.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

theorem keeps_region (t : u ≤ forget m) : u.Keeps m :=
  weaker.mp t _ (forget_keeps.mpr (.inl le_rfl))

theorem local_formula (h : u.Keeps m) : (u.restrict m).may x = x ⊔ u.may (x ⊓ m) := by
  change cut u m x = _
  rw [cut,inf_eq_left.mpr (h.le.mpr inf_le_right)]

theorem covered {n : B} (h : u ≤ forget m) (g : v ≤ forget n) (d : Disjoint m n) :
    ((confined h g d).combine).restrict m = u := by
  have a := confined h g d
  have t : a.combine.Keeps m := common_keeps.mpr ⟨keeps_region h,
    weaker.mp g _ (forget_keeps.mpr (.inr d.le_compl_left))⟩
  apply le_antisymm _ (restrict_greatest.mpr ⟨a.left.le,h⟩)
  apply order.mpr
  intro z
  have f : v.Keeps (z ⊓ m) :=
    exact_outside.mp g _ (inf_le_right.trans d.le_compl_right)
  rw [local_formula t]
  change z ⊔ u.may (v.may (z ⊓ m)) ≤ u.may z
  rw [f.eq]
  exact sup_le (u.above _) (u.mono inf_le_left)

abbrev Models (u : Loss B) (m : B) :=
  {v : Loss B // v.Keeps m ∧ fiber v m = fiber u m}

def attach (t : u.Keeps m) (d : Loss.Below (forget mᶜ)) : Models u m := by
  let h := confined (u.restrict_region m) d.property disjoint_compl_right
  have k : h.combine.Keeps m := common_keeps.mpr ⟨keeps_region (u.restrict_region m),
    weaker.mp d.property _ (forget_keeps.mpr (.inr le_rfl))⟩
  exact ⟨_,k,(same_fiber k t).mpr (covered (u.restrict_region m) d.property disjoint_compl_right)⟩

theorem detached (t : u.Keeps m) (d : Loss.Below (forget mᶜ)) :
    (attach t d).val.restrict mᶜ = d.val := by
  have a := confined (u.restrict_region m) d.property disjoint_compl_right
  have e : (attach t d).val = (confined d.property (u.restrict_region m) disjoint_compl_left).combine :=
    le_antisymm (a.order.mpr ⟨a.symm.right.le,a.symm.left.le⟩)
      (a.symm.order.mpr ⟨a.right.le,a.left.le⟩)
  rw [e]
  exact covered d.property (u.restrict_region m) disjoint_compl_left

theorem attached_order (t : u.Keeps m) (d e : Loss.Below (forget mᶜ)) :
    attach t d ≤ attach t e ↔ d ≤ e := by
  constructor
  · intro h
    change d.val ≤ e.val
    rw [← detached t d,← detached t e]
    exact restrict_greatest.mpr
      ⟨((attach t d).val.restrict_le _).trans h,(attach t d).val.restrict_region _⟩
  intro h
  let g := confined (u.restrict_region m) e.property disjoint_compl_right
  exact (confined (u.restrict_region m) d.property disjoint_compl_right).order.mpr
    ⟨g.left.le,le_trans (show d.val ≤ e.val from h) g.right.le⟩

theorem assembled (t : u.Keeps m) (v : Models u m) :
    attach t ⟨_,v.val.restrict_region mᶜ⟩ = v := by
  apply Subtype.ext
  have e := (same_fiber v.property.1 t).mp v.property.2
  let a := confined (u.restrict_region m) (v.val.restrict_region mᶜ) disjoint_compl_right
  change a.combine = v.val
  refine le_antisymm (a.order.mpr ⟨e.ge.trans (v.val.restrict_le m),v.val.restrict_le _⟩) ?_
  have i := (retain_greatest (u := v.val) (w := v.val)).mpr ⟨le_rfl,v.property.1⟩
  exact i.trans ((v.val.restrict_apart m).order.mpr ⟨e.le.trans a.left.le,a.right.le⟩)

def all_models (t : u.Keeps m) : Loss.Below (forget mᶜ) ≃o Models u m :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (attach t) (attached_order t))
    fun v => ⟨⟨_,v.val.restrict_region mᶜ⟩,assembled t v⟩

theorem unique (t : u.Keeps m) : Subsingleton (Models u m) ↔ ¬ Wide mᶜ := by
  rw [← forget_zero]
  let f := all_models t
  constructor
  · intro h
    exact congrArg Subtype.val (f.injective (h.elim
      (f ⟨forget mᶜ,le_rfl⟩) (f ⟨⊥,bot_le⟩)))
  intro h
  refine ⟨fun a b => f.symm.injective (Subtype.ext (le_antisymm ?_ ?_))⟩
  · exact (f.symm a).property.trans (h.le.trans bot_le)
  exact (f.symm b).property.trans (h.le.trans bot_le)

#print axioms covered
#print axioms attach
#print axioms detached
#print axioms attached_order
#print axioms assembled
#print axioms all_models
#print axioms unique

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
