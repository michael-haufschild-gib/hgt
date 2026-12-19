import GaloisForLFunctions.HTGeometry.Distinctions.SectionsOfLoss

/-!
# Boolean operations on consistent regions

Use intersection and union inside each uncertainty region.
The complement is relative to that region. The restriction
identities imply that all three operations preserve consistency.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {f g : B → B}

theorem whole (w : Loss B) : w.Section w.doubt :=
  ⟨fun _ => le_rfl,w.keeps_doubt,fun _ _ => inf_le_right⟩

theorem empty (w : Loss B) : w.Section (fun _ => ⊥) :=
  ⟨fun _ => bot_le,fun _ => w.keeps_bot,fun _ _ => inf_le_left⟩

theorem Section.inter (a : w.Section f) (b : w.Section g) :
    w.Section (fun x => f x ⊓ g x) := by
  refine ⟨fun _ => inf_le_of_left_le (a.1 _),fun x => (a.2.1 x).meet (b.2.1 x),fun x y => ?_⟩
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans (a.2.2 _ _))
    ((inf_le_inf_right _ inf_le_right).trans (b.2.2 _ _))

theorem Section.union (a : w.Section f) (b : w.Section g) :
    w.Section (fun x => f x ⊔ g x) := by
  refine ⟨fun _ => sup_le (a.1 _) (b.1 _),fun x => (a.2.1 x).join (b.2.1 x),fun x y => ?_⟩
  rw [inf_sup_right]
  exact sup_le_sup (a.2.2 _ _) (b.2.2 _ _)

theorem Section.rest (a : w.Section f) :
    w.Section (fun x => w.doubt x ⊓ (f x)ᶜ) := by
  refine ⟨fun _ => inf_le_left,fun x => (w.keeps_doubt x).meet (a.2.1 x).neg,
    fun x y => le_inf inf_le_right ?_⟩
  apply le_compl_iff_disjoint_left.mpr
  apply disjoint_iff_inf_le.mpr
  have t : f y ⊓ (w.doubt x ⊓ (f x)ᶜ ⊓ w.doubt y) ≤ f x :=
    (le_inf inf_le_left (inf_le_of_right_le (inf_le_of_left_le inf_le_left))).trans (a.2.2 y x)
  exact (le_inf t (inf_le_of_right_le (inf_le_of_left_le inf_le_right))).trans inf_compl_eq_bot.le

theorem Section.difference (a : w.Section f) (b : w.Section g) :
    w.Section (fun x => f x ⊓ (g x)ᶜ) := by
  have k := a.inter b.rest
  simp only [← inf_assoc,inf_eq_left.mpr (a.1 _)] at k
  exact k

theorem exclusive (x y : B) : x ∆ y = (x ⊓ yᶜ) ⊔ (y ⊓ xᶜ) := by
  rw [symmDiff_eq_sup_sdiff_inf,sdiff_eq,compl_inf,inf_sup_right,
    inf_sup_left,inf_sup_left,inf_compl_eq_bot,inf_compl_eq_bot,bot_sup_eq,sup_bot_eq]

theorem Section.add (a : w.Section f) (b : w.Section g) :
    w.Section (fun x => f x ∆ g x) := by
  simp only [exclusive]
  exact (a.difference b).union (b.difference a)

theorem Section.restrict (a : w.Section f) (k : w.Keeps r) :
    w.Section (fun x => f x ⊓ r) := by
  refine ⟨fun _ => inf_le_of_left_le (a.1 _),fun _ => (a.2.1 _).meet k,fun x y => ?_⟩
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans (a.2.2 _ _))
    (inf_le_of_left_le inf_le_right)

end Loss

#print axioms Loss.whole
#print axioms Loss.empty
#print axioms Loss.Section.inter
#print axioms Loss.Section.union
#print axioms Loss.Section.rest
#print axioms Loss.Section.difference
#print axioms Loss.exclusive
#print axioms Loss.Section.add
#print axioms Loss.Section.restrict

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
