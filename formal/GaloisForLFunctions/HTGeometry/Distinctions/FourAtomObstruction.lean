import GaloisForLFunctions.HTGeometry.Distinctions.SizeOfTheCore

/-!
# Complementation of all visible pairs cannot be a relabelling

At four atoms every two-sided region is a pair. Their
order permits simultaneous reversal of all three opposite
pairs. The underlying algebra forbids this permutation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Profiles

variable {p q t : Core B} {e : Core B ≃o Core C}

theorem two_crossed {a : B} (i : IsAtom a) (j : IsAtom b) (k : IsAtom c) (l : IsAtom d)
    (n : a ≠ b) (m : c ≠ d) (w : Disjoint (a ⊔ b) (c ⊔ d)) :
    TwoSided (a ⊔ c) := by
  obtain ⟨u,v⟩ := disjoint_sup_left.mp w
  obtain ⟨ac,ad⟩ := disjoint_sup_right.mp u
  obtain ⟨bc,bd⟩ := disjoint_sup_right.mp v
  have g : Wide (b ⊔ d) := divisible.mpr ⟨_,_,j.1,l.1,bd,rfl⟩
  refine ⟨divisible.mpr ⟨_,_,i.1,k.1,ac,rfl⟩,g.up ?_⟩
  exact (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨i.disjoint_of_ne j n,ad⟩,
    disjoint_sup_right.mpr ⟨bc.symm,k.disjoint_of_ne l m⟩⟩).le_compl_left

theorem no_total_flip (h : ¬Rich B) (p : Core B) (i : B ≃o B) :
    ¬∀ t : Core B, i t.val = t.valᶜ := by
  intro g
  obtain ⟨a,b,c,d,j,k,l,m,n,v,s,r⟩ := four_atoms h p
  have w : Disjoint (a ⊔ b) (c ⊔ d) := by rw [← s,← r]; exact disjoint_compl_right
  have f (t : Core B) (x y : B) (u : x ≤ t.val) (v : y ≤ t.val) : Disjoint (i x) y :=
    Disjoint.mono (i.monotone u) v (by rw [g]; exact disjoint_compl_left)
  have c₁ := two_crossed j k l m n v w
  have c₂ := two_crossed j k m l n v.symm (by rw [sup_comm d c]; exact w)
  have t := disjoint_sup_right.mpr
    ⟨f ⟨_,c₁⟩ a c le_sup_left le_sup_right,f ⟨_,c₂⟩ a d le_sup_left le_sup_right⟩
  have z : i a ≤ p.valᶜ := (i.monotone (le_sup_left.trans s.ge)).trans (g p).le
  exact ((i.isAtom_iff _).mpr j).1 (t.eq_bot_of_le (z.trans r.le))

def flipOrder (h : ¬Rich B) : Core B ≃o Core B where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_rel_iff' := by
    intro x y
    change flip x ≤ flip y ↔ x ≤ y
    rw [flat h,flat h]
    exact ⟨fun k => (flip_flip x).symm.trans ((congrArg flip k).trans (flip_flip y)),
      congrArg flip⟩

theorem flip_dual (h : ¬Rich B) : Dual (flipOrder h) := fun _ => rfl

#print axioms two_crossed
#print axioms no_total_flip
#print axioms flipOrder
#print axioms flip_dual

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
