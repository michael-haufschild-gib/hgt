import GaloisForLFunctions.HTGeometry.Distinctions.VisibleRegions

/-!
# Atoms as gaps between visible regions

A cover between two visible regions adds exactly one atom.
In the presence of a strict comparison every atom occurs this
way. The description uses only the order on visible regions.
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

def Gap (p q : Core B) := p < q ∧ ∀ t : Core B, p ≤ t → t ≤ q → t = p ∨ t = q

def extra (p q : Core B) : B := q.val ⊓ p.valᶜ

theorem wider (w : p.val ≤ r) (k : r ≤ q.val) : TwoSided r :=
  ⟨p.property.1.up w,q.property.2.up (compl_le_compl k)⟩

theorem extra_ne (h : p < q) : extra p q ≠ ⊥ := fun k =>
  h.not_ge (show q.val ≤ p.val from without.mpr k)

theorem add_extra (h : p ≤ q) : p.val ⊔ extra p q = q.val := by
  have m := split_at q.val p.val
  rw [inf_eq_right.mpr (show p.val ≤ q.val from h)] at m
  exact m

theorem Gap.atom (g : Gap p q) : IsAtom (extra p q) := by
  refine ⟨extra_ne g.1,fun x h => ?_⟩
  have l : p.val ⊔ x ≤ q.val := sup_le g.1.le (h.le.trans inf_le_left)
  let t : Core B := ⟨_,wider (p := p) (q := q) le_sup_left l⟩
  rcases g.2 t (show p.val ≤ p.val ⊔ x from le_sup_left) l with m|m
  · have k : x ≤ p.val := le_sup_right.trans (congrArg Subtype.val m).le
    exact le_bot_iff.mp ((le_inf k (h.le.trans inf_le_right)).trans inf_compl_eq_bot.le)
  have k : q.val ≤ p.val ⊔ x := (congrArg Subtype.val m).ge
  exact (h.not_ge (with_alternative.mp k)).elim

theorem gap_of_atom (h : p ≤ q) (a : IsAtom (extra p q)) : Gap p q := by
  have n : ¬q ≤ p := fun k => a.1 (without.mp k)
  refine ⟨lt_of_le_not_ge h n,fun t l m => ?_⟩
  rcases a.le_iff.mp (show extra p t ≤ extra p q from inf_le_inf_right _ m) with b|b
  · exact .inl (le_antisymm (show t.val ≤ p.val from without.mpr b) l)
  exact .inr (Subtype.ext ((add_extra l).symm.trans ((congrArg (p.val ⊔ ·) b).trans (add_extra h))))

theorem Gap.transfer (g : Gap p q) (e : Core B ≃o Core C) : Gap (e p) (e q) := by
  refine ⟨e.lt_iff_lt.mpr g.1,fun z => ?_⟩
  obtain ⟨t,rfl⟩ := e.surjective z
  exact fun l m => (g.2 _ (e.le_iff_le.mp l) (e.le_iff_le.mp m)).imp
    (congrArg e) (congrArg e)

theorem Rich.represents (h : Rich B) (a : IsAtom x) :
    ∃ p q : Core B, Gap p q ∧ extra p q = x := by
  obtain ⟨p,r,d,m⟩ := h.pieces a
  have k : p.val ≤ r.valᶜ := d.le_compl_right
  have t : extra p (flip r) = x := by
    change r.valᶜ ⊓ p.valᶜ = x
    rw [inf_comm,← compl_sup,← m,compl_compl]
  exact ⟨p,flip r,gap_of_atom (p := p) (q := flip r) k (by rw [t]; exact a),t⟩

#print axioms extra_ne
#print axioms add_extra
#print axioms Gap.atom
#print axioms gap_of_atom
#print axioms Gap.transfer
#print axioms Rich.represents

end Profiles

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
