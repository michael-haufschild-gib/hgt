import GaloisForLFunctions.HTGeometry.Distinctions.RegionsFromOrder

/-!
# Where to find the missing atoms

If some proper statement can be split, the complement of
every atom is divisible. The complements of atoms are exactly
the maximal proper divisible statements. This characterization
includes the atomless case.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

def Ample (B : Type*) [BooleanAlgebra B] := ∃ x : B, Wide x ∧ x ≠ ⊤

theorem Ample.wide_top (h : Ample B) : Wide (⊤ : B) := by
  obtain ⟨_,t,_⟩ := h
  exact t.up le_top

theorem Ample.not_top (h : Ample B) (a : IsAtom x) : x ≠ ⊤ :=
  fun e => h.wide_top.2 (e ▸ a)

theorem Ample.other (h : Ample B) (a : IsAtom x) : Wide xᶜ := by
  refine ⟨mt compl_eq_bot.mp (h.not_top a),fun b => ?_⟩
  obtain ⟨s,t,k⟩ := h
  have d : s ≤ x ⊔ xᶜ := by rw [sup_compl_eq_top]; exact le_top
  rcases parts a b d with rfl|rfl|rfl|e
  · exact t.1 rfl
  · exact t.2 a
  · exact t.2 b
  exact k (e.trans sup_compl_eq_top)

theorem ample_iff : Ample B ↔ Nontrivial (Regions B) := by
  constructor
  · rintro ⟨r,k,t⟩
    exact ⟨⟨⟨r,k⟩,⟨⊤,k.up le_top⟩,fun h => t (congrArg Subtype.val h)⟩⟩
  rintro ⟨⟨p,q,n⟩⟩
  by_cases h : p.val = ⊤
  · exact ⟨q.val,q.property,fun k => n (Subtype.ext (h.trans k.symm))⟩
  exact ⟨p.val,p.property,h⟩

theorem Ample.transfer (h : Ample B) (i : Regions B ≃o Regions C) : Ample C := by
  obtain ⟨⟨p,q,n⟩⟩ := ample_iff.mp h
  exact ample_iff.mpr ⟨⟨i p,i q,fun e => n (i.injective e)⟩⟩

theorem region_top (r : Regions B) : r.val = ⊤ ↔ ∀ s : Regions B, s ≤ r := by
  refine ⟨fun h s => (show s.val ≤ r.val from le_top.trans h.ge),fun h => ?_⟩
  exact top_unique (h ⟨⊤,r.property.up le_top⟩)

theorem map_region_top (i : Regions B ≃o Regions C) (r : Regions B) :
    (i r).val = ⊤ ↔ r.val = ⊤ := by
  rw [region_top,region_top]
  exact ⟨fun t s => i.le_iff_le.mp (t (i s)),fun t s => i.symm_apply_le.mp (t (i.symm s))⟩

theorem region_coatom (i : Regions B ≃o Regions C) (r : Regions B)
    (t : IsCoatom r.val) : IsCoatom (i r).val := by
  refine ⟨mt (map_region_top _ _).mp t.1,fun z h => ?_⟩
  let p : Regions C := ⟨z,(i r).property.up h.le⟩
  have k : i r < p := h
  obtain ⟨v,e⟩ := i.surjective p
  rw [← e] at k
  have f := t.2 v.val (i.lt_iff_lt.mp k)
  exact (congrArg Subtype.val e.symm).trans ((map_region_top i v).mpr f)

theorem atom_membership (a : IsAtom x) : x ≤ y ↔ ¬y ≤ xᶜ :=
  (atomic_hit a).trans (not_congr le_compl_iff_disjoint_left.symm)

#print axioms Ample.other
#print axioms ample_iff
#print axioms Ample.transfer
#print axioms map_region_top
#print axioms region_coatom
#print axioms atom_membership

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
