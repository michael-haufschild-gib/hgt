import GaloisForLFunctions.HTGeometry.Distinctions.CardinalModels

/-!
# All atom sets and arbitrary suprema

Suprema of families of atoms are forced to have exactly
those atoms. In an atomic logic realizing all sets of atoms
is equivalent to having all suprema.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

open Cardinal

theorem represented_finite (h : P.Finite) : Represented P := by
  induction P, h using Set.Finite.induction_on with
  | empty =>
    refine ⟨⊥,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    exact fun i m => i.property.1 (le_bot_iff.mp (contains.mp m))
  | @insert i s _ _ ih =>
    rw [← Set.singleton_union]
    exact Represented.union ⟨_,singleton i⟩ ih

theorem complete_represents (h : CompleteInside (⊤ : B)) (P : Set (Point B)) :
    Represented P := by
  obtain ⟨x,a⟩ := h (Subtype.val '' P) (fun _ _ => le_top)
  refine ⟨x,Set.ext fun i => ⟨?_,fun m => a.1 (Set.mem_image_of_mem _ m)⟩⟩
  intro m
  by_contra n
  have l : x ≤ i.valᶜ := by
    apply a.2
    rintro _ ⟨j,t,rfl⟩
    exact (atom_test j.property i.val).resolve_left fun k =>
      n ((Subtype.ext ((i.property.le_iff_eq j.property.1).mp k) : j = i) ▸ t)
  exact i.property.1 (le_bot_iff.mp
    ((le_inf le_rfl ((contains.mp m).trans l)).trans inf_compl_eq_bot.le))

theorem complete_iff [IsAtomic B] :
    CompleteInside (⊤ : B) ↔ ∀ P : Set (Point B), Represented P := by
  refine ⟨complete_represents,fun m A _ => ?_⟩
  obtain ⟨x,t⟩ := m {i | ∃ z ∈ A, i ∈ points z}
  refine ⟨x,fun z a => inclusion.mp ?_,fun y b => inclusion.mp ?_⟩
  · rw [t]
    exact fun i h => ⟨z,a,h⟩
  rw [t]
  rintro i ⟨z,p,k⟩
  exact inclusion.mpr (b p) k

theorem first_infinite (h : (missing B).Nonempty) : ℵ₀ ≤ sInf (missing B) := by
  obtain ⟨P,n,q⟩ := csInf_mem h
  rw [← q]
  exact not_lt.mp fun l => n (represented_finite
    (Set.finite_coe_iff.mp (lt_aleph0_iff_finite.mp l)))

theorem infinite_threshold [IsAtomic B] :
    Joins B ↔ ∃ κ, ℵ₀ ≤ κ ∧ Threshold B κ := by
  refine ⟨fun h => ?_,fun ⟨_,_,k⟩ => gluing_threshold.mpr ⟨_,k⟩⟩
  by_cases s : (missing B).Nonempty
  · exact ⟨_,first_infinite s,(gluing.mp h).threshold s⟩
  obtain ⟨κ,t⟩ := exists_gt (max ℵ₀ #(Point B))
  exact ⟨κ,(le_max_left _ _).trans t.le,fun P =>
    iff_of_true (by_contra fun r => s ⟨_,P,r,rfl⟩)
      (.inl (((mk_set_le P).trans (le_max_right _ _)).trans_lt t))⟩

#print axioms represented_finite
#print axioms complete_represents
#print axioms complete_iff
#print axioms first_infinite
#print axioms infinite_threshold

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
