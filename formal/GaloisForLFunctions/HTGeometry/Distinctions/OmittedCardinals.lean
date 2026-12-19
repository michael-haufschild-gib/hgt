import GaloisForLFunctions.HTGeometry.Distinctions.ThresholdNormalForm

/-!
# All possible sizes of missing sets

If there is any missing set, the omitted sizes are exactly
the closed interval from the threshold to the number of atoms.
This also removes the ambiguity in the threshold.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions.Atoms

open Loss Elementary

universe u
variable {B : Type u} [BooleanAlgebra B] {x y : B} {P Q : Set (Point B)}

open Cardinal
variable {κ μ : Cardinal.{u}}

theorem split_size {X : Type u} (b : ℵ₀ ≤ μ) (h : μ ≤ #X) :
    ∃ P : Set X, #P = μ ∧ μ ≤ #(Pᶜ : Set X) := by
  obtain ⟨A,t⟩ := le_mk_iff_exists_set.mp h
  have p : #(A ⊕ A) ≤ #X := by
    rw [mk_sum,lift_id,t,add_eq_self b]
    exact h
  obtain ⟨e⟩ := (le_def _ _).mp p
  let f : A → X := fun a => e (.inl a)
  have a : Function.Injective f := fun _ _ k => Sum.inl.inj (e.injective k)
  refine ⟨Set.range f,(mk_range_eq _ a).trans t,?_⟩
  let g : A → X := fun z => e (.inr z)
  have k : Function.Injective g := fun _ _ l => Sum.inr.inj (e.injective l)
  have m : Set.range g ⊆ (Set.range f)ᶜ := by
    rintro _ ⟨z,rfl⟩ ⟨r,l⟩
    exact Sum.inl_ne_inr (e.injective l)
  exact ((mk_range_eq _ k).trans t).ge.trans (mk_le_mk_of_subset m)

theorem missing_sizes (b : ℵ₀ ≤ κ) (h : Threshold B κ) :
    μ ∈ missing B ↔ κ ≤ μ ∧ μ ≤ #(Point B) := by
  constructor
  · rintro ⟨P,n,rfl⟩
    exact ⟨not_lt.mp fun r => n ((h _).mpr (.inl r)),mk_set_le _⟩
  rintro ⟨k,m⟩
  obtain ⟨P,p,q⟩ := split_size (b.trans k) m
  refine ⟨P,?_,p⟩
  rw [h,p]
  exact not_or.mpr ⟨k.not_gt,(k.trans q).not_gt⟩

theorem size_complete [IsAtomic B] (b : ℵ₀ ≤ κ) (h : Threshold B κ) :
    CompleteInside (⊤ : B) ↔ #(Point B) < κ := by
  rw [complete_iff]
  refine ⟨fun a => lt_of_not_ge fun n => ?_,fun g P =>
    (h _).mpr (.inl ((mk_set_le P).trans_lt g))⟩
  obtain ⟨P,t,_⟩ := (missing_sizes b h).mpr ⟨le_rfl,n⟩
  exact t (a P)

theorem unique_size [IsAtomic B] (n : ¬ CompleteInside (⊤ : B))
    (b : ℵ₀ ≤ κ) (h : Threshold B κ) (c : ℵ₀ ≤ μ) (j : Threshold B μ) : κ = μ := by
  have p := (missing_sizes b h).mpr ⟨le_rfl,not_lt.mp (mt (size_complete b h).mpr n)⟩
  have q := (missing_sizes c j).mpr ⟨le_rfl,not_lt.mp (mt (size_complete c j).mpr n)⟩
  exact le_antisymm ((missing_sizes b h).mp q).1 ((missing_sizes c j).mp p).1

#print axioms split_size
#print axioms missing_sizes
#print axioms size_complete
#print axioms unique_size

end Statements.Readings.Incidence.Unions.Atoms

end GaloisForLFunctions.HTGeometry.Distinctions
