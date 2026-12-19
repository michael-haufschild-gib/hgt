import GaloisForLFunctions.HTGeometry.Distinctions.BranchCodes
import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteSides
import GaloisForLFunctions.HTGeometry.Distinctions.EvidenceExchange

/-!
# The sharp size boundary for unique blocks

Every infinite source admits exceptions. The exceptional vertices can
all have the same prescribed number of answers, any number from three
up to the size of the source. The corresponding tables still have
unique reconstruction from every free row.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

open Hierarchy Cardinal
universe u
variable {X I : Type u} {D : Set (Setoid X)}

theorem binary_pair (X : Type u) [Infinite X] : Nonempty (X ≃ Bool × X) := by
  have k : #(X ⊕ X) = #X := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)]
  obtain ⟨e⟩ := Cardinal.eq.mp k
  exact ⟨e.symm.trans (Equiv.boolProdEquivSum X).symm⟩

theorem split_product [Infinite X] [Nonempty I] (b : #I ≤ #X) : Nonempty (X ≃ I × X) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,mul_comm,
    Cardinal.mul_eq_left (Cardinal.aleph0_le_mk X) b (Cardinal.mk_ne_zero _)]

theorem regular {J : Type*} [Nontrivial J] [Nonempty X]
    (a : X ≃ Bool × X) (e : X ≃ J × X) :
    ∃ D : Set (Setoid X), Exact D ∧ (branching D).Nonempty ∧
      ∀ s ∈ branching D, Nonempty (Quotient s ≃ Option J) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h := prescribes a e
  refine ⟨_,h.splits.exact,?_⟩
  rw [h.splits.forest.recover]
  exact ⟨⟨_,vertex_mem _ 0 x⟩,fun _ i => h.size i⟩

theorem source_infinite (h : Exact D) (i : (branching D).Nonempty) : Infinite X := by
  obtain ⟨s,k⟩ := i
  have m : Nonempty X := by_contra fun n => k.2 (fun x => (n ⟨x⟩).elim)
  obtain ⟨x⟩ := m
  have j := h.forest.infinite_block (show Used (branching D) (cell s x) from ⟨s,k,x,rfl⟩)
  exact Set.infinite_univ_iff.mp (j.mono (Set.subset_univ _))

theorem regular_iff [Nontrivial I] :
    (∃ D : Set (Setoid X), Exact D ∧ (branching D).Nonempty ∧
      ∀ s ∈ branching D, Nonempty (Quotient s ≃ Option I)) ↔
        Infinite X ∧ #I ≤ #X := by
  constructor
  · rintro ⟨D,h,i,l⟩
    refine ⟨source_infinite h i,?_⟩
    obtain ⟨s,k⟩ := i
    obtain ⟨e⟩ := l s k
    have t : #I ≤ #(Option I) := Cardinal.mk_le_of_injective (f := some) fun _ _ j => Option.some.inj j
    rw [← Cardinal.mk_congr e] at t
    exact t.trans (Cardinal.mk_le_of_surjective Quotient.mk_surjective)
  rintro ⟨m,b⟩
  obtain ⟨a⟩ := binary_pair X
  obtain ⟨e⟩ := split_product b
  exact regular a e

theorem branching_iff : (∃ D : Set (Setoid X), Exact D ∧ (branching D).Nonempty) ↔ Infinite X := by
  refine ⟨by rintro ⟨D,h,i⟩; exact source_infinite h i,fun m => ?_⟩
  obtain ⟨a⟩ := binary_pair X
  obtain ⟨D,h,i,_⟩ := regular a a
  exact ⟨D,h,i⟩

theorem infinite_third [Infinite X] : Third X := by
  intro x y
  by_contra w
  have k : (Set.univ : Set X) ⊆ {x,y} := fun z _ =>
    (show z = x ∨ z = y from or_iff_not_imp_left.mpr fun n =>
      by_contra fun m => w ⟨z,n,m⟩)
  exact Set.infinite_univ (((Set.finite_singleton _).insert _).subset k)

theorem different_iff [Nonempty X] :
    (∃ D : Set (Setoid X), Exact D ∧ D ≠ binary X) ↔ Infinite X := by
  rw [← branching_iff]
  constructor
  · rintro ⟨D,h,k⟩
    exact ⟨D,h,by_contra fun n => k (h.1.exact fun s i => by_contra fun j => n ⟨s,i,j⟩)⟩
  rintro ⟨D,h,s,i,j⟩
  exact ⟨D,h,fun w => j (show s ∈ binary X by rw [← w]; exact i)⟩

theorem infinite_counterexample [Infinite X] :
    ∃ C : Set (Set (Slot X)), Positive C ∧ Determined C ∧ ¬Exchangeable C ∧ ¬Negative C := by
  obtain ⟨D,h,k⟩ := (different_iff (X := X)).mpr inferInstance
  let e := Equiv.refl (Slot X)
  have p := h.1.positive e infinite_third
  have v : ¬Negative (rows e D) :=
    fun w => k (h.1.exact ((h.1.negative e infinite_third).mp w))
  exact ⟨_,p,(chart_simple e (h.1.chart e)).mpr h.2,fun r => v (p.exchangeable.mp r),v⟩

#print axioms regular
#print axioms source_infinite
#print axioms regular_iff
#print axioms branching_iff
#print axioms different_iff
#print axioms infinite_counterexample

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
