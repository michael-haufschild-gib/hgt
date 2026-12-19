import GaloisForLFunctions.HTGeometry.Distinctions.AllSparseMaps

/-!
# The exact finite boundary for reversibility on the least family

On any infinite atomic logic admitting all gluings, identify
two alternatives and shift the others along a bijection. The
inverse-image map preserves every single membership test.
It is injective and misses an item.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Bases

open Loss Elementary Incidence Incidence.Changes
open Incidence.Unions
open Incidence.Unions.Atoms (inclusion points)

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C]
  {x y : B} {i j : Item B} {p q r : Point B} {σ τ : Item B → Item B}
  {α : Item B → Item C} {f : Point C → Point B} {g : Point B → Point B}

open Cardinal

universe u
variable {X : Type u} {κ : Cardinal.{u}}

def foldOne (e : Option X ≃ X) (a : X) (x : X) := (e.symm x).getD a

theorem folds (e : Option X ≃ X) (a : X) :
    Function.Surjective (foldOne e a) ∧ ¬Function.Injective (foldOne e a) := by
  constructor
  · intro x
    exact ⟨e (some x),by rw [foldOne,e.symm_apply_apply,Option.getD_some]⟩
  intro i
  have m : foldOne e a (e none) = foldOne e a (e (some a)) := by
    rw [foldOne,foldOne,e.symm_apply_apply,e.symm_apply_apply,Option.getD_none,Option.getD_some]
  cases e.injective (i m)

theorem small_preimage (e : Option X ≃ X) (a : X) (b : ℵ₀ ≤ κ)
    {P : Set X} (k : #P < κ) : #(foldOne e a ⁻¹' P) < κ := by
  let f := fun x => e (some x)
  have l : foldOne e a ⁻¹' P ⊆ f '' P ∪ {e none} := by
    intro x
    obtain ⟨(_|z),rfl⟩ := e.surjective x
    · exact fun _ => .inr rfl
    intro t
    rw [Set.mem_preimage,foldOne,e.symm_apply_apply,Option.getD_some] at t
    exact .inl ⟨z,t,rfl⟩
  apply (mk_le_mk_of_subset l).trans_lt
  apply (mk_union_le _ _).trans_lt
  rw [mk_singleton]
  exact add_lt_of_lt b (mk_image_le.trans_lt k) (one_lt_aleph0.trans_le b)

theorem noninvertible [IsAtomic B] [Infinite (Point B)] (h : Ample B) (t : Joins B) :
    ∃ σ : Item B → Item B, Admissible (basic B) σ ∧ Function.Injective σ ∧
      ¬ Function.Surjective σ := by
  obtain ⟨κ,b,z⟩ := Atoms.infinite_threshold.mp t
  obtain ⟨e⟩ : Nonempty (Option (Point B) ≃ Point B) :=
    Cardinal.eq.mp (mk_option.trans (add_one_eq (aleph0_le_mk _)))
  obtain ⟨a⟩ := Infinite.nonempty (Point B)
  have n : Names (foldOne e a) := by
    intro x
    apply (z _).mpr
    rcases (z _).mp (Atoms.represented x) with m|m
    · exact .inl (small_preimage e a b m)
    right
    rw [← Set.preimage_compl]
    exact small_preimage e a b m
  obtain ⟨σ,k,_⟩ := (represents h _).mpr ⟨(folds e a).1,n⟩
  have l : Admissible (basic B) σ := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,(k.preimage p).symm⟩
  exact ⟨_,l,(OrderEmbedding.ofMapLEIff σ k.reflects).injective,
    fun g => (folds _ _).2 (k.one_to_one h g)⟩

theorem finite_boundary [IsAtomic B] (h : Ample B) (t : Joins B) :
    (∀ σ : Item B → Item B, Admissible (basic B) σ → Function.Surjective σ) ↔ Finite B := by
  constructor
  · intro k
    rcases finite_or_infinite (Point B) with g|g
    · exact Finite.of_injective _ (Atoms.injective (B := B))
    obtain ⟨σ,m,_,n⟩ := noninvertible h t
    exact (n (k _ m)).elim
  intro _ σ m
  obtain ⟨_,k,_⟩ := (sparse_maps h).mp m
  exact Finite.injective_iff_surjective.mp (OrderEmbedding.ofMapLEIff σ k.reflects).injective

#print axioms folds
#print axioms small_preimage
#print axioms noninvertible
#print axioms finite_boundary

end Statements.Readings.Bases

end GaloisForLFunctions.HTGeometry.Distinctions
