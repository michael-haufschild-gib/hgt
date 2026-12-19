import GaloisForLFunctions.HTGeometry.Distinctions.EveryUnionOfFibres

/-!
# Infinite images force all finite patterns

For a closed symmetric table with a missing row, every
substitution identifying two questions has finite image.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem Symmetric.inside (h : Symmetric a) (m : U.Finite) (l : V.Infinite) :
    ∃ t, Valid a t ∧ Function.Injective t ∧ t '' U ⊆ V := by
  induction U,m using Set.Finite.induction_on with
  | empty => exact ⟨id,(unit a).valid,fun _ _ t => t,by rw [Set.image_empty]; exact Set.empty_subset _⟩
  | @insert i U n k ih =>
    obtain ⟨t,b,c,r⟩ := ih
    obtain ⟨j,y,v⟩ := l.exists_notMem_finite (k.image t)
    refine ⟨_,(h (t i) j).comp b,(swap _ _).injective.comp c,?_⟩
    rintro z ⟨x,o,rfl⟩
    rw [Function.comp_apply]
    rcases o with rfl|a
    · rw [swap_apply_left]; exact y
    have w : t x ∈ t '' U := Set.mem_image_of_mem _ a
    have u : t x ≠ t i := fun p => n (c p ▸ a)
    rw [swap_apply_of_ne_of_ne u (fun p : t x = j => v (p ▸ w))]
    exact r w

theorem finite_rank [Nontrivial Q] (d : Reduced a) (h : Symmetric a) (c : ClosedPatterns a)
    (p : ¬ Function.Surjective (row a)) (l : Valid a s) (n : ¬ Function.Injective s) :
    (Set.range s).Finite := by
  by_contra t
  apply p
  intro V
  apply c
  intro U m
  obtain ⟨w,b,k,y⟩ := h.inside m (show (Set.range s).Infinite from t)
  obtain ⟨R,r,v⟩ := h.shatters d c l n (m.image w) y (w '' V)
  refine ⟨_,b _ r,fun i z => ?_⟩
  rw [Set.mem_preimage,v _ (Set.mem_image_of_mem _ z)]
  exact ⟨fun ⟨x,a,e⟩ => k e ▸ a,Set.mem_image_of_mem _⟩

#print axioms Symmetric.inside
#print axioms finite_rank

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
