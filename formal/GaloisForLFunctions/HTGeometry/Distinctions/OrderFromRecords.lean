import GaloisForLFunctions.HTGeometry.Distinctions.OrderErasures

/-!
# When the order itself is determined by the records

No order is supplied. Closure under unions and intersections
makes every implication-closed subset a record. The freedom
to realize shattered directions eliminates repeated places.
The resulting partial order is uniquely determined.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

namespace OrderRecords

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

def Complete (C : Set (Set I)) :=
  ∀ H ⊆ C, ⋃₀ H ∈ C ∧ ⋂₀ H ∈ C

def impliesAt (C : Set (Set I)) (i j : I) := ∀ S ∈ C, j ∈ S → i ∈ S

theorem Complete.principal (h : Complete C) (j : I) :
    {i | impliesAt C i j} ∈ C := by
  let U := {S ∈ C | j ∈ S}
  have e : {i | impliesAt C i j} = ⋂₀ U := by
    ext i
    exact ⟨fun t => Set.mem_sInter.mpr fun _ m => t _ m.1 m.2,
      fun t _ b c => Set.mem_sInter.mp t _ ⟨b,c⟩⟩
  rw [e]; exact (h U (fun _ a => a.1)).2

theorem Complete.record (h : Complete C) :
    T ∈ C ↔ ∀ i j, impliesAt C i j → j ∈ T → i ∈ T := by
  refine ⟨fun t _ _ v => v T t,fun p => ?_⟩
  let U := {A | ∃ j ∈ T, A = {i | impliesAt C i j}}
  have e : T = ⋃₀ U := by
    ext i
    constructor
    · intro m
      exact ⟨_,⟨i,m,rfl⟩,fun _ _ a => a⟩
    rintro ⟨_,⟨j,a,rfl⟩,t⟩
    exact p i j t a
  have t : U ⊆ C := by rintro _ ⟨j,_,rfl⟩; exact h.principal j
  rw [e]; exact (h U t).1

theorem Complete.antisymm (h : Complete C) (p : Independent C) (i j : I)
    (a : impliesAt C i j) (b : impliesAt C j i) : i = j := by
  by_contra d
  have t := h ∅ (Set.empty_subset _)
  rw [Set.sUnion_empty,Set.sInter_empty] at t
  have m : i ∈ toggle (Set.univ : Set I) ∅ := fun e => (e.mp trivial).elim
  obtain ⟨V,u,v⟩ := Cubes.edge p t.1 t.2 m
  have x : i ∈ V ↔ j ∈ V := ⟨b _ u,a _ u⟩
  have y : i ∈ toggle {i} V ↔ j ∈ toggle {i} V := ⟨b _ v,a _ v⟩
  simp [mem_toggle,Ne.symm d,x] at y

abbrev recoveredOrder (h : Complete C) (p : Independent C) : PartialOrder I where
  le := impliesAt C
  le_refl _ _ _ a := a
  le_trans _ _ _ a b S s k := a S s (b S s k)
  le_antisymm := h.antisymm p

theorem recovers (h : Complete C) (p : Independent C) : C = @ideals I (recoveredOrder h p) := by
  ext S
  rw [h.record]
  exact ⟨fun k i j a b => k j i a b,fun k i j a b => k a b⟩

theorem ideal_rules (P : PartialOrder I) (i j : I) :
    P.le i j ↔ impliesAt (@ideals I P) i j := by
  letI := P
  exact ⟨fun h _ a t => a h t,fun h => h _ (isLowerSet_Iic j) le_rfl⟩

theorem realization :
    Complete C ∧ Independent C ↔ ∃! P : PartialOrder I, C = @ideals I P := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨_,recovers h p,fun P e => PartialOrder.ext fun i j => ?_⟩
    have t := ideal_rules P i j
    rw [← e] at t
    exact t
  rintro ⟨P,rfl,_⟩
  letI := P
  refine ⟨fun H l => ⟨?_,?_⟩,independent I⟩
  · rintro _ _ a ⟨S,s,t⟩
    exact ⟨S,s,l s a t⟩
  exact fun _ _ a t => Set.mem_sInter.mpr fun S s => l s a (Set.mem_sInter.mp t S s)

#print axioms Complete.principal
#print axioms Complete.record
#print axioms Complete.antisymm
#print axioms recovers
#print axioms ideal_rules
#print axioms realization

end OrderRecords

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
