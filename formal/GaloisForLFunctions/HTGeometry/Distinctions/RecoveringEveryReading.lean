import GaloisForLFunctions.HTGeometry.Distinctions.TheSingleReading

/-!
# Recognition and uniqueness of the original family

The visible item readings can be extracted from an
arbitrary rule on families of samples. Returning their
common closure gives the least representable enlargement.
Every actual family is recovered without extra readings.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


def visible (L : Set (Sample X Z) → Set (Sample X Z)) :=
  {f : X → Z | Respects L (report f)}

def present (L : Set (Sample X Z) → Set (Sample X Z)) : visible L → X → Z :=
  Subtype.val

def envelope (L : Set (Sample X Z) → Set (Sample X Z)) := closure (present L)

variable {K : Set (Sample X Z) → Set (Sample X Z)} {G : J → X → Z}

theorem recover (F : I → X → Z) : visible (closure F) = Set.range F :=
  Set.ext fun _ => known

theorem comparison : L ≤ closure F ↔ Set.range F ⊆ visible L := by
  refine ⟨fun t => ?_,fun p S A h i => p (Set.mem_range_self i) S A h⟩
  rintro _ ⟨i,rfl⟩
  exact fun S A h => t S h i

theorem closure_order :
    closure F ≤ closure G ↔ Set.range G ⊆ Set.range F := by
  rw [comparison,recover]

theorem same_closure :
    closure F = closure G ↔ Set.range F = Set.range G := by
  refine ⟨fun e => (recover F).symm.trans ((congrArg visible e).trans (recover G)),
    fun e => le_antisymm (closure_order.mpr e.ge) (closure_order.mpr e.le)⟩

theorem returned (L : Set (Sample X Z) → Set (Sample X Z)) :
    visible (envelope L) = visible L := by
  rw [envelope,recover]
  exact Set.ext fun f => ⟨fun ⟨i,e⟩ => e ▸ i.property,fun h => ⟨⟨f,h⟩,rfl⟩⟩

theorem least : envelope L ≤ closure F ↔ L ≤ closure F := by
  rw [comparison,returned,comparison]

theorem grows (L : Set (Sample X Z) → Set (Sample X Z)) : L ≤ envelope L :=
  least.mp le_rfl

theorem recognize : envelope L = L ↔ ∃ H : Set (X → Z), closure (Subtype.val : H → X → Z) = L := by
  refine ⟨fun h => ⟨visible L,h⟩,?_⟩
  rintro ⟨H,rfl⟩
  exact le_antisymm (least.mpr le_rfl) (grows _)

theorem fixed (F : I → X → Z) : envelope (closure F) = closure F :=
  le_antisymm (least.mpr le_rfl) (grows _)

theorem visible_order (h : L ≤ K) : visible K ⊆ visible L :=
  fun _ t S A m => t S A (h S m)

theorem envelope_order (h : L ≤ K) : envelope L ≤ envelope K :=
  least.mpr (h.trans (grows _))

#print axioms recover
#print axioms comparison
#print axioms closure_order
#print axioms same_closure
#print axioms returned
#print axioms least
#print axioms grows
#print axioms recognize
#print axioms fixed
#print axioms visible_order
#print axioms envelope_order

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
