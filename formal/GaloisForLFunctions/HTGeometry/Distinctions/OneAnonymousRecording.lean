import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringEveryReading

/-!
# When an arbitrary recording comes from item readings

The raw input is a single map on families of samples.
Keep every item reading whose sample values can be
recovered as an unordered set from this map. Their joint
recording is the most informative one of the specified
form below the raw input.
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


variable {r : Set (Sample X Z) → W} {G : J → X → Z}

def Factors (r : X → Y) (s : X → W) := ∀ a b, r a = r b → s a = s b

def decoded (r : Set (Sample X Z) → W) :=
  {f : X → Z | Factors r (fun S => report f '' S)}

def decodedRecord (r : Set (Sample X Z) → W) :=
  logbook (Subtype.val : decoded r → X → Z)

theorem decode_iff :
    Factors r (logbook F) ↔ Set.range F ⊆ decoded r := by
  constructor
  · rintro p _ ⟨i,rfl⟩ A B e
    exact congrFun (p A B e) i
  intro p A B e
  exact funext fun i => p (Set.mem_range_self i) A B e

theorem decoded_logbook (F : I → X → Z) : decoded (logbook F) = Set.range F := by
  apply Set.ext
  intro f
  exact (test_record (F := readings F) (p := report f)).symm.trans known

theorem decoded_record (r : Set (Sample X Z) → W) : decoded (decodedRecord r) = decoded r := by
  rw [decodedRecord,decoded_logbook]
  exact Set.ext fun f => ⟨fun ⟨i,e⟩ => e ▸ i.property,fun h => ⟨⟨f,h⟩,rfl⟩⟩

theorem decoded_below (r : Set (Sample X Z) → W) : Factors r (decodedRecord r) := by
  apply decode_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact i.property

theorem best_fit : Factors (decodedRecord r) (logbook F) ↔ Factors r (logbook F) := by
  rw [decode_iff,decoded_record,decode_iff]

theorem recognizes_record :
    Factors (decodedRecord r) r ↔
    ∃ H : Set (X → Z), Factors r (logbook (Subtype.val : H → X → Z)) ∧
      Factors (logbook (Subtype.val : H → X → Z)) r := by
  refine ⟨fun h => ⟨decoded r,decoded_below _,h⟩,?_⟩
  rintro ⟨_,p,t⟩ A B e
  exact t _ _ (best_fit.mpr p A B e)

theorem reads_more :
    Factors (logbook F) (logbook G) ↔ Set.range G ⊆ Set.range F := by
  rw [decode_iff,decoded_logbook]

theorem record_iff_closure :
    Factors (logbook F) (logbook G) ↔ closure F ≤ closure G :=
  reads_more.trans closure_order.symm

#print axioms decode_iff
#print axioms decoded_logbook
#print axioms decoded_record
#print axioms decoded_below
#print axioms best_fit
#print axioms recognizes_record
#print axioms reads_more
#print axioms record_iff_closure

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
