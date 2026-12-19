import GaloisForLFunctions.HTGeometry.Distinctions.WhenDeterminismFollows

/-!
# Possible changes of one anonymous recording

Start with a single map on collections. A proposal
gives each item a set of possible outputs. It qualifies
if it cannot distinguish equally recorded collections.
No item map need be postulated.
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

variable {r : Set (Sample X Z) → W} {D E K : X → Set X} {p q v : X → X}

def Adequate (r : Set (Sample X Z) → W) := Factors (decodedRecord r) r

def family (r : Set (Sample X Z) → W) : decoded r → X → Z := Subtype.val

def action (Z : Type*) (D : X → Set Y) (B : Set (Sample X Z)) :=
  spread Z D '' B

def Allows (r : Set (Sample X Z) → W) (D : X → Set X) :=
  ∀ B C, r B = r C → r (action Z D B) = r (action Z D C)

def After (r : Set (Sample X Z) → W) (D E K : X → Set X) :=
  ∀ B, r (action Z K B) = r (action Z D (action Z E B))

def Compatible (r : Set (Sample X Z) → W) (D E : X → Set X) :=
  ∃ K, After r D E K ∧ After r E D K

def UniqueOutputs (r : Set (Sample X Z) → W) :=
  ∀ D, Allows r D → ∃ p, D = point p

theorem Adequate.same (h : Adequate r) {B C : Set (Sample X Z)} :
    r B = r C ↔ logbook (family r) B = logbook (family r) C :=
  ⟨decoded_below _ _ _,h _ _⟩

theorem actual_log (F : I → X → Z) : Adequate (logbook F) :=
  best_fit.mpr (fun _ _ h => h)

theorem Adequate.allows (h : Adequate r) :
    Allows r D ↔ Permits (closure (family r)) (closure (family r)) D := by
  refine Iff.trans ?_ by_record.symm
  exact ⟨fun k _ _ e => h.same.mp (k _ _ (h.same.mpr e)),
    fun k _ _ e => h.same.mpr (k _ _ (h.same.mp e))⟩

theorem Adequate.unique_outputs (h : Adequate r) :
    UniqueOutputs r ↔ IsEmpty X ∨ Nonempty (decoded r) ∧ Faithful (family r) := by
  rw [← deterministic]
  exact forall_congr' fun _ => imp_congr h.allows Iff.rfl

theorem Adequate.allows_point (h : Adequate r) :
    Allows r (point p) ↔ Sends (family r) (family r) p :=
  h.allows.trans permits_point

theorem Adequate.forces [Nonempty (decoded r)] (h : Adequate r) (t : Faithful (family r)) :
    Allows r D ↔ ∃! p, D = point p ∧ Sends (family r) (family r) p := by
  refine ⟨fun l => (h.allows.mp l).determined t,?_⟩
  rintro ⟨p,⟨rfl,m⟩,_⟩
  exact h.allows_point.mpr m

theorem After.allows (t : After r D E K) (a : Allows r D) (b : Allows r E) : Allows r K :=
  fun _ _ e => (t _).trans ((a _ _ (b _ _ e)).trans (t _).symm)

#print axioms Adequate.same
#print axioms actual_log
#print axioms Adequate.allows
#print axioms Adequate.unique_outputs
#print axioms Adequate.allows_point
#print axioms Adequate.forces
#print axioms After.allows

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
