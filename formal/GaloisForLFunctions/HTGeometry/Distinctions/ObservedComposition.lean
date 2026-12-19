import GaloisForLFunctions.HTGeometry.Distinctions.OnlyTheRecording

/-!
# Composition from two-stage observations

Two successive observations specify a class of possible
outcomes. Relational composition always belongs to it,
even for a raw recording without any presentation.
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


def thenApply (D E : X → Set X) (x : X) := {z | ∃ y ∈ E x, z ∈ D y}

def SameAction (r : Set (Sample X Z) → W) (D E : X → Set X) :=
  ∀ B, r (action Z D B) = r (action Z E B)

def UniqueLaw (r : Set (Sample X Z) → W) :=
  ∀ D E, Allows r D → Allows r E → ∃! K, After r D E K

theorem spread_comp (Z : Type*) (D E : X → Set X) (A) :
    spread Z (thenApply D E) A = spread Z D (spread Z E A) := by
  apply Set.ext
  rintro (x|z)
  · exact ⟨fun ⟨u,a,y,p,q⟩ => ⟨y,⟨u,a,p⟩,q⟩,fun ⟨y,⟨u,a,p⟩,q⟩ => ⟨u,a,y,p,q⟩⟩
  exact Iff.rfl

theorem apply_twice (Z : Type*) (D E : X → Set X) (B) :
    action Z (thenApply D E) B = action Z D (action Z E B) := by
  rw [action,action,action,Set.image_image]
  exact congrArg (fun u => u '' B) (funext (spread_comp Z D E))

theorem after : After r D E K ↔ SameAction r K (thenApply D E) :=
  forall_congr' fun B => by rw [apply_twice]

theorem twice (r : Set (Sample X Z) → W) (D E) : After r D E (thenApply D E) :=
  after.mpr fun _ => rfl

theorem compose_point (p q : X → X) : thenApply (point p) (point q) = point (p ∘ q) := by
  funext x
  apply Set.ext
  intro y
  refine ⟨?_,fun e => ⟨_,rfl,e⟩⟩
  rintro ⟨z,l,t⟩
  cases (show z = q x from l)
  exact t

theorem after_point (r : Set (Sample X Z) → W) (p q) :
    After r (point p) (point q) (point (p ∘ q)) :=
  compose_point p q ▸ twice r (point p) (point q)

theorem unit_action (Z : Type*) (B : Set (Sample X Z)) :
    action Z (point id) B = B := by
  have e : spread Z (point (@id X)) = id := by
    funext A
    apply Set.ext
    rintro (x|z)
    · refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
      rintro ⟨y,h,t⟩
      cases (show x = y from t)
      exact h
    exact Iff.rfl
  rw [action,e,Set.image_id]

theorem allows_unit (r : Set (Sample X Z) → W) : Allows r (point id) :=
  fun _ _ k => by rw [unit_action,unit_action]; exact k

theorem unique_law :
    UniqueLaw r ↔ ∀ D E, Allows r D → SameAction r E D → E = D := by
  constructor
  · intro h D E d e
    have k := h (point id) D (allows_unit r) d
    exact k.unique (fun B => by rw [unit_action]; exact e B)
      (fun B => by rw [unit_action])
  intro k D E a b
  have t := twice r D E
  exact ⟨_,t,fun M e => k _ M (t.allows a b) (after.mp e)⟩

#print axioms spread_comp
#print axioms apply_twice
#print axioms after
#print axioms twice
#print axioms compose_point
#print axioms after_point
#print axioms unit_action
#print axioms allows_unit
#print axioms unique_law

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
