import GaloisForLFunctions.HTGeometry.Distinctions.UnaryLanguages

/-!
# Every restriction is the loss of a single unary observation

Two observations yield the same language exactly when they
carry the same information. The canonical observation at a
point is the strongest retained consequence of that point.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

def read (f : X → Y) : Loss (Set X) := byRelation (Setoid.ker f)

theorem kernel (f : X → Y) : same (read f) = Setoid.ker f := same_relation _

theorem equality : same (read f) x y ↔ f x = f y := by rw [kernel,Setoid.ker_def]

theorem read_may : x ∈ (read f).may A ↔ ∃ y, f x = f y ∧ y ∈ A := Iff.rfl

theorem read_must : x ∈ (read f).must A ↔ ∀ y, f x = f y → y ∈ A := by
  simp only [necessary,equality]

theorem read_keeps :
    (read f).Keeps A ↔ ∀ x y, f x = f y → (x ∈ A ↔ y ∈ A) := by
  rw [expressed,kernel,Setoid.le_def]
  exact ⟨fun h _ _ t => (asks _ _ _).mp (h t),fun h {_ _} t => (asks _ _ _).mpr (h _ _ t)⟩

theorem preimage : (read f).Keeps A ↔ ∃ D : Set Y, A = f ⁻¹' D := by
  rw [read_keeps]
  constructor
  · intro h
    exact ⟨f '' A,Set.ext fun x => ⟨fun t => ⟨x,t,rfl⟩,fun ⟨y,t,l⟩ => (h y x l).mp t⟩⟩
  rintro ⟨D,rfl⟩ x y t
  change f x ∈ D ↔ f y ∈ D
  rw [t]

theorem read_order : read f ≤ read g ↔ ∀ x y, f x = f y → g x = g y := by
  rw [← same_order,kernel,kernel,Setoid.le_def]
  exact ⟨fun h _ _ t => h t,fun h {_ _} => h _ _⟩

theorem information : read f = read g ↔ SameInformation f g := by
  rw [le_antisymm_iff,read_order,read_order]
  exact ⟨fun k x y => ⟨k.1 x y,k.2 x y⟩,fun k =>
    ⟨fun x y => (k x y).mp,fun x y => (k x y).mpr⟩⟩

def observation (u : Loss (Set X)) (x : X) := u.may {x}

theorem observe_same : observation u x = observation u y ↔ same u x y := by
  constructor
  · intro t
    rw [same_point]
    change x ∈ observation u y
    rw [← t]
    exact u.above _ (Set.mem_singleton x)
  intro k
  ext z
  simp only [observation,← same_point]
  exact ⟨fun l => (same u).trans l k,fun l => (same u).trans l ((same u).symm k)⟩

theorem read_all (u : Loss (Set X)) : read (observation u) = u := by
  have t : Setoid.ker (observation u) = same u := Setoid.ext fun _ _ => observe_same
  rw [read,t,restore]

theorem sufficient : u ≤ read f ↔ ∀ x y, same u x y → f x = f y := by
  rw [← same_order,kernel,Setoid.le_def]
  exact ⟨fun h _ _ t => h t,fun h {_ _} => h _ _⟩

theorem from_statement : u ≤ read (question A) ↔ u.Keeps A := by
  rw [← same_order,kernel,expressed]

theorem coatom (f : X → Y) : IsCoatom (same (read f)) ↔ First f := by
  rw [kernel,coatom_ker]

#print axioms kernel
#print axioms read_may
#print axioms read_must
#print axioms read_keeps
#print axioms preimage
#print axioms read_order
#print axioms information
#print axioms observe_same
#print axioms read_all
#print axioms sufficient
#print axioms from_statement
#print axioms coatom

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
