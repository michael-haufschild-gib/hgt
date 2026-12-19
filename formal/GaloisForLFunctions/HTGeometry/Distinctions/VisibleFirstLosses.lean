import GaloisForLFunctions.HTGeometry.Distinctions.Coexistence
import GaloisForLFunctions.HTGeometry.Distinctions.RegionalReadings

/-!
# Two sources of the same elementary step

The first losses which the reading can distinguish are
exactly the minimal changes it can see. The identification
does not require a cardinal bound on input or output.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

variable {a b : Move f}

def erase (a : Move f) := forget a.val

theorem erase_atom (a : Move f) : IsAtom (erase a) := by
  obtain ⟨x,y,n,t⟩ := a.exists_endpoints
  rw [erase,t]
  exact pair_is_first (mt (congrArg f) n)

theorem erase_visible (a : Move f) : ¬erase a ≤ read f := by
  obtain ⟨x,y,n,t⟩ := a.exists_endpoints
  rw [erase,t,blur_pair]
  exact n

theorem erase_injective : Function.Injective (erase (f := f)) := by
  intro a b e
  exact Subtype.ext (le_antisymm ((forget_order (erase_atom a).1).mp e.le)
    ((forget_order (erase_atom b).1).mp e.ge))

theorem visible_steps : (∃ a : Move f, erase a = u) ↔ IsAtom u ∧ ¬ u ≤ read f := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨erase_atom _,erase_visible _⟩
  rintro ⟨h,m⟩
  obtain ⟨x,y,_,rfl⟩ := first_is_pair h
  exact ⟨Move.make (mt blur_pair.mpr m),rfl⟩

def visible (f : X → Y) : Move f ≃ {u : Loss (Set X) // IsAtom u ∧ ¬u ≤ read f} :=
  Equiv.ofBijective (fun a => ⟨erase a,erase_atom a,erase_visible a⟩)
    ⟨fun _ _ k => erase_injective (congrArg Subtype.val k),
      fun u => by
        obtain ⟨a,k⟩ := visible_steps.mpr u.property
        exact ⟨a,Subtype.ext k⟩⟩

theorem erase_support (a : Move f) : (erase a).support = a.val := by
  obtain ⟨x,y,n,t⟩ := a.exists_endpoints
  rw [erase,t,← blur_read]
  ext z
  rw [fiber_support]
  have p : x ≠ y := mt (congrArg f) n
  constructor
  · rintro ⟨w,q,m⟩
    exact ((blur_eq.mp q).resolve_left m.symm).1
  intro h
  rcases eq_or_ne z x with rfl|k
  · exact ⟨y,blur_eq.mpr (.inr ⟨h,.inr rfl⟩),p.symm⟩
  exact ⟨x,blur_eq.mpr (.inr ⟨h,.inl rfl⟩),k.symm⟩

theorem erase_apart : (erase a).Apart (erase b) ↔ Disjoint a.val b.val :=
  disjoint_regions (erase_atom a).1 (erase_atom b).1

#print axioms erase_atom
#print axioms erase_visible
#print axioms erase_injective
#print axioms visible_steps
#print axioms visible
#print axioms erase_support
#print axioms erase_apart

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
