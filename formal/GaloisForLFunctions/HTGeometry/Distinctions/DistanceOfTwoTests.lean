import GaloisForLFunctions.HTGeometry.Distinctions.WhereSingleReadingsOccur
import GaloisForLFunctions.HTGeometry.Distinctions.WhichFillingsReturn
import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryOfReadings

/-!
# Where two experiments differ

A point contributes to a directed distance exactly when
its entire first fibre does not fit in the second. The
vector criterion becomes comparability at each point.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

open Geometry Answers.Simultaneous

theorem in_excess :
    x ∈ excess (read f) (read g) ↔ ∃ y, f x = f y ∧ g x ≠ g y := by
  constructor
  · let C := {x | ∃ y, f x = f y ∧ g x ≠ g y}
    have t : excess (read f) (read g) ≤ C := by
      apply directed.mpr
      rintro A x ⟨y,k,l⟩
      by_cases e : g x = g y
      · exact .inl ⟨y,e,l⟩
      exact .inr ⟨y,k,e⟩
    exact fun k => t k
  rintro ⟨y,k,l⟩
  have h := directed.mp (le_refl (excess (read f) (read g))) {y}
    (show x ∈ (read f).may {y} from ⟨y,k,rfl⟩)
  rcases h with ⟨z,e,m⟩|m
  · exact (l (e.trans (congrArg g (Set.mem_singleton_iff.mp m)))).elim
  exact m

theorem agrees_at :
    x ∉ distance (read f) (read g) ↔ ∀ y, f x = f y ↔ g x = g y := by
  change (¬ (x ∈ excess (read f) (read g) ∨ x ∈ excess (read g) (read f))) ↔ _
  rw [in_excess,in_excess]
  constructor
  · intro k y
    exact ⟨fun e => by_contra fun n => k (.inl ⟨y,e,n⟩),
      fun e => by_contra fun n => k (.inr ⟨y,e,n⟩)⟩
  rintro t (⟨y,e,l⟩|⟨y,e,l⟩)
  · exact l ((t y).mp e)
  exact l ((t y).mpr e)

theorem no_growth :
    Nested (read f) (read g) ↔ ∀ x,
      (∀ y, f x = f y → g x = g y) ∨ (∀ y, g x = g y → f x = f y) := by
  rw [one_direction,Set.disjoint_left]
  constructor
  · intro k x
    by_cases h : ∀ y, f x = f y → g x = g y
    · exact .inl h
    right
    intro y t
    by_contra d
    apply h
    intro z m
    exact by_contra fun n => k (in_excess.mpr ⟨z,m,n⟩) (in_excess.mpr ⟨y,t,d⟩)
  intro h x a b
  obtain ⟨y,k,l⟩ := in_excess.mp a
  obtain ⟨z,t,n⟩ := in_excess.mp b
  exact (h x).elim (fun e => l (e _ k)) (fun e => n (e _ t))

theorem grid (X Y : Type*) :
    Permutes (read (@Prod.fst X Y)) (read (@Prod.snd X Y)) := by
  intro A
  apply Set.ext
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨_,_,⟨p,q⟩,_,h⟩
    exact ⟨(p,y),rfl,(p,q),rfl,h⟩
  rintro ⟨_,_,⟨p,q⟩,_,h⟩
  exact ⟨(x,q),rfl,(p,q),rfl,h⟩

theorem square :
    ¬ ∃ w, Answers.answers w =
      vector {read (@Prod.fst Bool Bool),read (@Prod.snd Bool Bool)} := by
  rintro ⟨w,t⟩
  rcases no_growth.mp (nested t) (true,true) with h|h
  · have b : true = false := h (true,false) rfl
    cases b
  have b : true = false := h (false,true) rfl
  cases b

#print axioms in_excess
#print axioms agrees_at
#print axioms no_growth
#print axioms grid
#print axioms square

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
