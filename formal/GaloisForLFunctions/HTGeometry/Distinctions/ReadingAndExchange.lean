import GaloisForLFunctions.HTGeometry.Distinctions.VisibleFirstLosses

/-!
# The exchange dictated by the two bounds

On a singleton the forced reversal is precisely the
visible transposition. It therefore acts by pullback
on every question, including infinite ones.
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

theorem turn_on_point (a : Move f) (x : X) :
    (erase a).turn {x} = {a.turn x} := by
  by_cases h : x ∈ a.val
  · have n : ({x} : Set X) ≠ {a.turn x} := by
      intro e
      have g : x ∈ ({a.turn x} : Set X) := by rw [← e]; exact Set.mem_singleton _
      exact a.realizes.1 x h (congrArg f (Set.mem_singleton_iff.mp g).symm)
    rw [erase,Move.site h,← Set.singleton_union]
    exact exchange_acts (Set.isAtom_singleton _) (Set.isAtom_singleton _) n
  rw [a.realizes.2 x h,stationary,kept_outside,erase_support]
  exact h

theorem turn_on_set (a : Move f) (A : Set X) :
    (erase a).turn A = a.turn ⁻¹' A := by
  have m := binary.mpr (elementary_binary (erase_atom a))
  ext x
  rw [Set.mem_preimage,← Set.singleton_subset_iff,← Set.singleton_subset_iff,
    ← turn_on_point]
  exact ⟨fun k => (m k).trans ((erase a).reversal _).le,
    fun k => ((erase a).reversal _).ge.trans (m k)⟩

theorem point_commutation :
    Function.Commute (erase a).turn (erase b).turn ↔ Function.Commute a.turn b.turn := by
  constructor
  · intro k x
    have l := k {x}
    rw [turn_on_point,turn_on_point,turn_on_point,turn_on_point] at l
    exact Set.mem_singleton_iff.mp (show a.turn (b.turn x) ∈ ({b.turn (a.turn x)} : Set X)
      by rw [← l]; exact Set.mem_singleton _)
  intro k A
  rw [turn_on_set,turn_on_set,turn_on_set,turn_on_set]
  exact Set.ext fun x => show b.turn (a.turn x) ∈ A ↔ a.turn (b.turn x) ∈ A by rw [k x]

theorem commute_from_readings (n : a ≠ b) :
    Function.Commute a.turn b.turn ↔ Recovers {erase a,erase b} := by
  rw [← point_commutation,elementary_commute (erase_atom a) (erase_atom b)
    (erase_injective.ne n)]

#print axioms turn_on_point
#print axioms turn_on_set
#print axioms point_commutation
#print axioms commute_from_readings

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
