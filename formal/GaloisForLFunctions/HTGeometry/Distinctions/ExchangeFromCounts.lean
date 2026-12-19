import GaloisForLFunctions.HTGeometry.Distinctions.SplitParity

/-!
# When numbers of affirmative answers force exchange

All columns may be unnamed and rows may repeat.
Recorded patterns must fill entire layers, omit at least
one pattern and on four questions include a row of odd size.
Each pattern must have just one realization.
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

theorem Pure.distinct (d : Function.Injective a) (h : Pure a) :
    Function.Injective (row a) := by
  intro x y t
  by_contra n
  have e : ∀ D ∈ Set.range a, x ∈ D ↔ y ∈ D := by
    rintro _ ⟨i,rfl⟩
    exact Set.ext_iff.mp t i
  obtain ⟨l,m,_⟩ := repeated n e
  obtain ⟨i,j,b,k⟩ := (h.2 _).mp l
  exact swap_ne b (funext fun r => d ((k r).symm.trans (m _ (Set.mem_range_self r))))

def Counts (a : Q → Set X) :=
  Function.Injective (row a) ∧ Layers a ∧ ¬ Function.Surjective (row a) ∧
    (Nat.card Q = 4 → OddRow a)

theorem pure_iff [Finite Q] [Nontrivial Q] (d : Function.Injective a) :
    Pure a ↔ Counts a := by
  constructor
  · intro k
    have h : Reduced a := ⟨d,k.distinct d⟩
    obtain ⟨s,n,m⟩ := (pure h).mp k
    exact ⟨h.2,s.layers,(no_copy h s).mp n,(no_coincidence h s).mp m⟩
  rintro ⟨l,m,n,b⟩
  have h : Reduced a := ⟨d,l⟩
  exact (pure h).mpr ⟨m.symmetric,(no_copy h m.symmetric).mpr n,
    (no_coincidence h m.symmetric).mpr b⟩

theorem family (H : Set (Set X)) [Finite H] [Nontrivial H] :
    Pure (Subtype.val : H → Set X) ↔ Counts (Subtype.val : H → Set X) :=
  pure_iff Subtype.val_injective

#print axioms Pure.distinct
#print axioms pure_iff
#print axioms family

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
