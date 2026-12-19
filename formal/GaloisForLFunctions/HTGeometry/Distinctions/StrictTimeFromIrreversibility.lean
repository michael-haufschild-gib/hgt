import GaloisForLFunctions.HTGeometry.Distinctions.FutureOfOneItem
import GaloisForLFunctions.HTGeometry.Distinctions.NaturalChangeLaws

/-!
# A descending integer on a finite first support

Count the items still reachable inside the support. The
count is constant along reversible steps and drops with every
irreversible step before exit. Consequently any word containing
enough irreversible steps sends every item outside.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {S : Set X} {z : X}

def height (H : Set (Set X)) (S : Set X) (x : X) := (future H S x).ncard

theorem bound (p : S.Finite) (x : X) : height H S x ≤ S.ncard :=
  Set.ncard_le_ncard (future_subset _ _ _) p

theorem positive (p : S.Finite) : 0 < height H S x ↔ x ∈ S := by
  rw [height,Set.ncard_pos (p.subset (future_subset _ _ _))]
  exact ⟨fun h => by_contra fun n => h.ne_empty (future_exterior n),
    fun h => ⟨_,future_self _ h⟩⟩

theorem Site.strict (s : Site H S) (a : Within H S f) (p : S.Finite) (q : x ∈ S) :
    ¬ Reversible H S f ↔ height H S (f x) < height H S x :=
  ⟨fun n => Set.ncard_lt_ncard ((s.decrease a q).mp n) (p.subset (future_subset _ _ _)),
    fun t h => t.ne (congrArg Set.ncard (h.future_eq x))⟩

theorem Within.origin (a : Within H S f) (h : f x ∈ S) : x ∈ S :=
  by_contra fun t => t (a.outside t ▸ h)

open Dynamics.Synthesis

def losses (H : Set (Set X)) (S : Set X) : List (X → X) → ℕ
  | [] => 0
  | f :: fs => if Reversible H S f then losses H S fs else losses H S fs + 1

theorem Site.survival (s : Site H S) (p : S.Finite) (l : List (X → X))
    (m : ∀ f ∈ l, Within H S f) (q : run id l x ∈ S) :
    height H S (run id l x) + losses H S l ≤ height H S x := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih =>
    let y := run id l x
    have a := m f (List.mem_cons_self)
    change f y ∈ S at q
    have t : height H S y + losses H S l ≤ height H S x :=
      ih (fun g h => m g (List.mem_cons_of_mem _ h)) (a.origin q)
    change height H S (f y) + losses H S (f :: l) ≤ _
    rw [losses]
    split
    · rename_i k
      rw [show height H S (f y) = height H S y from congrArg Set.ncard (k.future_eq y)]
      exact t
    rename_i k
    have d := (s.strict a p (a.origin q)).mp k
    omega

theorem Site.exit (s : Site H S) (p : S.Finite) (l : List (X → X))
    (m : ∀ f ∈ l, Within H S f) (t : S.ncard ≤ losses H S l) (x : X) :
    run id l x ∉ S := by
  intro h
  have n := (positive (H := H) p).mpr h
  have d := (s.survival p l m h).trans (bound p x)
  omega

#print axioms bound
#print axioms positive
#print axioms Site.strict
#print axioms Site.survival
#print axioms Site.exit

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
