import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteAvailabilityOfContexts
import Mathlib.SetTheory.Cardinal.Finite

/-!
# How few distinguishable states can a joint record have?

Any subpopulation with the original mark supplies a lower bound. At equality each such subpopulation represents every distinguishable state of the joint record.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

/-- Compare the number of distinguishable values of two arbitrary readings. -/
theorem range_ranks {A B C D : Type*} {p : A → B} {q : C → D} {f : A → C}
    (reflects : ∀ x y, q (f x) = q (f y) → p x = p y) (fin : (Set.range q).Finite) :
    Nat.card (Set.range p) ≤ Nat.card (Set.range q) ∧
    (Nat.card (Set.range q) ≤ Nat.card (Set.range p) →
      (∀ c, ∃ x, q (f x) = q c) ∧ ∀ x y, p x = p y → q (f x) = q (f y)) := by
  haveI : Finite (Set.range q) := fin
  have b (t : Set.range p) : ∃ x, p x = t.val := t.property
  choose a h using b
  let j : Set.range p → Set.range q := fun t => ⟨_,Set.mem_range_self (f (a t))⟩
  have inj : Function.Injective j := by
    intro t w e
    exact Subtype.ext ((h t).symm.trans ((reflects _ _ (congrArg Subtype.val e)).trans (h w)))
  have l := Nat.card_le_card_of_injective j inj
  refine ⟨l,fun z => ?_⟩
  have onto := ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,le_antisymm l z⟩).2
  have hit (c : C) : ∃ t, q (f (a t)) = q c := by
    obtain ⟨t,m⟩ := onto ⟨_,Set.mem_range_self c⟩
    exact ⟨t,congrArg Subtype.val m⟩
  refine ⟨fun c => ?_,fun x y eq => ?_⟩
  · obtain ⟨t,m⟩ := hit c
    exact ⟨a t,m⟩
  obtain ⟨t,m⟩ := hit (f x)
  obtain ⟨w,n⟩ := hit (f y)
  have eq' : t = w := Subtype.ext ((h t).symm.trans
    ((reflects _ _ m).trans (eq.trans ((reflects _ _ n).symm.trans (h w)))))
  subst w
  exact m.symm.trans n

/-- Number of distinguishable sample profiles when finite. -/
def rank (M : Set (Set X)) := Nat.card (Set.range (profile M))

/-- A population in the larger experiment with the original marginals. -/
def Presents (M : Set (Set X)) (N : Set (Set Y)) (a : X → Y) :=
  ∀ S, a '' S ∈ N ↔ S ∈ M

/-- Every larger profile already occurs on this population. -/
def Exhausts (N : Set (Set Y)) (a : X → Y) :=
  ∀ U, ∃ S, profile N (a '' S) = profile N U

theorem Presents.reflects (h : Presents M N a) (S T : Set X)
    (e : profile N (a '' S) = profile N (a '' T)) : profile M S = profile M T := by
  apply profiles.mpr
  intro U
  rw [← h,← h (T ∪ U),Set.image_union,Set.image_union,profiles.mp e]

theorem Presents.lower (h : Presents M N a) (k : Few N) : rank M ≤ rank N :=
  (range_ranks h.reflects k).1

theorem Presents.hits (h : Presents M N a) (k : Few N) (l : rank N ≤ rank M) :
    Exhausts N a := ((range_ranks h.reflects k).2 l).1

theorem Presents.equal (h : Presents M N a) (t : Exhausts N a) :
    profile N (a '' S) = profile N (a '' T) ↔ profile M S = profile M T := by
  refine ⟨h.reflects _ _,fun b => profiles.mpr fun U => ?_⟩
  obtain ⟨V,l⟩ := t U
  rw [Set.union_comm,Set.union_comm (a '' T),← profiles.mp l,← profiles.mp l,
    ← Set.image_union,← Set.image_union,h,h,Set.union_comm,Set.union_comm V,profiles.mp b]

theorem Presents.rank_eq (h : Presents M N a) (t : Exhausts N a) :
    rank N = rank M := by
  let C := Set.range (profile M)
  have rep (w : C) : ∃ S, profile M S = w.val := w.property
  choose u l using rep
  let p : C → Set.range (profile N) := fun w => ⟨_,Set.mem_range_self (a '' (u w))⟩
  symm
  apply Nat.card_eq_of_bijective p
  constructor
  · intro w z e
    exact Subtype.ext ((l w).symm.trans ((h.reflects _ _ (congrArg Subtype.val e)).trans (l z)))
  rintro ⟨_,U,rfl⟩
  obtain ⟨S,g⟩ := t U
  let w : C := ⟨_,Set.mem_range_self S⟩
  exact ⟨w,Subtype.ext (((h.equal t).mpr (show profile M (u w) = profile M S from l w)).trans g)⟩

#print axioms range_ranks
#print axioms Presents.reflects
#print axioms Presents.lower
#print axioms Presents.hits
#print axioms Presents.equal
#print axioms Presents.rank_eq

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
