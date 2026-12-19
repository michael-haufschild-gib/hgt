import GaloisForLFunctions.HTGeometry.Distinctions.UniqueProductsWithInfiniteSamples
import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteOutput

/-!
# Profile counts for the faces of a higher observation

The cost of restricting a record to a face increases by at most one profile. Combining two bits costs at most the product of the two profile counts. Both operations preserve any infinite upper bound.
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

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {N₃ : Triple X}
  {U₃ V₃ : Set (Option Bool × X)} {W : Set (Bool × X)}

/-- A code taking at most as many values as the profiles of M. -/
def Within (M : Set (Set X)) (N : Set (Set Y)) :=
  ∃ u : Set.range (profile N) → Set.range (profile M), Function.Injective u

theorem least_by_code (i : I) :
    LeastRank M K ↔ Joint M K ∧ Within M K := by
  refine ⟨fun h => ⟨h.1,h.embeds i⟩,?_⟩
  rintro ⟨a,u,b⟩
  refine ⟨a,fun L t => ?_⟩
  obtain ⟨v,l⟩ := (t i).embeds
  exact ⟨_,l.comp b⟩

theorem enough_room (m : ¬Few M) :
    Nonempty (((Set.range (profile M) × Set.range (profile M)) ⊕
      Set.range (profile M)) ≃ Set.range (profile M)) := by
  haveI : Infinite (Set.range (profile M)) := ⟨m⟩
  exact Laws.spread_exists _

theorem Within.by_code (u : Set Y → Set.range (profile M))
    (b : ∀ U V, u U = u V → profile N U = profile N V) : Within M N := by
  have p (w : Set.range (profile N)) : ∃ S, profile N S = w.val := w.property
  choose f l using p
  exact ⟨u ∘ f,fun x y h => Subtype.ext ((l x).symm.trans ((b _ _ h).trans (l y)))⟩

variable {N' : Set (Set Y)}

theorem Within.union (m : ¬Few M) (a : Within M N) (b : Within M N') :
    Within M (N ∪ N') := by
  obtain ⟨u,t⟩ := a
  obtain ⟨v,w⟩ := b
  obtain ⟨e⟩ := enough_room m
  let f (S : Set Y) := e (.inl (u ⟨_,Set.mem_range_self S⟩,v ⟨_,Set.mem_range_self S⟩))
  apply Within.by_code f
  intro S T l
  have z := Sum.inl.inj (e.injective l)
  have n : profile N S = profile N T := congrArg Subtype.val (t (congrArg Prod.fst z))
  have q : profile N' S = profile N' T := congrArg Subtype.val (w (congrArg Prod.snd z))
  exact profiles.mpr fun U => or_congr (profiles.mp n U) (profiles.mp q U)

/-- A face contributes its given bit only when the unused population
is absent. A single extra code value suffices for leaving that face. -/
def supported (B : Set (Set (Bool × X))) (i j k : I) : Set (Set (I × X)) :=
  {U | slice U k = ∅ ∧ two (slice U i) (slice U j) ∈ B}

theorem empty_parts :
    S ∪ T = ∅ ↔ S = ∅ ∧ T = ∅ := by
  constructor
  · intro h
    exact ⟨Set.Subset.antisymm (Set.subset_union_left.trans h.le) (Set.empty_subset _),
      Set.Subset.antisymm (Set.subset_union_right.trans h.le) (Set.empty_subset _)⟩
  rintro ⟨rfl,rfl⟩
  exact Set.empty_union _

theorem Within.supported_face (m : ¬Few M) (b : Within M B) (i j k : I) :
    Within M (supported B i j k) := by
  obtain ⟨u,t⟩ := b
  obtain ⟨e⟩ := enough_room m
  let c : Set.range (profile M) := ⟨_,Set.mem_range_self ∅⟩
  let w (S : Set (I × X)) := two (slice S i) (slice S j)
  let f (S : Set (I × X)) := e (if slice S k = ∅ then .inr (u ⟨_,Set.mem_range_self (w S)⟩)
    else .inl (c,c))
  apply Within.by_code f
  intro S T l
  have z := e.injective l
  apply profiles.mpr
  intro U
  change (slice (S ∪ U) k = ∅ ∧ w (S ∪ U) ∈ B) ↔
    (slice (T ∪ U) k = ∅ ∧ w (T ∪ U) ∈ B)
  have g (S : Set (I × X)) : w (S ∪ U) = w S ∪ w U := two_union _ _ _ _
  rw [slice_union,slice_union,g,g,empty_parts,empty_parts]
  by_cases s : slice S k = ∅ <;> by_cases a : slice T k = ∅
  · rw [if_pos s,if_pos a] at z
    have p : profile B (w S) = profile B (w T) :=
      congrArg Subtype.val (t (Sum.inr.inj z))
    rw [s,a,profiles.mp p]
  · rw [if_pos s,if_neg a] at z
    cases z
  · rw [if_neg s,if_pos a] at z
    cases z
  simp only [s,a,false_and]

#print axioms least_by_code
#print axioms enough_room
#print axioms Within.by_code
#print axioms Within.union
#print axioms empty_parts
#print axioms Within.supported_face

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
