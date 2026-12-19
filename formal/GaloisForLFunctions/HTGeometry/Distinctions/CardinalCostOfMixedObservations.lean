import GaloisForLFunctions.HTGeometry.Distinctions.AStableBitOnInfinitelyManyCopies

/-!
# Minimum cost at arbitrary cardinalities

Compare numbers of profiles by injections. Exhaustive realizations remain minimum at every size. A minimum realization is necessarily exhaustive if the original population has only finitely many profiles.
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

variable {U₀ V₀ : Set (I × X)} {w : Set (I × X) → Closed M}

/-- Cardinal comparison without collapsing infinite ranks to zero. -/
def LeastRank (M : Set (Set X)) (K : Set (Set (I × X))) :=
  Joint M K ∧ ∀ L : Set (Set (I × X)), Joint M L →
    ∃ u : Set.range (profile K) → Set.range (profile L), Function.Injective u

theorem range_embeds {A B C D : Type*} {p : A → B} {q : C → D}
    (f : A → C) (l : ∀ x y, q (f x) = q (f y) → p x = p y) :
    ∃ u : Set.range p → Set.range q, Function.Injective u := by
  have rep (t : Set.range p) : ∃ x, p x = t.val := t.property
  choose r b using rep
  let u : Set.range p → Set.range q := fun t => ⟨_,Set.mem_range_self (f (r t))⟩
  exact ⟨u,fun x y e => Subtype.ext
    ((b x).symm.trans ((l _ _ (congrArg Subtype.val e)).trans (b y)))⟩

theorem Presents.embeds (h : Presents M N a) :
    ∃ u : Set.range (profile M) → Set.range (profile N), Function.Injective u :=
  range_embeds _ h.reflects

theorem Presents.retract (h : Presents M N a) (v : Exhausts N a) :
    ∃ u : Set.range (profile N) → Set.range (profile M), Function.Injective u := by
  have l {S T : Set X} := h.equal (S := S) (T := T) v
  choose r b using v
  exact range_embeds r (fun U V p => (b U).symm.trans ((l.mpr p).trans (b V)))

theorem Exhaustive.least (h : Exhaustive M K) (i : I) : LeastRank M K := by
  obtain ⟨u,l⟩ := (h.1 i).retract (h.2 i)
  refine ⟨h.1,fun L t => ?_⟩
  obtain ⟨p,r⟩ := (t i).embeds
  exact ⟨_,r.comp l⟩

theorem copy_projection (M : Set (Set X)) (I : Type*) :
    Exhaustive M {S : Set (I × X) | Prod.snd '' S ∈ M} := by
  have eq (i : I) (S : Set X) : Prod.snd '' (port i '' S) = S := by
    rw [← Set.image_comp]
    exact Set.image_id _
  constructor
  · intro i S
    exact (congrArg (fun T => T ∈ M) (eq i S)).to_iff
  intro i U
  refine ⟨Prod.snd '' U, profiles.mpr fun V => ?_⟩
  change Prod.snd '' (port i '' (Prod.snd '' U) ∪ V) ∈ M ↔ Prod.snd '' (U ∪ V) ∈ M
  rw [Set.image_union,Set.image_union,eq]

theorem LeastRank.embeds (h : LeastRank M K) (i : I) :
    ∃ u : Set.range (profile K) → Set.range (profile M), Function.Injective u := by
  have l := copy_projection M I
  obtain ⟨a,t⟩ := h.2 _ l.1
  obtain ⟨b,q⟩ := (l.1 i).retract (l.2 i)
  exact ⟨_,q.comp t⟩

theorem least_few (m : Few M) (i : I) : LeastRank M K ↔ Exhaustive M K := by
  refine ⟨fun h => ?_,fun t => t.least i⟩
  obtain ⟨u,l⟩ := h.embeds i
  haveI : Finite (Set.range (profile M)) := m
  have b : Few K := Finite.of_injective u l
  exact ⟨h.1,fun j => (h.1 j).hits b (Nat.card_le_card_of_injective u l)⟩

theorem least_finite [Finite I] [Finite X] (i : I) :
    LeastRank M K ↔ Minimum M K := by
  rw [least_few (finite_profiles M) i,minimum_iff i]

/-- With finitely many profiles the exact criterion for all minimum joint
bits to be determined by finite mixtures. -/
theorem minimum_stability [Finite X] (M : Set (Set X)) (i : I) :
    (∀ K : Set (Set (I × X)), LeastRank M K → Complete K) ↔ Finite I ∨ AllTop M := by
  simp only [least_few (finite_profiles M) i]
  exact automatic_stability (finite_complete M) i

#print axioms range_embeds
#print axioms Presents.embeds
#print axioms Presents.retract
#print axioms Exhaustive.least
#print axioms copy_projection
#print axioms LeastRank.embeds
#print axioms least_few
#print axioms least_finite
#print axioms minimum_stability

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
