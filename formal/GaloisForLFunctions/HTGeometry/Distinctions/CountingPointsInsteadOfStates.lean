import GaloisForLFunctions.HTGeometry.Distinctions.CompositionAtTheCardinalThreshold

/-!
# When one counts only distinguishable points

Each copy already forces the original number of distinguishable singleton profiles. At the minimum every point can be replaced within any one population, simultaneously. Hence the state count is also minimum.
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

def point (M : Set (Set X)) (x : X) := profile M {x}

def points (M : Set (Set X)) := Nat.card (Set.range (point M))

/-- Minimizing distinguishable *items* across all mixed observations. -/
def MinimumPoints (M : Set (Set X)) (K : Set (Set (I × X))) :=
  Joint M K ∧ ∀ L : Set (Set (I × X)), Joint M L → points K ≤ points L

def AllPoints (N : Set (Set Y)) (a : X → Y) := ∀ y, ∃ x, point N (a x) = point N y

theorem Presents.reflects_points (h : Presents M N a) (x y : X)
    (l : point N (a x) = point N (a y)) : point M x = point M y := by
  apply h.reflects
  rwa [Set.image_singleton,Set.image_singleton]

theorem Presents.point_lower [Finite Y] (h : Presents M N a) : points M ≤ points N :=
  (range_ranks h.reflects_points (Set.finite_range _)).1

theorem Presents.point_enough [Finite Y] (h : Presents M N a) (l : points N ≤ points M) :
    AllPoints N a := ((range_ranks h.reflects_points (Set.finite_range _)).2 l).1

theorem AllPoints.exhausts (d : Complete N) (q : AllPoints N a) : Exhausts N a := by
  choose p b using q
  intro U
  refine ⟨p '' U,?_⟩
  rw [← Set.image_comp]
  let r := (fun y => ({a (p y)} : Set Y)) '' U
  let s := (fun y => ({y} : Set Y)) '' U
  have t : profile N '' r = profile N '' s := by
    simp only [r,s,Set.image_image]
    exact congrArg (fun v => v '' U) (funext b)
  have k := d.stable t
  rw [show ⋃₀ r = a ∘ p '' U from out_ordinary (a ∘ p) U,show ⋃₀ s = U from atoms U] at k
  exact k

theorem AllPoints.count [Finite X] [Finite Y] (h : Presents M N a)
    (d : Complete N) (q : AllPoints N a) : points N = points M := by
  have t (x y : X) (l : point M x = point M y) : point N (a x) = point N (a y) := by
    have e := (h.equal (q.exhausts d)).mpr l
    rwa [Set.image_singleton,Set.image_singleton] at e
  have w (y : Y) := q y
  choose r b using w
  exact le_antisymm (range_ranks (p := point N) (q := point M) (f := r)
    (fun _ _ l => (b _).symm.trans ((t _ _ l).trans (b _))) (Set.finite_range _)).1
    h.point_lower

theorem projection_points (M : Set (Set X)) (i : I) :
    AllPoints {S : Set (I × X) | Prod.snd '' S ∈ M} (port i) := by
  intro y
  refine ⟨y.2,profiles.mpr ?_⟩
  intro V
  change Prod.snd '' ({port i y.2} ∪ V) ∈ M ↔ Prod.snd '' ({y} ∪ V) ∈ M
  rw [Set.image_union,Set.image_union,Set.image_singleton,Set.image_singleton]
  rfl

theorem point_minimum [Finite X] [Finite I] (i : I) :
    MinimumPoints M K ↔ Joint M K ∧ points K = points M := by
  constructor
  · intro h
    have v := (copy_projection M I).1
    have l := (projection_points M i).count (v i) (finite_complete _)
    exact ⟨h.1,le_antisymm ((h.2 _ v).trans l.le) (h.1 i).point_lower⟩
  rintro ⟨h,e⟩
  exact ⟨h,fun _ b => e.le.trans (b i).point_lower⟩

theorem point_exhaustion [Finite X] [Finite I] (i : I) :
    MinimumPoints M K ↔ Joint M K ∧ ∀ j, AllPoints K (port j) := by
  rw [point_minimum i]
  exact ⟨fun h => ⟨h.1,fun j => (h.1 j).point_enough h.2.le⟩,
    fun h => ⟨h.1,(h.2 i).count (h.1 i) (finite_complete K)⟩⟩

theorem MinimumPoints.minimum [Finite X] [Finite I] (h : MinimumPoints M K) (i : I) :
    Minimum M K := by
  have b := (point_exhaustion i).mp h
  exact (minimum_iff i).mpr ⟨b.1,fun j => (b.2 j).exhausts (finite_complete K)⟩

#print axioms Presents.reflects_points
#print axioms Presents.point_lower
#print axioms Presents.point_enough
#print axioms AllPoints.exhausts
#print axioms AllPoints.count
#print axioms projection_points
#print axioms point_minimum
#print axioms point_exhaustion
#print axioms MinimumPoints.minimum

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
