import GaloisForLFunctions.HTGeometry.Distinctions.CountingPointsInsteadOfStates

/-!
# The extra information retained by minimizing point counts

At minimum singleton count the acting symmetries preserve the subset of the order occupied by individual items. This constraint is automatic when singleton samples and the empty sample are closed.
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

/-- The subset of closed states realized by individual items. -/
def Named (g : Complete M) (R : Closed M) := ∃ x, close g {x} = R

def MarksPoints (g : Complete M) (e : Equiv.Perm (Closed M)) :=
  ∀ R, Named g (e R) ↔ Named g R

theorem Coordinates.single (h : Exhaustive M K) (l : Coordinates g K i E) (j : I) (x y : X) :
    point K (port i y) = point K (port j x) ↔ close g {y} = E j (close g {x}) := by
  have b := l.2 j {x}
  rw [Set.image_singleton] at b
  constructor
  · intro r
    have t := (h.1 i).reflects {y} (E j (close g {x})).val (by rw [Set.image_singleton]; exact Eq.trans r b)
    have q := (close_equal g).mpr t
    rwa [back] at q
  intro r
  have t : close g {y} = close g (E j (close g {x})).val := r.trans (back g _).symm
  have z := (close_equal g).mp t
  have u := ((h.1 i).equal (h.2 i)).mpr z
  rw [Set.image_singleton] at u
  exact u.trans b.symm

theorem Coordinates.named_iff [Finite X] [Finite I] (h : Exhaustive M K)
    (l : Coordinates g K i E) :
    MinimumPoints M K ↔ ∀ j, MarksPoints g (E j) := by
  constructor
  · intro t j R
    have b := ((point_exhaustion i).mp t).2
    constructor
    · rintro ⟨y,m⟩
      obtain ⟨x,q⟩ := b j (port i y)
      exact ⟨x,(E j).injective (((l.single h j x y).mp q.symm).symm.trans m)⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,q⟩ := b i (port j x)
    exact ⟨y,(l.single h j x y).mp q⟩
  intro t
  have a : AllPoints K (port i) := by
    rintro ⟨j,x⟩
    obtain ⟨y,m⟩ := (t j (close g {x})).mpr ⟨x,rfl⟩
    exact ⟨y,(l.single h j x y).mpr m⟩
  exact (point_minimum i).mpr ⟨h.1,a.count (h.1 i) (finite_complete _)⟩

/-- Complete classification when counting singleton profiles only. -/
theorem joint_by_points [Finite X] [Finite I] (M : Set (Set X)) (i : I)
    (K : Set (Set (I × X))) :
    MinimumPoints M K ↔ ∃! E, Family M E ∧ E i = Equiv.refl _ ∧
      (∀ j, MarksPoints (finite_complete M) (E j)) ∧ K = jointBit (finite_complete M) E := by
  constructor
  · intro h
    have r := (minimum_iff i).mp (h.minimum i)
    obtain ⟨E,t,_⟩ := r.coordinates (finite_complete M) i
    refine ⟨E,⟨t.1,t.origin r.1,(t.named_iff r).mp h,t.determines r (finite_complete K)⟩,?_⟩
    rintro W ⟨l,w,_,b⟩
    exact ((finite_coordinates M i K).mp (h.minimum i)).unique
      ⟨l,w,b⟩ ⟨t.1,t.origin r.1,t.determines r (finite_complete K)⟩
  rintro ⟨E,⟨h,t,q,rfl⟩,_⟩
  exact ((h.anchored _ t).named_iff (h.exhaustive _)).mpr q

theorem Simple.names (s : Simple M) (g : Complete M) (h : Symmetry M e) :
    MarksPoints g e := by
  obtain ⟨u,a,t⟩ := lifts_to_items g h
  obtain ⟨p,_,rfl⟩ := (point_test s a).mp t.covers
  have b (x : X) : close g {p x} = e (close g {x}) := by
    have q := t {x}
    rw [out_one] at q
    exact q
  intro R
  constructor
  · rintro ⟨x,l⟩
    obtain ⟨y,rfl⟩ := p.surjective x
    exact ⟨y,e.injective ((b y).symm.trans l)⟩
  rintro ⟨x,rfl⟩
  exact ⟨p x,b x⟩

theorem Simple.point_count [Finite X] [Finite I] (s : Simple M) (i : I) :
    MinimumPoints M K ↔ Minimum M K := by
  refine ⟨fun h => h.minimum i,fun h => ?_⟩
  have a := (minimum_iff i).mp h
  obtain ⟨E,t,_⟩ := a.coordinates (finite_complete M) i
  exact (t.named_iff a).mpr fun j => s.names _ (t.1 j)

#print axioms Coordinates.single
#print axioms Coordinates.named_iff
#print axioms joint_by_points
#print axioms Simple.names
#print axioms Simple.point_count

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
