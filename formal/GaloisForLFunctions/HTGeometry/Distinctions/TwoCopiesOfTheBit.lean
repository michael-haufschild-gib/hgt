import GaloisForLFunctions.HTGeometry.Distinctions.LeastJointBitsAreRigid

/-!
# The two-copy records

A two-copy minimum record is exactly one relative symmetry. The joints with one specified reference population determine even the bits on mixed samples involving all copies.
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

def chooseCopy (i j : I) : Bool → I
  | false => i
  | true => j

def pair (K : Set (Set (I × X))) (i j : I) :=
  restrict K (chooseCopy i j)

def link (g : Complete M) (e : Equiv.Perm (Closed M)) :=
  jointBit g (chooseCopy (Equiv.refl _) e)

theorem Symmetry.on_two (h : Symmetry M e) :
    Family M (chooseCopy (Equiv.refl (Closed M)) e) := by
  intro j
  cases j
  · exact identity_symmetry _
  exact h

theorem Symmetry.linked (h : Symmetry M e) (g : Complete M) :
    Exhaustive M (link g e) ∧ Complete (link g e) ∧
    Matches g (link g e) (port false) (port true) e :=
  ⟨h.on_two.exhaustive g,h.on_two.stable g false,(h.on_two.anchored (i := false) g rfl).2 true⟩

theorem link_spec (h : Exhaustive M B) (v : Complete B) (s : Symmetry M e) :
    Matches g B (port false) (port true) e ↔ B = link g e := by
  obtain ⟨E,l,_⟩ := h.coordinates g false
  constructor
  · intro b
    have eq : E = chooseCopy (Equiv.refl _) e := by
      funext t
      cases t
      · exact l.origin h.1
      exact (l.2 true).unique (h.1 false) b
    rw [l.determines h v,eq]
    rfl

  rintro rfl
  exact (s.linked g).2.2

theorem link_unique (s : Symmetry M e) (t : Symmetry M f)
    (b : link g e = link g f) : e = f := by
  have h := (s.linked g).2.2
  rw [b] at h
  exact h.unique ((t.linked g).1.1 false) (t.linked g).2.2

theorem two_coordinates (g : Complete M) :
    Exhaustive M B ∧ Complete B ↔ ∃! e, Symmetry M e ∧ B = link g e := by
  constructor
  · rintro ⟨h,d⟩
    obtain ⟨e,t,_⟩ := matched g (h.1 false) (h.2 false) (h.1 true) (h.2 true)
    have l := t.symmetry (h.1 false) (h.2 false) (h.1 true) (h.2 true)
    have b := (link_spec h d l).mp t
    exact ⟨e,⟨l,b⟩,fun _ w => link_unique w.1 l (w.2.symm.trans b)⟩
  rintro ⟨e,⟨s,rfl⟩,_⟩
  exact ⟨(s.linked g).1,(s.linked g).2.1⟩

theorem two_finite [Finite X] (M : Set (Set X)) (B : Set (Set (Bool × X))) :
    Minimum M B ↔ ∃! e, Symmetry M e ∧ B = link (finite_complete M) e := by
  rw [minimum_iff false,← two_coordinates]
  exact ⟨fun h => ⟨h,finite_complete _⟩,And.left⟩

theorem Family.two (h : Family M E) (g : Complete M) (i j : I) :
    pair (jointBit g E) i j = link g ((E j).trans (E i).symm) := by
  let r := chooseCopy i j
  have t : Family M (E ∘ r) := fun k => h _
  rw [pair,jointBit_restrict]
  exact (link_spec (t.exhaustive g) (t.stable g false)
    ((h j).then_do (h i).inverse)).mp (t.matching g false true)

theorem Coordinates.two (h : Exhaustive M K) (v : Complete K)
    (t : Coordinates g K i E) (j k : I) :
    pair K j k = link g ((E k).trans (E j).symm) := by
  rw [t.determines h v,t.1.two]

theorem Coordinates.from_origin (h : Exhaustive M K) (v : Complete K)
    (t : Coordinates g K i E) (j : I) :
    pair K i j = link g (E j) := by
  rw [t.two h v,t.origin h.1]
  rfl

theorem two_determine (g : Complete M) (i : I) (h : Exhaustive M K) (v : Complete K)
    (l : Exhaustive M L) (w : Complete L) :
    K = L ↔ ∀ j, pair K i j = pair L i j := by
  refine ⟨by rintro rfl j; rfl,fun b => ?_⟩
  obtain ⟨E,t,_⟩ := h.coordinates g i
  obtain ⟨D,s,_⟩ := l.coordinates g i
  have a : E = D := by
    funext j
    exact link_unique (t.1 j) (s.1 j)
      ((t.from_origin h v j).symm.trans ((b j).trans (s.from_origin l w j)))
  exact (t.determines h v).trans ((congrArg (jointBit g) a).trans (s.determines l w).symm)

#print axioms Symmetry.on_two
#print axioms Symmetry.linked
#print axioms link_spec
#print axioms link_unique
#print axioms two_coordinates
#print axioms two_finite
#print axioms Family.two
#print axioms Coordinates.two
#print axioms Coordinates.from_origin
#print axioms two_determine

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
