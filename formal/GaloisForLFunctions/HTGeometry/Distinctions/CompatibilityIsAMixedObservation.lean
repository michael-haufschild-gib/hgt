import GaloisForLFunctions.HTGeometry.Distinctions.LawsOfMixedObservations

/-!
# Compatibility from the existence of one four-copy record

A square with equal opposite restrictions exists exactly when the two three-copy extensions give the same outer record. Even the four-population observations are then uniquely forced.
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

variable {P R : Set (Set ((Bool × Bool) × X))}

theorem Minimum.chain [Finite I] [Finite X] (h : Minimum M K) (i j k : I) :
    Then M (pair K i j) (pair K j k) (pair K i k) := by
  have a := (minimum_iff j).mp h
  obtain ⟨E,t,_⟩ := a.coordinates (finite_complete M) j
  rw [t.two a (finite_complete _) i j,t.from_origin a (finite_complete _) k,
    t.two a (finite_complete _) i k,t.origin a.1]
  exact (then_link _ (t.1 i).inverse (t.1 k)).mpr rfl

theorem Minimum.diagonal [Finite I] [Finite X] (h : Minimum M K) (i : I) :
    pair K i i = eraseIndex M := by
  have a := (minimum_iff i).mp h
  obtain ⟨E,t,_⟩ := a.coordinates (finite_complete M) i
  rw [t.from_origin a (finite_complete _),t.origin a.1,link_id]

theorem Minimum.backward [Finite I] [Finite X] (h : Minimum M K) (i j : I) :
    pair K j i = reverse (pair K i j) := by
  have t := h.chain i j i
  rw [h.diagonal] at t
  exact ((reversal _ _ _).mp t).2

/-- A square is one joint bit on four populations. Opposite two-copy
restrictions agree. No diagonal or mixed observation is specified. -/
def Square (M : Set (Set X)) (B C : Set (Set (Bool × X)))
    (P : Set (Set ((Bool × Bool) × X))) :=
  Minimum M P ∧ pair P (false,false) (false,true) = B ∧
    pair P (false,true) (true,true) = C ∧ pair P (false,false) (true,false) = C ∧
    pair P (true,false) (true,true) = B

def Compatible (M : Set (Set X)) (B C : Set (Set (Bool × X))) :=
  ∃ P, Square M B C P

theorem Square.across [Finite X] (t : Square M B C P) :
    Then M B C (pair P (false,false) (true,true)) ∧
    Then M C B (pair P (false,false) (true,true)) := by
  obtain ⟨h,a,b,l,r⟩ := t
  constructor
  · rw [← a,← b]
    exact h.chain _ _ _
  rw [← l,← r]
  exact h.chain _ _ _

theorem Square.unique [Finite X] (t : Square M B C P) (s : Square M B C R) :
    P = R := by
  let i := (false,false)
  apply (two_determine (finite_complete M) i ((minimum_iff i).mp t.1) (finite_complete _)
    ((minimum_iff i).mp s.1) (finite_complete _)).mpr
  rintro ⟨_|_,_|_⟩
  · exact (t.1.diagonal i).trans (s.1.diagonal i).symm
  · exact t.2.1.trans s.2.1.symm
  · exact t.2.2.2.1.trans s.2.2.2.1.symm
  exact t.across.1.unique s.across.1

def grid (e f : Equiv.Perm (Closed M)) : Bool × Bool → Equiv.Perm (Closed M)
  | (false,false) => Equiv.refl _
  | (false,true) => e
  | (true,false) => f
  | (true,true) => f.trans e

theorem Symmetry.grid (s : Symmetry M e) (t : Symmetry M f) :
    Family M (Pool.grid e f) := by
  rintro ⟨_|_,_|_⟩
  · exact identity_symmetry _
  · exact s
  · exact t
  exact t.then_do s

theorem commuting_square [Finite X] (g : Complete M) (s : Symmetry M e) (t : Symmetry M f)
    (h : f.trans e = e.trans f) :
    Square M (link g e) (link g f) (jointBit g (grid e f)) := by
  have l := s.grid t
  refine ⟨(l.exhaustive g).minimum (false,false),?_,?_,?_,?_⟩
  · rw [l.two]; rfl
  · rw [l.two]
    apply congrArg (link g)
    apply Equiv.ext
    intro R
    exact e.symm_apply_apply _
  · rw [l.two]; rfl
  rw [l.two]
  change link g ((f.trans e).trans f.symm) = _
  rw [h]
  apply congrArg (link g)
  apply Equiv.ext
  intro R
  exact f.symm_apply_apply _

theorem compatible_link [Finite X] (g : Complete M) (s : Symmetry M e) (t : Symmetry M f) :
    Compatible M (link g e) (link g f) ↔ f.trans e = e.trans f := by
  refine ⟨?_,fun h => ⟨_,commuting_square g s t h⟩⟩
  rintro ⟨_,p⟩
  obtain ⟨a,b⟩ := p.across
  exact link_unique (t.then_do s) (s.then_do t)
    (((then_link g s t).mp a).symm.trans ((then_link g t s).mp b))

theorem common_result [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Compatible M B C ↔ ∃ D, Then M B C D ∧ Then M C B D := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,p⟩
    exact ⟨_,p.across⟩
  rintro ⟨D,a,b⟩
  obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp a.valid.1
  obtain ⟨f,⟨t,rfl⟩,_⟩ := (two_finite _ _).mp b.valid.1
  exact (compatible_link _ s t).mpr (link_unique (t.then_do s) (s.then_do t)
    (((then_link _ s t).mp a).symm.trans ((then_link _ t s).mp b)))

theorem unique_square [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Compatible M B C ↔ ∃! P, Square M B C P :=
  ⟨by rintro ⟨P,t⟩; exact ⟨P,t,fun _ s => s.unique t⟩,fun p => p.exists⟩

#print axioms Minimum.chain
#print axioms Minimum.diagonal
#print axioms Minimum.backward
#print axioms Square.across
#print axioms Square.unique
#print axioms Symmetry.grid
#print axioms commuting_square
#print axioms compatible_link
#print axioms common_result
#print axioms unique_square

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
