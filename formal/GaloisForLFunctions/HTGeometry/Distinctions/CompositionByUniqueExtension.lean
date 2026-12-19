import GaloisForLFunctions.HTGeometry.Distinctions.TwoCopiesOfTheBit

/-!
# The third bit and the operation forced by it

Specifying consecutive two-copy restrictions determines every mixed observation at the minimum number of profiles. Restricting to the outside populations defines the product. Its formula is forced by equality of profiles.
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

abbrev Triple (X : Type*) := Set (Set (Option Bool × X))

variable {T₃ : Triple X}

/-- A three-copy extension of two consecutive records. No constraint
on the two outer populations or on fully mixed samples is supplied. -/
def Extension (M : Set (Set X)) (B C : Set (Set (Bool × X))) (K : Triple X) :=
  Minimum M K ∧ pair K (some false) none = B ∧ pair K none (some true) = C

def corners (e f : Equiv.Perm (Closed M)) : Option Bool → Equiv.Perm (Closed M)
  | none => Equiv.refl _
  | some false => e.symm
  | some true => f

theorem Symmetry.corners (h : Symmetry M e) (l : Symmetry M f) :
    Family M (Pool.corners e f) := by
  rintro (_|(_|_))
  · exact identity_symmetry _
  · exact h.inverse
  exact l

theorem Minimum.part [Finite X] [Finite I] (h : Minimum M K) (i j : I) :
    Minimum M (pair K i j) :=
  (((minimum_iff i).mp h).restrict (chooseCopy i j)).minimum false

theorem extension_link [Finite X] (g : Complete M) (h : Symmetry M e) (l : Symmetry M f) :
    Extension M (link g e) (link g f) T₃ ↔ T₃ = jointBit g (corners e f) := by
  constructor
  · rintro ⟨t,r,s⟩
    have a := (minimum_iff none).mp t
    obtain ⟨E,m,_⟩ := a.coordinates g none
    have d := finite_complete T₃
    rw [m.two a d,m.origin a.1] at r
    rw [m.from_origin a d] at s
    have b : (E (some false)).symm = e := link_unique (m.1 _).inverse h r
    have c := link_unique (m.1 (some true)) l s
    have z : E = corners e f := by
      funext u
      rcases u with _|(_|_)
      · exact m.origin a.1
      · rw [← b]
        rfl
      exact c
    rw [m.determines a d,z]
  rintro rfl
  have w := h.corners l
  refine ⟨(w.exhaustive g).minimum none,?_,?_⟩
  · rw [w.two]
    rfl
  rw [w.two]
  rfl

/-- The observational rule forces exactly one composite, even at the
level of the complete three-copy bit. -/
theorem unique_extension [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Minimum M B ∧ Minimum M C ↔ ∃! T₃, Extension M B C T₃ := by
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp h
    obtain ⟨f,⟨t,rfl⟩,_⟩ := (two_finite _ _).mp l
    have p := finite_complete M
    exact ⟨_,(extension_link p s t).mpr rfl,fun _ w => (extension_link p s t).mp w⟩
  rintro ⟨K,⟨h,rfl,rfl⟩,_⟩
  exact ⟨h.part _ _,h.part _ _⟩

/-- Composition is defined by restriction of an extension. -/
def Then (M : Set (Set X)) (B C D : Set (Set (Bool × X))) :=
  ∃ K, Extension M B C K ∧ pair K (some false) (some true) = D

theorem then_link [Finite X] (g : Complete M) (h : Symmetry M e) (l : Symmetry M f) :
    Then M (link g e) (link g f) D' ↔ D' = link g (f.trans e) := by
  constructor
  · rintro ⟨K,t,rfl⟩
    rw [(extension_link g h l).mp t,(h.corners l).two]
    rfl
  rintro rfl
  refine ⟨_,(extension_link g h l).mpr rfl,?_⟩
  rw [(h.corners l).two]
  rfl

theorem unique_product [Finite X] (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Minimum M B ∧ Minimum M C ↔ ∃! D, Then M B C D := by
  constructor
  · intro t
    obtain ⟨K,h,b⟩ := (unique_extension M B C).mp t
    refine ⟨_,⟨K,h,rfl⟩,?_⟩
    rintro _ ⟨L,l,rfl⟩
    rw [b _ l]
  rintro ⟨_,⟨K,⟨h,rfl,rfl⟩,_⟩,_⟩
  exact ⟨h.part _ _,h.part _ _⟩

#print axioms Symmetry.corners
#print axioms Minimum.part
#print axioms extension_link
#print axioms unique_extension
#print axioms then_link
#print axioms unique_product

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
