import GaloisForLFunctions.HTGeometry.Distinctions.ClassificationByStateValues

/-!
# The smallest joint record of any number of populations

Every joint record contains at least as many profiles as a single copy. The lower bound is attained. At equality each copy accounts for all the joint profiles.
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

/-- Embed one of several copies of the population. -/
def port (i : I) (x : X) := (i,x)

def Joint (M : Set (Set X)) (K : Set (Set (I × X))) :=
  ∀ i : I, Presents M K (port i)

def Exhaustive (M : Set (Set X)) (K : Set (Set (I × X))) :=
  Joint M K ∧ ∀ i, Exhausts K (port i)

/-- Test against *all* joint bits with the specified one-copy restrictions. -/
def Minimum (M : Set (Set X)) (K : Set (Set (I × X))) :=
  Joint M K ∧ ∀ L : Set (Set (I × X)), Joint M L → rank K ≤ rank L

def Family (M : Set (Set X)) (E : I → Equiv.Perm (Closed M)) := ∀ i, Symmetry M (E i)

def Realizes (g : Complete M) (z : Set (I × X) → Closed M)
    (E : I → Equiv.Perm (Closed M)) :=
  ∀ i S, z (port i '' S) = E i (close g S)

/-- Pool the values assigned to individual items. -/
def read (g : Complete M) (E : I → Equiv.Perm (Closed M)) (p : I × X) :=
  (E p.1 (close g {p.2})).val

def collect (g : Complete M) (E : I → Equiv.Perm (Closed M)) (U : Set (I × X)) :=
  close g (out (read g E) U)

def jointBit (g : Complete M) (E : I → Equiv.Perm (Closed M)) :=
  painted (collect g E)

theorem joins_collect (g : Complete M) (E : I → Equiv.Perm (Closed M)) :
    Joins g (collect g E) := by
  intro U V
  rw [collect,collect,collect,out_union,blend_close]

theorem all_collect (g : Complete M) (E : I → Equiv.Perm (Closed M)) :
    AllJoins (collect g E) := by
  intro A R
  change close g (out _ (⋃₀ A)) ≤ R ↔ _
  rw [out_total,is_upper]
  refine ⟨fun h _ b => h _ ⟨_,b,rfl⟩,?_⟩
  rintro h _ ⟨S,b,rfl⟩
  exact h _ b

theorem Family.realizes (h : Family M E) (g : Complete M) :
    Realizes g (collect g E) E := by
  intro i S
  rw [collect,out_maps]
  exact out_induced (u := read g E ∘ port i) g (h i) (fun _ => back g _) S

theorem Realizes.copies (h : Family M E) (b : Joins g z) (t : Realizes g z E) :
    Exhaustive M (painted z) := by
  have l (i : I) := b.is_copy (h i) (t i)
  exact ⟨fun i => (l i).1,fun i => (l i).2⟩

theorem Family.exhaustive (h : Family M E) (g : Complete M) :
    Exhaustive M (jointBit g E) :=
  (h.realizes g).copies h (joins_collect _ _)

theorem Exhaustive.rank_eq (t : Exhaustive M K) (i : I) : rank K = rank M :=
  (t.1 i).rank_eq (t.2 i)

theorem Exhaustive.minimum [Finite I] [Finite X] (t : Exhaustive M K) (i : I) :
    Minimum M K :=
  ⟨t.1,fun L h => (t.rank_eq i).le.trans ((h i).lower (finite_profiles L))⟩

theorem minimum_exists [Finite I] [Finite X] (M : Set (Set X)) (i : I) :
    ∃ K : Set (Set (I × X)), Minimum M K ∧ rank K = rank M := by
  have t : Family M (fun _ : I => Equiv.refl (Closed M)) := fun _ => identity_symmetry M
  have q := t.exhaustive (finite_complete M)
  exact ⟨_,q.minimum i,q.rank_eq i⟩

theorem minimum_iff [Finite I] [Finite X] (i : I) :
    Minimum M K ↔ Exhaustive M K := by
  refine ⟨fun h => ⟨h.1,fun j => ?_⟩,fun t => t.minimum i⟩
  obtain ⟨L,a,r⟩ := minimum_exists M i
  exact (h.1 j).hits (finite_profiles K) ((h.2 L a.1).trans r.le)

theorem minimum_order [Finite I] [Finite X] (i : I) :
    Minimum M K ↔ Joint M K ∧ rank K = rank M := by
  rw [minimum_iff i]
  exact ⟨fun h => ⟨h.1,h.rank_eq i⟩,fun h =>
    ⟨h.1,fun j => (h.1 j).hits (finite_profiles K) h.2.le⟩⟩

#print axioms joins_collect
#print axioms all_collect
#print axioms Family.realizes
#print axioms Realizes.copies
#print axioms Family.exhaustive
#print axioms Exhaustive.rank_eq
#print axioms Exhaustive.minimum
#print axioms minimum_exists
#print axioms minimum_iff
#print axioms minimum_order

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
