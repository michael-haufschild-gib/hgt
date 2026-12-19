import GaloisForLFunctions.HTGeometry.Distinctions.Components
import Mathlib.Data.Set.Card

/-!
# Irredundant explanations of one change

Record just the subset where answers change. Explanations are
inclusion-minimal covers by elementary visible supports. No constraint
on the number of pieces, their intersections, or their compatibility
enters this definition.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {A B : Set (Move f)} {s t : Set X}
variable {a b : Move f}

def explanations (f : X → Y) (s : Set X) : Set (Set (Move f)) :=
  {A | extent A = s ∧ ∀ B ⊆ A, extent B = s → B = A}

def Ambiguous (f : X → Y) (s : Set X) : Prop :=
  Possible f s ∧ (explanations f s).Nontrivial

def MinimalAmbiguity (f : X → Y) (s : Set X) : Prop :=
  Ambiguous f s ∧ ∀ t ⊆ s, Ambiguous f t → t = s

theorem extent_empty : extent (∅ : Set (Move f)) = ∅ := by
  ext
  simp [extent]

theorem extent_singleton (a : Move f) : extent {a} = a.val := by
  ext
  simp [extent]

theorem inside (p : a ∈ A) : a.val ⊆ extent A := fun _ q => ⟨a,p,q⟩

theorem explained_inside (h : A ∈ explanations f s) (p : a ∈ A) : a.val ⊆ s :=
  h.1 ▸ inside p

theorem Move.eq_of_subset (e : a.val ⊆ b.val) : a = b :=
  Subtype.ext (b.property.2.2 _ e a.property.1 a.property.2.1)

theorem cover_pair (e : extent {a,b} = s) : {a,b} ∈ explanations f s := by
  refine ⟨e,fun B k r => Set.Subset.antisymm k (Set.pair_subset_iff.mpr ?_)⟩
  have u {x y : Move f} (p : B ⊆ {x,y}) (q : x.val ⊆ s) : x ∈ B := by
    by_contra n
    have sub : B ⊆ {y} := fun z t => (Set.mem_insert_iff.mp (p t)).resolve_left
      fun h => n (h ▸ t)
    have v := extent_mono sub
    rw [r,extent_singleton] at v
    have eq := Move.eq_of_subset (q.trans v)
    obtain ⟨w,hw⟩ := x.property.1
    obtain ⟨z,hz,_⟩ := show w ∈ extent B by rw [r]; exact q hw
    exact n ((Set.mem_singleton_iff.mp (sub hz)).trans eq.symm ▸ hz)
  have both := e
  rw [extent_pair] at both
  exact ⟨u k (both ▸ Set.subset_union_left),u (by rwa [Set.pair_comm]) (both ▸ Set.subset_union_right)⟩

theorem Ambiguous.nonempty (h : Ambiguous f s) : s.Nonempty := by
  by_contra k
  have e := not_not.mp (mt Set.nonempty_iff_ne_empty.mpr k)
  obtain ⟨a,p,b,q,t⟩ := h.2
  exact t ((p.2 _ (Set.empty_subset _) (extent_empty.trans e.symm)).symm.trans
    (q.2 _ (Set.empty_subset _) (extent_empty.trans e.symm)))

theorem Ambiguous.composite (h : Ambiguous f s) : ¬ Elementary f s := by
  intro l
  let a : Move f := ⟨s,l⟩
  have only {A : Set (Move f)} (p : A ∈ explanations f s) : A = {a} := by
    have sub : A ⊆ {a} := fun _ u => Move.eq_of_subset (b := a) (explained_inside p u)
    obtain ⟨z,t⟩ := l.1
    obtain ⟨x,hx,_⟩ := show z ∈ extent A by rw [p.1]; exact t
    exact Set.Subset.antisymm sub
      (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (sub hx)) ▸ hx))
  obtain ⟨_,p,_,q,t⟩ := h.2
  exact t ((only p).trans (only q).symm)

/-- The first possible support of two-colour ambiguity. -/
def Square (f : X → Y) (s : Set X) : Prop :=
  ∃ x y z w, f x = f y ∧ f z = f w ∧ f x ≠ f z ∧ x ≠ y ∧ z ≠ w ∧ s = {x,y,z,w}

/-- Three distinct answers in one support. -/
def Triangle (f : X → Y) (s : Set X) : Prop :=
  ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z ∧ s = {x,y,z}

theorem Triangle.size (h : Triangle f s) : s.Finite ∧ s.ncard = 3 := by
  obtain ⟨x,y,z,p,q,r,rfl⟩ := h
  exact ⟨((Set.finite_singleton z).insert y).insert x,
    Set.ncard_eq_three.mpr ⟨x,y,z,fun e => p (congrArg f e),fun e => q (congrArg f e),
      fun e => r (congrArg f e),rfl⟩⟩

theorem Square.size (h : Square f s) : s.Finite ∧ s.ncard = 4 := by
  obtain ⟨x,y,z,w,a,b,n,p,q,rfl⟩ := h
  refine ⟨(((Set.finite_singleton w).insert z).insert y).insert x,?_⟩
  have u : x ∉ ({y,z,w} : Set X) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (e|e|e)
    · exact p e
    · exact n (congrArg f e)
    exact n ((congrArg f e).trans b.symm)
  have v : ({y,z,w} : Set X).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_,_,_,fun e => n (a.trans (congrArg f e)),
      fun e => n (a.trans ((congrArg f e).trans b.symm)),q,rfl⟩
  rw [Set.ncard_insert_of_notMem u,v]

theorem Triangle.not_first (h : Triangle f s) : ¬ First f := by
  obtain ⟨x,y,z,p,q,r,_⟩ := h
  intro k
  exact (k.covers p z).elim q.symm r.symm

theorem Square.no_triangle (h : Square f s) (l : t ⊆ s) : ¬ Triangle f t := by
  obtain ⟨a,b,c,d,p,q,_,_,_,rfl⟩ := h
  have two (x : X) (u : x ∈ t) : f x = f a ∨ f x = f c := by
    have v := l u
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at v
    rcases v with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inl p.symm
    · exact .inr rfl
    exact .inr q.symm
  rintro ⟨x,y,z,i,j,k,rfl⟩
  rcases two x (by simp) with u|u <;> rcases two y (by simp) with v|v <;>
    rcases two z (by simp) with w|w <;>
    first | exact i (u.trans v.symm) | exact j (u.trans w.symm) | exact k (v.trans w.symm)

#print axioms cover_pair
#print axioms Ambiguous.composite
#print axioms Triangle.size
#print axioms Square.size
#print axioms Square.no_triangle

end GaloisForLFunctions.HTGeometry.Distinctions
