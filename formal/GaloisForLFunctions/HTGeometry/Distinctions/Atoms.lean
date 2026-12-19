import GaloisForLFunctions.HTGeometry.Distinctions.First
import Mathlib.Data.Set.Lattice

/-!
# What can change, and the smallest changes

For every subset of the source ask one question. Can its elements
be relabelled so that each answer there changes and everything
outside stays in place? The smallest nonempty affirmative answers
have size two for every observation, with no finiteness condition.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y Z : Type*} {f : X → Y} {g : X → Z}
variable {s t : Set X} {x y : X} {e : Equiv.Perm X}

/-- The relabelling moves only the points at which a change can be seen. -/
def Realizes (f : X → Y) (s : Set X) (e : Equiv.Perm X) : Prop :=
  (∀ x ∈ s, f (e x) ≠ f x) ∧ ∀ x ∉ s, e x = x

def Possible (f : X → Y) (s : Set X) : Prop := ∃ e, Realizes f s e

theorem Realizes.stays (h : Realizes f s e) (p : x ∈ s) : e x ∈ s := by
  by_contra k
  exact k (by rwa [e.injective (h.2 _ k)])

theorem Realizes.support (h : Realizes f s e) (x : X) : x ∈ s ↔ f (e x) ≠ f x :=
  ⟨h.1 x,fun p => by
    by_contra k
    exact p (congrArg f (h.2 x k))⟩

theorem Realizes.back (h : Realizes f s e) : Realizes f s e.symm := by
  have fix (x : X) (k : x ∉ s) : e.symm x = x := e.injective (by rw [e.apply_symm_apply,h.2 x k])
  refine ⟨fun x p => ?_,fix⟩
  have inside : e.symm x ∈ s := by
    by_contra k
    exact k (by rwa [← h.2 _ k,e.apply_symm_apply])
  have n := (h.1 _ inside).symm
  rwa [e.apply_symm_apply] at n

theorem SameInformation.possible (h : SameInformation f g) : Possible f s ↔ Possible g s := by
  exact ⟨fun ⟨e,r,t⟩ => ⟨e,fun x p k => r x p ((h _ _).mpr k),t⟩,
    fun ⟨e,r,t⟩ => ⟨e,fun x p k => r x p ((h _ _).mp k),t⟩⟩

theorem possible_empty (f : X → Y) : Possible f ∅ :=
  ⟨Equiv.refl X,fun _ p => p.elim,fun _ _ => rfl⟩

theorem Possible.crossing (h : Possible f s) (p : x ∈ s) :
    ∃ y ∈ s, f x ≠ f y := by
  obtain ⟨e,r⟩ := h
  exact ⟨e x,r.stays p,(r.1 _ p).symm⟩

theorem swap_realizes (n : f x ≠ f y) : Realizes f {x,y} (Equiv.swap x y) := by
  constructor
  · intro z p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p
    rcases p with rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact n.symm
    rw [Equiv.swap_apply_right]
    exact n
  intro z p
  exact Equiv.swap_apply_of_ne_of_ne (fun k => p (.inl k)) (fun k => p (.inr k))

/-- A site of the derived geometry is a support minimal under inclusion. -/
def Elementary (f : X → Y) (s : Set X) : Prop :=
  s.Nonempty ∧ Possible f s ∧ ∀ t ⊆ s, t.Nonempty → Possible f t → t = s

theorem pair_elementary (n : f x ≠ f y) : Elementary f {x,y} := by
  refine ⟨⟨x,.inl rfl⟩,⟨_,swap_realizes n⟩,fun t sub ht h => ?_⟩
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb,d⟩ := h.crossing ha
  have p := sub ha
  have q := sub hb
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p q
  refine Set.Subset.antisymm sub (Set.pair_subset_iff.mpr ?_)
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact (d rfl).elim
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩
  exact (d rfl).elim

theorem elementary_iff :
    Elementary f s ↔ ∃ x y, f x ≠ f y ∧ s = {x,y} := by
  constructor
  · rintro ⟨⟨x,p⟩,h,m⟩
    obtain ⟨y,q,n⟩ := h.crossing p
    exact ⟨x,y,n,(m _ (Set.pair_subset_iff.mpr ⟨p,q⟩) ⟨x,.inl rfl⟩
      ⟨_,swap_realizes n⟩).symm⟩
  rintro ⟨x,y,n,rfl⟩
  exact pair_elementary n

/-- Every change contains a smallest one through each of its points. -/
theorem Possible.through (h : Possible f s) (p : x ∈ s) :
    ∃ t ⊆ s, Elementary f t ∧ x ∈ t := by
  obtain ⟨y,q,n⟩ := h.crossing p
  exact ⟨{x,y},Set.pair_subset_iff.mpr ⟨p,q⟩,pair_elementary n,.inl rfl⟩

theorem Elementary.forced (n : f x ≠ f y) (r : Realizes f {x,y} e) :
    e = Equiv.swap x y := by
  apply Equiv.ext
  intro a
  by_cases p : a ∈ ({x,y} : Set X)
  · have b := r.stays p
    have k := r.1 _ p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p b
    rcases p with rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact b.resolve_left fun eq => k (congrArg f eq)
    rw [Equiv.swap_apply_right]
    exact b.resolve_right fun eq => k (congrArg f eq)
  exact (r.2 a p).trans ((swap_realizes n).2 a p).symm

abbrev Move (f : X → Y) := {s : Set X // Elementary f s}

namespace Move

def make {x y : X} (n : f x ≠ f y) : Move f := ⟨{x,y},pair_elementary n⟩

theorem exists_endpoints (a : Move f) : ∃ x y, f x ≠ f y ∧ a.val = {x,y} :=
  elementary_iff.mp a.property

theorem unique (a : Move f) : ∃! e, Realizes f a.val e := by
  obtain ⟨x,y,n,r⟩ := a.exists_endpoints
  rw [r]
  exact ⟨_,swap_realizes n,fun _ h => Elementary.forced n h⟩

def turn (a : Move f) : Equiv.Perm X := (unique a).choose

theorem realizes (a : Move f) : Realizes f a.val a.turn := (unique a).choose_spec.1

theorem involutive (a : Move f) : Function.Involutive a.turn := by
  have eq := (unique a).choose_spec.2 _ a.realizes.back
  change a.turn.symm = a.turn at eq
  intro x
  exact (congrArg (fun e : Equiv.Perm X => e (a.turn x)) eq.symm).trans (a.turn.symm_apply_apply x)

theorem turn_make {x y : X} (n : f x ≠ f y) : (make n).turn = Equiv.swap x y :=
  Elementary.forced n (make n).realizes

end Move

#print axioms SameInformation.possible
#print axioms elementary_iff
#print axioms Possible.through
#print axioms Move.unique
#print axioms Move.involutive

end GaloisForLFunctions.HTGeometry.Distinctions
