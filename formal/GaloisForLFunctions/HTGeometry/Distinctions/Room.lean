import GaloisForLFunctions.HTGeometry.Distinctions.Atoms
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# When can every answer change?

It suffices to assign each point a place with a different answer,
injectively within each answer class. Collisions between classes
can always be removed. The finite case uses Hall's theorem. On an
infinite set every class complement then has full cardinality.
A transfinite injection and relational Schröder–Bernstein suffice.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {s : Set X}

/-- Destination choices are made separately in each fibre. -/
def Room (f : X → Y) : Prop :=
  ∃ g : X → X, (∀ x, f (g x) ≠ f x) ∧ ∀ x y, f x = f y → g x = g y → x = y

theorem Room.permute_finite [Finite X] (h : Room f) :
    ∃ e : Equiv.Perm X, ∀ x, f (e x) ≠ f x := by
  letI := Fintype.ofFinite X
  obtain ⟨g,d,t⟩ := h
  let options := fun x => Finset.univ.filter fun y => f y ≠ f x
  have hall (A : Finset X) : A.card ≤ (A.biUnion options).card := by
    by_cases mono : ∀ x ∈ A, ∀ y ∈ A, f x = f y
    · apply Finset.card_le_card_of_injOn g _ (fun x hx y hy => t x y (mono x hx y hy))
      exact fun x p => Finset.mem_biUnion.mpr
        ⟨x,p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d x⟩⟩
    apply Finset.card_le_card
    intro x _
    by_contra k
    have same (y) (hy : y ∈ A) : f x = f y := by
      by_contra u
      exact k (Finset.mem_biUnion.mpr
        ⟨y,hy,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩⟩)
    exact mono fun a ha b hb => (same a ha).symm.trans (same b hb)
  obtain ⟨k,inj,p⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  exact ⟨Equiv.ofBijective k ⟨inj,Finite.injective_iff_surjective.mp inj⟩,
    fun x => (Finset.mem_filter.mp (p x)).2⟩

open Cardinal

/-- Distinct choices when every permitted set has full cardinality. -/
theorem full_choices (A : X → Set X) (h : ∀ x, #X ≤ #(A x)) :
    ∃ g : X → X, Function.Injective g ∧ ∀ x, g x ∈ A x := by
  obtain ⟨o,w,ord⟩ := Cardinal.exists_ord_eq_type_lt X
  letI : LinearOrder X := o
  letI : WellFoundedLT X := w
  have pick (x : X) (v : ∀ y, y < x → X) :
      ∃ z ∈ A x, ∀ y (p : y < x), z ≠ v y p := by
    let b : Set.Iio x → X := fun y => v y.val y.property
    have small : #(Set.range b) < #(A x) :=
      lt_of_le_of_lt Cardinal.mk_range_le ((Cardinal.mk_Iio_lt x ord).trans_le (h x))
    obtain ⟨z,p,q⟩ := Set.not_subset.mp fun le => small.not_ge (Cardinal.mk_le_mk_of_subset le)
    exact ⟨z,p,fun y r e => q ⟨⟨y,r⟩,e.symm⟩⟩
  let step := fun x v => (pick x v).choose
  let g : X → X := wellFounded_lt.fix (C := fun _ => X) step
  have spec (x : X) : g x ∈ A x ∧ ∀ y, y < x → g x ≠ g y := by
    have eq : g x = step x (fun y _ => g y) := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick x (fun y _ => g y)).choose_spec
  refine ⟨g,?_,fun x => (spec x).1⟩
  intro x y e
  rcases lt_trichotomy x y with p|p|p
  · exact ((spec y).2 x p e.symm).elim
  · exact p
  exact ((spec x).2 y p e).elim

theorem Room.permute_infinite [Infinite X] (h : Room f) :
    ∃ e : Equiv.Perm X, ∀ x, f (e x) ≠ f x := by
  obtain ⟨g,d,t⟩ := h
  let C := fun x => {y | f y = f x}
  let D : X → Set X := fun x => (C x)ᶜ
  have full (x : X) : #X ≤ #(D x) := by
    let r : C x → D x := fun a =>
      ⟨g a.val,fun p => d a.val (Eq.trans p (Eq.symm a.property))⟩
    have inj : Function.Injective r := fun a b e =>
      Subtype.ext (t _ _ (Eq.trans a.property (Eq.symm b.property)) (congrArg Subtype.val e))
    have le : #(C x) ≤ #(D x) := Cardinal.mk_le_of_injective inj
    by_contra! small
    exact (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk X) (lt_of_le_of_lt le small) small).ne
      (Cardinal.mk_sum_compl (C x))
  obtain ⟨b,i,p⟩ := full_choices D full
  obtain ⟨e,bij,q⟩ := Function.Embedding.schroeder_bernstein_of_rel i i
    (fun x y => f y ≠ f x) p (fun y => Ne.symm (p y))
  exact ⟨Equiv.ofBijective e bij,q⟩

theorem Room.permute (h : Room f) : ∃ e : Equiv.Perm X, ∀ x, f (e x) ≠ f x := by
  rcases finite_or_infinite X with fin|inf
  · exact h.permute_finite
  exact h.permute_infinite

theorem possible_iff_room :
    Possible f s ↔ Room (fun x : s => f x.val) := by
  constructor
  · rintro ⟨e,r⟩
    exact ⟨fun x => ⟨e x.val,r.stays x.property⟩,fun x => r.1 _ x.property,
      fun x y _ p => Subtype.ext (e.injective (congrArg Subtype.val p))⟩
  intro h
  obtain ⟨e,a⟩ := h.permute
  refine ⟨Equiv.Perm.ofSubtype e,fun x p => ?_,
    fun _ p => Equiv.Perm.ofSubtype_apply_of_not_mem e p⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem e p]
  exact a ⟨x,p⟩

#print axioms Room.permute_finite
#print axioms full_choices
#print axioms Room.permute_infinite
#print axioms possible_iff_room

end GaloisForLFunctions.HTGeometry.Distinctions
