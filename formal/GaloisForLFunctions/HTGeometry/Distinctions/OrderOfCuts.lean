import GaloisForLFunctions.HTGeometry.Distinctions.OrderCompletion

/-!
# All observations by unions of first ones

One record marks the least identity losses that its observation
can detect. Arbitrary unions of such records are exactly arbitrary
parallel experiments. Every partition is recovered from the first
distinctions it refines.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

variable {P E X : Type*} [CompleteLattice P] {s t : Setoid X}

theorem atomistic (X : Type*) : IsAtomistic (Setoid X) := by
  apply atoms_detect.mpr
  intro r s h
  apply Setoid.le_def.mpr
  intro x y k
  by_cases n : x = y
  · rw [n]
  exact (collapse_le n).mp (h _ (atom_collapse _) ((collapse_le n).mpr k))

theorem coatomistic (X : Type*) : IsCoatomistic (Setoid X) := by
  apply coatoms_detect.mpr
  intro r s h
  apply Setoid.le_def.mpr
  intro x y k
  by_contra n
  have a := coatom_iff.mpr ⟨visible.mpr ⟨x,y,separates n⟩,narrow_question _⟩
  exact separates n (h _ a (recognizes s x) k)

variable (e : E ≃ Slot X)

def apart (r : Setoid X) : Set E := {d | ¬collapse (e d) ≤ r}

theorem apart_at {x y : X} (n : x ≠ y) (r : Setoid X) :
    link e n ∈ apart e r ↔ ¬r x y := by
  rw [apart,Set.mem_setOf_eq,link,e.apply_symm_apply,collapse_le]

theorem apart_le (s t : Setoid X) : apart e t ⊆ apart e s ↔ s ≤ t := by
  refine ⟨fun h => ?_,fun h _ k i => k (i.trans h)⟩
  apply Setoid.le_def.mpr
  intro x y k
  by_cases n : x = y
  · rw [n]
  exact by_contra fun m => (apart_at e n s).mp (h ((apart_at e n t).mpr m)) k

theorem apart_injective : Function.Injective (apart e) := fun _ _ k =>
  le_antisymm ((apart_le e _ _).mp k.ge) ((apart_le e _ _).mp k.le)

theorem apart_question (S : Set X) : apart e (questionOf S) = front e S := by
  ext d
  apply every_link e _ d
  intro x y n
  rw [apart_at,link_front,asks]

theorem apart_cut (s : Setoid X) :
    apart e s ∈ cuts e ↔ Narrow s := by
  rw [narrow_iff]
  constructor
  · rintro ⟨S,k⟩
    exact ⟨S,apart_injective e ((apart_question e S).trans k)⟩
  rintro ⟨S,rfl⟩
  exact ⟨S,(apart_question e S).symm⟩

theorem apart_generated (s : Setoid X) : apart e s ∈ generated (cuts e) := by
  intro d i
  by_contra h
  apply i
  apply coatoms_detect.mp (coatomistic X)
  intro y k j
  exact by_contra fun n =>
    h ⟨_,(apart_cut e _).mpr (coatom_iff.mp k).2,n,(apart_le e s y).mpr j⟩

theorem generated_iff {A : Set E} :
    A ∈ generated (cuts e) ↔ ∃ s, apart e s = A := by
  refine ⟨fun h => ?_,?_⟩
  · let R := {s : Setoid X | apart e s ⊆ A}
    refine ⟨sInf R,Set.ext fun d => ?_⟩
    constructor
    · intro n
      by_contra k
      exact n (le_sInf fun x p => by_contra fun m => k (p m))
    intro i
    obtain ⟨_,⟨S,rfl⟩,j,k⟩ := h _ i
    rw [← apart_question] at j k
    exact (apart_le e _ _).mpr (sInf_le (show questionOf S ∈ R from k)) j
  rintro ⟨r,rfl⟩
  exact apart_generated _ _

/-- The completion of all cuts recovers all observations, with no
finiteness requirement on the source. -/
def allOrder : Setoid X ≃o Completion (cuts e) :=
  let f := fun s => OrderDual.toDual (⟨apart e s,apart_generated e s⟩ : generated (cuts e))
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f (apart_le e)) (by
    intro a
    obtain ⟨s,h⟩ := (generated_iff e).mp (OrderDual.ofDual a).property
    exact ⟨s,OrderDual.ofDual.injective (Subtype.ext h)⟩)

theorem allOrder_at (s : Setoid X) : (OrderDual.ofDual (allOrder e s)).val = apart e s := rfl

/-- An arbitrary realization of the abstract order by partitions
automatically labels all its atoms. -/
def numbering (f : P ≃o Setoid X) : Atom P ≃ Slot X :=
  ((Equiv.ofBijective f f.bijective).subtypeEquiv (p := IsAtom) (q := IsAtom)
      (fun x => (f.isAtom_iff x).symm)).trans (losses X).symm

theorem numbered (f : P ≃o Setoid X) (a : Atom P) :
    collapse (numbering f a) = f a.val := by
  let i : Atom (Setoid X) := ⟨f a.val,(f.isAtom_iff _).mpr a.property⟩
  exact congrArg Subtype.val ((losses X).apply_symm_apply i)

theorem plot_apart (f : P ≃o Setoid X) (x : P) :
    plot x = apart (numbering f) (f x) := by
  ext a
  change (¬a.val ≤ x) ↔ ¬collapse (numbering f a) ≤ f x
  rw [numbered,f.le_iff_le]

theorem table (f : P ≃o Setoid X) : records P = cuts (numbering f) := by
  ext A
  constructor
  · rintro ⟨x,k,rfl⟩
    rw [plot_apart f x,apart_cut,← top_or_coatom,f.isCoatom_iff]
    rcases k with rfl|k
    · exact Or.inl f.map_top
    exact Or.inr k
  rintro ⟨S,rfl⟩
  obtain ⟨x,h⟩ := f.surjective (questionOf S)
  refine ⟨x,?_,by rw [plot_apart f x,h,apart_question]⟩
  have k := top_or_coatom.mpr (narrow_question S)
  rw [← h,f.isCoatom_iff] at k
  exact k.imp_left fun i => f.injective (i.trans f.map_top.symm)

#print axioms atomistic
#print axioms coatomistic
#print axioms apart_le
#print axioms apart_cut
#print axioms generated_iff
#print axioms allOrder
#print axioms numbered
#print axioms plot_apart
#print axioms table

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
