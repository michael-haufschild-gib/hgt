import GaloisForLFunctions.HTGeometry.Distinctions.OrderExtremes

/-!
# Reconstructing an order from its extreme incidences

Record the atoms incompatible with lying below a given element.
Keep the records of the coatoms and the blank. If both extremes
generate the order, the full order is recovered by taking all unions
of records and reversing inclusion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

variable {P Q E : Type*} [CompleteLattice P] [CompleteLattice Q]

theorem atoms_detect : IsAtomistic P ↔
    ∀ x y : P, (∀ a, IsAtom a → a ≤ x → a ≤ y) → x ≤ y := by
  constructor
  · intro d x y h
    obtain ⟨s,w,g⟩ := IsAtomistic.isLUB_atoms x
    exact w.2 (fun _ i => h _ (g _ i) (w.1 i))
  intro k
  exact ⟨fun x => ⟨{a | IsAtom a ∧ a ≤ x},
    ⟨fun _ i => i.2,fun _ w => k _ _ (fun _ a b => w ⟨a,b⟩)⟩,fun _ i => i.1⟩⟩

theorem coatoms_detect : IsCoatomistic P ↔
    ∀ x y : P, (∀ a, IsCoatom a → y ≤ a → x ≤ a) → x ≤ y := by
  constructor
  · intro d x y h
    obtain ⟨s,w,g⟩ := IsCoatomistic.isGLB_coatoms y
    exact w.2 (fun _ i => h _ (g _ i) (w.1 i))
  intro k
  exact ⟨fun x => ⟨{a | IsCoatom a ∧ x ≤ a},
    ⟨fun _ i => i.2,fun _ w => k _ _ (fun _ a b => w ⟨a,b⟩)⟩,fun _ i => i.1⟩⟩

theorem atoms_transfer (f : P ≃o Q) (h : IsAtomistic Q) : IsAtomistic P := by
  apply atoms_detect.mpr
  intro x y k
  apply f.le_iff_le.mp
  apply atoms_detect.mp h
  intro a
  obtain ⟨p,rfl⟩ := f.surjective a
  exact fun i j => f.le_iff_le.mpr (k p ((f.isAtom_iff _).mp i) (f.le_iff_le.mp j))

theorem coatoms_transfer (f : P ≃o Q) (h : IsCoatomistic Q) : IsCoatomistic P := by
  apply coatoms_detect.mpr
  intro x y k
  apply f.le_iff_le.mp
  apply coatoms_detect.mp h
  intro a
  obtain ⟨p,rfl⟩ := f.surjective a
  exact fun i j => f.le_iff_le.mpr (k p ((f.isCoatom_iff _).mp i) (f.le_iff_le.mp j))

abbrev Atom (P : Type*) [CompleteLattice P] := {a : P // IsAtom a}

def plot (x : P) : Set (Atom P) := {a | ¬a.val ≤ x}

def records (P : Type*) [CompleteLattice P] :=
  {D | ∃ x : P, (x = ⊤ ∨ IsCoatom x) ∧ plot x = D}

theorem plot_le {x y : P} (l : x ≤ y) : plot y ⊆ plot x :=
  fun _ k p => k (p.trans l)

theorem plot_iff (d : IsAtomistic P) (x y : P) : plot y ⊆ plot x ↔ x ≤ y :=
  ⟨fun h => atoms_detect.mp d x y (fun a i k => by_contra fun q =>
    h (show (⟨a,i⟩ : Atom P) ∈ plot y from q) k),plot_le⟩

theorem plot_top : plot (⊤ : P) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ i => i le_top

theorem empty_record (P : Type*) [CompleteLattice P] : ∅ ∈ records P :=
  ⟨_,.inl rfl,plot_top⟩

/-- The union closure, including the empty union. -/
def generated (C : Set (Set E)) : Set (Set E) :=
  {A | ∀ d ∈ A, ∃ r ∈ C, d ∈ r ∧ r ⊆ A}

abbrev Completion (C : Set (Set E)) := (↥(generated C))ᵒᵈ

theorem plot_generated (d : IsCoatomistic P) (x : P) : plot x ∈ generated (records P) := by
  intro a n
  by_contra l
  apply n
  apply coatoms_detect.mp d
  intro y k h
  exact by_contra fun m => l ⟨_,⟨y,.inr k,rfl⟩,m,plot_le h⟩

theorem plot_surjective {A : Set (Atom P)} (g : A ∈ generated (records P)) :
    ∃ x : P, plot x = A := by
  let T := {x : P | plot x ⊆ A}
  refine ⟨sInf T,Set.ext fun d => ?_⟩
  constructor
  · intro n
    by_contra k
    exact n (le_sInf fun x p => by_contra fun m => k (p m))
  intro i
  obtain ⟨_,⟨x,_,rfl⟩,p,k⟩ := g _ i
  exact plot_le (sInf_le (show x ∈ T from k)) p

/-- No coordinates are involved in the recovery map. -/
def completeOrder (d : IsAtomistic P) (h : IsCoatomistic P) : P ≃o Completion (records P) :=
  let f := fun x => OrderDual.toDual (⟨plot x,plot_generated h x⟩ : generated (records P))
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f (plot_iff d)) (by
    intro a
    obtain ⟨x,g⟩ := plot_surjective (OrderDual.ofDual a).property
    exact ⟨x,OrderDual.ofDual.injective (Subtype.ext g)⟩)

theorem complete_at (d : IsAtomistic P) (h : IsCoatomistic P) (x : P) :
    (OrderDual.ofDual (completeOrder d h x)).val = plot x := rfl

#print axioms atoms_detect
#print axioms coatoms_detect
#print axioms atoms_transfer
#print axioms coatoms_transfer
#print axioms plot_iff
#print axioms plot_generated
#print axioms plot_surjective
#print axioms completeOrder
#print axioms complete_at

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
