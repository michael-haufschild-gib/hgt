import GaloisForLFunctions.HTGeometry.UniformObservations.Inventory

/-!
# A labels-only test of simultaneous realizability

Forget the labels of all readings identifying a particular pair. A conclusion
is forced if every possible common refinement still refines it. On putting
the labels back, there can be additional pairs identified by this inference.
There are no additional pairs exactly for the simultaneous realizations.
No joint closure or transitivity of the family is imposed on the candidates.
-/

open Finset
open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations

variable {X : Type*} {C : Set (Setoid X)} {R S P : Setoid X}

def Represents (C : Set (Setoid X)) : Prop :=
  (∀ R ∈ C, Anonymous R) ∧ (∀ R, Anonymous R → ∃ S ∈ C, Relabels R S)

/-- Logical consequence after forgetting the point labels on the observations. -/
def Consequence (C : Set (Setoid X)) (x y : X) (R : Setoid X) : Prop :=
  ∀ P, Anonymous P → (∀ Q ∈ C, Q x y → CanRefine P Q) → CanRefine P R

/-- Forgetting labels and making all valid inferences adds no identifications. -/
def Exact (C : Set (Setoid X)) : Prop :=
  ∀ R ∈ C, ∀ x y, Consequence C x y R → R x y

theorem CanRefine.trans (h : CanRefine P R) (k : CanRefine R S) : CanRefine P S := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.trans f, fun _ _ r => hf _ _ (he _ _ r)⟩

theorem Exact.lift (h : Exact C) (hr : R ∈ C) (hs : S ∈ C) (k : CanRefine R S) :
    R ≤ S :=
  Setoid.le_def.mpr fun {x y} p =>
    h S hs x y (fun _ _ all => (all R hr p).trans k)

variable [Fintype X] [Nonempty X]

theorem Complete.exact (h : Complete C) : Exact C := by
  intro R hr x y force
  obtain ⟨mem, xy, least⟩ := h.least x y
  have ref := force _ (h.1 _ mem)
    (fun Q hq q => ⟨Equiv.refl _, fun _ _ p => Setoid.le_def.mp (least Q hq q) p⟩)
  exact Setoid.le_def.mp (h.2.2.1 _ mem R hr ref) xy

/-- Coherence of inference implies all simultaneous symmetries and all joint tests. -/
theorem simultaneous_iff_exact (C : Set (Setoid X)) :
    Simultaneous C ↔ Represents C ∧ Exact C := by
  rw [simultaneous_iff]
  constructor
  · exact fun c => ⟨⟨c.1, c.2.1⟩, c.exact⟩
  · rintro ⟨⟨test, cover⟩, closed⟩
    refine ⟨test, cover, fun _ hr _ hs => closed.lift hr hs, ?_⟩
    intro A ha B hb
    obtain ⟨i, hA⟩ := (anonymous_iff A).mp (test _ ha)
    obtain ⟨j, hB⟩ := (anonymous_iff B).mp (test _ hb)
    obtain ⟨R, u⟩ := exists_uniform (dvd_trans (Nat.gcd_dvd_left i j) hA.dvd_card)
    obtain ⟨S, hs, e⟩ := cover R u.anonymous
    have hS := e.uniform u
    have l : S ≤ A := closed.lift hs ha ((canRefine_iff hS hA).mpr (Nat.gcd_dvd_left _ _))
    have r : S ≤ B := closed.lift hs hb ((canRefine_iff hS hB).mpr (Nat.gcd_dvd_right _ _))
    have lower : A ⊓ B ≤ S := by
      apply Setoid.le_def.mpr
      intro x y xy
      apply closed _ hs x y
      intro D hd all
      obtain ⟨d, hD⟩ := (anonymous_iff D).mp hd
      exact (canRefine_iff hD hS).mpr (Nat.dvd_gcd
        ((canRefine_iff hD hA).mp (all A ha xy.1))
        ((canRefine_iff hD hB).mp (all B hb xy.2)))
    rwa [le_antisymm lower (le_inf l r)]

/-- The inferred cell contains all the alternatives of the measured cell. -/
def inferred (C : Set (Setoid X)) (R : Setoid X) (x : X) : Finset X :=
  univ.filter fun y => Consequence C x y R

omit [Nonempty X] in
theorem cell_subset_inferred (hr : R ∈ C) (x : X) :
    cell R x ⊆ inferred C R x := by
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, fun _ _ all => all R hr (mem_cell.mp hy)⟩

omit [Nonempty X] in
theorem inferred_iff (C : Set (Setoid X)) :
    Exact C ↔ ∀ R ∈ C, ∀ x, (inferred C R x).card = (cell R x).card := by
  constructor
  · intro h R hr x
    have rev : inferred C R x ⊆ cell R x :=
      fun y hy => mem_cell.mpr (h _ hr _ _ (mem_filter.mp hy).2)
    rw [Subset.antisymm rev (cell_subset_inferred hr x)]
  · intro all R hr x y c
    have eq := eq_of_subset_of_card_le (cell_subset_inferred hr x) (all R hr x).le
    apply mem_cell.mp
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _, c⟩

/-- Unconditional existence, and the law of every exact presentation. -/
theorem from_consequences (X : Type*) [Fintype X] [Nonempty X] :
    (∃ C : Set (Setoid X), Represents C ∧ Exact C) ∧
    ∀ C : Set (Setoid X), Represents C → Exact C → ∀ x, multiplicity C x = Shape.distribution X := by
  obtain ⟨C, c⟩ := complete_exists X
  exact ⟨⟨C, ⟨c.1, c.2.1⟩, c.exact⟩, fun _ r e =>
    Shape.realized ((simultaneous_iff_exact _).mpr ⟨r, e⟩)⟩

#print axioms simultaneous_iff_exact
#print axioms inferred_iff
#print axioms from_consequences

end GaloisForLFunctions.HTGeometry.UniformObservations
