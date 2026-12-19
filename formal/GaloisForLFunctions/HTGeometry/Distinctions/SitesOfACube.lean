import GaloisForLFunctions.HTGeometry.Distinctions.NoIntermediateSize

/-!
# Unlabelled groups intrinsic to a binary cube

Each group of sites is reversed as a unit. A group can be read off
from agreements on the support, without knowing the base vertex.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset Gap

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
  {P Q : Set (Set V)} {A B C : Set V} {i j : V}
  {x y o : Finset V} {z : Finset V → ℤ}
  {D E : Set P} {a b : ℤ}

/-- Agreement in the binary table of all subsets. -/
def probe (i : V) : Setoid (Finset V) where
  r x y := i ∈ x ↔ i ∈ y
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩

/-- Unlabelled groups of copies. Unused sites are permitted. -/
def Packing (P : Set (Set V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ A, i ∈ B → A = B

def moving (D : Set P) (i : V) : Prop :=
  ∃ u ∈ D, i ∈ u.val

/-- Reverse all answers in selected groups from a base row. -/
def vertex (o : Finset V) (D : Set P) : Finset V :=
  univ.filter fun i => (i ∈ o ↔ ¬moving D i)

theorem changed (o : Finset V) (D : Set P) (i : V) :
    probe i o (vertex o D) ↔ ¬ moving D i := by
  change (i ∈ o ↔ i ∈ vertex o D) ↔ _
  simp only [vertex,mem_filter,mem_univ,true_and]
  tauto

theorem initial (o : Finset V) (P : Set (Set V)) : vertex o (∅ : Set P) = o := by
  apply Finset.ext
  intro i
  exact ((changed o _ i).mpr (by simp [moving]) : i ∈ o ↔ _).symm

omit [Fintype V] [DecidableEq V] in
theorem Packing.member (p : Packing P) (D : Set P) (u : P) (h : i ∈ u.val) :
    moving D i ↔ u ∈ D := by
  refine ⟨?_, fun b => ⟨u,b,h⟩⟩
  rintro ⟨w,l,s⟩
  exact (show w = u from Subtype.ext (p.2 _ w.property _ u.property _ s h)) ▸ l

theorem Packing.injective (p : Packing P) (o : Finset V) :
    Function.Injective (vertex o : Set P → Finset V) := by
  intro D E e
  apply Set.ext
  intro u
  obtain ⟨i,h⟩ := p.1 _ u.property
  rw [← p.member D _ h,← p.member E _ h,← not_iff_not,← changed o D i,
    ← changed o E i,e]

theorem Packing.agree (p : Packing P) (o : Finset V) (D E : Set P) (u : P) (h : i ∈ u.val) :
    probe i (vertex o D) (vertex o E) ↔ (u ∈ D ↔ u ∈ E) := by
  change (i ∈ vertex o D ↔ i ∈ vertex o E) ↔ _
  simp only [vertex,mem_filter,mem_univ,true_and,p.member _ _ h]
  tauto

/-- Geometry obtained by retaining the positions of the nonzero weights. -/
def diagram (z : Finset V → ℤ) : Set (Set V) :=
  {B | ∃ i, ¬ Silent probe z i ∧ B = {j | SameReading probe z i j}}

theorem Packing.recover (p : Packing P)
    (e : occupied z = Set.range (vertex o : Set P → Finset V)) :
    diagram z = P := by
  have row (D : Set P) : vertex o D ∈ occupied z := by rw [e]; exact ⟨D,rfl⟩
  have diff {i : V} (u : P) (h : i ∈ u.val) : ¬ Silent probe z i := by
    intro s
    have r := (p.agree o ∅ {u} u h).mp (s _ (row _) _ (row _))
    exact r.mpr rfl
  have same {i : V} (u : P) (h : i ∈ u.val) :
      {j | SameReading probe z i j} = u.val := by
    apply Set.ext
    intro j
    change SameReading probe z i j ↔ _
    constructor
    · intro g
      by_contra b
      have t : ¬ moving ({u} : Set P) j := by
        rintro ⟨w,r,l⟩
        change w = u at r
        subst w
        exact b l
      have m : o ∈ occupied z := by simpa only [initial] using row ∅
      have r := (g _ m _ (row {u})).mpr ((changed o {u} j).mpr t)
      exact (changed o {u} i).mp r ⟨u,rfl,h⟩
    intro l x a y b
    rw [e] at a b
    obtain ⟨D,rfl⟩ := a
    obtain ⟨E,rfl⟩ := b
    rw [p.agree o D E u h,p.agree o D E u l]
  apply Set.ext
  intro B
  constructor
  · rintro ⟨i,t,rfl⟩
    obtain ⟨u,g⟩ : ∃ u : P, i ∈ u.val := by
      by_contra n
      apply t
      intro x a y b
      rw [e] at a b
      obtain ⟨D,rfl⟩ := a
      obtain ⟨E,rfl⟩ := b
      have k (S : Set P) : probe i o (vertex o S) :=
        (changed o S i).mpr fun ⟨u,_,l⟩ => n ⟨u,l⟩
      exact (probe _).trans ((probe _).symm (k D)) (k E)
    rw [same u g]
    exact u.property
  intro t
  obtain ⟨i,g⟩ := p.1 _ t
  exact ⟨i,diff ⟨B,t⟩ g,(same ⟨B,t⟩ g).symm⟩

#print axioms changed
#print axioms initial
#print axioms Packing.member
#print axioms Packing.injective
#print axioms Packing.agree
#print axioms Packing.recover

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
