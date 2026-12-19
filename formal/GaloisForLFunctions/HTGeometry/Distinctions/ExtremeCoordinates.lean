import GaloisForLFunctions.HTGeometry.Distinctions.OrderComposition

/-!
# Dual coordinates of the order of experiments

On each side include the trivial extreme. The bottom and its
covers give the questions. The top and the elements it covers
give all possible finite changes. Both constructions commute with
arbitrary isomorphisms of the order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

abbrev FamilyOrder (C : Set (Set I)) := ↥(Catalog C)

def Low {P : Type*} [PartialOrder P] (x : P) :=
  ∀ y, y ≤ x → y = x ∨ ∀ z, y ≤ z

def High {P : Type*} [PartialOrder P] (x : P) :=
  ∀ y, x ≤ y → y = x ∨ ∀ z, z ≤ y

section Lattice
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem Low.map {x : P} (h : Low x) (f : P ≃o Q) : Low (f x) := by
  intro y
  obtain ⟨z,rfl⟩ := f.surjective y
  intro l
  rcases h z (f.le_iff_le.mp l) with rfl|g
  · exact .inl rfl
  right
  intro u
  obtain ⟨w,rfl⟩ := f.surjective u
  exact f.le_iff_le.mpr (g w)

theorem High.map {x : P} (h : High x) (f : P ≃o Q) : High (f x) := by
  intro y
  obtain ⟨z,rfl⟩ := f.surjective y
  intro l
  rcases h z (f.le_iff_le.mp l) with rfl|g
  · exact .inl rfl
  right
  intro u
  obtain ⟨w,rfl⟩ := f.surjective u
  exact f.le_iff_le.mpr (g w)

def lowMap (f : P ≃o Q) : {x : P // Low x} ≃ {y : Q // Low y} where
  toFun x := ⟨_,x.property.map f⟩
  invFun y := ⟨_,y.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

def highMap (f : P ≃o Q) : {x : P // High x} ≃ {y : Q // High y} where
  toFun x := ⟨_,x.property.map f⟩
  invFun y := ⟨_,y.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

end Lattice

theorem high_iff (x : FamilyOrder C) : High x ↔ Point C x.val := by
  refine ⟨fun k => ⟨x.property,fun Q q u => ?_⟩,fun k y w => ?_⟩
  · exact (k ⟨Q,q⟩ u).imp (congrArg Subtype.val) (fun g _ v => g ⟨_,v⟩)
  exact (k.2 _ y.property w).imp Subtype.ext (fun g z => g _ z.property)

section Coordinates
variable (h : Completes C) (a : C.Nonempty)

def ask (p : Bit I) : FamilyOrder C := ⟨_,catalog_response h a p⟩
def atChange (d : Change I) : FamilyOrder C := ⟨_,place h a d.property⟩

include h a in
theorem low_iff (x : FamilyOrder C) : Low x ↔ x.val = ∅ ∨ Irreducible C x.val := by
  have s : ∅ ∈ Catalog C := by rw [← response_zero]; exact catalog_response h a _
  constructor
  · intro k
    by_cases n : x.val = ∅
    · exact .inl n
    refine .inr ⟨x.property,Set.nonempty_iff_ne_empty.mpr n,fun Q q u l => ?_⟩
    rcases k ⟨Q,q⟩ l with e|t
    · exact congrArg Subtype.val e
    exact (u.ne_empty (Set.Subset.antisymm (t ⟨∅,s⟩) (Set.empty_subset _))).elim
  intro v y j
  by_cases g : y.val.Nonempty
  · left
    rcases v with k|m
    · have l : y.val ⊆ x.val := j
      rw [k] at l
      exact (g.mono l).ne_empty rfl |>.elim
    exact Subtype.ext (m.2.2 _ y.property g j)
  right
  intro z
  exact show y.val ⊆ z.val by rw [show y.val = ∅ from by_contra (fun n => g (Set.nonempty_iff_ne_empty.mpr n))]; exact Set.empty_subset _

def questions : Bit I ≃ {x : FamilyOrder C // Low x} := by
  let f : Bit I → {x : FamilyOrder C // Low x} := fun p =>
    ⟨ask h a p,(low_iff h a _).mpr ((recover_question h a).mpr
      ⟨p,rfl,fun _ t => response_injective t⟩)⟩
  refine Equiv.ofBijective f ⟨fun _ _ k =>
    response_injective (congrArg (fun x => x.val.val) k),?_⟩
  intro x
  obtain ⟨p,v,_⟩ := (recover_question h a).mp ((low_iff h a _).mp x.property)
  exact ⟨p,Subtype.ext (Subtype.ext v)⟩

def differences : Change I ≃ {x : FamilyOrder C // High x} := by
  let f : Change I → {x : FamilyOrder C // High x} := fun d =>
    ⟨atChange h a d,(high_iff _).mpr (point h a d.property)⟩
  refine Equiv.ofBijective f ⟨fun d e k => Subtype.ext
    (zone_injective d.property e.property (congrArg (fun x => x.val.val) k)),?_⟩
  intro x
  obtain ⟨d,v,_⟩ := (points h a).mp ((high_iff _).mp x.property)
  exact ⟨d,Subtype.ext (Subtype.ext v)⟩

end Coordinates

#print axioms lowMap
#print axioms highMap
#print axioms high_iff
#print axioms low_iff
#print axioms questions
#print axioms differences

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
