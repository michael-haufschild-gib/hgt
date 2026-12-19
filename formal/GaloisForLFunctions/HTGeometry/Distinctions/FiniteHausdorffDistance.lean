import GaloisForLFunctions.HTGeometry.Distinctions.DistanceFromDisagreement

/-!
# Common tests are exactly invariants of finite Hausdorff distance

All the new answers in a one-step enlargement can be
added in just two reports, one for each direction of
disagreement. Iterating proves invariance at finite
distance for arbitrary subsets, including infinite ones.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


variable {P : Set Z → Prop}
variable {n m : ℕ} {D E : Set Z}

theorem absorb (h : D ⊆ U) : D ∪ U = U :=
  Set.Subset.antisymm (Set.union_subset h fun _ t => t) Set.subset_union_right

theorem Common.grow (p : Common f g P) (h : U ⊆ V) (q : V ⊆ near f g U) :
    P U ↔ P V := by
  let S := {x | f x ∈ U ∧ g x ∈ V}
  let R := {x | g x ∈ U ∧ f x ∈ V}
  let M := g '' S ∪ U
  have l : M ⊆ V := Set.union_subset (Set.image_subset_iff.mpr fun _ m => m.2) h
  have a : f '' S ∪ U = U := absorb (Set.image_subset_iff.mpr fun _ m => m.1)
  have b : g '' R ∪ M = M := absorb (Set.image_subset_iff.mpr fun _ m => .inr m.1)
  have c : f '' R ∪ M = V := by
    refine Set.Subset.antisymm
      (Set.union_subset (Set.image_subset_iff.mpr fun _ m => m.2) l) ?_
    intro z t
    obtain ⟨w,r,k⟩ := q t
    rcases k with rfl|⟨x,rfl,rfl⟩|⟨x,rfl,rfl⟩
    · exact .inr (.inr r)
    · exact .inr (.inl ⟨x,⟨r,t⟩,rfl⟩)
    exact .inl ⟨x,⟨r,t⟩,rfl⟩
  have e := p (sample S U)
  have d := p (sample R M)
  rw [at_sample,at_sample,a] at e
  rw [at_sample,at_sample,b,c] at d
  exact e.trans d.symm

theorem Common.enlarge (p : Common f g P) (U V n) :
    P (U ∪ V) ↔ P (ball f g n U ∪ V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k : ball f g n U ⊆ ball f g n U ∪ V := Set.subset_union_left
    refine ih.trans (p.grow ?_ ?_)
    · exact Set.union_subset_union (near_self _ _ _) (fun _ t => t)
    exact Set.union_subset (near_mono _ _ k)
      (Set.subset_union_right.trans (near_self _ _ _))

theorem Common.reach (p : Common f g P) (t : Reach f g U V) : P U ↔ P (U ∪ V) := by
  obtain ⟨n,q⟩ := t
  have l := p.enlarge U ∅ n
  rw [Set.union_empty,Set.union_empty] at l
  have k := p.enlarge U V n
  have w : ball f g n U ∪ V = ball f g n U :=
    Set.Subset.antisymm (Set.union_subset (fun _ t => t) q) Set.subset_union_left
  rw [w] at k
  exact l.trans k.symm

theorem common_iff :
    Common f g P ↔ ∀ U V, Close f g U V → (P U ↔ P V) := by
  refine ⟨fun h U V t => ?_,fun h A => h _ _ (reports_near _ _ _)⟩
  have e : V ∪ U = U ∪ V := Set.ext fun _ => Or.comm
  have q := h.reach t.2
  rw [e] at q
  exact (h.reach t.1).trans q.symm

theorem common_close (f g : X → Z) (U : Set Z) : Common f g (Close f g U) :=
  common_iff.mpr fun _ _ t => ⟨fun p => p.trans t,fun p => p.trans t.symm⟩

theorem same_common :
    Close f g U V ↔ ∀ P, Common f g P → (P U ↔ P V) :=
  ⟨fun t _ h => common_iff.mp h _ _ t,fun p =>
    (p _ (common_close f g U)).mp ⟨Reach.refl _ _ _,Reach.refl _ _ _⟩⟩

#print axioms absorb
#print axioms Common.grow
#print axioms Common.enlarge
#print axioms Common.reach
#print axioms common_iff
#print axioms common_close
#print axioms same_common

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
