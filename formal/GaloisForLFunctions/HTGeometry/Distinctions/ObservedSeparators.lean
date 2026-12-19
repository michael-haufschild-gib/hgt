import GaloisForLFunctions.HTGeometry.Distinctions.OutsideConnections

/-!
# Recovering observed separators from local tests

For any region which is covered but never seen in full, find a
partition into two smaller regions meeting on an observed set.
The two sides contain all the views, restricted to the region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {x y a b j : I} {W U : Set I}

def Splits (H : Set (Set I)) (S : Set I) :=
  ∃ A ⊂ S, ∃ B ⊂ S, A ∪ B = S ∧ A ∩ B ∈ observed H ∧
    ∀ D ∈ H, D ∩ S ⊆ A ∨ D ∩ S ⊆ B

def Decomposable (H : Set (Set I)) :=
  ∀ S ⊆ ⋃₀ H, S ∈ observed H ∨ Splits H S

theorem uncovered (c : Conformal H) (n : S ∉ observed H) :
    ∃ x ∈ S, ∃ y ∈ S, ¬together H x y := by
  by_contra p
  exact n (c S fun i a j b => by_contra fun v => p ⟨i,a,j,b,v⟩)

theorem observed_self (v : S ⊆ ⋃₀ H) (t : x ∈ S) : together H x x := by
  obtain ⟨A,a,k⟩ := v t
  exact ⟨A,a,k,k⟩

theorem separators (c : Conformal H) (g : Orientable H) : Decomposable H := by
  intro S v
  by_cases n : S ∈ observed H
  · exact Or.inl n
  right
  obtain ⟨x,l,y,m,f⟩ := uncovered c n
  let W := {i ∈ S | ¬together H x i}
  let D := fringe H W y
  let B := {i ∈ S | ∃ j ∈ D, together H j i}
  have yD : y ∈ D := fringe_in (show y ∈ W from ⟨m,f⟩)
  have b : D ⊆ B := fun i t => ⟨t.1.1,i,t,observed_self v t.1.1⟩
  have sx : x ∉ B := by
    rintro ⟨_,i,t,h⟩
    exact t.1.2 h.swap
  have edge (i : I) (t : i ∈ (S \ D) ∩ B) : together H x i := by
    by_contra p
    obtain ⟨j,u,h⟩ := t.2.2
    exact t.1.2 (fringe_next u (show i ∈ W from ⟨t.1.1,p⟩) h)
  refine ⟨S \ D,⟨fun _ t => t.1,fun q => (q m).2 yD⟩,B,
    ⟨fun _ t => t.1,fun q => sx (q l)⟩,?_,c _ ?_,?_⟩
  · ext i
    change ((i ∈ S ∧ i ∉ D) ∨ i ∈ B) ↔ i ∈ S
    refine ⟨fun t => t.elim And.left And.left,fun h => ?_⟩
    by_cases p : i ∈ D
    · exact Or.inr (b p)
    exact Or.inl ⟨h,p⟩
  · intro a h d k
    obtain ⟨i,p,r⟩ := h.2.2
    obtain ⟨j,q,t⟩ := k.2.2
    have e : Linked H W i j := fun _ w => (p.2 _ w).symm.trans (q.2 _ w)
    exact g.closes (edge _ h) (edge _ k) (fun _ u => u.2) p.1 q.1 e r t
  intro A a
  by_cases p : ∃ i ∈ A, i ∈ D
  · obtain ⟨i,u,t⟩ := p
    exact Or.inr fun _ h => ⟨h.2,i,t,A,a,u,h.1⟩
  exact Or.inl fun _ h => ⟨h.2,fun t => p ⟨_,h.1,t⟩⟩

#print axioms uncovered
#print axioms separators

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
