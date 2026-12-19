import GaloisForLFunctions.HTGeometry.Distinctions.BranchHierarchy

/-!
# The local observations of a hierarchy form a tree

The parent is recovered from a repeated exterior, or from the
level of a shared interior block. An exterior can never be an
interior. Hence there is no repeated block, and complement gives
the edges of the hierarchy.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations.Blocks

open Records Laws

namespace Hierarchy

variable {X : Type*} {L : ℕ → Setoid X} {n m : ℕ} {x y z : X}
namespace Splits
variable (h : Splits L)
include h

theorem no_mixing (n m : ℕ) (x y : X) : (cell (L n) x)ᶜ ≠ cell (L (m+1)) y := by
  intro e
  by_cases k : L 0 x y
  · obtain ⟨z,u⟩ := h.away x
    have i : z ∈ (cell (L n) x)ᶜ := fun v => u (h.mono (Nat.zero_le _) v)
    rw [e] at i
    exact u ((L 0).trans k (h.mono (Nat.zero_le (m+1)) (show L (m+1) y z from i)))
  apply (h.2.2 y (Nat.zero_lt_succ m)).not_ge
  intro z i
  change z ∈ cell (L (m+1)) y
  rw [← e]
  exact fun j => k ((L 0).trans (h.mono (Nat.zero_le n) (show L n x z from j)) ((L 0).symm i))

theorem same_parent (e : cell (L n) x = cell (L m) y) :
    n = m ∧ L n x y := by
  have w : L n x y := (show y ∈ cell (L n) x by rw [e]; exact self _ _)
  exact ⟨(h.2.2 y).injective ((cell_eq w).symm.trans e),w⟩

theorem simple : Simple (tree L) := by
  rintro _ ⟨n,x,rfl⟩ _ ⟨m,y,rfl⟩ z e
  by_cases i : L n x z
  · rw [h.inside i] at e
    by_cases j : L m y z
    · rw [h.inside j] at e
      have g := Nat.succ.inj ((h.2.2 z).injective e)
      subst m
      exact vertex_eq ((L n).trans i ((L n).symm j))
    rw [outside j] at e
    exact (h.no_mixing m n y z e.symm).elim
  rw [outside i] at e
  by_cases j : L m y z
  · rw [h.inside j] at e
    exact (h.no_mixing n m x z e).elim
  rw [outside j] at e
  obtain ⟨rfl,g⟩ := h.same_parent (compl_injective e)
  exact vertex_eq g

theorem forest : Forest (tree L) := by
  refine ⟨h.simple,?_,?_⟩
  · rintro _ ⟨n,x,rfl⟩; exact h.proper n x
  rintro _ ⟨_,⟨n,x,rfl⟩,y,rfl⟩
  exact h.complement n x y

theorem exact : Exact (fill (tree L)) := h.forest.exact

theorem different : fill (tree L) ≠ binary X := by
  intro e
  obtain ⟨x,_,_⟩ := visible.mp h.1
  exact h.proper 0 x (show vertex L 0 x ∈ binary X by rw [← e]; exact .inl (vertex_mem L 0 x))

/-- Every refinement step is an edge of the intrinsic forest. -/
theorem branch (n : ℕ) (x : X) :
    Edge (tree L) (vertex L n x) (vertex L (n+1) x) (cell (L (n+1)) x) :=
  ⟨vertex_mem _ _ _,vertex_mem _ _ _,⟨x,h.inside ((L n).refl x)⟩,h.back _ _⟩

theorem across {x y : X} (m : ¬L 0 x y) :
    Edge (tree L) (vertex L 0 x) (vertex L 0 y) (cell (L 0) y) :=
  ⟨vertex_mem _ _ _,vertex_mem _ _ _,(h.root (fun j => m ((L 0).symm j))) ▸ h.back _ _,h.back _ _⟩

theorem point_ray (n : ℕ) (x : X) :
    (h.forest.ray ⟨_,vertex_mem L 0 x⟩ x n).val = vertex L n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [h.forest.step]
    have q := h.forest.advances x (h.forest.ray ⟨_,vertex_mem L 0 x⟩ x n)
    have t := q.2.2.2
    rw [ih,h.inside ((L n).refl x)] at t
    exact h.simple.eq q.2.1 (vertex_mem L _ _) t (h.back _ _)

theorem point_region (n : ℕ) (x : X) :
    h.forest.region ⟨_,vertex_mem L 0 x⟩ x n = cell (L (n+1)) x := by
  rw [Forest.region,h.point_ray,h.inside ((L n).refl _)]

end Splits

#print axioms Splits.no_mixing
#print axioms Splits.simple
#print axioms Splits.forest
#print axioms Splits.exact
#print axioms Splits.different
#print axioms Splits.branch
#print axioms Splits.across
#print axioms Splits.point_ray
#print axioms Splits.point_region

end Hierarchy

end Observations.Blocks

end GaloisForLFunctions.HTGeometry.Distinctions
