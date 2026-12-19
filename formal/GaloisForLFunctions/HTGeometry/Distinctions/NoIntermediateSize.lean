import GaloisForLFunctions.HTGeometry.Distinctions.IntegerPopulationGap

/-!
# Minimum size without a specified first detector

The absence of all lower-order distinctions and a
small total variation already imply the existence of
a chart attaining equality. The chart can be found
inside any detecting set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


theorem Quiet.any_minimum (l : Quiet F z d) (s : small z d) (b : Essential F z A) :
    A.ncard = d := by
  have u := (b.occupied_size).trans (volume_size z)
  have a : d ≤ A.ncard := le_of_not_gt fun e => l _ b.finite e b.1
  apply le_antisymm _ a
  by_contra n
  have k := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show d+1 ≤ A.ncard by omega)).trans u
  rw [pow_succ] at k
  unfold small at s
  omega

theorem Quiet.minimum_inside (l : Quiet F z d) (s : small z d) (b : Detects F z B) :
    ∃ A ⊆ B, A.ncard = d ∧ Exact F z A := by
  obtain ⟨A,p,f,t⟩ := b.reduce
  have g := l.any_minimum s t
  exact ⟨A,p,g,f,g.symm ▸ l,t.1⟩

theorem any_order (l : Quiet F z d) (s : small z d) (u : SeparateOn F (occupied z))
    (b : Detects F z B) :
    ∃ A ⊆ B, A.ncard = d ∧ Tight F z A ∧ volume z = 2^d ∧
      ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  obtain ⟨A,p,e,t⟩ := l.minimum_inside s b
  obtain ⟨g,w,k⟩ := rigidity t (e.symm ▸ s) u
  exact ⟨_,p,e,g,w.trans (congrArg (fun n : ℕ => 2^n) e),k⟩

theorem Quiet.all (l : Quiet F z d) (s : small z d) (u : SeparateOn F (occupied z))
    (n : z ≠ 0) :
    ∃ A, A.ncard = d ∧ Tight F z A ∧ volume z = 2^d ∧
      ∀ x ∈ occupied z, (z x).natAbs = 1 := by
  obtain ⟨x,a⟩ : (occupied z).Nonempty :=
    by_contra fun e => n (funext fun x => by_contra fun p => e ⟨x,p⟩)
  have b : Detects F z Set.univ := detects_one (x := x)
    (fun y m t => u _ a _ m fun i => t i (Set.mem_univ _)) a
  obtain ⟨A,_,g⟩ := any_order l s u b
  exact ⟨A,g⟩

theorem Quiet.gap (l : Quiet F z d) (u : SeparateOn F (occupied z)) (n : z ≠ 0) :
    volume z = 2^d ∨ 3*2^d ≤ 2*volume z := by
  by_cases s : small z d
  · obtain ⟨_,_,_,e,_⟩ := l.all s u n
    exact .inl e
  exact .inr (le_of_not_gt s)


#print axioms Quiet.any_minimum
#print axioms Quiet.minimum_inside
#print axioms any_order
#print axioms Quiet.all
#print axioms Quiet.gap

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
