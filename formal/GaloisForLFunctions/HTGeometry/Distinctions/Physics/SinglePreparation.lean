import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.Preparation
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarInverse

/-!
# One prepared state for every finite spectrum on given labels

A single state can retain every distinction made with arbitrary populations.
At finite order its populations may have integer ratios. At all orders the
initial positive weights may lie in any open box before normalization.
These results refer to exact completed values.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Scalar

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Uniform over the underlying energy tables. -/
def UniversalAt (w : X → ℝ) (m : ℕ) :=
  ∀ E F : X → ℝ, SameLimit E F w m ↔ ∀ v, Preparation v → SameLimit E F v m

theorem universal_normalize {w : X → ℝ} {m : ℕ}
    (hw : ∀ i, 0 < w i) (s : Separating w m) : UniversalAt (normalize w) m := by
  intro E F
  rw [same_limit_normalize hw,same_limit_eval,populations_iff]
  exact ⟨s _ _,fun a => by rw [a]⟩

/-- For bounded orders, one fixed state with rational populations suffices. -/
theorem integer_ratios (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] (N : ℕ) :
    ∃ w : X → ℕ, (∀ i, 0 < w i) ∧ Preparation (normalize (fun i => (w i : ℝ))) ∧
      ∀ m ≤ N, UniversalAt (normalize (fun i => (w i : ℝ))) m := by
  obtain ⟨w,h,s⟩ := integer_preparation X N
  have p (i : X) : 0 < (w i : ℝ) := Nat.cast_pos.mpr (h i)
  exact ⟨w,h,normalized p,fun m a => universal_normalize p (s m a)⟩

/-- One fixed state at all orders. The initial weights before normalization
can be confined to an arbitrarily small positive open box. -/
theorem universal_box (a b : X → ℝ) (low : ∀ i, 0 ≤ a i) (d : ∀ i, a i < b i) :
    ∃ w : X → ℝ, (∀ i, a i < w i ∧ w i < b i) ∧ Preparation (normalize w) ∧
      ∀ m, UniversalAt (normalize w) m := by
  obtain ⟨w,h,s⟩ := box_preparation a b d
  have p (i : X) : 0 < w i := (low i).trans_lt (h i).1
  exact ⟨w,h,normalized p,fun m => universal_normalize p (s m)⟩

/-- For this one preparation the full sequence of limits is a complete
invariant of the common reflection class of the relation lattice. -/
theorem single_preparation (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X] :
    ∃ w : X → ℝ, Preparation w ∧ ∀ E F : X → ℝ, (∀ m, SameLimit E F w m) ↔
      ∃ σ, ∀ z, z ∈ projectiveSpectralRelationLattice E ↔
        signed σ z ∈ projectiveSpectralRelationLattice F := by
  obtain ⟨w,_,p,s⟩ := universal_box (fun _ : X => 0) (fun _ => 1) (fun _ => le_rfl)
    (fun _ => zero_lt_one)
  refine ⟨normalize w,p,fun E F => ?_⟩
  rw [← all_moments_iff]
  exact forall_congr' fun m => s m E F

#print axioms integer_ratios
#print axioms universal_box
#print axioms single_preparation

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
