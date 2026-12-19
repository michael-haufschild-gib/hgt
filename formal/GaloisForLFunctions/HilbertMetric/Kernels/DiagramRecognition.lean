import GaloisForLFunctions.HilbertMetric.Kernels.FrameTransitions
import GaloisForLFunctions.HilbertMetric.Kernels.AlgebraTransitions

/-!
# Recognition of the actual transitions between laws

A diagram of bounded shifts and polynomial matrices occurs with each
shift minimal between unital algebras exactly when it transports the
unit by the indicated powers and every matrix remains nonzero at
collision. The bound on the shifts can be half the precision of the
constructed algebras. For linear families the shift bound alone
suffices as a precision.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}
  {L : κ → Family ι} {n : ℕ}

theorem based_transition {A B : Family ι} (h : Depth N A) (k : Depth n B) :
    Based (transition h k) :=
  (based_frame _ _).factor ((based_frame _ _).delay _) (transition_eq h k)

namespace Diagram

/-- The shifts are minimal and S are the resulting matrices. -/
def Realizes (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (L : κ → Family ι)
    (h : ∀ i, Depth n (L i)) :=
  lags L = d ∧ ∀ i j, transition (h i) (h j) = S i j

theorem Realizes.diagram {h : ∀ i, Depth n (L i)} (r : Realizes d S L h)
    (hd : ∀ i j, d i j ≤ N) : Diagram N d S := by
  rcases r with ⟨rfl,hr⟩
  refine ⟨hd,(directed_lags h).1,(directed_lags h).2,?_,?_,?_⟩
  · intro i j
    rw [← hr]
    exact based_transition _ _
  · intro i
    rw [← hr,transition_self]
  · intro i j k
    rw [← hr,← hr,← hr,transition_mul]
    rfl

theorem Realizes.carries {h : ∀ i, Depth n (L i)} (r : Realizes d S L h) :
    Carries d S (fun i => frame n (L i)) := by
  rcases r with ⟨rfl,hr⟩
  intro i j
  rw [← hr]
  exact transition_eq (h i) (h j)

theorem Carries.realizes (h : ∀ i, Depth n (L i))
    (c : Carries d S (fun i => frame n (L i))) (hz : ∀ i j, atScale 0 (S i j) ≠ 0) :
    Realizes d S L h := by
  have e (i j : κ) : lag (L i) (L j) = d i j :=
    le_antisymm (lag_le ((absorbs_iff_divides (h i) (h j) _).mpr ⟨_,c i j⟩))
      ((based_frame _ _).minimal (c i j) (hz i j) (transition_eq (h i) (h j)))
  refine ⟨funext fun i => funext (e i),fun i j => ?_⟩
  exact (transition_unique _ _ (by rw [e];exact c i j)).symm

theorem realizes (h : Diagram N d S) (hz : ∀ i j, atScale 0 (S i j) ≠ 0) :
    Realizes d S (solution N d S) (solution_depth _ _ _) :=
  Carries.realizes _ h.carries hz

theorem realizes_unique {h : ∀ i, Depth n (L i)} (r : Realizes d S L h)
    (hd : ∀ i j, d i j ≤ N) (hs : (⨆ j, L j) = ⊤) :
    L = solution N d S := by
  have e : (⨆ j, columns (frame n (L j))) = ⊤ := by
    simp only [frame_columns (h _)]
    exact hs
  funext i
  have eq := r.carries.unique (r.diagram hd) (fun j => based_frame _ _) e i
  exact (frame_columns (h i)).symm.trans
    ((congrArg columns eq).trans (frame_columns (solution_depth _ _ _ i)))

theorem law_criterion [Nonempty ι] (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) :
    Diagram N d S ∧ Coherent d S 1 ∧ (∀ i j, atScale 0 (S i j) ≠ 0) ↔
      (∀ i j, d i j ≤ N) ∧ ∃ A : κ → Subalgebra ℝ (Orders ι (2*N)),
        ∃ h : ∀ i u, (fun _ : ι => u) ∈ A i,
          Realizes d S (fun i => liftLaw (A i)) (fun i => lift_depth _ (h i)) := by
  constructor
  · rintro ⟨g,hu,hz⟩
    obtain ⟨A,h,c⟩ := g.algebras.mpr hu
    exact ⟨g.bound,A,h,Carries.realizes _ c hz⟩
  · rintro ⟨hd,A,h,r⟩
    refine ⟨r.diagram hd,needed (m := 2*N) ⟨A,h,r.carries⟩,fun i j => ?_⟩
    rw [← r.2 i j]
    apply transition_ne_zero
    rw [lifted,map_one]
    exact (A j).one_mem

end Diagram

end
end HilbertMetric.PolynomialFrame
