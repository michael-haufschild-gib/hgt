import GaloisForLFunctions.HilbertMetric.Kernels.DiagramDirections
import GaloisForLFunctions.HilbertMetric.Kernels.CommonContact

/-!
# Which polynomial transitions come from algebras?

For a prescribed coherent diagram the test is a single direction.
If the maps transport the diagonal unit by the specified powers,
the same matrices occur between unital subalgebras on exactly the
given sites, at twice the common precision. Every such realization
forces the condition on the unit.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι] {d : κ → κ → ℕ} {S : κ → κ → PolyMatrix ι ι}

namespace Diagram

open Contact

/-- A tuple of actual embedded algebras, with each common jet available. -/
def AlgebraRealization (m : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) :=
  ∃ A : κ → Subalgebra ℝ (Orders ι m),
    (∀ i u, (fun _ : ι => u) ∈ A i) ∧
    Carries d S (fun i => frame m (liftLaw (A i)))

theorem needed {m : ℕ} (h : AlgebraRealization m d S) : Coherent d S 1 := by
  obtain ⟨A,_,ha⟩ := h
  have hu (i : κ) : C ∘ (1:ι → ℝ) ∈ liftLaw (A i) := by
    rw [ones_constant,lifted,map_one]
    exact (A i).one_mem
  rw [← ones_constant]
  exact fun i j => fixed_transfer (ha i j) (hu i) (hu j)

theorem padded (N : ℕ) (d : κ → κ → ℕ) (S : κ → κ → PolyMatrix ι ι) (i : κ) :
    AlgebraMetric (metric (2*N) (pad N (solution N d S i))) := by
  apply (algebra_metric (Contact.depth LinearMap.id (solution_depth _ _ _ _))).mpr
  exact ⟨includes_base _ _ _ 1,fun _ hx _ hy => closed (solution_depth _ _ _ _) hx hy⟩

theorem padded_carries [Nonempty ι] (h : Diagram N d S) (hu : Coherent d S 1) :
    Carries d S (fun i => frame (2*N) (pad N (solution N d S i))) := by
  have he (i : κ) : frame (2*N) (pad N (solution N d S i)) =
      frame N (pad N (⊤:Family ι)) * frame N (solution N d S i) := by
    rw [two_mul,pad_frame (solution_depth _ _ _ _) (h.unit.mp hu i)]
  rw [funext he]
  exact h.full _

theorem algebras [Nonempty ι] (h : Diagram N d S) :
    AlgebraRealization (2*N) d S ↔ Coherent d S 1 := by
  refine ⟨needed,fun hu => ?_⟩
  choose A ha he using fun i => (recover_law (Contact.depth LinearMap.id
    (solution_depth N d S i))).mp (padded N d S i)
  refine ⟨A,ha,?_⟩
  simp only [he]
  exact h.padded_carries hu

theorem some_algebras [Nonempty ι] (h : Diagram N d S) :
    (∃ m, AlgebraRealization m d S) ↔ Coherent d S 1 :=
  ⟨fun ⟨_,ha⟩ => needed ha,fun hu => ⟨_,h.algebras.mpr hu⟩⟩

end Diagram

end
end HilbertMetric.PolynomialFrame
