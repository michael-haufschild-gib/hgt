import GaloisForLFunctions.HilbertMetric.Kernels.SingleInputs

/-!
# Memory dimension from measured transfers

Sample the two-variable kernel on every pair of distinct controls
and on the diagonal, avoiding reciprocal pairs. The resulting matrix
has rank exactly the codimension of the law.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def axis (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

def samples (N : ℕ) (L : Family ι) (S : Finset ℝ) : Matrix (S × ι) (S × ι) ℝ :=
  Matrix.of fun i j =>
    (axis i.2 ⬝ᵥ axis j.2 -
      axis i.2 ⬝ᵥ (cross N L i.1.val j.1.val *ᵥ axis j.2))/(1-i.1.val*j.1.val)

def Admissible (S : Finset ℝ) := ∀ s ∈ S, ∀ t ∈ S, s*t ≠ 1

theorem samples_gram (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) (i j : S × ι) :
    samples N L S i j = scalar h (singleState h S i) (singleState h S j) :=
  (measured_pair h (hs _ i.1.property _ j.1.property) _ _).symm

theorem sample_columns (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) :
    (samples N L S).col = record h S ∘ singleState h S :=
  funext fun j => funext fun i => samples_gram h hs i j

theorem sample_rank (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) (hn : N ≤ S.card) :
    (samples N L S).rank = loss L := by
  rw [rank_eq_finrank_span_cols,sample_columns h hs,Set.range_comp,← Submodule.map_span,
    single_span h S hn,Submodule.map_top,LinearMap.finrank_range_of_inj (full_record h S hn)]
  rfl

/-- Even a nonsymmetric factorization of the recorded data
needs at least this many state coordinates. -/
theorem size_floor (h : Depth N L) {S : Finset ℝ} (hs : Admissible S) (hn : N ≤ S.card)
    {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (f : M →ₗ[ℝ] (S × ι → ℝ)) (u : S × ι → M)
    (hu : (samples N L S).col = f ∘ u) :
    loss L ≤ finrank ℝ M := by
  have he : Submodule.span ℝ (Set.range (f ∘ u)) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  rw [← sample_rank h hs hn,rank_eq_finrank_span_cols,hu]
  exact (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le f)

end Memory

end
end HilbertMetric.PolynomialFrame
