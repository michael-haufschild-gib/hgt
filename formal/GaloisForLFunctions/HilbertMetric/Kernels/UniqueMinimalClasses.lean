import GaloisForLFunctions.HilbertMetric.Kernels.MeasuredCoordinates

/-!
# No duplication of minimal solutions

Every competing device of minimal dimension has exactly one update in
the canonical coordinates. Distinct orthogonal completions therefore
represent distinct input-labelled realization classes.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

variable {h : Depth N L} {f : seen h S →ₗ[ℝ] M} {V : End ℝ (seen h S × (ι → ℝ))}

theorem same_coordinates (u : Matches N L U S) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S)
    {W : End ℝ (seen h S × (ι → ℝ))}
    (hv : Fits h S V) (hv' : Realizes h S d U V)
    (hw : Fits h S W) (hw' : Realizes h S d U W) : V = W := by
  obtain ⟨f,hf,ha,ha'⟩ := hv'
  obtain ⟨g,_,hb,hb'⟩ := hw'
  have he := (alignment h u e hd hs).unique
    (realization_aligned hv e hd hs ha ha') (realization_aligned hw e hd hs hb hb')
  subst g
  apply LinearMap.ext
  intro p
  have heq := (ha' p).symm.trans (hb' p)
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  exact Prod.ext (hf.1 h₁) h₂

theorem minimal_unique [FiniteDimensional ℝ M] (h : Depth N L)
    (u : Matches N L U S) (e : Preserves d U) (hd : ∀ y, d y y = 0 → y = 0)
    (hs : Admissible S) (hr : (samples N L S).rank = finrank ℝ M) :
    ∃! V, Fits h S V ∧ Realizes h S d U V := by
  obtain ⟨G,hg,hg'⟩ := realize_at_rank h u e hd hs hr
  exact ⟨G,⟨hg,hg'⟩,fun _ hu => same_coordinates u e hd hs hu.1 hu.2 hg hg'⟩

theorem represents_self (V : End ℝ (seen h S × (ι → ℝ))) : Realizes h S (storedForm h S) V V :=
  ⟨LinearMap.id,Function.bijective_id,fun _ _ => rfl,fun _ => rfl⟩

theorem distinct_classes {W : End ℝ (seen h S × (ι → ℝ))}
    (hv : Fits h S V) (hw : Fits h S W) (hs : Admissible S) :
    Realizes h S (storedForm h S) V W ↔ V = W := by
  refine ⟨fun he => same_coordinates hv.matches hv.preserves (stored_definite h S) hs
    hv (represents_self V) hw he,?_⟩
  rintro rfl
  exact represents_self V

end Memory

end
end HilbertMetric.PolynomialFrame
