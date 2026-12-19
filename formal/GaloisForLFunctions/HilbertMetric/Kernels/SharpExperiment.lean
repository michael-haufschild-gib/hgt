import GaloisForLFunctions.HilbertMetric.Kernels.ExtendibleUpdate

/-!
# Sharp distinction between learning the size and the dynamics

At full rank there is one extendible minimal update. At the first
full rank there are still inequivalent updates, each other one failing
at every additional admissible value. Once rank repeats every matching
conservative realization contains the complete system.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

theorem cannot_continue (h : Depth N L) (ha : Admissible S) (hs : S.Nonempty)
    (hn : S.card ≤ horizon h) :
    ∃ V, Fits h S V ∧ ∀ t ∉ S, Admissible (insert t S) → ¬ Matches N L V (insert t S) := by
  by_cases he : horizon h ≤ S.card
  · obtain ⟨V,⟨hv,_⟩,hu⟩ := extendible h ha he
    have hp := mt (free_zero h hs).mp (not_lt.mpr hn)
    obtain ⟨W,hw,hnw⟩ := second_update h hv hp
    exact ⟨W,hw,fun _ ht hk hc => hnw (hu W ⟨hw,(extra_iff hw ht hk).mp hc⟩)⟩
  obtain ⟨W,hw⟩ := interpolate h S
  exact ⟨W,hw,fun _ ht hk hc => he (extra_forces_full hw ht hk hc)⟩

theorem all_continue (h : Depth N L) (hs : S.Nonempty)
    {t : ℝ} (ht : t ∉ S) (hk : Admissible (insert t S)) :
    (∀ V, Fits h S V → Matches N L V (insert t S)) ↔ horizon h < S.card := by
  constructor
  · intro hg
    by_contra! hn
    obtain ⟨V,hv,hw⟩ := cannot_continue h (admissible_subset hk) hs hn
    exact hw t ht hk (hg V hv)
  intro hn V hv
  obtain ⟨W,⟨hw,he⟩,_⟩ := extendible h (admissible_subset hk) hn.le
  rw [((unique_iff h hs).mpr hn).unique hv hw]
  exact realizes_all he _

theorem sharp_recognition (h : Depth N L) (ha : Admissible S) (hs : S.Nonempty) :
    (∀ V, Fits h S V → ∃ f, Carries h (storedForm h S) V f) ↔ horizon h < S.card := by
  refine ⟨fun hg => ?_,fun hn _ hv => (identify_at_index h hv.preserves
    (stored_definite h S) ha hn).mp hv.matches⟩
  letI := h.finite
  obtain ⟨U,hu⟩ := interpolate h S
  obtain ⟨f,hf⟩ := hg U hu
  have hi := LinearMap.finrank_le_finrank_of_injective (copy_injective h hf.1)
  have hfull : horizon h ≤ S.card := (seen_iff h S).mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hi))
  apply (unique_iff h hs).mp
  refine ⟨U,hu,fun V hv => ?_⟩
  obtain ⟨g,hg'⟩ := hg V hv
  exact (extendible h ha hfull).unique ⟨hv,realize_copy hfull hg'⟩ ⟨hu,realize_copy hfull hf⟩

end Memory

end
end HilbertMetric.PolynomialFrame
