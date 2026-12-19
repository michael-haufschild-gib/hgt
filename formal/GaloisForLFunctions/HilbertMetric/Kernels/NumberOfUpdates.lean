import GaloisForLFunctions.HilbertMetric.Kernels.FreeReflectingLines
import GaloisForLFunctions.HilbertMetric.Kernels.UniqueMinimalClasses
import GaloisForLFunctions.HilbertMetric.Kernels.SpaceOfUpdates

/-!
# The number of measured completions

One new rank gives exactly two updates in the canonical coordinates.
Two or more give at least a real line of distinct updates. Orthogonal
completion already produces them all at the measured rank.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

theorem two_updates (h : Depth N L) (hp : finrank ℝ (freePorts h S) = 1) :
    Nat.card (Solutions h S) = 2 := by
  letI := h.finite
  obtain ⟨U,hu⟩ := interpolate h S
  rw [Nat.card_congr (possibilities hu)]
  exact line_motion (fun x hx => Subtype.ext (port_definite h S x.val hx)) hp

theorem family_of_updates (h : Depth N L) (hp : 1 < finrank ℝ (freePorts h S)) :
    ∃ f : ℝ → Solutions h S, Function.Injective f := by
  letI := h.finite
  obtain ⟨U,hu⟩ := interpolate h S
  obtain ⟨f,hf⟩ := plane_motion (V := ↥(freePorts h S))
    (b := (finiteForm h S).restrict (freePorts h S))
    (fun x y => port_symm h S x.val y.val)
    (fun x hx => Subtype.ext (port_definite h S x.val hx)) hp
  exact ⟨_,(possibilities hu).symm.injective.comp hf⟩

theorem different_updates (h : Depth N L) (hs : Admissible S) (hp : 1 < finrank ℝ (freePorts h S)) :
    ∃ f : ℝ → Solutions h S, ∀ s t : ℝ,
      Realizes h S (storedForm h S) (f s).val (f t).val ↔ s = t := by
  obtain ⟨f,hf⟩ := family_of_updates h hp
  refine ⟨f,fun s t => ?_⟩
  rw [distinct_classes (f s).property (f t).property hs]
  exact ⟨fun he => hf (Subtype.ext he),fun he => by rw [he]⟩

end Memory

end
end HilbertMetric.PolynomialFrame
