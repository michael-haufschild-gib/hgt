import GaloisForLFunctions.HilbertMetric.Kernels.InterpolateUpdates

/-!
# Canonical identification of the visible states

On matching input and output trials, pair each observed state of the
canonical model with the corresponding state of the other experiment.
The pairing extends uniquely to a linear isometry of the entire visible
space regardless of the size of the other realization.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

def matched (h : Depth N L) (S : Finset ℝ) (U : End ℝ (M × (ι → ℝ))) :
    Set (seen h S × M) :=
  {p | ∃ t : S, ∃ a, point h t a = p.1 ∧ U (t.val • p.2,a) =
      (p.2,(atScale t.val (frame N L))ᵀ *ᵥ a)}

theorem paired_of_matched (h : Depth N L) (p) (hp : p ∈ matched h S U) :
    (p.1.val,p.2) ∈ paired h U S := by
  obtain ⟨t,a,he,hw⟩ := hp
  exact ⟨_,t.property,a,congrArg Subtype.val he,hw⟩

theorem matched_span (h : Depth N L) (u : Matches N L U S) :
    Submodule.span ℝ (Prod.fst '' matched h S U) = ⊤ := by
  apply Submodule.map_injective_of_injective (seen h S).injective_subtype
  rw [Submodule.map_top,Submodule.range_subtype]
  apply le_antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  rw [seen_le]
  intro t ht a
  obtain ⟨y,hy⟩ := u t ht a
  let p := (point h (⟨t,ht⟩ : S) a,y)
  exact ⟨p.1,Submodule.subset_span ⟨p,⟨⟨t,ht⟩,a,rfl,hy⟩,rfl⟩,rfl⟩

def Aligned (h : Depth N L) (S : Finset ℝ) (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (U : End ℝ (M × (ι → ℝ))) (f : seen h S →ₗ[ℝ] M) :=
  (∀ x y, storedForm h S x y = d (f x) (f y)) ∧
    ∀ p ∈ matched h S U, f p.1 = p.2

theorem alignment (h : Depth N L) (u : Matches N L U S) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) :
    ∃! f, Aligned h S d U f := by
  have hp (p) (ha : p ∈ matched h S U) (q) (hb : q ∈ matched h S U) :
      storedForm h S p.1 q.1 = d p.2 q.2 :=
    same_pairings h e hs _ (paired_of_matched h p ha) _ (paired_of_matched h q hb)
  obtain ⟨f,hf⟩ := paired_map (matched_span h u) hd hp
  refine ⟨f,hf,fun g hg => LinearMap.ext_on (matched_span h u) ?_⟩
  rintro _ ⟨p,ha,rfl⟩
  exact (hg.2 p ha).trans (hf.2 p ha).symm

end Memory

end
end HilbertMetric.PolynomialFrame
