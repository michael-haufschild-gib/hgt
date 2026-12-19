import GaloisForLFunctions.HilbertMetric.Kernels.AlignStates

/-!
# Minimality for every finite interpolation problem

The measured rank is the least dimension of a matching device with
a definite conserved form. At this dimension the canonical alignment is
bijective, even if the competing device was not assumed reversible.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

variable {h : Depth N L} {f : seen h S →ₗ[ℝ] M}

theorem Aligned.injective (ha : Aligned h S d U f) : Function.Injective f := by
  intro x y he
  apply sub_eq_zero.mp
  apply stored_definite h S
  rw [ha.1,map_sub,he,sub_self,map_zero]

theorem Aligned.values (ha : Aligned h S d U f) (u : Matches N L U S)
    (t : S) (a : ι → ℝ) :
    U (t.val • f (point h t a),a) =
      (f (point h t a),(atScale t.val (frame N L))ᵀ *ᵥ a) := by
  obtain ⟨y,hy⟩ := u t.val t.property a
  have he : f (point h t a) = y := ha.2 (_,y) ⟨t,a,rfl,hy⟩
  rw [he,hy]

theorem rank_floor [FiniteDimensional ℝ M] (h : Depth N L)
    (u : Matches N L U S) (e : Preserves d U) (hd : ∀ y, d y y = 0 → y = 0)
    (hs : Admissible S) : (samples N L S).rank ≤ finrank ℝ M := by
  obtain ⟨f,hf,_⟩ := alignment h u e hd hs
  rw [rank_seen h hs]
  exact LinearMap.finrank_le_finrank_of_injective hf.injective

theorem rank_attained (h : Depth N L) (hs : Admissible S) :
    ∃ V : End ℝ (seen h S × (ι → ℝ)), Fits h S V ∧ Matches N L V S ∧ Function.Bijective V ∧
      Preserves (storedForm h S) V ∧ (∀ y, storedForm h S y y = 0 → y = 0) ∧
      finrank ℝ (seen h S) = (samples N L S).rank := by
  obtain ⟨V,hv⟩ := interpolate h S
  exact ⟨V,hv,hv.matches,hv.bijective,hv.preserves,stored_definite h S,(rank_seen h hs).symm⟩

theorem Aligned.bijective [FiniteDimensional ℝ M] (ha : Aligned h S d U f)
    (hs : Admissible S) (he : (samples N L S).rank = finrank ℝ M) : Function.Bijective f := by
  refine ⟨ha.injective,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [LinearMap.finrank_range_of_inj ha.injective,← rank_seen h hs,he]

end Memory

end
end HilbertMetric.PolynomialFrame
