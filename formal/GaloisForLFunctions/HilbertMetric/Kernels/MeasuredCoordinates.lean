import GaloisForLFunctions.HilbertMetric.Kernels.MinimalInterpolation

/-!
# Isomorphism classes of minimal experiments

Transport a minimal matching device to the measured space. Its state
coordinates are fixed by the input and output labels. Every isometric
change of coordinates to that device agrees with this transport.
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

def Realizes (h : Depth N L) (S : Finset ℝ) (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (U : End ℝ (M × (ι → ℝ))) (V : End ℝ (seen h S × (ι → ℝ))) :=
  ∃ f : seen h S →ₗ[ℝ] M, Function.Bijective f ∧
    (∀ x y, storedForm h S x y = d (f x) (f y)) ∧
    ∀ p : seen h S × (ι → ℝ), U (f (p.1),p.2) = (f (V p).1,(V p).2)

theorem realization_aligned (hv : Fits h S V) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S)
    (hf : ∀ x y, storedForm h S x y = d (f x) (f y))
    (hg : ∀ p : seen h S × (ι → ℝ), U (f (p.1),p.2) = (f (V p).1,(V p).2)) :
    Aligned h S d U f := by
  refine ⟨hf,?_⟩
  rintro p ⟨t,a,he,hy⟩
  rw [← he]
  have hm := hg (source h t a)
  rw [hv.2] at hm
  change U (f (t.val • point h t a),a) =
    (f (point h t a),(atScale t.val (frame N L))ᵀ *ᵥ a) at hm
  rw [map_smul] at hm
  exact paired_function hd (same_pairings h e hs)
    (Submodule.subset_span (show (response h t.val a,f (point h t a)) ∈ paired h U S from
      ⟨_,t.property,a,rfl,hm⟩))
    (Submodule.subset_span ⟨_,t.property,a,rfl,hy⟩)

theorem realize_at_rank [FiniteDimensional ℝ M] (h : Depth N L)
    (u : Matches N L U S) (e : Preserves d U) (hd : ∀ y, d y y = 0 → y = 0)
    (hs : Admissible S) (hr : (samples N L S).rank = finrank ℝ M) :
    ∃ V, Fits h S V ∧ Realizes h S d U V := by
  obtain ⟨f,hf,_⟩ := alignment h u e hd hs
  have hi := hf.bijective hs hr
  let j := f.prodMap (LinearMap.id : End ℝ (ι → ℝ))
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext (hi.1 h₁) h₂
    · rintro ⟨y,a⟩
      obtain ⟨x,rfl⟩ := hi.2 y
      exact ⟨(x,a),rfl⟩
  let i := LinearEquiv.ofBijective j hj
  let G := i.symm.toLinearMap.comp (U.comp j)
  have hg (p) : j (G p) = U (j p) := i.apply_symm_apply _
  have hw (p q) : finiteForm h S p q = total d (j p) (j q) :=
    congrArg (· + p.2 ⬝ᵥ q.2) (hf.1 p.1 q.1)
  refine ⟨G,⟨?_,?_⟩,f,hi,hf.1,fun p => (hg p).symm⟩
  · intro x y
    rw [hw,hg,hg,e _ _,← hw]
  intro t a
  apply hj.1
  rw [hg]
  change U (f (t.val • point h t a),a) =
    (f (point h t a),(atScale t.val (frame N L))ᵀ *ᵥ a)
  rw [map_smul,hf.values u]

end Memory

end
end HilbertMetric.PolynomialFrame
