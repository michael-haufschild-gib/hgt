import GaloisForLFunctions.HilbertMetric.Kernels.MeasuredEmbedding
import GaloisForLFunctions.HilbertMetric.Kernels.InputIdentification

/-!
# Finite recognition of the whole reversible system

Matching N+1 feedback settings is equivalent to carrying an isometric
copy of the full state evolution. Matching N settings already gives
the sharp lower bound for the size of the memory.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

def ports (f : State L →ₗ[ℝ] M) : (State L × (ι → ℝ)) →ₗ[ℝ] (M × (ι → ℝ)) :=
  LinearMap.prodMap f LinearMap.id

def Carries (h : Depth N L) (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (U : End ℝ (M × (ι → ℝ)))
    (f : State L →ₗ[ℝ] M) :=
  (∀ x y, scalar h x y = d (f x) (f y)) ∧ U.comp (ports f) = (ports f).comp (tick h)

theorem copy_injective (h : Depth N L) {f : State L →ₗ[ℝ] M}
    (e : ∀ x y, scalar h x y = d (f x) (f y)) : Function.Injective f := by
  intro x y he
  apply sub_eq_zero.mp
  rw [← scalar_definite h,e,map_sub,he,sub_self,map_zero]

theorem least_size [FiniteDimensional ℝ M] (h : Depth N L) (u : Matches N L U S)
    (e : Preserves d U) (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) (hn : N ≤ S.card) :
    loss L ≤ finrank ℝ M := by
  obtain ⟨f,hf,_⟩ := sampled_copy h u e hd hs hn
  exact LinearMap.finrank_le_finrank_of_injective (copy_injective h hf.1)

theorem Carries.agrees {h : Depth N L} {f : State L →ₗ[ℝ] M}
    (hf : Carries h d U f) (t : ℝ) (a : ι → ℝ) :
    U (t • f (response h t a),a) =
      (f (response h t a),(atScale t (frame N L))ᵀ *ᵥ a) := by
  have he := LinearMap.congr_fun hf.2 (t • response h t a,a)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,transfer] at he
  change U (f (t • response h t a),a) = _ at he
  rw [map_smul] at he
  exact he

theorem recognition (h : Depth N L) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) (hn : N < S.card) :
    Matches N L U S ↔ ∃ f, Carries h d U f := by
  constructor
  · intro u
    obtain ⟨f,⟨hf,hp⟩,_⟩ := sampled_copy h u e hd hs hn.le
    refine ⟨f,hf,LinearMap.ext_on (incoming_span h S hn) ?_⟩
    rintro _ ⟨t,ht,a,rfl⟩
    obtain ⟨y,hy⟩ := u t ht a
    have eq : f (response h t a) = y := hp (_,y) ⟨t,ht,a,rfl,hy⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,transfer]
    change U (f (t • response h t a),a) =
      (f (response h t a),(atScale t (frame N L))ᵀ *ᵥ a)
    rw [map_smul,eq,hy]
  · rintro ⟨f,hf⟩
    exact fun t _ a => ⟨_,hf.agrees t a⟩

end Memory

end
end HilbertMetric.PolynomialFrame
