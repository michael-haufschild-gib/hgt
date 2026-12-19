import GaloisForLFunctions.HilbertMetric.Kernels.StateDimension
import GaloisForLFunctions.HilbertMetric.Kernels.PairedObservations

/-!
# Comparing state spaces from finite feedback data

Any linear system conserving a definite form and reproducing the
frame at N controls contains a unique isometric copy of the sampled
state vectors. No degree or dimension bound is put on the other system.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}
  {M : Type*} [AddCommGroup M] [Module ℝ M]
  {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {U : End ℝ (M × (ι → ℝ))} {S : Finset ℝ}

def total (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (p q : M × (ι → ℝ)) :=
  d p.1 q.1 + p.2 ⬝ᵥ q.2

def Preserves (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (U : End ℝ (M × (ι → ℝ))) :=
  ∀ p q, total d (U p) (U q) = total d p q

def Matches (N : ℕ) (L : Family ι) (U : End ℝ (M × (ι → ℝ))) (S : Finset ℝ) :=
  ∀ t ∈ S, ∀ a, ∃ y : M, U (t • y,a) = (y,(atScale t (frame N L))ᵀ *ᵥ a)

/-- Pair all state observations having the same input and output. -/
def paired (h : Depth N L) (U : End ℝ (M × (ι → ℝ))) (S : Finset ℝ) : Set (State L × M) :=
  {p | ∃ t ∈ S, ∃ a, response h t a = p.1 ∧
    U (t • p.2,a) = (p.2,(atScale t (frame N L))ᵀ *ᵥ a)}

theorem same_pairings (h : Depth N L) (e : Preserves d U) (hs : Admissible S)
    (p : State L × M) (hp : p ∈ paired h U S) (q : State L × M) (hq : q ∈ paired h U S) :
    scalar h p.1 q.1 = d p.2 q.2 := by
  obtain ⟨s,h₁,a,ha,ea⟩ := hp
  obtain ⟨t,h₂,b,hb,eb⟩ := hq
  have he := e (s • p.2,a) (t • q.2,b)
  rw [ea,eb] at he
  simp only [total,map_smul,LinearMap.smul_apply,smul_eq_mul] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hs s h₁ t h₂).symm)
  rw [← ha,← hb,state_kernel,cross_value]
  linarith only [he]

theorem paired_full (h : Depth N L) (u : Matches N L U S) (hn : N ≤ S.card) :
    Submodule.span ℝ (Prod.fst '' paired h U S) = ⊤ := by
  apply top_unique
  rw [← sample_span h S hn]
  apply Submodule.span_mono
  rintro _ ⟨t,ht,a,rfl⟩
  obtain ⟨y,hy⟩ := u t ht a
  exact ⟨(response h t a,y),⟨t,ht,a,rfl,hy⟩,rfl⟩

theorem sampled_copy (h : Depth N L) (u : Matches N L U S) (e : Preserves d U)
    (hd : ∀ y, d y y = 0 → y = 0) (hs : Admissible S) (hn : N ≤ S.card) :
    ∃! f : State L →ₗ[ℝ] M,
      (∀ x y, scalar h x y = d (f x) (f y)) ∧
      ∀ p ∈ paired h U S, f p.1 = p.2 := by
  have ht := paired_full h u hn
  obtain ⟨f,hf⟩ := paired_map ht hd (same_pairings h e hs)
  refine ⟨f,hf,fun g hg => LinearMap.ext_on ht ?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact (hg.2 p hp).trans (hf.2 p hp).symm

end Memory

end
end HilbertMetric.PolynomialFrame
