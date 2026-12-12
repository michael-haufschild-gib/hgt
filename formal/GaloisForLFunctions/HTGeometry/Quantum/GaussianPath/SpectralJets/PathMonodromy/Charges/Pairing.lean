import GaloisForLFunctions.HTGeometry.SpectralMonodromyRelationRigidity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic

/-! # A nonsingular matching of two independent families modulo constants -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section

variable {I J : Type} [Fintype I]

def combine (F : I → J → ℝ) (u : I → ℝ) (a : J) : ℝ := ∑ i, u i * F i a

/-- Linear independence of the images in the quotient by constant functions. -/
def independentModConstants (F : I → J → ℝ) : Prop :=
  ∀ u, (∀ a b, combine F u a = combine F u b) → u = 0

private theorem common_pair {f g : J → ℝ} (hf : ∃ a b, f a ≠ f b) (hg : ∃ a b, g a ≠ g b) :
    ∃ a b, f a ≠ f b ∧ g a ≠ g b := by
  by_contra h
  push Not at h
  obtain ⟨a,b,hab⟩ := hf
  have he (c) : g c = g a := by
    by_cases hc : f c = f a
    · exact (h c b (fun h' => hab (hc.symm.trans h'))).trans (h a b hab).symm
    exact h c a hc
  obtain ⟨c,d,hcd⟩ := hg
  exact hcd ((he c).trans (he d).symm)

private theorem paired_indices {F C : I → J → ℝ} (hf : independentModConstants F)
    (hc : independentModConstants C) (σ : Equiv.Perm J) {u v : I → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ a b, combine F u (σ a) ≠ combine F u (σ b) ∧ combine C v a ≠ combine C v b := by
  apply common_pair (f := combine F u ∘ σ) (g := combine C v)
  · by_contra h
    push Not at h
    exact hu (hf u fun a b => by simpa using h (σ.symm a) (σ.symm b))
  · by_contra h
    push Not at h
    exact hv (hc v h)

variable [Fintype J]

def pairing (F C : I → J → ℝ) (σ : Equiv.Perm J) : Matrix I I ℝ :=
  Matrix.of fun i k => ∑ j, F i (σ j) * C k j

theorem pairing_mul (F C : I → J → ℝ) (σ : Equiv.Perm J) (v : I → ℝ) (i : I) :
    (pairing F C σ *ᵥ v) i = ∑ j, F i (σ j) * combine C v j := by
  simp only [mulVec,dotProduct,pairing,of_apply,combine,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The change of the bilinear pairing under a swap factors into two differences. -/
theorem swap_difference [DecidableEq J] (F C : I → J → ℝ) (σ : Equiv.Perm J)
    (u v : I → ℝ) (a b : J) :
    u ⬝ᵥ (pairing F C (σ * Equiv.swap a b) *ᵥ v) - u ⬝ᵥ (pairing F C σ *ᵥ v) =
      (combine F u (σ b) - combine F u (σ a)) * (combine C v a - combine C v b) := by
  have hb (τ : Equiv.Perm J) : u ⬝ᵥ (pairing F C τ *ᵥ v) =
      ∑ j, combine F u (τ j) * combine C v j := by
    simp only [dotProduct,pairing_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i, u i * (F i (τ j) * combine C v j)) = (∑ i, u i * F i (τ j)) * combine C v j
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  rw [hb,hb]
  have h := weightedSum_swap_sub a b (combine F u ∘ σ) (combine C v)
  simp only [Function.comp_apply] at h
  simp only [Equiv.Perm.mul_apply]
  rw [h]
  ring

private theorem annihilate {A : Matrix I I ℝ} {u : I → ℝ} (h : Aᵀ *ᵥ u = 0) (v : I → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = 0 := by
  rw [dotProduct_mulVec,←mulVec_transpose,h,zero_dotProduct]

variable [DecidableEq J]

/-- If the old kernel and cokernel both see a swap, the new kernel is a
proper subspace of the old one. -/
private theorem shrink {F C : I → J → ℝ} (hf : independentModConstants F)
    (hc : independentModConstants C) (σ : Equiv.Perm J) {u v : I → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hl : (pairing F C σ)ᵀ *ᵥ u = 0)
    (hr : pairing F C σ *ᵥ v = 0) :
    ∃ τ : Equiv.Perm J, LinearMap.ker (pairing F C τ).mulVecLin <
      LinearMap.ker (pairing F C σ).mulVecLin := by
  obtain ⟨a,b,hf',hc'⟩ := paired_indices hf hc σ hu hv
  let τ := σ * Equiv.swap a b
  have he (w) (hw : pairing F C τ *ᵥ w = 0) : combine C w a = combine C w b := by
    have ht := swap_difference F C σ u w a b
    rw [show pairing F C (σ * Equiv.swap a b) *ᵥ w = 0 from hw,
      annihilate hl,dotProduct_zero,sub_zero] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (sub_ne_zero.mpr hf'.symm))
  refine ⟨τ,?_,fun h => hc' (he v (h (show v ∈ LinearMap.ker (pairing F C σ).mulVecLin from hr)))⟩
  intro w hw
  have hn := he w hw
  change pairing F C σ *ᵥ w = 0
  change pairing F C τ *ᵥ w = 0 at hw
  funext i
  have ht := weightedSum_swap_sub a b (F i ∘ σ) (combine C w)
  simp only [Function.comp_apply,hn] at ht
  have hh : (pairing F C τ *ᵥ w) i - (pairing F C σ *ᵥ w) i = 0 := by
    rw [pairing_mul,pairing_mul]
    exact ht.trans (by ring)
  exact (sub_eq_zero.mp hh).symm.trans (congrFun hw i)

/-- Some bijection pairs the two row families nonsingularly. No genericity
or positivity of the entries is required. -/
theorem exists_nonsingular_pairing [DecidableEq I] {F C : I → J → ℝ}
    (hf : independentModConstants F) (hc : independentModConstants C) :
    ∃ σ : Equiv.Perm J, (pairing F C σ).det ≠ 0 := by
  classical
  let d (σ) := Module.finrank ℝ (LinearMap.ker (pairing F C σ).mulVecLin)
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨σ,fun h => ?_⟩
  obtain ⟨v,hv,hr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨u,hu,hl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ((det_transpose (pairing F C σ)).trans h)
  obtain ⟨τ,ht⟩ := shrink hf hc σ hu hv hl hr
  exact (hs τ (Finset.mem_univ τ)).not_gt (Submodule.finrank_lt_finrank_of_lt ht)

#print axioms exists_nonsingular_pairing
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
