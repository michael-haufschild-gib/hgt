import GaloisForLFunctions.HilbertMetric.Kernels.StateGeometry

/-!
# Recovering a linear map from paired observations

If the first coordinates span and both systems give the same pairwise
products, their correspondence extends to a linear isometry. The target
form need only have no nonzero isotropic vector.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
variable {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ}
  {P : Set (V × M)}

theorem paired_span (e : ∀ x ∈ P, ∀ y ∈ P, g x.1 y.1 = d x.2 y.2)
    {x y : V × M} (hx : x ∈ Submodule.span ℝ P) (hy : y ∈ Submodule.span ℝ P) :
    g x.1 y.1 = d x.2 y.2 := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => g x.1 y.1 = d x.2 y.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · exact fun a b ha hb => e a ha b hb
  · intro y _
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero,LinearMap.zero_apply]
  · intro x _
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
  · intro x y z _ _ _ h k
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,h,k]
  · intro x y z _ _ _ h k
    simp only [Prod.fst_add,Prod.snd_add,map_add,h,k]
  · intro r x y _ _ h
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,h]
  intro r x y _ _ h
  simp only [Prod.smul_fst,Prod.smul_snd,map_smul,h]

theorem paired_function (hd : ∀ y, d y y = 0 → y = 0)
    (e : ∀ x ∈ P, ∀ y ∈ P, g x.1 y.1 = d x.2 y.2)
    {x : V} {y z : M} (hy : (x,y) ∈ Submodule.span ℝ P)
    (hz : (x,z) ∈ Submodule.span ℝ P) : y = z := by
  have ha := (Submodule.span ℝ P).sub_mem hy hz
  have ht := paired_span e ha ha
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,map_zero] at ht
  exact sub_eq_zero.mp (hd _ ht.symm)

theorem paired_map (hs : Submodule.span ℝ (Prod.fst '' P) = ⊤)
    (hd : ∀ y, d y y = 0 → y = 0)
    (e : ∀ x ∈ P, ∀ y ∈ P, g x.1 y.1 = d x.2 y.2) :
    ∃ f : V →ₗ[ℝ] M, (∀ x y, g x y = d (f x) (f y)) ∧ ∀ x ∈ P, f x.1 = x.2 := by
  let A := Submodule.span ℝ P
  have h (x : V) : ∃ y, (x,y) ∈ A := by
    have hA : A.map (LinearMap.fst ℝ V M) = ⊤ :=
      (Submodule.map_span _ _).trans hs
    have hm : x ∈ A.map (LinearMap.fst ℝ V M) := by rw [hA];exact Submodule.mem_top
    obtain ⟨⟨w,y⟩,hy,hx⟩ := hm
    change w = x at hx
    exact ⟨y,hx ▸ hy⟩
  choose f hf using h
  let F : V →ₗ[ℝ] M :=
    { toFun := f
      map_add' := fun x y => paired_function hd e (hf _) (A.add_mem (hf x) (hf y))
      map_smul' := fun r x => paired_function hd e (hf _) (A.smul_mem r (hf x)) }
  exact ⟨F,fun x y => paired_span e (hf x) (hf y),
    fun x hx => paired_function hd e (hf x.1) (Submodule.subset_span hx)⟩

end Memory

end
end HilbertMetric.PolynomialFrame
