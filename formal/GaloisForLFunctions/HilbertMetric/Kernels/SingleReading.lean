import GaloisForLFunctions.HilbertMetric.Kernels.CyclicLength

/-!
# Adding one prescribed reading

The independent channel with response b enlarges the image by the
cyclic module of the class of b. The drop in codimension is its delay.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable {L M : Family ι}

def multiples (b : VectorPolys ι) : ℝ[X] →ₗ[ℝ] VectorPolys ι :=
  (LinearMap.id : ℝ[X] →ₗ[ℝ] ℝ[X]).smulRight b

def extendBy (L : Family ι) (b : VectorPolys ι) := L ⊔ LinearMap.range (multiples b)

theorem extend_le (a : Depth N M) (L : Family ι) (b : VectorPolys ι) :
    extendBy L b ≤ M ↔ L ≤ M ∧ b ∈ M := by
  rw [extendBy,sup_le_iff]
  constructor
  · rintro ⟨hl,hb⟩
    exact ⟨hl,hb ⟨1,one_smul ℝ[X] b⟩⟩
  · rintro ⟨hl,hb⟩
    refine ⟨hl,?_⟩
    rintro _ ⟨p,rfl⟩
    exact a.1 _ _ hb

theorem extend_depth (h : Depth N L) (b : VectorPolys ι) : Depth N (extendBy L b) := by
  refine ⟨fun p v hv => ?_,fun v => le_sup_left (a := L) (h.2 v)⟩
  obtain ⟨x,hx,_,⟨q,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  rw [smul_add]
  exact Submodule.mem_sup.mpr ⟨_,h.1 _ _ hx,_,⟨p*q,mul_smul p q b⟩,rfl⟩

def stringMap (L : Family ι) (b : VectorPolys ι) := L.mkQ.comp (multiples b)

theorem string_size (h : Depth N L) (b : VectorPolys ι) :
    finrank ℝ (LinearMap.range (stringMap L b)) = lateness L b := by
  let q := (AdjoinRoot.mkₐ ((X:ℝ[X])^(lateness L b))).toLinearMap
  have he : LinearMap.ker (stringMap L b) = LinearMap.ker q := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change L.mkQ (p • b) = 0 ↔ AdjoinRoot.mk _ p = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ,lateness_dvd h,AdjoinRoot.mk_eq_zero]
  rw [← (stringMap L b).quotKerEquivRange.finrank_eq,he,
    (q.quotKerEquivOfSurjective AdjoinRoot.mk_surjective).finrank_eq]
  exact jet_size _

theorem extend_loss [Fintype ι] (h : Depth N L) (b : VectorPolys ι) :
    loss (extendBy L b) + lateness L b = loss L := by
  letI := h.finite
  let M := extendBy L b
  have hl : L ≤ M := le_sup_left
  let f : (VectorPolys ι ⧸ L) →ₗ[ℝ] (VectorPolys ι ⧸ M) :=
    L.mapQ M LinearMap.id hl
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v,rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v,rfl⟩
  have hk : LinearMap.ker f = LinearMap.range (stringMap L b) := by
    ext x
    obtain ⟨v,rfl⟩ := L.mkQ_surjective x
    rw [LinearMap.mem_ker]
    change M.mkQ v = 0 ↔ ∃ p : ℝ[X], L.mkQ (p • b) = L.mkQ v
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · intro hv
      obtain ⟨w,hw,_,⟨p,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
      have hz := (show L.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw)
      exact ⟨p,by rw [map_add,hz,zero_add];rfl⟩
    · rintro ⟨p,hp⟩
      exact Submodule.mem_sup.mpr ⟨_,(Submodule.Quotient.eq L).mp hp.symm,_,⟨p,rfl⟩,
        sub_add_cancel _ _⟩
  have hs := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,hk,string_size h] at hs
  exact hs

end
end HilbertMetric.PolynomialFrame
