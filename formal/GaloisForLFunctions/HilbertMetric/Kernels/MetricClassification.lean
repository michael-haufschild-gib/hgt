import GaloisForLFunctions.HilbertMetric.Kernels.ReciprocalReduction

/-!
# Intrinsic classification by reciprocal metrics

Families stable under one parameter and containing its Nth power
correspond exactly to positive symmetric reciprocal polynomial matrices
of degree at most 2N. Their initial planes are the images at zero.
Inclusion becomes pointwise Loewner order on the unit interval.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

variable [Fintype ι] [DecidableEq ι]
variable {W : Direction ι} {L H : Family ι} {G : PolyMatrix ι ι}

def prepend (W : Direction ι) (L : Family ι) := L.map (action (step W))

theorem in_prepend (W : Direction ι) (L : Family ι) (v : VectorPolys ι) :
    v ∈ prepend W L ↔ ∃ w ∈ L, step W *ᵥ w = v := Iff.rfl

theorem prepend_depth (W : Direction ι) (h : Depth N L) : Depth (N+1) (prepend W L) := by
  constructor
  · intro p v hv
    obtain ⟨w,hw,rfl⟩ := (in_prepend _ _ _).mp hv
    exact (in_prepend _ _ _).mpr ⟨_,h.1 p _ hw,mulVec_smul _ _ _⟩
  · intro v
    apply (in_prepend _ _ _).mpr
    refine ⟨_,h.2 (back W *ᵥ v),?_⟩
    rw [mulVec_smul,mulVec_mulVec,inverse_right,smul_mulVec,one_mulVec,← mul_smul,← pow_succ]

theorem prepend_value (W : Direction ι) (L : Family ι) : value (prepend W L) ≤ W := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,_,rfl⟩ := (in_prepend _ _ _).mp hx
  rw [step_read]
  exact proj_in _ _

theorem peel_prepend (h : value (prepend W L) = W) : peel (prepend W L) = L := by
  ext x
  rw [in_peel,h,in_prepend]
  exact ⟨fun ⟨y,hy,e⟩ => step_injective W e ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

theorem metric_prepend (N : ℕ) (h : value (prepend W L) = W) :
    metric (N+1) (prepend W L) = step W * metric N L * step W := by
  rw [metric,frame,h,peel_prepend h,gram,transpose_mul,step_symm,metric,gram,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem metric_mem (h : Depth N L) (x : VectorPolys ι) : metric N L *ᵥ x ∈ L := by
  rw [metric,gram,← mulVec_mulVec]
  exact (represents h _).mpr ⟨_,rfl⟩

theorem prepend_initial (h : Depth N L)
    (he : G = step (initial G) * metric N L * step (initial G)) :
    value (prepend (initial G) L) = initial G := by
  apply le_antisymm (prepend_value _ _)
  rintro v ⟨x,hx⟩
  rw [mulVecLin_apply] at hx
  obtain ⟨y,hy⟩ := read_onto 0 x
  refine ⟨G *ᵥ y,?_,by rw [read_mulVec,hy,hx]⟩
  apply (in_prepend _ _ _).mpr
  nth_rw 2 [he]
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact ⟨_,metric_mem h _,rfl⟩

theorem realize_metric (h : Reciprocal N G) :
    ∃ L, Depth N L ∧ metric N L = G ∧ value L = initial G := by
  induction N generalizing G with
  | zero =>
    rw [reciprocal_zero h]
    refine ⟨⊤,⟨fun _ _ _ => trivial,fun _ => trivial⟩,?_,?_⟩
    · rw [metric,gram,frame,transpose_one,mul_one]
    · have hv : value (⊤:Family ι) = ⊤ := by
        apply top_unique
        intro x _
        obtain ⟨v,hv⟩ := read_onto 0 x
        exact ⟨v,trivial,hv⟩
      rw [hv]
      symm
      exact top_unique fun x _ => ⟨x,by rw [mulVecLin_apply,scale_one,one_mulVec]⟩
  | succ n ih =>
    obtain ⟨K,hk,he⟩ := reduce_reciprocal h
    obtain ⟨L,hl,rfl,_⟩ := ih hk
    have hv := prepend_initial hl he
    exact ⟨_,prepend_depth _ hl,(metric_prepend n hv).trans he.symm,hv⟩

theorem metric_initial (h : Depth N L) : initial (metric N L) = value L := by
  obtain ⟨U,hu,he,hv⟩ := realize_metric (metric_reciprocal N L)
  rw [← hv,(metric_eq h hu).mp he]

/-- No presentation or auxiliary factor appears in the test. -/
theorem metric_classification (N : ℕ) (G : PolyMatrix ι ι) :
    Reciprocal N G ↔ ∃! L, Depth N L ∧ metric N L = G := by
  constructor
  · intro h
    obtain ⟨L,hl,rfl,_⟩ := realize_metric h
    exact ⟨L,⟨hl,rfl⟩,fun _ h' => (metric_eq hl h'.1).mp h'.2⟩
  · rintro ⟨L,⟨_,rfl⟩,_⟩
    exact metric_reciprocal _ _

end
end HilbertMetric.PolynomialFrame
