import GaloisForLFunctions.HilbertMetric.Kernels.OrthogonalStep

/-!
# Removing a layer of a polynomial family

On stripping the shift in directions missing at zero, precision drops by
one. Orthogonal projection from the next visible subspace onto the previous
one is surjective. The quotient loses exactly the codimension of the
subspace visible at the present step.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

/-- What can be read without taking derivatives. -/
def value (L : Family ι) := L.map (readAt 0)

theorem read_mem {L : Family ι} {v} (h : v ∈ L) : readAt 0 v ∈ value L := ⟨v,h,rfl⟩

theorem Depth.zero {L : Family ι} (h : Depth 0 L) : L = ⊤ :=
  top_unique fun x _ => by simpa only [pow_zero,one_smul] using h.2 x

variable [Fintype ι]

def action (M : PolyMatrix κ ι) : VectorPolys ι →ₗ[ℝ] VectorPolys κ :=
  M.mulVecLin.restrictScalars ℝ

theorem action_apply (M : PolyMatrix κ ι) (v : VectorPolys ι) :
    action M v = M *ᵥ v := rfl

variable [DecidableEq ι]

/-- Remove one shift only in the directions not yet visible. -/
def peel (L : Family ι) := L.comap (action (step (value L)))

theorem in_peel (L : Family ι) (v : VectorPolys ι) :
    v ∈ peel L ↔ step (value L) *ᵥ v ∈ L := Iff.rfl

theorem reaches {L : Family ι} {v} (hv : v ∈ L) :
    ∃ w ∈ peel L, step (value L) *ᵥ w = v := by
  obtain ⟨w,hw⟩ := (step_range _ _).mpr (read_mem hv)
  exact ⟨w,(in_peel _ _).mpr (by rw [hw];exact hv),hw⟩

theorem covers {L : Family ι} {v} (hv : v ∈ value L) :
    ∃ w ∈ value (peel L), projector (value L) *ᵥ w = v := by
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨w,hw,rfl⟩ := reaches hx
  exact ⟨_,read_mem hw,(step_read _ _).symm⟩

theorem Depth.peel_depth {L : Family ι} (h : Depth (N+1) L) : Depth N (peel L) := by
  constructor
  · intro p v hv
    rw [in_peel,mulVec_smul]
    exact h.1 p _ hv
  · intro v
    have hv := proj_in (value L) (readAt 0 v)
    obtain ⟨x,hx,he⟩ := hv
    have hz : readAt 0 (step (value L) *ᵥ v - x) = 0 := by
      rw [map_sub,step_read,he,sub_self]
    obtain ⟨y,hy⟩ := (read_zero _).mp hz
    rw [in_peel,mulVec_smul,sub_eq_iff_eq_add.mp hy,smul_add,← mul_smul,← pow_succ]
    exact L.add_mem (h.2 y) (h.1 _ _ hx)

omit [Fintype ι] [DecidableEq ι] in
/-- The quotient on the constant row. Its kernel counts the remaining
constraints after removing the first shift. -/
def firstQuotient (L : Family ι) :
    (VectorPolys ι ⧸ L) →ₗ[ℝ] ((ι → ℝ) ⧸ value L) :=
  L.mapQ (value L) (readAt 0) fun _ hv => read_mem hv

omit [Fintype ι] [DecidableEq ι] in
theorem first_quotient_onto (L : Family ι) :
    Function.Surjective (firstQuotient L) := by
  intro y
  obtain ⟨x,rfl⟩ := (value L).mkQ_surjective y
  obtain ⟨v,rfl⟩ := read_onto 0 x
  exact ⟨L.mkQ v,rfl⟩

theorem first_quotient_kernel (L : Family ι) :
    LinearMap.ker (firstQuotient L) = LinearMap.range
      (L.mkQ.comp (action (step (value L)))) := by
  ext y
  obtain ⟨v,rfl⟩ := L.mkQ_surjective y
  rw [LinearMap.mem_ker]
  change (value L).mkQ (readAt 0 v) = 0 ↔ _
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,← step_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,rfl⟩
  · rintro ⟨w,hw⟩
    have hm : v - step (value L) *ᵥ w ∈ L := by
      exact (Submodule.Quotient.eq L).mp hw.symm
    obtain ⟨x,_,hx⟩ := reaches hm
    exact ⟨x+w,by rw [mulVec_add,hx,sub_add_cancel]⟩

theorem Depth.loss_peel {L : Family ι} (h : Depth (N+1) L) :
    loss L = finrank ℝ ((ι → ℝ) ⧸ value L) + loss (peel L) := by
  letI := h.finite
  have e := (firstQuotient L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (first_quotient_onto L),finrank_top,first_quotient_kernel,
      ← (LinearMap.quotKerEquivRange _).finrank_eq,LinearMap.ker_comp,Submodule.ker_mkQ] at e
  exact e.symm

end
end HilbertMetric.PolynomialFrame
