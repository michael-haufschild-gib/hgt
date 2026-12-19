import GaloisForLFunctions.HilbertMetric.Kernels.ObservationInterval

/-!
# Linear maps preserving the families in both directions

A fixed matrix and its transpose respect the two families exactly
when the matrix intertwines their canonical frames. Orthogonal
projections recover the successive factors functorially.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}
variable [Fintype ι] [Fintype κ] {U : Family ι} {L : Family κ} {R : Matrix ι κ ℝ}

def Preserves (R : Matrix ι κ ℝ) (L : Family κ) (U : Family ι) :=
  ∀ x ∈ L, constant R *ᵥ x ∈ U

omit [Fintype ι] in
theorem Preserves.initial (h : Preserves R L U) (x : κ → ℝ) (hx : x ∈ value L) :
    R *ᵥ x ∈ value U := by
  obtain ⟨v,hv,rfl⟩ := hx
  have hc := read_mem (h _ hv)
  rwa [read_mulVec,constant_scale] at hc

variable [DecidableEq ι] [DecidableEq κ]

theorem project_into {W : Direction ι} {V : Direction κ}
    (h : ∀ x ∈ V, R *ᵥ x ∈ W) :
    projector W * R * projector V = R * projector V := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  exact proj_eq W (h _ (proj_in V x))

theorem project_between {W : Direction ι} {V : Direction κ}
    (h : ∀ x ∈ V, R *ᵥ x ∈ W) (k : ∀ x ∈ W, Rᵀ *ᵥ x ∈ V) :
    R * projector V = projector W * R := by
  have he := congrArg Matrix.transpose (project_into k)
  simp only [transpose_mul,symmetric,transpose_transpose] at he
  rw [← project_into h,Matrix.mul_assoc,he]

theorem step_between {W : Direction ι} {V : Direction κ}
    (h : ∀ x ∈ V, R *ᵥ x ∈ W) (k : ∀ x ∈ W, Rᵀ *ᵥ x ∈ V) :
    constant R * step V = step W * constant R := by
  have hp : constant R * fixed V = fixed W * constant R := by
    unfold constant fixed
    rw [← Matrix.map_mul,← Matrix.map_mul,project_between h k]
  rw [step,step,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,hp]

theorem peel_preserves (h : Preserves R L U) (k : Preserves Rᵀ U L) :
    Preserves R (peel L) (peel U) := by
  intro x hx
  rw [in_peel,mulVec_mulVec,← step_between h.initial k.initial,← mulVec_mulVec]
  exact h _ hx

theorem frame_between (h : Preserves R L U) (k : Preserves Rᵀ U L) (N : ℕ) :
    constant R * frame N L = frame N U * constant R := by
  induction N generalizing L U with
  | zero => rw [frame,frame,Matrix.mul_one,Matrix.one_mul]
  | succ n ih =>
    have h' : Preserves Rᵀᵀ L U := by rw [transpose_transpose];exact h
    rw [frame,frame,← Matrix.mul_assoc,step_between h.initial k.initial,Matrix.mul_assoc,
      ih (peel_preserves h k) (peel_preserves k h'),Matrix.mul_assoc]

theorem preserves_of_frame (h : Depth N L) (k : Depth N U)
    (he : constant R * frame N L = frame N U * constant R) : Preserves R L U := by
  intro v hv
  obtain ⟨x,rfl⟩ := (represents h _).mp hv
  rw [mulVec_mulVec,he,← mulVec_mulVec]
  exact (represents k _).mpr ⟨_,rfl⟩

theorem frame_transpose (he : constant R * frame N L = frame N U * constant R) :
    constant Rᵀ * frame N U = frame N L * constant Rᵀ := by
  apply scale_ext
  intro t ht
  have ha := reciprocal_frame N U ht
  have hb := reciprocal_frame N L ht
  have hm := congrArg (atScale t⁻¹) he
  rw [scale_mul,scale_mul,constant_scale] at hm
  have hv := congrArg Matrix.transpose hm
  rw [transpose_mul,transpose_mul] at hv
  rw [scale_mul,scale_mul,constant_scale]
  calc
    _ = atScale t (frame N L) * ((atScale t⁻¹ (frame N L))ᵀ * Rᵀ) *
        atScale t (frame N U) := by rw [← Matrix.mul_assoc,hb,Matrix.one_mul]
    _ = _ := by rw [hv,Matrix.mul_assoc,Matrix.mul_assoc,mul_eq_one_comm.mp ha,Matrix.mul_one]

theorem frame_intertwines (h : Depth N L) (k : Depth N U) (R : Matrix ι κ ℝ) :
    constant R * frame N L = frame N U * constant R ↔
    Preserves R L U ∧ Preserves Rᵀ U L :=
  ⟨fun he => ⟨preserves_of_frame h k he,preserves_of_frame k h (frame_transpose he)⟩,
    fun p => frame_between p.1 p.2 _⟩

end
end HilbertMetric.PolynomialFrame
