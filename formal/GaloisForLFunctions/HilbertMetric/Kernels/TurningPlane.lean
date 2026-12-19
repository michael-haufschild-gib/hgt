import GaloisForLFunctions.HilbertMetric.Kernels.LeadingProfile

/-!
# A coupling turns the final plane

For v and w mutually orthogonal and perpendicular to the constants,
the last two planes are spanned by 1 and v, then by 1 and v+w.
The change in the second plane is dictated by the order-one correction.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Bend

variable [Fintype ι] [DecidableEq ι] {v w : ι → ℝ}

/-- The profiles are centered and the correction is normal to the
leading direction. -/
def Normal (v w : ι → ℝ) :=
  (1:ι → ℝ) ⬝ᵥ v = 0 ∧ (1:ι → ℝ) ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0

def first (v w : ι → ℝ) := value (family 0 v w)
def last (v w : ι → ℝ) := value (peel (family 0 v w))

omit [Fintype ι] [DecidableEq ι] in
theorem first_contains (v w : ι → ℝ) : v ∈ first v w ∧ (1:ι → ℝ) ∈ first v w :=
  ⟨(on_plane _ _ _).mpr ⟨0,1,by simp⟩,(on_plane _ _ _).mpr ⟨1,0,by simp⟩⟩

theorem normal_projection (h : Normal v w) : projector (first v w) *ᵥ w = 0 := by
  apply projected_zero
  intro y hy
  obtain ⟨a,b,rfl⟩ := (on_plane _ _ _).mp hy
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,h.2.1,h.2.2,smul_zero,smul_zero,zero_add]

theorem step_turn (h : Normal v w) :
    step (first v w) *ᵥ (C ∘ (v+w)) = C ∘ v + (X:ℝ[X]) • (C ∘ w) := by
  have he : C ∘ (v+w) = C ∘ v + C ∘ w := funext fun i => map_add C (v i) (w i)
  rw [he,mulVec_add,constant_step (first_contains _ _).1,step,add_mulVec,smul_mulVec,
    sub_mulVec,one_mulVec,fixed_constant,normal_projection h,
    show C ∘ (0:ι → ℝ) = (0:VectorPolys ι) from funext fun i => map_zero C,sub_zero,zero_add]

theorem step_base (v w : ι → ℝ) (f : ℝ[X]) :
    step (first v w) *ᵥ (fun _ : ι => f) = (fun _ : ι => f) := by
  have he : (fun _ : ι => f) = f • (C ∘ (1:ι → ℝ)) := by
    funext i
    change f = f * C 1
    rw [map_one,mul_one]
  rw [he,mulVec_smul,constant_step (first_contains _ _).2]

theorem last_plane (h : Normal v w) (u : ι → ℝ) :
    u ∈ last v w ↔ ∃ a b : ℝ, u = a • (1:ι → ℝ) + b • (v+w) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨f,g,y,hx'⟩ := (in_peel _ _).mp hx
    have he : x = (fun _ => f) + g • (C ∘ (v+w)) +
        (X:ℝ[X]) • (back (first v w) *ᵥ y) := by
      apply step_injective (first v w)
      rw [mulVec_add,mulVec_add,step_base,mulVec_smul,step_turn h,mulVec_smul,mulVec_mulVec,
        inverse_right,smul_mulVec,one_mulVec,← mul_smul,← sq]
      funext i
      have hi := hx' i
      rw [pow_zero,one_mul] at hi
      exact hi
    refine ⟨eval 0 f,eval 0 g,?_⟩
    rw [he,map_add,(read_zero _).mpr ⟨_,rfl⟩,add_zero]
    funext i
    change eval 0 (f + g * C (v i + w i)) = eval 0 f * 1 + eval 0 g * (v i + w i)
    rw [eval_add,eval_mul,eval_C,mul_one]
  · rintro ⟨a,b,rfl⟩
    have hu : (1:ι → ℝ) ∈ last v w := by
      refine ⟨(fun _ => C 1),(in_peel _ _).mpr ?_,funext fun _ => eval_C⟩
      rw [← show first v w = value (family 0 v w) from rfl,step_base]
      exact base _
    have hv : v+w ∈ last v w := by
      refine ⟨C ∘ (v+w),(in_peel _ _).mpr ?_,funext fun _ => eval_C⟩
      rw [← show first v w = value (family 0 v w) from rfl,step_turn h]
      change (fun i => C (v i) + X * C (w i)) ∈ family 0 v w
      simpa only [pow_zero,one_mul] using (wave (d := 0) (v := v) (w := w))
    exact (last v w).add_mem ((last v w).smul_mem a hu) ((last v w).smul_mem b hv)

end Bend

end
end HilbertMetric.PolynomialFrame
