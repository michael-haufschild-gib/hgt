import GaloisForLFunctions.HilbertMetric.Kernels.CollisionFrame

/-!
# How one orthogonal layer stores a history

Split a polynomial history uniquely into a constant normal vector
and the output of the layer. The normal vector stays in memory.
The remaining polynomial is the history passed to the next layer.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

abbrev State (L : Family ι) := VectorPolys ι ⧸ L

def letter : (ι → ℝ) →ₗ[ℝ] VectorPolys ι where
  toFun a := C ∘ a
  map_add' _ _ := funext fun _ => map_add C _ _
  map_smul' r a := by
    funext i
    change C (r*a i) = r • C (a i)
    rw [map_mul,Polynomial.smul_eq_C_mul]

theorem read_letter (a : ι → ℝ) (t : ℝ) : readAt t (letter a) = a :=
  funext fun _ => eval_C

/-- A new sample enters at the constant coefficient. -/
def enter (v : VectorPolys ι) (a : ι → ℝ) : VectorPolys ι := (X:ℝ[X]) • v + letter a

theorem read_enter (v : VectorPolys ι) (a : ι → ℝ) : readAt 0 (enter v a) = a := by
  rw [enter,map_add,(read_zero _).mpr ⟨v,rfl⟩,read_letter,zero_add]

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def normal (W : Direction ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.id - (projector W).mulVecLin

theorem normal_eq (W : Direction ι) (a : ι → ℝ) :
    normal W a = a - projector W *ᵥ a := rfl

theorem normal_ker (W : Direction ι) (a : ι → ℝ) : normal W a = 0 ↔ a ∈ W := by
  rw [normal_eq,sub_eq_zero]
  exact ⟨fun e => e.symm ▸ proj_in W a,fun h => (proj_eq W h).symm⟩

theorem normal_proj (W : Direction ι) (a : ι → ℝ) :
    projector W *ᵥ normal W a = 0 := by
  rw [normal_eq,mulVec_sub,proj_eq W (proj_in W a),sub_self]

def storeAt (W : Direction ι) := (normal W).comp (readAt 0)

theorem stored (W : Direction ι) (v : VectorPolys ι) :
    storeAt W v = normal W (readAt 0 v) := rfl

def rest (W : Direction ι) : VectorPolys ι →ₗ[ℝ] VectorPolys ι :=
  LinearMap.id - letter.comp (storeAt W)

theorem rest_eq (W : Direction ι) (v : VectorPolys ι) :
    rest W v = v - letter (storeAt W v) := rfl

theorem divides_rest (W : Direction ι) (v : VectorPolys ι) :
    ∃ y, step W *ᵥ y = rest W v := by
  rw [step_range,rest_eq,map_sub,read_letter,stored,normal_eq,sub_sub_cancel]
  exact proj_in _ _

def reduce (W : Direction ι) : VectorPolys ι →ₗ[ℝ] VectorPolys ι where
  toFun v := (divides_rest W v).choose
  map_add' v w := by
    apply step_injective W
    rw [mulVec_add,(divides_rest W _).choose_spec,(divides_rest W _).choose_spec,
      (divides_rest W _).choose_spec,map_add]
  map_smul' a v := by
    apply step_injective W
    rw [RingHom.id_apply,mulVec_smul,(divides_rest W _).choose_spec,
      (divides_rest W _).choose_spec,map_smul]

theorem step_reduce (W : Direction ι) (v : VectorPolys ι) :
    step W *ᵥ reduce W v = rest W v := (divides_rest W v).choose_spec

theorem store_reduce (L : Family ι) (v : VectorPolys ι) :
    v ∈ L ↔ storeAt (value L) v = 0 ∧ reduce (value L) v ∈ peel L := by
  rw [in_peel,step_reduce,rest_eq]
  constructor
  · intro hv
    have e := (normal_ker _ _).mpr (read_mem hv)
    rw [stored,e,map_zero,sub_zero]
    exact ⟨rfl,hv⟩
  · rintro ⟨e,h⟩
    rwa [e,map_zero,sub_zero] at h

end Memory

end
end HilbertMetric.PolynomialFrame
