import GaloisForLFunctions.HilbertMetric.Kernels.HistoryGeometry

/-!
# The Euclidean structure on the space of missing readings

Classes of histories are states. The scalar product measured at the
layers descends to a positive definite symmetric form on these classes.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι}

def stateTest (h : Depth N L) (v : VectorPolys ι) : State L →ₗ[ℝ] ℝ :=
  L.liftQ (pairing N L v) (fun _ hw => overlap_vanish h hw v)

theorem test_mk (h : Depth N L) (v w : VectorPolys ι) :
    stateTest h v (L.mkQ w) = overlap N L w v := rfl

def tests (h : Depth N L) : VectorPolys ι →ₗ[ℝ] (State L →ₗ[ℝ] ℝ) where
  toFun v := stateTest h v
  map_add' v w := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := L.mkQ_surjective x
    rw [LinearMap.add_apply,test_mk,test_mk,test_mk,exchange,overlap_add,exchange _ _ v,
      exchange _ _ w]
  map_smul' r v := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := L.mkQ_surjective x
    rw [LinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,test_mk,test_mk,exchange,
      overlap_smul,exchange]

def scalar (h : Depth N L) : State L →ₗ[ℝ] State L →ₗ[ℝ] ℝ :=
  L.liftQ (tests h) (by
    intro v hv
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := L.mkQ_surjective x
    change overlap N L z v = 0
    rw [exchange,overlap_vanish h hv])

theorem scalar_mk (h : Depth N L) (v w : VectorPolys ι) :
    scalar h (L.mkQ v) (L.mkQ w) = overlap N L v w := exchange _ _ w v

theorem scalar_symm (h : Depth N L) (x y : State L) : scalar h x y = scalar h y x := by
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  obtain ⟨w,rfl⟩ := L.mkQ_surjective y
  rw [scalar_mk,scalar_mk,exchange]

theorem scalar_nonnegative (h : Depth N L) (x : State L) : 0 ≤ scalar h x x := by
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  rw [scalar_mk]
  exact overlap_nonneg _ _ _

theorem scalar_definite (h : Depth N L) (x : State L) : scalar h x x = 0 ↔ x = 0 := by
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  rw [scalar_mk,overlap_zero h,← LinearMap.mem_ker,Submodule.ker_mkQ]

end Memory

end
end HilbertMetric.PolynomialFrame
