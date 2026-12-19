import GaloisForLFunctions.HilbertMetric.Kernels.SimultaneousPolynomials
import GaloisForLFunctions.HilbertMetric.Kernels.StateRelations

/-!
# Multiplication on the state space

The effective algebra of multiplication operators is linearly
isomorphic to the relations between the input subspaces. Its kernel
on histories is the conductor, given by separate local delays.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L H : Family ι} {n : ℕ}

variable {h : Depth N L}

def operate (h : Depth N L) (a : AlgebraMetric (metric N L)) (b : L) : End ℝ (State L) :=
  L.mapQ L (LinearMap.mul ℝ _ b.val) (fun x hx => ((algebra_metric h).mp a).2 _ b.property x hx)

theorem operate_mk (h : Depth N L) (a : AlgebraMetric (metric N L)) (b : L)
    (x : VectorPolys ι) : operate h a b (L.mkQ x) = L.mkQ (b.val*x) := rfl

def operations (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    L →ₗ[ℝ] End ℝ (State L) where
  toFun := operate h a
  map_add' b c := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective y
    change L.mkQ ((b.val+c.val)*x) = L.mkQ (b.val*x) + L.mkQ (c.val*x)
    rw [add_mul,map_add]
  map_smul' r b := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := L.mkQ_surjective y
    change L.mkQ ((r • b.val)*x) = r • L.mkQ (b.val*x)
    rw [smul_mul_assoc,map_smul]

theorem operations_mk (h : Depth N L) (a : AlgebraMetric (metric N L)) (b : L)
    (x : VectorPolys ι) : operations h a b (L.mkQ x) = L.mkQ (b.val*x) := rfl

theorem conductor_test (h : Depth N L) (b : VectorPolys ι) :
    separate L b = 0 ↔ ∀ v, b*v ∈ L := by
  constructor
  · intro e v
    have hp (i : ι) : b i • mark i ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).mp
      exact congrArg Subtype.val (congrFun e i)
    rw [← split_sites v,Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [isolate_multiple]
    exact h.1 _ _ (hp i)
  intro e
  funext i
  apply Subtype.ext
  have hu := e (mark i)
  rw [isolate] at hu
  exact (Submodule.Quotient.mk_eq_zero _).mpr hu

theorem local_powers (h : Depth N L) (b : VectorPolys ι) :
    (∀ v, b*v ∈ L) ↔ ∀ i, (X:ℝ[X])^(lateness L (mark i)) ∣ b i := by
  rw [← conductor_test h]
  constructor
  · intro e i
    apply (lateness_dvd h _ _).mp
    apply (Submodule.Quotient.mk_eq_zero L).mp
    exact congrArg Subtype.val (congrFun e i)
  intro e
  funext i
  apply Subtype.ext
  exact (Submodule.Quotient.mk_eq_zero L).mpr ((lateness_dvd h _ _).mpr (e i))

theorem ineffective (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    LinearMap.ker (operations h a) = LinearMap.ker ((separate L).comp L.subtype) := by
  ext b
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,conductor_test h]
  constructor
  · intro e x
    apply (Submodule.Quotient.mk_eq_zero L).mp
    exact LinearMap.congr_fun e (L.mkQ x)
  intro e
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := L.mkQ_surjective y
  exact (Submodule.Quotient.mk_eq_zero L).mpr (e x)

theorem operation_size (h : Depth N L) (a : AlgebraMetric (metric N L)) :
    finrank ℝ (LinearMap.range (operations h a)) = relationCount L := by
  rw [← (operations h a).quotKerEquivRange.finrank_eq,ineffective,
    ((separate L).comp L.subtype).quotKerEquivRange.finrank_eq,relations]
  rfl
end Memory

end
end HilbertMetric.PolynomialFrame
