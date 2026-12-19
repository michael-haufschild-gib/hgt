import GaloisForLFunctions.HilbertMetric.Kernels.StateKernel
import GaloisForLFunctions.HilbertMetric.Kernels.PulseExperiments

/-!
# Independent site inputs suffice

The memory is spanned by injecting a single site at a time at any
set of at least N distinct controls.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι} [Fintype ι] [DecidableEq ι]

def stimulus (n : ℕ) (t : ℝ) : (ι → ℝ) →ₗ[ℝ] VectorPolys ι where
  toFun a := pulse n t a
  map_add' a b := by
    induction n with
    | zero => rw [pulse,pulse,pulse,add_zero]
    | succ n ih => rw [pulse,pulse,pulse,ih,smul_add,enter_add]
  map_smul' r a := by
    rw [RingHom.id_apply]
    induction n with
    | zero => rw [pulse,pulse,smul_zero]
    | succ n ih => rw [pulse,pulse,ih,smul_comm t r,enter_smul]

def singleState (h : Depth N L) (S : Finset ℝ) (i : S × ι) : State L :=
  response h i.1.val (fun j => if i.2 = j then 1 else 0)

theorem single_span (h : Depth N L) (S : Finset ℝ) (hn : N ≤ S.card) :
    Submodule.span ℝ (Set.range (singleState h S)) = ⊤ := by
  apply top_unique
  rw [← sample_span h S hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,a,rfl⟩
  let e := L.mkQ.comp (stimulus N t)
  rw [show response h t a = e a from rfl,e.pi_apply_eq_sum_univ a]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨t,ht⟩,i),rfl⟩)

def record (h : Depth N L) (S : Finset ℝ) : State L →ₗ[ℝ] (S × ι → ℝ) :=
  LinearMap.pi fun i => scalar h (singleState h S i)

theorem full_record (h : Depth N L) (S : Finset ℝ) (hn : N ≤ S.card) :
    Function.Injective (record h S) := by
  intro x y he
  have hz : Submodule.span ℝ (Set.range (singleState h S)) ≤
      LinearMap.ker (scalar h (x-y)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change scalar h (x-y) (singleState h S i) = 0
    rw [scalar_symm,map_sub,sub_eq_zero]
    exact congrFun he i
  rw [single_span h S hn] at hz
  exact sub_eq_zero.mp ((scalar_definite h _).mp (hz (show x-y ∈ (⊤:Submodule ℝ (State L)) from Submodule.mem_top)))

end Memory

end
end HilbertMetric.PolynomialFrame
