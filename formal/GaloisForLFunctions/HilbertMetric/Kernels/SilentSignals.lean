import GaloisForLFunctions.HilbertMetric.Kernels.LastVector
import GaloisForLFunctions.HilbertMetric.Kernels.DeletionDistance

/-!
# Unobserved signals under a single repeated shift

A scalar output on the state for H determines a family between H
and U. If X^r U is contained in H, there are just r new linear tests.
If the output sees every last vector, the lengths of the individual
strings stay unchanged from H.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Deletion
open Memory

variable {L H U : Family ι} {o i : ι} {m n r : ℕ}

/-- Signals in U that remain invisible under every polynomial in
the unforced shift on the state space of H. -/
def silent (U H : Family ι) (z : Dual ℝ (State H)) : Family ι where
  carrier := {x | x ∈ U ∧ ∀ p : ℝ[X], z (H.mkQ (p • x)) = 0}
  zero_mem' := ⟨U.zero_mem,fun p => by rw [smul_zero,map_zero,map_zero]⟩
  add_mem' {x y} hx hy := ⟨U.add_mem hx.1 hy.1,fun p => by
    rw [smul_add,map_add,map_add,hx.2 p,hy.2 p,add_zero]⟩
  smul_mem' c x hx := ⟨U.smul_mem c hx.1,fun p => by
    rw [smul_comm p c,map_smul,map_smul,hx.2 p,smul_zero]⟩

variable {z : Dual ℝ (State H)}

theorem silent_below (U H : Family ι) (z : Dual ℝ (State H)) :
    silent U H z ≤ U := fun _ hx => hx.1

theorem below_silent (h : Depth N H) (e : H ≤ U) (z : Dual ℝ (State H)) :
    H ≤ silent U H z := by
  intro x hx
  refine ⟨e hx,fun p => ?_⟩
  have hv : H.mkQ (p • x) = 0 := (Submodule.Quotient.mk_eq_zero H).mpr (h.1 p x hx)
  rw [hv,map_zero]

theorem silent_depth (h : Depth N H) (u : Depth n U) (e : H ≤ U) (z : Dual ℝ (State H)) :
    Depth N (silent U H z) := by
  refine ⟨fun p x hx => ⟨u.1 p x hx.1,fun q => ?_⟩,fun v => below_silent h e z (h.2 v)⟩
  rw [← mul_smul,hx.2]

/-- The finite list of tests, preceded by the original observation. -/
def monitor (U H : Family ι) (z : Dual ℝ (State H)) (r : ℕ) :
    VectorPolys ι →ₗ[ℝ] State U × (Fin r → ℝ) where
  toFun x := (U.mkQ x,fun j => z (H.mkQ ((X:ℝ[X])^j.val • x)))
  map_add' x y := by
    refine Prod.ext (map_add U.mkQ x y) ?_
    funext j
    change z (H.mkQ ((X:ℝ[X])^j.val • (x+y))) =
      z (H.mkQ ((X:ℝ[X])^j.val • x)) + z (H.mkQ ((X:ℝ[X])^j.val • y))
    rw [smul_add,map_add,map_add]
  map_smul' c x := by
    refine Prod.ext (map_smul U.mkQ c x) ?_
    funext j
    change z (H.mkQ ((X:ℝ[X])^j.val • (c • x))) = c • z (H.mkQ ((X:ℝ[X])^j.val • x))
    rw [smul_comm _ c,map_smul,map_smul]

theorem silent_kernel (h : Depth N H) (e : Absorbs H U r) (z : Dual ℝ (State H)) :
    silent U H z = LinearMap.ker (monitor U H z r) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero U).mpr hx.1) ?_
    exact funext fun j => hx.2 (X^j.val)
  intro hx
  have xu : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (congrArg Prod.fst hx)
  have hz (j : ℕ) : z (H.mkQ ((X:ℝ[X])^j • x)) = 0 := by
    by_cases hj : j < r
    · exact congrFun (congrArg Prod.snd hx) ⟨j,hj⟩
    have he := e.mono h (le_of_not_gt hj) x xu
    have hv : H.mkQ ((X:ℝ[X])^j • x) = 0 := (Submodule.Quotient.mk_eq_zero H).mpr he
    rw [hv,map_zero]
  refine ⟨xu,fun p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_smul,map_add,map_add,hp,hq,add_zero]
  | monomial j a =>
    have he (v : VectorPolys ι) : C a • v = a • v :=
      funext fun _ => (Polynomial.smul_eq_C_mul _).symm
    rw [← C_mul_X_pow_eq_monomial,mul_smul,he,map_smul,map_smul,hz,smul_zero]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem silent_bound (h : Depth N H) (u : Depth n U) (e : Absorbs H U r)
    (z : Dual ℝ (State H)) : loss (silent U H z) ≤ loss U + r := by
  letI := u.finite
  rw [loss,silent_kernel h e z,(monitor U H z r).quotKerEquivRange.finrank_eq]
  apply (Submodule.finrank_le (LinearMap.range (monitor U H z r))).trans
  rw [finrank_prod,finrank_pi,Fintype.card_fin]
  exact le_rfl

omit [Fintype ι] in
theorem silent_level (h : Depth N H) (u : Depth n U) (e : H ≤ U)
    (hz : HitsEnds H z) (i : ι) :
    level i (silent U H z) = level i H := by
  have k := silent_depth h u e z
  refine le_antisymm (level_anti h i (below_silent h e z)) ?_
  have ht := at_lateness k (mark i)
  exact lateness_le (detect_string h _ _ (hz i) ht.2)

end Deletion

end
end HilbertMetric.PolynomialFrame
